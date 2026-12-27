module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Layout.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Puncture

/-!
# Reading cohomology in the Thom construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration

open CategoryTheory Common Plate BSDSpec.RegImage Slat Slots
open P6.PathMark.Thom

variable {G : Type} [Group G] (D : Bank G)

/-! ## Boundary rows -/

lemma run_diag (i : D.Cell) {M : Type} [AddCommGroup M]
    (f : (Σ t, D.obj i ⟶ D.obj t) → M) :
    (D.dia.δ i).run f = ∑ t : Face D i, i.val.bord t.val •
      f ⟨shorter D i t,t.val.head⟩ := by
  let g := Function.extend D.mark f (fun _ => 0)
  have hg (p) : g (D.mark p) = f p := Function.Injective.extend_apply D.mark_inj _ _ p
  rw [show f = fun p => g (D.mark p) from funext (fun p => (hg p).symm)]
  change ((D.dia.δ i).map D.mark).run g = _
  rw [D.markδ]
  have h : i.val.edge.All (fun t => t ∈ i.val.bord.support) :=
    Word.all_iff.mpr fun t ht => Finsupp.mem_support_iff.mpr ((i.val.coeff_edge t) ▸ ht)
  rw [← Word.expansion h,Word.run_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have e : D.mark (y:=D.obj i) ⟨shorter D i t,t.val.head⟩ = t.val := t.val.tag_core
  dsimp only
  rw [Word.run_zsmul,Word.run_single,Slat.coeff_edge,e]

lemma run_fin {I M : Type} [Fintype I] [AddCommGroup M] (x : Word I)
    (z : I → ℤ) (hz : ∀ i, x.coeff i = z i) (f : I → M) :
    x.run f = ∑ i, z i • f i := by
  have h : x.All (fun i => i ∈ Finset.univ) := Word.All.of_forall fun _ => Finset.mem_univ _
  rw [← Word.expansion h,Word.run_sum]
  simp [hz]

lemma run_head (i : D.Cell) {M : Type} [AddCommGroup M]
    (f : (Σ t, D.obj i ⟶ D.obj t) → M) (v : M) (z : D.Cell → ℤ)
    (g : Face D i ⊕ Unit → M)
    (p : ∀ t, f ⟨shorter D i t,t.val.head⟩ = g (.inl t))
    (q : v = g (.inr ())) :
    -((D.dia.δ i).run f) + v =
      ∑ t : Face D i ⊕ Unit, coeff D z (.inr (.inl i)) t • g t := by
  rw [run_diag,Fintype.sum_sum_type]
  simp [coeff,neg_smul,p,q]

variable {D} (k : ℕ) {r : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
  (h : (ground R).Smooth) (Φ : G →* SquareGL R r)
  {d : ℕ} (y : D.dia.Intro (-(d:ℤ)))
  {z : D.Cell → ℤ} (hz : ∀ i, y.word.coeff i = z i)

abbrev whole : Dia (QP ℚ) := route k (ground R) h Φ y

open Tile

include hz in
lemma checked (i : Slots.I D) {M : Type} [AddCommGroup M]
    (f : (Σ l, total k r D h i ⟶ total k r D h l) → M) :
    letI := finiteEdges D i
    ((whole k h Φ y).δ i).run f =
      ∑ e : Edges D i, coeff D z i e •
        f ⟨dst D i e,(arrow k D h Φ i e).restrict _ h⟩ := by
  rcases i with _|(i|i)
  · erw [rowB k _ h ((flag Φ y).tag (VI.gl R r))]
    let : Fintype D.Cell := D.fin.fintype
    exact run_fin y.word z hz (fun i => f ⟨.inr (.inr i),((sec0 k r).bc (ground R)).restrict _ h⟩)
  · erw [rowH k _ h ((flag Φ y).tag (VI.gl R r)) i]
    exact run_head D i
      (fun b => f ⟨.inr (.inl b.1),(stepH k h (Φ b.2)).restrict _ h⟩)
      (f ⟨.inr (.inr i),((hyp0 k r).bc (ground R)).restrict _ h⟩)
      z _ (fun _ => rfl) rfl
  · exact run_diag D i
      (fun b => f ⟨.inr (.inr b.1),(stepQ h (Φ b.2)).restrict _ h⟩)

/-- Present the diagram using the edges of the explicit cone. -/
@[instance_reducible]
def present : Layout (whole k h Φ y) where
  fin := Slots.fin D
  E := Edges D
  edges := finiteEdges D
  dst := dst D
  c := coeff D z
  arrow := (cone k D h Φ).arrow
  run i := checked k h Φ y hz i

open RdAux

variable (t : ℤ)

/-- Read on the explicit cone. -/
@[instance_reducible]
def castReads :
    Reads models j ((cone k D h Φ).diagram d z) (2*r) t (parcel (whole k h Φ y) (2*r) t) :=
  (present k h Φ y hz).reads (2*r) t

/-! ## Anchors -/

open P6.PathMark Character.Space

lemma restricts (u : (whole k h Φ y).BQ.slice (2*r)) (q : ℚ) :
    (cone k D h Φ).Restricts (castReads k h Φ y hz t) u q ↔
      (bowRoute k _ h Φ y).BQ u =
        q • (q' k _ h r).BQ (slice (r+(k+1)) r).eval :=
  restrict_iff u (vertex D) (q' k _ h r) q (bowRoute k _ h Φ y)
    (bow_mat _ _ _ _ _)

open scoped P6.RegImage

lemma root_smooth (E : EC ℚ) : (ground E.sap.S).Smooth := E.sap.smooth

abbrev root (E : EC ℚ) : B' k _ (root_smooth E) ⟶ E.qp :=
  (B k _).projRestrict _ (root_smooth E) ≫ E.sap.ι

lemma source (E : EC ℚ) (Ψ : G →* SquareGL E.sap.S r)
    (u : (whole k (root_smooth E) Ψ y).BQ.slice (2*r))
    (x : Sprite E.qp 1)
    (hr : 1 + 2*k + (1+d) = 2*r)
    (e : u.val = (pinRoute k _ (root_smooth E) Ψ y).BQ (
      (B' k _ (root_smooth E)).bqCup
        ((root k E).BQ (run x))
        ((oB k _ (root_smooth E)).BQ (slice (k+1) k).eval))) :
    (cone k D (root_smooth E) Ψ).Source
      (castReads k (root_smooth E) Ψ y hz t) (puncture E) x.val u := by
  refine source_boundary (present k (root_smooth E) Ψ y hz) u (Slots.base D)
    (root k E) (oB k _ (root_smooth E)) x (pinRoute k _ (root_smooth E) Ψ y)
    rfl ?_ (by omega)
    ((cone k D (root_smooth E) Ψ).fromSource (puncture E) x.val) rfl ?_ e
  · rintro (_|l) hne
    · exact (hne rfl).elim
    · rfl
  · rintro (_|l) hne
    · exact (hne rfl).elim
    · rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Calibration
