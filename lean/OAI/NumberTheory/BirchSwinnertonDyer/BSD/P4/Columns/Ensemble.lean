module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.FinitePulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PlaceOver.PlaceOverCompact

/-!
# Partition and assembly of columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory P2 P3

variable {v : Place ℚ}

/-- Partition of the place space. -/
def Partition {I : Type*} (U : I → Zone v) : Prop :=
  ∀ x, ∃! i, x ∈ U i

lemma Partition.sum {I : Type*} [Fintype I] {U : I → Zone v} (h : Partition U) :
    ∑ i, flag (U i) = 1 := by
  refine LocallyConstant.ext (fun x => ?_)
  obtain ⟨i,hi,hx⟩ := h x
  calc
    _ = ∑ j, flag (U j) x := map_sum (LocallyConstant.evalAddMonoidHom x) (fun j => flag (U j)) _
    _ = flag (U i) x := Fintype.sum_eq_single i (fun j hj => flag_out fun h => hj (hx j h))
    _ = _ := flag_in hi

/-- Partition with choices attached. Use `Log.Shape` (carries the
finiteness data) for the index type. -/
lemma exists_partition {A : Type*} (P : A → PlaceOver v → Prop)
    (h : ∀ x, ∃ U : Zone v, x ∈ U ∧ ∃ a, ∀ y ∈ U, P a y) :
    ∃ (I : Log.Shape) (U : I → Zone v) (a : I → A),
      Partition U ∧ ∀ i x, x ∈ U i → P (a i) x := by
  classical
  let := PlaceOver.compactSpace v
  choose U hu hx using h
  choose a ha using hx

  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x).carrier)
    (fun x => (U x).isClopen.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  let tag := LocallyConstant.unflip (fun x : s => flag (U x))
  let I := Set.range tag
  let : Fintype I := tag.range_finite.fintype
  let V (i : I) : Zone v :=
    ⟨tag ⁻¹' {i.val}, ⟨isOpen_compl_iff.mp
      (tag.isLocallyConstant ({i.val}ᶜ)),tag.isLocallyConstant _⟩⟩
  have aux (i : I) : ∃ a, ∀ x ∈ V i, P a x := by
    obtain ⟨y,hy⟩ := i.prop
    obtain ⟨j,hj,hjy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    refine ⟨a j, fun x hx => ha j x ?_⟩
    have h : tag x = tag y := Eq.trans hx hy.symm
    have e : flag (U j) x = flag (U j) y := congrFun h ⟨j,hj⟩
    by_contra hn
    rw [flag_out hn, flag_in (show y ∈ U j from hjy)] at e
    exact zero_ne_one e
  choose a' ha' using aux
  exact ⟨.of I, V, a', fun x => ⟨⟨tag x,x,rfl⟩,rfl,fun _ h => Subtype.ext (Eq.symm h)⟩, ha'⟩


lemma congruent_local {l : ℕ} {f g : Local v ℤ}
    (h : ∀ x, (f x : ZMod l) = g x) : Congruent l f g := by
  obtain ⟨z,e⟩ := congruent_pi_local (fun _ : Unit => h)
  exact ⟨_,congrFun e ()⟩

variable {D : Type*} [Category* D] [Preadditive D]

structure Ensemble (C : Coeff) (W : Pole ⥤ D) (v : Place ℚ) (s t r : ℝ) where
  I : Log.Shape
  score : I → Score C W v s t r
  partition : Partition (fun i => (score i).seat.U)

namespace Ensemble

variable {s t r : ℝ} {C : Coeff} {W : Pole ⥤ D} (hW : Rect.Binary 0 W)
variable (E : Ensemble C W v s t r)

def signal : Stream C W ((Pane.band v s t).obj W) r :=
  Stream.combine (fun i => (E.score i).signal hW)

/-- The assembled wire lifts have global formula over the entire focus place. -/
lemma lift {Z : Pole} {p : Nat.Primes} {n : ℕ} {κ : Local v (C.ι → ℤ)}
    (L : ∀ i, (E.score i).Certificate Z p n κ)
    (hd : ∀ i, ((E.score i).wide hW).Delayed r) :
    ∃ wire, (E.signal hW).Lift Z p n wire ∧
      ∀ a, wire a ≫ (Pane.band v s t).read W Z =
        emit hW (Pane.band v s t) (κ.map (fun c => c a)) := by
  choose wire lw e using fun i => (L i).lift hW (hd i)
  refine ⟨fun a => ∑ i, wire i a, Stream.combine_lift _ lw, fun a => ?_⟩
  simp_rw [Preadditive.sum_comp, e]
  rw [← map_sum, ← Finset.sum_mul, E.partition.sum, one_mul]


lemma feeds {p : Nat.Primes} (E : Ensemble C W (.finite p) 0 t r)
    {Z : Pole} {ℓ : Nat.Primes} {n : ℕ} {κ : Local (.finite p) (C.ι → ℤ)}
    (L : ∀ i, (E.score i).Certificate Z ℓ n κ)
    (hd : ∀ i, (E.score i).pre = r)
    {η : PlaceOver (.finite p) → GalAbs ℚ} {w : C.ι → ZMod (ℓ.val ^ n)}
    (hκ : ∀ x a, (κ x a : ZMod (ℓ.val ^ n)) = (actMod C ℓ n (η x)).mulVec w a) :
    (E.signal hW).Feeds Z η ℓ n w := by
  obtain ⟨wire,hw,e⟩ := E.lift hW L (fun i => (E.score i).no_delay hW (hd i))
  refine ⟨wire, hw, fun U a z h => ?_⟩
  rw [← Category.assoc, e, emit_mask, ← emit_flag hW, ← map_zsmul]
  refine Congruent.map (congruent_local fun x => ?_) _
  change ((flag U x * κ x a : ℤ) : ZMod (ℓ.val ^ n)) =
    ((z * flag U x : ℤ) : ZMod (ℓ.val ^ n))
  by_cases hx : x ∈ U
  · rw [flag_in hx, mul_one, one_mul, hκ]
    exact h x hx
  · rw [flag_out hx, zero_mul, mul_zero]

def Reproduces (E : Ensemble C W arch s t s) (e : C.ι → ℤ) : Prop :=
  ∀ i, (E.score i).Reproduces e


namespace Reproduces

variable {E : Ensemble C W arch s t s} {e : C.ι → ℤ}

lemma prefix_entry (h : E.Reproduces e) (a) : (E.signal hW).entry a t = e a • 𝟙 _ := by
  rw [Ensemble.signal, Stream.combine_entry]
  simp_rw [(h _).signal, ← emit_flag hW]
  rw [← Finset.smul_sum, ← map_sum, E.partition.sum, emit_one]

lemma lift (h : E.Reproduces e)
    {Z : Pole} {p : Nat.Primes} {n : ℕ} {κ : Local arch (C.ι → ℤ)}
    (L : ∀ i, (E.score i).Certificate Z p n κ) :
    ∃ wire, (E.signal hW).Lift Z p n wire := by
  obtain ⟨_,w,_⟩ := E.lift hW L (fun i => (h i).delayed hW)
  exact ⟨_,w⟩

end Reproduces

end Ensemble
namespace Ensemble


open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Type*} [Ring R] {L : Plot R} {ι : Type} {B : Budget ι}
  {v : ι → Place ℚ} {s t r : ι → ℝ} {C : Coeff}
  {rings : ι → Subring R} {W : ∀ i, Pole ⥤ RawOver (rings i)}

lemma good (hW : Tidy L B W)
    (E : ∀ i, Ensemble C (W i) (v i) (s i) (t i) (r i))
    (a : ι → C.ι) (z : ι → ℝ)
    (hin : ScaledModerate B.v B.T (fun i => (t i - s i)⁺))
    (hout : ScaledModerate B.v B.T (fun i => (z i - r i)⁺))
    (hI : B.Fits (fun i => (E i).I))
    (h : L.GoodOver (B.comp Sigma.fst) (fun ix : Σ i, (E i).I =>
      (((E ix.1).score ix.2).signal (hW.binary ix.1)).entry (a ix.1) (z ix.1))) :
    L.GoodOver B (fun i => ((E i).signal (hW.binary i)).entry (a i) (z i)) :=
  Plot.GoodOver.sum hI (fun i x => (((E i).score x).signal (hW.binary i)).entry (a i) (z i))
    (hW.fits (WidthOK.band_iff.mpr hin)) (hW.fits (WidthOK.band_iff.mpr hout)) h

end Ensemble
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
