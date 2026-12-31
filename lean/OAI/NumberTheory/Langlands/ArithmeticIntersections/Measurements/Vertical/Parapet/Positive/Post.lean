module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Postage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# A single countable diagram for posting at a continuous price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

open Assembly Model

/-- Checking an individual grade threshold. -/
def Station {D : Stage p N κ} (w : World D) (a : Apt N)
    (S : Finset (Cell Plane)) (C : Cell Plane) (b r : ℝ) (X : Raw p Ls) :=
  ∃ Y, w.Val 0 Y r ∧ Graph w a S C 0 b X Y

variable {D : Stage p N κ} {w v : World D} {a : Apt N} {X : Raw p Ls}
variable {S : Finset (Cell Plane)} {C : Cell Plane} {b r : ℝ}
variable [Engine] [Nontrivial N]

lemma Definable.station (p : ℕ) [Fact p.Prime] (a : Apt N)
    (hC : C ∈ S) (b r : ℝ) (T : Term I) :
    Definable p N I (fun c X => Station c.w a S C b r (aeval X T)) := by
  let v : Term (I ⊕ Unit) := MvPolynomial.X (.inr ())
  refine (ex (and (val p N 0 r v)
    (graph p a S hC 0 b (MvPolynomial.rename Sum.inl T) v))).iff ?_
  intro c X
  simp only [v, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨Y,k⟩; exact ⟨_,k⟩
  · rintro ⟨Y,k⟩; exact ⟨fun _ => Y,k⟩
lemma Station.extend (h : Station w a S C b r X) (hv : w ≤ v) :
    Station v a S C b r X :=
  h.imp fun _ k => ⟨k.1.extend hv,(Relay.extend hv).graph k.2⟩

lemma station_iff {M : Model D.rawData} [Good M] (hs : Cell.IsSubdivision S ⊤) (hC : C ∈ S)
    (hx : w.Val 0 X b) :
    (∃ v, w.Free v ∧ Station v a S C b r X) ↔ Grade ((M.cuts w 0 a).proj C (M.val w 0 X)) r := by
  constructor
  · rintro ⟨v,k,Y,hy,g⟩
    rw [← grade_map_iff k, Good.map_cuts, Good.map_val k.le hx.live,
      g.correct hs hC (hx.extend k.le).1 hy.live]
    exact (grade_val hy.live _).mpr hy
  · intro h
    obtain ⟨u,k,Y,hy,e⟩ := Good.represent ((M.cuts w 0 a).proj C (M.val w 0 X))
    change w.Free u at k
    have h := grade_map k.le h
    rw [e] at h
    rw [Good.map_cuts,Good.map_val k.le hx.live] at e
    obtain ⟨v,l,g⟩ := (graph_iff hs hC (hx.extend k.le) hy).mpr e
    exact ⟨_,k.trans l,_,((grade_val hy _).mp h).extend l.le,g⟩


/-- Given a value bound, the dominance condition on profiles at a continuous
price has a countable positive diagram. -/
theorem diagram_post (p : ℕ) [Fact p.Prime] (a : Apt N) (b : ℝ) {f : Plane → ℝ}
    (hf : Continuous f) :
    ∃ F : Code N Unit, ∀ {L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
      [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
      (M : Model D.rawData) [Good M] {w : World D} {X}, w.Val 0 X b →
        (F.Poss w (fun _ => X) ↔ Posted M a w X f) := by
  obtain ⟨B,hc,hb⟩ := Cell.exists_countable_basis (E := Plane)
  let : Countable B := hc
  let A := {q : B × ℚ // ∀ z ∈ q.1.val, (q.2 : ℝ) ≤ f z}
  let C (i : A) := i.val.1.val
  let r (i : A) : ℝ := i.val.2
  choose S hs hC using fun i => Cell.exists_isSubdivision_mem (d := C i) le_top
  obtain ⟨F,hF⟩ := Definable.all fun i =>
    Definable.station p a (hC i) b (r i) (MvPolynomial.X ())
  simp only [MvPolynomial.aeval_X] at hF
  refine ⟨F,fun {L Ω Ls κ _ _ D} M _ w X hx => ?_⟩
  constructor

  · rintro ⟨v,k,h⟩ z
    have g := (hF ⟨L,Ω,Ls,κ,D,v⟩ _).mp h
    refine firm fun d hd => ?_
    obtain ⟨q,l,m⟩ := exists_rat_btwn (WithTop.coe_lt_coe.mp hd)
    obtain ⟨E,he,hz,hE⟩ := hb z _ (hf.continuousAt.eventually (lt_mem_nhds m))
    let i : A := ⟨(⟨_,he⟩,q),fun _ hx => le_of_lt (hE hx)⟩
    have hi := (station_iff (M := M) (hs i) (hC i) hx).mp ⟨_,k,g i⟩
    exact level_ge hz (hi.mono l.le)
  · intro post
    have acquire i (u : World D) (hu : w ≤ u) :
        ∃ v, u.Free v ∧ Station v a (S i) (C i) b (r i) X := by
      rw [station_iff (M := M) (hs i) (hC i) (hx.extend hu), grade_proj_iff]
      exact .of_forall fun z hz => (WithTop.coe_le_coe.mpr (i.property z hz)).trans
        (post.extend hu hx.live z)
    obtain ⟨v,k,g⟩ := gather (w := w) (fun i v _ => Station v a (S i) (C i) b (r i) X)
      (fun i u hu => let ⟨_,l,h⟩ := acquire i u hu; ⟨_,l,h⟩) (fun _ _ _ _ h => h.extend)
    exact ⟨_,k,(hF ⟨L,Ω,Ls,κ,D,v⟩ _).mpr g⟩

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
