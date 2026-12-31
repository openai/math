module

public import OAI.NumberTheory.Langlands.ED.Physical.Flash

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

/-- Rank-one source prepared for a physical test. -/
structure Spark (s : Scalar R) (q : Labels) (X : Cargo R Bool) : Prop where
  vertical : s.Vertical X.D X.A
  diag (A B : ℚ) : 0 < A+B → diagonal A B + reset ∈ X.D ∧
    brank (X.A (diagonal A B + reset)) = (A:ℝ) + (B:ℝ)
  entry : vert s X (axis true) (axis false) = q.val

variable [Division.Laws] [PencilExtension.{0}] [AnomalyAPI] [R.Coherent]
variable {q : Labels} {X : Cargo R Bool}

namespace Spark

omit [AnomalyAPI] [R.Coherent] in
lemma test (h : Spark s q X) (v : s.Valid) : Test s (shift X) := by
  have b : Loaded s (shift X) := Loaded.ride (X := X) (h.vertical.family v) reset
  exact ⟨b.upper,b.pencil,fun _ g => h.vertical.neutral _ g,h.diag⟩

def page (s : Scalar R) (X : Cargo R Bool) (a b : Bool → ℂ) : Torch R Bool :=
  ⟨shift X,a,b,vert s X b a⟩

variable (v : s.Valid)
include v

omit [AnomalyAPI] [R.Coherent] in
lemma openCap (h : s.Vertical X.D X.A) (a b : Bool → ℂ) :
    cap (page s X a b) [] = (vert s X b a).z := by
  have z : Loaded s X := h.family v
  change dxy b a (drift (blow reset) X).rk 0 = _
  rw [z.ride_rk,dxy_translate]
  exact h.dxy_eq ..

lemma openGate (h : s.Vertical X.D X.A) {Y : Cargo R Bool}
    (k : s.Vertical Y.D Y.A) (a b c g : Bool → ℂ) :
    gate s (page s X a b) [] (page s Y c g) =
      -(vert s X b a).w * conj (vert s Y g c).w := by
  have x : Loaded s X := h.family v
  have y : Loaded s Y := k.family v
  let m := blow reset
  change dxy (leftRow b) (rightRow g) (dxy (leftRow a) (rightRow c)
    (pair s (drift m X) (drift m Y)).rk) 0 = _
  rw [Loaded.rk_drift m m x y (x.ride reset) (y.ride reset),dxy_translate,dxy_translate,neg_mul]
  exact h.vv_dxy v k (x.isBox y) ..

omit [AnomalyAPI] [R.Coherent] in
lemma star_vert (h : s.Vertical X.D X.A) (a b : Bool → ℂ) :
    star (vert s X a b) = vert s X b a := by
  change Label.mk (conj (vgram X.D X.A a b)) (-s.vomega X.D X.A a b) = _
  rw [h.conj_vgram v, ← h.vomega_swap v b a]
  rfl

variable {t : Tests R} (p : ∀ q, Spark s q (t q))
include p

omit [AnomalyAPI] [R.Coherent] in
lemma page_mem {T} (k : T ∈ bank (fun q => shift (t q))) :
    ∃ q a b, T = page s (t q) a b := by
  rcases k with (⟨q,rfl⟩|⟨q,rfl⟩)
  · exact ⟨q,axis false,axis true, by unfold page; rw [(p q).entry]; rfl⟩
  · refine ⟨q,axis true,axis false,?_⟩
    unfold page
    rw [← star_vert v (p q).vertical,(p q).entry]
    rfl

theorem physical : IsPhysical s (fun q => shift (t q)) where
  test q := (p q).test v
  cycles := by
    apply cycles
    intro T k
    obtain ⟨q,a,b,rfl⟩ := page_mem v p k
    have h := (p q).vertical
    refine ⟨?_,openCap v h a b,?_⟩
    · exact Loaded.ride (X := t q) (h.family v) reset
    · intro U i
      obtain ⟨r,c,g,rfl⟩ := page_mem v p i
      exact openGate v h (p r).vertical a b c g
  vertical q _ _ Y k x y := by
    have h := shot_vertical (X := t q) v (p q).vertical Y k x y
    rwa [(p q).entry] at h
  horizontal q _ _ _ k x y := by
    have h := shot_horizontal (X := t q) v (p q).vertical k x y
    rwa [(p q).entry] at h

end Spark

theorem exists_physical (v : s.Valid) (h : ∀ q, ∃ X, Spark s q X) :
    ∃ t, IsPhysical s t := by
  choose t p using h
  exact ⟨_,Spark.physical v p⟩

end OAI.NumberTheory.Langlands.ED.Physical
