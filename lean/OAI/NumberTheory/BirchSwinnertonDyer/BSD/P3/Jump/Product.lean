module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Cadenza

/-! # Augmenting a root product using one line

Divisibility by a list of roots through r in an auxiliary track Y means
rod order (for the product of linear factors) at least r times list length.
Also suppose vanishing along an affine line through s; let it pass through
(X=0,Y=c). Then X-record through d augments the root list by c at depth
min(r,s)-d. And vanishing at c through r yields vanishing through r+s-d.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

lemma Bound.split {x y : Cp p} {s} (hs : 0 < s) (hx : Bound 0 x) (hy : Bound 0 y)
    (h : Bound s (x*y)) :
    ∃ u ∈ Icc (0:ℝ) 1, Bound (u*s) x ∧ Bound ((1-u)*s) y := by
  by_cases hx' : Bound s x
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simpa,by simpa⟩
  rw [Bound,not_le] at hx'
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hx'.ne_top
  have ha0 : 0 ≤ a := WithTop.coe_le_coe.mp (hx.trans_eq ha.symm)
  have ha1 : a ≤ s := WithTop.coe_le_coe.mp (ha.le.trans hx'.le)
  refine ⟨a/s,⟨by positivity,(div_le_one hs).mpr ha1⟩,?_,?_⟩

  · rw [div_mul_cancel₀ _ hs.ne']; exact ha.le
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hs.ne', Bound]
  rw [Bound,AddValuation.map_mul, ← ha] at h
  by_contra! hb
  exact h.not_gt (by simpa only [← WithTop.coe_add, add_sub_cancel] using
    WithTop.add_lt_add_left (WithTop.coe_ne_top (a := a)) hb)

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Window
variable (W : Window p C) (t : Track)

/-- Divisibility by the list of roots through r. -/
def factors (l : List (TiltInt p)) (r : ℝ) :=
  W.order t (bouquet l) (l.length * r)

lemma factors_anti (l) : Antitone (W.factors t l) :=
  fun _ _ h => W.order_anti _ _ (mul_le_mul_of_nonneg_left h (by positivity))

@[simp] lemma factors_nil (r) : W.factors t [] r = ⊤ :=
  W.order_top _ _ (by simp)

lemma factors_singleton (b r) : W.factors t [b] r = (W.pad t).van (bud b).val r := by
  simp [factors,bouquet,W.order_root]

end Window

namespace Plane.Cool

variable {W : Window p C} {P : Plane W} (h : P.Cool) (g : Stroke p)
    {c : TiltInt p} {f : El W.room} {r s : ℝ}
include h

lemma through (b) : P.Valid (g.through b) 1 := h.valid ..


/-- Line order s plus Y vanishing through r gives order r+s. -/
lemma through_gain
    (hf : f ∈ P.total 1 P.y.A)
    (hx : f ∈ P.order (g.through (g.read c)) s)
    (hy : f ∈ P.padY.van (bud c).val r) (d) :
    P.padX.low d ❯ f ∈ P.padY.van (bud c).val (r+s-d) := by
  let l := (h.through g (g.read c)).full (.root (bud c))
  have ht := (l.test 1 1 (r+s)).get hf
    (((l.order _).gives hx).and ((l.vanY _).gives hy))
    (fun _ _ h => by linarith [h.1,h.2])
  refine P.swap.tayY_of_point (b := 0) ?_ d
  rw [P.point_swap]
  refine mem_of_le (P.test_mono (Eventually.of_forall fun n x y e => ?_) le_rfl) ht
  simp [h.x,h.y] at e
  simpa [region,h.x,h.y,Stroke.through_d] using And.intro (g.bound e.1 e.2 le_rfl) e.2

/-- Test for total power through s after augmenting the list by c. -/
lemma through_region (hf : f ∈ P.total 1 P.y.A) {l} (hl : l ≠ [])
    (hx : f ∈ P.order (g.through (g.read c)) s)
    (hy : f ∈ W.factors P.y l s) :
    f ∈ P.test (P.region (.rod (.root 0)) (bouquet (c :: l)) 1
      ((c :: l).length : ℝ)⁻¹) s := by
  let lens := (h.through g (g.read c)).full (bouquet l)
  have hl1 : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.mpr hl
  have hl0 : (0 : ℝ) < l.length := zero_lt_one.trans_le hl1
  refine lens.cloud hf (((lens.order _).gives hx).and ((lens.orderY _).gives hy))
    (Eventually.of_forall fun n => ⟨1,zero_le_one,fun x y e => ?_⟩)
  -- v(X), v(product) both at least cool
  rw [region,h.x,h.y,one_mul,show (Bow.rod (.root (0 : Center p))).d n = 1 from rfl,Nat.cast_one,mul_one,
    bouquet_d (List.cons_ne_nil _ _), mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast (List.length_pos_iff.mpr
      (List.cons_ne_nil c l)).ne'),one_mul] at e
  have hs := cool_pos p n
  have hy0 := (Rod.unit ..).mp (e.2.mono hs.le)
  refine ⟨(Bow.unit _ _ _ hy0).mp (e.1.mono hs.le),hy0,?_⟩
  simp [bouquet_cons hl,Bow.apply,Rod.apply] at e
  obtain ⟨u,⟨hu0,hu⟩,hc,hp⟩ := Bound.split hs (hy0.sub ((bud c).bound n))
    ((Rod.unit ..).mpr hy0) e.2
  refine ⟨u,hu,(1-u)/l.length,(div_le_one hl0).mpr (by linarith), ?_,?_⟩

  · simp only [region,h.x,h.y,bouquet_d hl,Stroke.through_d,
      Nat.cast_one,mul_one]
    refine ⟨g.bound e.1 hc (mul_le_of_le_one_left hs.le hu), ?_⟩
    rwa [mul_right_comm, div_mul_cancel₀ _ hl0.ne']
  · rintro z _ ⟨ha,hb⟩
    calc
      _ = u*s + (1-u)*s := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hu0)
        (by rw [div_mul_eq_mul_div, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              ((le_div_iff₀' hl0).mpr hb) (by linarith))

lemma through_augment
    (hf : f ∈ P.total 1 P.y.A)
    (hx : f ∈ P.order (g.through (g.read c)) s)
    {l} (hy : f ∈ W.factors P.y l s) (d) :
    P.padX.low d ❯ f ∈ W.factors P.y (c :: l) (s-d) := by
  by_cases hl : l = []
  · rw [hl,W.factors_singleton]
    simpa only [zero_add] using h.through_gain g hf hx (r := 0)
      (by rw [Console.van_top _ _ le_rfl]; exact mem_top _) d
  let lens := P.rect (.root 0) (bouquet (c :: l))
  refine (lens.orderY _).get (mem_top _)
    ((lens.tayX (mem_top _) ((lens.test ..).gives (h.through_region g hf hl hx hy)) d).and
     ((lens.degX _).gives (P.padX.apply_low ..))) ?_
  rintro z _ ⟨ha,hb⟩
  exact (le_inv_mul_iff₀ (by exact_mod_cast List.length_pos_iff.mpr (List.cons_ne_nil c l))).mp (by linarith)

end Plane.Cool

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
