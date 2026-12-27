module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeviceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Price bounds for devices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H
open Flat
open scoped NNReal

namespace Factor
open Format

variable {P K Λ A I J : Type} [Field K] [Finite Λ]

lemma price_budget (p : TF P K) (C : Factor P K Λ)
    {L M : Layout P I} {a : Λ → I → K} {c : ℝ}
    (hf : M.fmt = L.fmt) (h : ∀ i, M.score i ≤ L.score i + c) :
    (C * of M a).price p ≤ (C * of L a).price p + c := by
  rw [← price_mul_cash, mul_assoc, of_mul_cash]
  apply price_select p C id _ (fun _ _ => rfl) (fun _ i _ => h i)
  intro x i j ha
  rw [hf] at ha
  exact ha

/-- Applying a kernel at the second location only. -/
lemma price_second (p : TF P K) (C : Factor P K Λ)
    {L : Layout P A} {x : P} {f : I → ℝ} {g : J → ℝ}
    {a : Λ → A × I → K} {b : Λ → A × J → K}
    (k : I → J → K)
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(f i - g j))
    (hf : ∀ l u j, (Function.support (fun i => a l (u,i) * k i j)).Finite)
    (hb : ∀ l u j, b l (u,j) = ∑ᶠ i, a l (u,i) * k i j) :
    (C * of (L.prod (.leg x g)) b).price p ≤
      (C * of (L.prod (.leg x f)) a).price p := by
  classical
  let z (r : A × I) (s : A × J) := (if r.1 = s.1 then 1 else 0) * k r.2 s.2
  have fin : ∀ l s, (Function.support (fun r => a l r * z r s)).Finite := by
    rintro l ⟨u,j⟩
    refine ((hf l u j).image (Prod.mk u)).subset ?_
    rintro ⟨v,i⟩ h
    by_cases e : v = u
    · subst v
      exact ⟨i, by simpa [z] using h, rfl⟩
    exact False.elim (h (by simp [z,e]))
  apply price_kernel₀ p C z _ _ fin
  · rintro l ⟨u,j⟩
    rw [finsum_curry _ (fin l (u,j)), finsum_eq_single _ u]
    · simp [z, hb]
    · intro v e; simp [z,e]
  · refine (Sep.delta _ _ (morph_fst.comp morph_fst) (morph_fst.comp morph_snd)).mul ?_
    exact Local.sep (p := x) fun _ _ h => congrArg₂ k (h.1.2 rfl) (h.2.2 rfl)
  · rintro ⟨u,i⟩ ⟨v,j⟩
    by_cases e : u = v
    · subst v; simpa [z] using hc i j
    simp [z,e]

omit [Finite Λ] in
lemma of_swap (L : Layout P I) (M : Layout P J) (a : Λ → I × J → K) :
    of (L.prod M) a = of (M.prod L) (fun l r => a l (r.2,r.1)) := by
  exact of_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => add_comm _ _)
    (fun _ _ => rfl)

end Factor
namespace Table.Device

variable {F : Type} [Field F] [NumberField F] [Places F] {Λ A : Type} [Finite Λ]
variable {K : Type} [Field K] (d : Device F A)
    {t : Temp} {p : TF Point K} {ι : F →+* K} (h : Reader t p ι)
    (C : Factor Point K Λ) (f : Λ → A) (x : Point)

def unit (ι : F →+* K) (y : Point) (c : d.Col → ℝ) (m : d.Row → ℝ) :=
  Factor.of ((Layout.leg y c).prod (Layout.leg x m)) (fun l r => ι (d.value (f l) r.1 r.2))

include h in
private lemma unit_zero (y : Point) (c : d.Col → ℝ) :
    (C * d.unit f x ι y c 0).price p =
      (C * Factor.record x f).price p + wbIncl (lse (dist y x) fun i => ↑(c i)) := by
  classical
  let w := (Layout.leg y c).prod (Layout.leg x (0 : d.Col → ℝ))
  let D (r : d.Col × d.Col) : K := if r.1 = r.2 then 1 else 0
  have eprice : p.price w D = wbIncl (lse (dist y x) fun i => ↑(c i)) := by
    rw [p.price_eq_eval, p.eval_wire]
    simp [h.realizes y x]
  let u := (Layout.leg y c).prod (Layout.leg x (0 : d.Col × A → ℝ))
  let e : Λ → d.Col × (d.Col × A) → K :=
    fun l r => if (r.1, f l) = r.2 then 1 else 0
  have ew : Factor.record x f * Factor.of w (fun _ => D) = Factor.of u e := by
    rw [mul_comm, Factor.record_def, Factor.of_mul]
    apply Factor.of_equiv (Equiv.prodAssoc ..)
    · simp [u,w,Prod.ext_iff,and_assoc, imp_and]
    · simp [u,w]
    · rintro l ⟨⟨i,j⟩,a⟩
      simp [D,e]
      split_ifs <;> simp_all only [not_false_eq_true, not_true_eq_false, and_true,and_false]
  rw [← eprice, ← Factor.price_mul_fixed, mul_assoc, ew]
  apply le_antisymm
  · apply Factor.price_second p C (fun r j => ι (d.value r.2 r.1 j))
    · exact fun r j => by simpa using h.integral (d.integral r.2 r.1 j)
    · intro l i _
      refine (Set.finite_singleton (i,f l)).subset ?_
      intro r hr
      by_contra g
      exact hr (by simp [e, Ne.symm (show r ≠ _ from g)])
    · intro l i j
      rw [finsum_eq_single _ (i,f l)]
      · simp [e]
      · intro v hv; simp [e, Ne.symm hv]
  · choose k ki ka kb using d.split
    apply Factor.price_second p C (fun j r => ι (k r.2 r.1 j))
    · exact fun j r => by simpa using h.integral (ki r.2 r.1 j)
    · exact fun _ _ _ => Set.toFinite _
    · rintro l i ⟨j,a⟩
      rw [finsum_eq_sum_of_fintype]
      simp_rw [← map_mul, ← map_sum]
      simp_rw [mul_comm _ (k ..)]
      by_cases ha : f l = a ∧ i = j
      · rcases ha with ⟨rfl,rfl⟩
        simp [e,ka]
      · rw [kb _ _ _ _ ha]
        simp [e,show ¬ (i = j ∧ f l = a) from and_comm.not.mp ha]

private lemma lse_partition {H : ℝ} (hp : 0 < H) (s : ℝ≥0) (c : d.Col → ℝ) :
    lse ((s:ℝ)*H) (fun i => ↑((s:ℝ)*c i)) = ↑((s:ℝ)*d.partition H c) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [lse_const _ le_rfl]
  have h0 : 0 < (s:ℝ) := by positivity
  apply (wbExpScaled _ (mul_pos h0 hp)).injective
  rw [wbExpScaled_lse, finsum_eq_sum_of_fintype]
  have h (r : ℝ) :
      (wbExpScaled _ (mul_pos h0 hp) (↑((s:ℝ)*r)):ℝ) = Real.exp (r/H) := by
    change Real.exp (((s:ℝ)*H)⁻¹ * _) = _
    congr 1
    field_simp
  ext
  simp only [NNReal.coe_sum,h]
  rw [partition, mul_div_cancel_left₀ _ hp.ne', Real.exp_log]
  positivity

end Table.Device

namespace Pose

lemma atBase_eq {p : Pose} {P : Page} {x : Plane} (h : p.center = P.place x) (d : Base) :
    p.atBase d = P.place (x + (p.size : ℝ) • Base.plane d) := by
  rw [← map_smul, Pages.place_add_ofBase, atBase, h]

lemma dist_atBase (p : Pose) (d : Base) :
    dist (p.atBase d) p.center = (p.size:ℝ)*‖d‖ := by
  obtain ⟨_, ⟨_,e⟩, _⟩ := Pages.two p.center p.center
  rw [atBase_eq e.symm, ← e, Pages.dist_place, dist_eq_norm, add_sub_cancel_left, norm_smul]
  simp

variable {p q r : Pose} {u : ℝ}

private lemma step (hu : u ∈ Set.Icc (0:ℝ) 1) (P : Page) (x y : Plane) :
    Step u (P.place x) (P.place y) (P.place ((1-u) • x + u • y)) := by
  simp only [Step, Pages.dist_place, dist_eq_norm]
  rw [show x - ((1-u) • x + u • y) = u • (x-y) by module, show y - ((1-u) • x + u • y) = (1-u) • (-(x-y)) by module]
  rw [norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
  exact ⟨rfl,rfl⟩

lemma Interp.center (h : Interp u p q r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Step u p.center q.center r.center := by
  obtain ⟨P,x,y,ex,ey,ez⟩ := h.1
  rw [ex,ey,ez]
  exact step hu ..

lemma Interp.atBase (h : Interp u p q r) (hu : u ∈ Set.Icc (0:ℝ) 1) (d : Base) :
    Step u (p.atBase d) (q.atBase d) (r.atBase d) := by
  obtain ⟨P,x,y,ex,ey,ez⟩ := h.1
  rw [atBase_eq ex, atBase_eq ey, atBase_eq ez, h.2]
  convert step hu .. using 2
  module

lemma interpSize {s t w : ℝ≥0} (x : Point) (h : (w:ℝ) = (1-u) * s + u * t) :
    Interp u ⟨x,s⟩ ⟨x,t⟩ ⟨x,w⟩ := by
  obtain ⟨P,⟨a,e⟩,_⟩ := Pages.two x x
  exact ⟨⟨P,a,a,e.symm,e.symm, by rw [← add_smul, sub_add_cancel, one_smul, e]⟩,h⟩

end Pose

namespace Table.Device

variable {F : Type} [Field F] [NumberField F] [Places F] {Λ A : Type} [Finite Λ]
variable {K : Type} [Field K] (d : Device F A)
    {t : Temp} {p : TF Point K} {ι : F →+* K} (h : Reader t p ι)
    {side : Base} (hs : 0 < ‖side‖)
    (C : Factor Point K Λ) (f : Λ → A) (x : Point)

include h hs in
lemma price_atTest_impl (s : ℝ≥0) {m : d.Row → ℝ} {a b : ℝ}
    (lo : ∀ i, a ≤ m i) (hi : ∀ i, m i ≤ b) :
    let P := (C * Factor.record x f).price p
    let Q := (C * Factor.mapCoeff ι (d.atTest side f x s m)).price p
    P + a ≤ Q ∧ Q ≤ P + b := by
  have e : (C * Factor.mapCoeff ι (d.atTest side f x s 0)).price p =
      (C * Factor.record x f).price p := by
    simp only [atTest, map_mul, Factor.mapCoeff_of, Factor.mapCoeff_cash]
    rw [← mul_assoc, Factor.price_mul_cash]
    change (C * d.unit f x ι ((⟨x,s⟩ : Pose).atBase side) (fun i => _ * d.p i) 0).price p + _ = _
    rw [unit_zero d h, (⟨x,s⟩ : Pose).dist_atBase side, lse_partition d hs, wbIncl_coe,
      base, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  dsimp only
  rw [← e]
  simp only [atTest, Factor.mapCoeff_of, Factor.of_mul_cash]
  constructor
  · rw [← EReal.le_sub_iff_add_le (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
    refine Factor.price_budget _ _ rfl ?_
    intro i
    simp
    linarith [lo i.2]
  · refine Factor.price_budget _ _ rfl ?_
    intro i
    simp
    linarith [hi i.2]

omit [Finite Λ] in
lemma interpTest (side : Base) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    {u v w : Pose} (hw : Pose.Interp r u v w)
    {m n o : d.Row → ℝ} (h : ∀ i, o i = (1-r)*m i + r*n i) :
    Factor.Interp r (d.atTest side f u.center u.size m) (d.atTest side f v.center v.size n)
      (d.atTest side f w.center w.size o) := by
  unfold atTest
  apply Factor.Interp.mul
  · apply Factor.Interp.of
    exact (.prod (.leg (hw.atBase hr side) (fun _ => by rw [hw.2]; ring)) (.leg (hw.center hr) h))
  · apply Factor.Interp.cash; rw [hw.2]; ring

omit [Finite Λ] in
lemma interpFactor (side : Base) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    {u v w : Pose} (hw : Pose.Interp r u v w) :
    Factor.Interp r (d.factor side f u) (d.factor side f v) (d.factor side f w) :=
  d.interpTest f side hr hw (fun _ => by rw [hw.2]; ring)

private lemma anti_of_convex (g : ℝ≥0 → EReal)
    (hc : ∀ (u v w : ℝ≥0) (r : ℝ), r ∈ Set.Icc (0:ℝ) 1 →
      (w:ℝ) = (1-r)*u + r*v → g w ≤ ↑(1-r)*g u + r*g v)
    {a : EReal} {x y : ℝ} (hb : ∀ s, a+x ≤ g s ∧ g s ≤ a+y) : Antitone g := by
  intro u w h
  by_contra! e
  obtain ⟨c,hc1,hc2⟩ := EReal.exists_between_coe_real e
  obtain ⟨d,hd1,hd2⟩ := EReal.exists_between_coe_real hc2
  have ha : a ≤ ↑(c-x) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact (hb u).1.trans hc1.le
  have lo (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) : d ≤ (1-r)*c + r*(c-x+y) := by
    let v : ℝ≥0 := ⟨u + ((w:ℝ)-u)/r, add_nonneg u.coe_nonneg (div_nonneg (sub_nonneg.mpr h) hr.1.le)⟩
    have he := hc u v w r ⟨hr.1.le,hr.2⟩ (by
      rw [show (v:ℝ) = u + ((w:ℝ)-u)/r from rfl]; field_simp [hr.1.ne']; ring)
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_add]
    exact (hd2.le.trans he).trans (add_le_add
      (mul_le_mul_of_nonneg_left hc1.le (EReal.coe_nonneg.mpr (sub_nonneg.mpr hr.2)))
      (mul_le_mul_of_nonneg_left ((hb v).2.trans (add_le_add ha le_rfl)) (EReal.coe_nonneg.mpr hr.1.le)))
  have cont : Continuous (fun r : ℝ => (1-r)*c + r*(c-x+y)) := by fun_prop
  have : d ≤ (1-0)*c + 0*(c-x+y) :=
    ge_of_tendsto (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) (fun _ hr => lo _ hr))
  exact (EReal.coe_lt_coe_iff.mp hd1).not_ge (by simpa using this)

include h hs in
lemma price_atTest_anti_impl (m : d.Row → ℝ) :
    Antitone (fun s : ℝ≥0 => (C * Factor.mapCoeff ι (d.atTest side f x s m)).price p) := by
  obtain ⟨a,ha⟩ := (Set.finite_range m).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range m).bddAbove
  refine anti_of_convex _ ?_ (fun s => d.price_atTest_impl h hs C f x s
    (fun i => ha (Set.mem_range_self _)) (fun i => hb (Set.mem_range_self _)))
  intro u v w r hr hw
  exact (Factor.Interp.mul (.refl _ C)
    ((d.interpTest f side hr (Pose.interpSize x hw) (m:=m) (n:=m) (o:=m) (fun _ => by ring)).mapCoeff ι)
    ).price_le h.realizes hr

end Table.Device
end BSD.H

namespace BSD.H.Factor
open Flat

variable {P K Λ : Type} [Field K] [Finite Λ] {p : TF P K} {A B C D : Factor P K Λ} {c d : ℝ}

/-- One-sided replacement price allowance. -/
def Allow (p : TF P K) (A B : Factor P K Λ) (c : ℝ) : Prop :=
  ∀ C, (C*A).price p ≤ (C*B).price p + c

namespace Allow

lemma refl (p : TF P K) (A : Factor P K Λ) : Allow p A A 0 := fun _ => by simp

lemma mono (h : Allow p A B c) (e : c ≤ d) : Allow p A B d :=
  fun X => (h X).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr e))

lemma here (h : Allow p A B c) : A.price p ≤ B.price p + c := by simpa using h 1

lemma left (h : Allow p A B c) (C : Factor P K Λ) : Allow p (C*A) (C*B) c :=
  fun X => by simpa only [← mul_assoc] using h (X*C)

lemma right (h : Allow p A B c) (C : Factor P K Λ) : Allow p (A*C) (B*C) c := by
  rw [mul_comm A C, mul_comm B C]
  exact h.left C

lemma trans (h : Allow p A B c) (g : Allow p B C d) : Allow p A C (c+d) := by
  intro X
  rw [add_comm c d, EReal.coe_add, ← add_assoc]
  exact (h X).trans (add_le_add (g X) le_rfl)

lemma mul (h : Allow p A B c) (g : Allow p C D d) : Allow p (A*C) (B*D) (c+d) :=
  (h.right _).trans (g.left _)

lemma prod {ι : Type*} {A B : ι → Factor P K Λ} {c : ι → ℝ}
    {s : Finset ι} (h : ∀ i ∈ s, Allow p (A i) (B i) (c i)) :
    Allow p (∏ i ∈ s, A i) (∏ i ∈ s, B i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl p (1 : Factor P K Λ)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun i hi => h i (by simp [hi]))

lemma multiset {ι : Type*} {A B : ι → Factor P K Λ} {c : ι → ℝ}
    {s : Multiset ι} (h : ∀ i ∈ s, Allow p (A i) (B i) (c i)) :
    Allow p (s.map A).prod (s.map B).prod (s.map c).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using refl p (1 : Factor P K Λ)
  | cons i s ih =>
    simpa using (h i (by simp)).mul (ih fun i hi => h i (by simp [hi]))

end Allow

def EqualRate (p : TF P K) (A B : Factor P K Λ) : Prop :=
  ∀ C, (C*A).price p = (C*B).price p

namespace EqualRate

lemma refl (p : TF P K) (A : Factor P K Λ) : EqualRate p A A := fun _ => rfl

lemma symm (h : EqualRate p A B) : EqualRate p B A := fun X => (h X).symm

lemma trans (h : EqualRate p A B) (g : EqualRate p B C) : EqualRate p A C :=
  fun X => (h X).trans (g X)

lemma here (h : EqualRate p A B) : A.price p = B.price p := by simpa using h 1

lemma left (h : EqualRate p A B) (C : Factor P K Λ) : EqualRate p (C*A) (C*B) :=
  fun X => by simpa only [← mul_assoc] using h (X*C)

lemma right (h : EqualRate p A B) (C : Factor P K Λ) : EqualRate p (A*C) (B*C) := by
  rw [mul_comm A C, mul_comm B C]
  exact h.left C

lemma mul (h : EqualRate p A B) (g : EqualRate p C D) : EqualRate p (A*C) (B*D) :=
  (h.right _).trans (g.left _)

end EqualRate

/-! ### Triangular column gauges -/
namespace Gauges

variable {I J : Type} {v : LogVal K} {f : I → ℝ} {X : I → J → K}

private def Spans (v : LogVal K) (f : I → ℝ) (X : I → J → K) (r : ℝ) (y : J → K) : Prop :=
  ∃ c : I →₀ K, (∀ i, v (c i) ≤ ↑(f i - r)) ∧ Finsupp.linearCombination K X c = y

namespace Spans

variable {r s : ℝ} {y z : J → K}

private theorem self (i : I) : Spans v f X (f i) (X i) := by
  classical
  refine ⟨Finsupp.single i 1, fun j => ?_, by simp⟩
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

private theorem add (h : Spans v f X r y) (g : Spans v f X r z) : Spans v f X r (y+z) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a+b,fun i => (v.map_add_le_max ..).trans (max_le (ha i) (hb i)),map_add ..⟩

private theorem smul (h : Spans v f X r y) (c : K) (hc : v c ≤ ↑(r-s)) :
    Spans v f X s (c • y) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨c • a, fun i => ?_, map_smul ..⟩
  rw [Finsupp.smul_apply, smul_eq_mul, v.map_mul]
  refine (add_le_add hc (ha i)).trans_eq ?_
  rw [← WithBot.coe_add, add_comm, sub_add_sub_cancel]

private theorem neg (h : Spans v f X r y) : Spans v f X r (-y) := by
  rw [← neg_one_smul K]
  apply h.smul
  simp only [sub_self, WithBot.coe_zero]
  by_contra! e
  have he := add_le_add e.le le_rfl (c:=v (-1))
  rw [zero_add, ← v.map_mul, neg_mul_neg, one_mul, v.map_one] at he
  exact e.not_ge he

private theorem sum {s : Finset I} {z : I → J → K} (h : ∀ i ∈ s, Spans v f X r (z i)) :
    Spans v f X r (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i hi => h i (by simp [hi]))

end Spans

private theorem allow_spans {X Y : I → Λ × J → K}
    (x : P) (L : Layout P J) (h : ∀ i, Spans p.logVal f X (f i) (Y i)) :
    Allow p
      (of ((Layout.leg x f).prod L) (fun l s => Y s.1 (l,s.2)))
      (of ((Layout.leg x f).prod L) (fun l s => X s.1 (l,s.2))) 0 := by
  intro C
  rw [EReal.coe_zero, add_zero, of_swap, of_swap (Layout.leg x f)]
  choose c hc hy using h
  apply price_second p C (fun i k => c k i) (fun i k => hc k i)
  · intro l u k
    refine (c k).support.finite_toSet.subset ?_
    intro i hi
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
  · intro l u k
    rw [← hy k, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      finsum_eq_sum_of_support_subset _ (s := (c k).support)]
    · simp [mul_comm]
    · exact fun i hi => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)

/-- A triangular change with p-compatible cost, on first-coordinate columns.
Works equally well with coefficient embedding from an input field. -/
theorem triangular {F : Type} [Field F] {ι : F →+* K} {X Y : Λ → I × J → F}
    {R : I → I → Prop} (hr : WellFounded R)
    (h : ∀ i, ∃ (s : Finset I) (c : I → F),
      (∀ k ∈ s, R k i ∧ p.logVal (ι (c k)) ≤ ↑(f k - f i)) ∧
      ∀ l j, Y l (i,j) = X l (i,j) + ∑ k ∈ s, c k * X l (k,j))
    (x : P) (L : Layout P J) :
    EqualRate p
      (mapCoeff ι (of ((Layout.leg x f).prod L) X))
      (mapCoeff ι (of ((Layout.leg x f).prod L) Y)) := by
  choose s c hc hy using h
  let x' i (r : Λ × J) := ι (X r.1 (i,r.2))
  let y' i (r : Λ × J) := ι (Y r.1 (i,r.2))
  have e i : y' i = x' i + ∑ k ∈ s i, ι (c i k) • x' k := by
    funext
    simp [x', y', hy, Finset.sum_apply]
  have h1 i : Spans p.logVal f x' (f i) (y' i) := by
    rw [e i]
    exact (Spans.self _).add (Spans.sum fun k hk =>
      (Spans.self k).smul _ (hc i k hk).2)
  have h2 i : Spans p.logVal f y' (f i) (x' i) := by
    induction i using hr.induction with
    | h i ih =>
      rw [(eq_sub_iff_add_eq.mpr (e i).symm), sub_eq_add_neg]
      exact (Spans.self _).add (Spans.sum fun k hk =>
        (ih k (hc i k hk).1).smul _ (hc i k hk).2).neg
  intro C
  rw [mapCoeff_of, mapCoeff_of]
  have a := allow_spans x L h1 C
  have b := allow_spans x L h2 C
  rw [EReal.coe_zero, add_zero] at a b
  exact le_antisymm b a

end Gauges
end BSD.H.Factor

end OAI.NumberTheory.BirchSwinnertonDyer
