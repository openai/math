module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.NullProof

/-!
# Harmonic language conventions

Some further explanations of the definitions:

* writing estimates using ε or choosing explicit tolerances;
* the balance relation for locally constant rational coefficients;
* realization and smallness on a display with exact decoration family.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open Filter Topology CategoryTheory Sites TensorProduct

private lemma schedule {α : Type} (l : Filter α) (n : α → ℕ) (hn : Tendsto n l atTop)
    (P : α → ℝ → Prop) (one : ∀ a, P a 1) (tiny : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, P a ε) :
    ∃ t, Tendsto t l (𝓝 0) ∧ ∀ a, t a ∈ Set.Ioc 0 1 ∧ P a (t a) := by
  classical
  let i a := Nat.findGreatest (fun j => P a (tol j)) (n a)
  have hi : Tendsto i l atTop := tendsto_atTop.2 fun j => by
    filter_upwards [hn.eventually (eventually_ge_atTop j), tiny _ (tol_pos j)] with a ha hp
    exact Nat.le_findGreatest ha hp
  refine ⟨_, tendsto_tol.comp hi, fun a => ⟨⟨tol_pos _, ?_⟩, ?_⟩⟩
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  · exact Nat.findGreatest_spec (P := fun j => P a (tol j)) (Nat.zero_le _) (by simpa [tol] using one a)

variable {k : Type} [Field k] [Points k]
variable {R : CommAlgCat.{0} k} {d : Deco R}

/-- The full-list bill condition in the definition of symbol
(together with `IsSymbol.entry`). -/
lemma Symbol.tolerances (x : Symbol d) :
    ∃ b : Budget R, b.Valid d ∧ ∃ t : ℕ × ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ p, t p ∈ Set.Ioc 0 1 ∧ b.Pays (𝟙 R) d (x p.1 - x p.2) (t p) := by
  obtain ⟨a, ha, h⟩ := x.isSymbol.entry
  obtain ⟨b, hb, g⟩ := x.isSymbol.difference
  refine ⟨_, (ha.merge ha).merge hb, schedule atTop Prod.fst ?_ _ ?_ ?_⟩
  · rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  · intro p
    rw [sub_eq_add_neg]
    exact ((h p.1).add (h p.2).neg).mono (Budget.le_merge_left ..)
  · intro ε hε
    filter_upwards [g ε hε] with p hp
    exact hp.mono (Budget.le_merge_right ..)

lemma IsSymbol.lcq {x} (h : IsSymbol d x) (c : LCQ R) :
    IsSymbol d (fun n => c • x n) := by
  constructor
  · exact fun n => d.pb_lcq (h.pb _) c
  · obtain ⟨b, hb, g⟩ := h.entry
    exact ⟨_, hb.scale ‖c‖, fun n => (g n).scale c le_rfl⟩
  · obtain ⟨b, hb, g⟩ := h.difference
    refine ⟨_, hb.scale ‖c‖, fun ε hε => ?_⟩
    filter_upwards [g ε hε] with p hp
    rw [← smul_sub]
    exact hp.scale c le_rfl

variable [HaveOmega k]

lemma balance {c : LCQ R} (a : Reals R) (x y : Symbol d) (h : ∀ n, y n = c • x n) :
    Null d (a ⊗ₜ[ℚ] y - (a * c.toReal) ⊗ₜ[ℚ] x) := by
  apply (Expr.realize_eq_zero _).mp
  have e : Expr.realize (1 ⊗ₜ[ℚ] y) = Expr.realize (c.toReal ⊗ₜ[ℚ] x) := by
    rw [realize_lcq c x y h, ← Expr.realize_smul, smul_tmul', smul_eq_mul, mul_one]
  have e' := congrArg (d.act (toComplex a)) e
  simp only [← Expr.realize_smul, smul_tmul', smul_eq_mul, mul_one] at e'
  rw [map_sub, e', sub_self]

namespace Deco

variable {x y : ℕ → d.O}

/-- The finite head of a sequence is irrelevant for the convergence rule.
(This matters if allowing tolerance schedules for small data unbounded on
the first few slices.) -/
lemma Small.congr (hx : d.Small x) (he : x =ᶠ[atTop] y) : d.Small y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  clear he
  induction N generalizing y with
  | zero =>
    have : x = y := funext fun n => hN n (Nat.zero_le _)
    rwa [← this]
  | succ N ih =>
    let a : ℕ → Complexes R := fun n => if n = N then 1 else 0
    have ha : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop N] with n hn
      exact (ite_eq_right hn.ne').symm)
    let z := y N - x N
    have hy : d.Small (fun n => y n - d.act (a n) z) := by
      apply ih
      intro n hn
      rcases hn.eq_or_lt with rfl|hn
      · simp [a,z]
      · simpa [a,hn.ne'] using hN n hn
    simpa using hy.add (small_act z ha)

/-- Tolerances uniformly small as n tends to infinity, no
uniformity requirement at small n. -/
lemma small_of_affords (b : Budget R) (hb : b.Valid d) (N : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, b.Affords N (x n) ε) :
    d.Small x := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h _ one_pos)
  let y n := x (max n M)
  have he : y =ᶠ[atTop] x := by
    filter_upwards [eventually_ge_atTop M] with n hn
    simp only [y, max_eq_left hn]
  have g (ε) (hε : 0 < ε) : ∀ᶠ n in atTop, b.Affords N (y n) ε := by
    filter_upwards [h ε hε, he] with n hn e
    rwa [e]
  obtain ⟨t,ht,ht'⟩ := schedule atTop id tendsto_id _ (fun n => hM _ (le_max_right n M)) g
  have hy : d.Tiny y := tiny_iff.mpr ⟨b,hb,N,t,ht,fun n => (ht' n).2⟩
  exact hy.toSmall.congr he

namespace Family

variable {D : Display k} [IsSite D] (U : Family D) {X : D.Test}

lemma realize_locally (x : (U.dec X).O) :
    Locally X fun Y f => ∃ e : Expr (U.dec Y), Expr.realize e = (U.hom f).omap x :=
  Locally.comap U.displayMap (omega_locally x)

lemma small_iff (hu : U.Exact) (x : ℕ → (U.dec X).O) :
    U.Small x ↔ Locally X fun Y f => (U.dec Y).Tiny (fun n => (U.hom f).omap (x n)) := by
  have := hu.isSiteMap
  constructor
  · exact Locally.comap U.displayMap
  · intro h
    exact small_locally (h.mono fun _ _ e => e.toSmall)

end Family
end Deco
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-! ## The least relation, on an exact family -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
open CategoryTheory Sites Opposite

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {U : Family D}

/-- Any candidate expression-null predicate on tests. -/
abbrev Candidate (U : Family D) :=
  ∀ X : D.Test, Expr (U.dec X) → Prop

/-- The predicate holds over a base change. We use this for principal opens.
Here we have arranged bases of tests to literally match; e.g. the occurrence
of `op S` fixes the base affine of test Y. -/
@[expose] def There (M : Candidate U) (X : D.Test) {S : CommAlgCat.{0} k}
    (f : X.base.unop ⟶ S) (x : Expr ((U.dec X).push f)) : Prop :=
  ∃ (Y : D.Obj (op S)) (g : ⟨_,Y⟩ ⟶ X), Cartesian g ∧ baseMap g = f.op ∧
    ∃ h : (U.dec X).push f = U.dec ⟨_,Y⟩, M ⟨_,Y⟩ (Eq.mp (congrArg Expr h) x)

/-- The closure rules for nullity on tests. -/
structure ClosedNull (M : Candidate U) : Prop where
  zero (X) : M X 0
  add {X x y} : M X x → M X y → M X (x + y)
  smul {X x} : M X x → (a : Reals X.base.unop) → M X (a • x)
  pull {X Y x} (g : Y ⟶ X) : M X x → M Y (Expr.map (U.hom g) x)
  basic {X x} (c : BasicCover X) :
    (∀ i, M _ (Expr.map (U.hom (c.f i)) x)) → M X x
  approx {X x b N} (hb : Budget.Valid b (U.dec X))
    (p : (n : ℕ) → Page (U.dec X) b N (tol n)) :
    (∀ n i, There M X _ (x.restrict ((p n).x i) - (p n).e i)) → M X x

lemma closedNull_null (hu : U.Exact) : ClosedNull (U := U) (fun X => Null (U.dec X)) where
  zero _ := .zero _
  add := .add
  smul h a := .smul a h
  pull g h := NullRel.map h (U.hom g)
  basic c h := by
    have := hu.isSiteMap
    exact Null.basic (c.map U.displayMap) h
  approx hb p h := .approx hb p (by
    have aux {R : CommAlgCat.{0} k} (d d' : Deco R) (e : d = d') (x) :
        Null d' (Eq.mp (congrArg Expr e) x) → Null d x := by
      subst d'; exact id
    intro n i
    obtain ⟨_,_,_,_,e,g⟩ := h n i
    exact aux _ _ e _ g)

private lemma castMap {R S : CommAlgCat.{0} k} {d : Deco R} {d' : Deco S}
    {f g : R ⟶ S} (e : g = f) (hd : d.push f = d') (hg : d.Hom d' g) (x) :
    Eq.mp (congrArg Expr hd) (Expr.map (d.hom_push f) x) = Expr.map hg x := by
  subst d' g
  rfl

variable [IsSite D]

private lemma null_aux {M : Candidate U} (hu : U.Exact) (hc : ClosedNull M)
    {R : CommAlgCat.{0} k} {d : Deco R} {x} (hx : Null d x) :
    ∀ (X : D.Obj (op R)) (e : d = U.dec ⟨_,X⟩), M ⟨_,X⟩ (Eq.mp (congrArg Expr e) x) := by
  induction hx with
  | zero => rintro _ rfl; exact hc.zero _
  | add _ _ h g => rintro _ rfl; exact hc.add (h _ rfl) (g _ rfl)
  | smul _ _ h => rintro _ rfl; exact hc.smul (h _ rfl) _
  | @free R S d f x hf _ _ h =>
    rintro X rfl
    obtain ⟨Y,g,hc',hg⟩ := IsSite.hasLift (D := D) ⟨_,X⟩ _ hf.flat
    apply hc.basic (.ofPositiveFree g hc' (hg.symm ▸ hf))
    intro i
    have e : (U.dec ⟨_,X⟩).push f = U.dec ⟨_,Y⟩ := by
      simpa only [hg] using! hu g
    have r := h Y e
    rw [castMap (g := (baseMap g).unop) (by rw [hg]; rfl) e (U.hom g)] at r
    exact r
  | approx hb p _ h =>
    rintro X rfl
    refine hc.approx hb p fun n i => ?_
    obtain ⟨Y,g,hc',hg⟩ := IsSite.hasLift (D := D) ⟨_,X⟩ _
      (principal_toAway _ ((p n).x i)).flat
    have e := hu g
    rw [hg] at e
    exact ⟨Y,g,hc',hg,e,h n i _ e⟩

lemma null_least {M : Candidate U} (hu : U.Exact) (hc : ClosedNull M)
    (X : D.Test) {x : Expr (U.dec X)} (hx : Null _ x) : M X x :=
  null_aux hu hc hx X.data rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family
