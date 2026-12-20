module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Price units modulo infinitesimals

`Cost U` is the ordered real vector space of real sequences along an ultrafilter `U`
modulo infinitesimals. Reals sit inside as a convex subspace and there is an
extended-real standard-part map (not additive in general).
-/

public noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C02

universe u
variable {I : Type u}

private def tiny (U : Ultrafilter I) : Submodule ℝ (I → ℝ) where
  carrier := {f | Tendsto f U (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := (zero_add (0 : ℝ)) ▸ Tendsto.add hx hy
  smul_mem' a x hx := by
    change Tendsto (a • x) U (𝓝 (0 : ℝ))
    rw [← smul_zero a]
    exact Tendsto.const_smul hx a

def Cost (U : Ultrafilter I) := (I → ℝ) ⧸ tiny U

namespace Cost
variable {U : Ultrafilter I}

@[no_expose] instance : AddCommGroup (Cost U) := inferInstanceAs (AddCommGroup ((I → ℝ) ⧸ tiny U))

@[no_expose] instance : Module ℝ (Cost U) := inferInstanceAs (Module ℝ ((I → ℝ) ⧸ tiny U))

def mk (U : Ultrafilter I) : (I → ℝ) →ₗ[ℝ] Cost U := Submodule.mkQ (tiny U)

theorem mk_surj : Function.Surjective (mk U) := Submodule.mkQ_surjective _

theorem mk_eq_zero {f : I → ℝ} :
    mk U f = 0 ↔ Tendsto f U (𝓝 0) :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk {f g : I → ℝ} :
    mk U f = mk U g ↔ Tendsto (fun i => f i - g i) U (𝓝 0) := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]; rfl

theorem mk_congr {f g : I → ℝ} (h : f =ᶠ[U] g) : mk U f = mk U g := by
  rw [mk_eq_mk]
  exact tendsto_const_nhds.congr' (h.mono fun i hi => (sub_eq_zero.mpr hi).symm)

@[no_expose] instance : LinearOrder (Cost U) where
  le x y := ∃ f, mk U f = y - x ∧ ∀ᶠ i in U, 0 ≤ f i
  toDecidableLE := Classical.decRel _
  le_refl x := ⟨0, by simp, .of_forall (fun _ => le_rfl)⟩
  le_trans x y z := by
    rintro ⟨f, fx, fp⟩ ⟨g, gy, gp⟩
    exact ⟨g + f, by rw [map_add, gy, fx, sub_add_sub_cancel],
      (gp.and fp).mono fun _ p => add_nonneg p.1 p.2⟩
  le_total x y := by
    obtain ⟨f, h⟩ := mk_surj (y - x)
    have he : ∀ᶠ i in U, 0 ≤ f i ∨ f i ≤ 0 := .of_forall (fun _ => le_total ..)
    rcases Ultrafilter.eventually_or.mp he with h₁ | h₂
    · exact .inl ⟨f, h, h₁⟩
    · exact .inr ⟨-f, by rw [map_neg, h, neg_sub], h₂.mono fun _ p => neg_nonneg.mpr p⟩
  le_antisymm x y := by
    rintro ⟨f, fx, fp⟩ ⟨g, gy, gp⟩
    have h : mk U (f + g) = 0 := by
      rw [map_add, fx, gy, sub_add_sub_cancel, sub_self]
    refine (sub_eq_zero.mp (fx.symm.trans (mk_eq_zero.mpr ?_))).symm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (mk_eq_zero.mp h) fp
      (gp.mono fun _ p => le_add_of_nonneg_right p)

private theorem le_spec {x y : Cost U} :
    x ≤ y ↔ ∃ f, mk U f = y - x ∧ ∀ᶠ i in U, 0 ≤ f i :=
  Iff.rfl

instance : IsOrderedAddMonoid (Cost U) where
  add_le_add_left x y h z := by
    rw [le_spec] at *
    rwa [add_sub_add_right_eq_sub]

instance : PosSMulMono ℝ (Cost U) where
  smul_le_smul_of_nonneg_left {r} hr {x y} h := by
    obtain ⟨f, hf, he⟩ := le_spec.mp h
    exact le_spec.mpr ⟨r • f, by rw [map_smul, hf, smul_sub],
      he.mono fun _ p => mul_nonneg hr p⟩

@[expose] def real (U : Ultrafilter I) : ℝ →ₗ[ℝ] Cost U :=
  (mk U).comp (LinearMap.pi fun _ => LinearMap.id)

@[simp]
theorem mk_const (U : Ultrafilter I) (c : ℝ) :
    mk U (fun _ => c) = real U c := rfl

def repr (x : Cost U) : I → ℝ := (mk_surj x).choose

@[simp]
theorem mk_repr (x : Cost U) : mk U x.repr = x :=
  (mk_surj x).choose_spec

theorem mk_eq_real {f : I → ℝ} {c : ℝ} :
    mk U f = real U c ↔ Tendsto f U (𝓝 c) := by
  rw [← mk_const, mk_eq_mk]; exact tendsto_sub_nhds_zero_iff

theorem mk_mono {f g : I → ℝ} (h : ∀ᶠ i in U, f i ≤ g i) :
    mk U f ≤ mk U g :=
  le_spec.mpr ⟨g - f, map_sub .., h.mono fun _ p => sub_nonneg.mpr p⟩

theorem eventually_lt {f g : I → ℝ} (h : mk U f < mk U g) :
    ∀ᶠ i in U, f i < g i := by
  by_contra hn
  exact h.not_ge (mk_mono <|
    (Ultrafilter.eventually_not.mpr hn).mono fun _ p => not_lt.mp p)

@[simp]
theorem real_inj {c d : ℝ} : real U c = real U d ↔ c = d :=
  ⟨fun h => tendsto_nhds_unique tendsto_const_nhds (mk_eq_real.mp ((mk_const U c).trans h)),
    congrArg _⟩

theorem real_strictMono (U : Ultrafilter I) : StrictMono (real U) := by
  intro c d h
  exact lt_of_le_of_ne
    (mk_mono (f := fun _ => c) (g := fun _ => d) (.of_forall fun _ => h.le))
    (fun e => h.ne (real_inj.mp e))

@[simp]
theorem real_le_real {c d : ℝ} : real U c ≤ real U d ↔ c ≤ d :=
  (real_strictMono U).le_iff_le

@[simp]
theorem real_lt_real {c d : ℝ} : real U c < real U d ↔ c < d :=
  (real_strictMono U).lt_iff_lt

@[simp]
theorem real_pos {c : ℝ} : 0 < real U c ↔ 0 < c := by
  rw [← real_lt_real (U := U) (c := 0), map_zero]

@[simp]
theorem real_nonneg {c : ℝ} : 0 ≤ real U c ↔ 0 ≤ c := by
  rw [← real_le_real (U := U) (c := 0), map_zero]

theorem mk_le_mk {f g : I → ℝ} :
    mk U f ≤ mk U g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, f i ≤ g i + ε := by
  refine ⟨fun h ε hε => ?_, fun he => ?_⟩
  · have h' := h.trans_lt (lt_add_of_pos_right _ (real_pos (U := U) |>.mpr hε))
    rw [← mk_const, ← map_add] at h'
    exact (eventually_lt h').mono fun _ p => p.le
  · by_contra! hn
    refine hn.ne' (mk_eq_mk.mpr ?_)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he _ (half_pos hε), eventually_lt hn] with i h₁ h₂
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Standard part. -/
def st (x : Cost U) : EReal :=
  (U.map (fun i => (x.repr i : EReal))).lim

theorem tendsto_st_repr (x : Cost U) :
    Tendsto (fun i => (x.repr i : EReal)) U (𝓝 x.st) :=
  Ultrafilter.le_nhds_lim (U.map (fun i => (x.repr i : EReal)))

private theorem tendstoAdd {f g : I → ℝ} {x y : EReal}
    (hf : Tendsto (fun i => (f i : EReal)) U (𝓝 x))
    (hg : Tendsto (fun i => (g i : EReal)) U (𝓝 y))
    (h : x ≠ ⊤ ∨ y ≠ ⊥) (h' : x ≠ ⊥ ∨ y ≠ ⊤) :
    Tendsto (fun i => ((f i + g i : ℝ) : EReal)) U (𝓝 (x + y)) := by
  simp only [EReal.coe_add]
  have ht := Tendsto.comp
      (EReal.continuousAt_add (p := (x,y)) h h') (hf.prodMk_nhds hg)
  exact ht

theorem tendsto_st_mk (U : Ultrafilter I) (f : I → ℝ) :
    Tendsto (fun i => (f i : EReal)) U (𝓝 (mk U f).st) := by
  have e := mk_eq_mk.mp (mk_repr (mk U f)).symm
  simpa only [sub_add_cancel, EReal.coe_zero, zero_add] using
    tendstoAdd (EReal.tendsto_coe.mpr e) (tendsto_st_repr (mk U f)) (by simp) (by simp)

theorem st_mono : Monotone (st (U := U)) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨f, rfl⟩ := mk_surj x
  obtain ⟨g, rfl⟩ := mk_surj y
  exact le_of_tendsto_of_tendsto (tendsto_st_mk U f) (tendsto_st_mk U g)
    ((eventually_lt h).mono fun _ p => EReal.coe_le_coe_iff.mpr p.le)

@[simp]
theorem st_real (U : Ultrafilter I) (c : ℝ) : (real U c).st = c :=
  tendsto_nhds_unique (tendsto_st_mk U (fun _ => c)) tendsto_const_nhds

theorem st_eq_iff {x : Cost U} {c : ℝ} : x.st = c ↔ x = real U c := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ st_real U c⟩
  obtain ⟨f, rfl⟩ := mk_surj x
  have t := tendsto_st_mk U f
  rw [h, EReal.tendsto_coe] at t
  exact mk_eq_real.mpr t

theorem st_le_iff {x : Cost U} {c : ℝ} : x.st ≤ c ↔ x ≤ real U c := by
  refine ⟨fun h => ?_, fun e => (st_mono e).trans_eq (st_real U c)⟩
  rcases le_total x (real U c) with h₁ | h₂
  · exact h₁
  exact (st_eq_iff.mp (h.antisymm (by simpa using st_mono h₂))).le

theorem le_st_iff {x : Cost U} {c : ℝ} : (c : EReal) ≤ x.st ↔ real U c ≤ x := by
  refine ⟨fun h => ?_, fun e => (st_real U c).symm.trans_le (st_mono e)⟩
  rcases le_total (real U c) x with h₁ | h₂
  · exact h₁
  exact (st_eq_iff.mp ((st_le_iff.mpr h₂).antisymm h)).ge

theorem eq_real_of_bdd {x : Cost U} {a b : ℝ}
    (ha : real U a ≤ x) (hb : x ≤ real U b) :
    x = real U x.st.toReal :=
  st_eq_iff.mp (EReal.coe_toReal
    ((st_le_iff.mpr hb).trans_lt (by simp)).ne
    ((EReal.bot_lt_coe _).trans_le (le_st_iff.mpr ha)).ne').symm

theorem exists_pos_real_lt {x : Cost U} (hx : 0 < x) :
    ∃ c : ℝ, 0 < c ∧ real U c < x := by
  have hs : (↑(0 : ℝ) : EReal) < x.st := by rw [← not_le, st_le_iff, map_zero]; exact hx.not_ge
  obtain ⟨c, c₀, cx⟩ := EReal.exists_between_coe_real hs
  exact ⟨c, EReal.coe_lt_coe_iff.mp c₀, by rw [← not_le, ← st_le_iff]; exact cx.not_ge⟩

theorem le_of_forall_pos {x y : Cost U}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + real U ε) : x ≤ y := by
  by_contra! hn
  obtain ⟨ε, hε, he⟩ := exists_pos_real_lt (sub_pos.mpr hn)
  exact (lt_sub_iff_add_lt'.mp he).not_ge (h _ hε)

@[simp]
theorem st_zero : (0 : Cost U).st = 0 := by
  simpa using st_real U 0

theorem st_add {x y : Cost U}
    (h : x.st ≠ ⊤ ∨ y.st ≠ ⊥)
    (h' : x.st ≠ ⊥ ∨ y.st ≠ ⊤) :
    (x + y).st = x.st + y.st := by
  obtain ⟨f, rfl⟩ := mk_surj x
  obtain ⟨g, rfl⟩ := mk_surj y
  rw [← map_add]
  exact tendsto_nhds_unique (tendsto_st_mk U (f + g))
    (tendstoAdd (tendsto_st_mk U f) (tendsto_st_mk U g) h h')

theorem st_add_real (x : Cost U) (c : ℝ) :
    (x + real U c).st = x.st + c := by
  rw [st_add (by simp) (by simp), st_real]

@[simp]
theorem st_neg (x : Cost U) : (-x).st = -x.st := by
  obtain ⟨f, rfl⟩ := mk_surj x
  rw [← map_neg]
  exact tendsto_nhds_unique (tendsto_st_mk U (-f)) (by
    simp only [Pi.neg_apply, EReal.coe_neg]
    exact (tendsto_st_mk U f).neg)

section Bot

open scoped Classical

/-- With-bottom version of `mk`. The bottom value occurs iff bottom along
the ultrafilter (not just standard part `-∞`). -/
def mkB (U : Ultrafilter I) (f : I → WithBot ℝ) : WithBot (Cost U) :=
  if ∀ᶠ i in U, f i = ⊥ then ⊥ else ↑(mk U (fun i => (f i).unbotD 0))

@[simp]
theorem mkB_bot_iff {f : I → WithBot ℝ} :
    mkB U f = ⊥ ↔ ∀ᶠ i in U, f i = ⊥ := by
  by_cases h : ∀ᶠ i in U, f i = ⊥
  · rw [mkB, ite_eq_left h]; exact iff_of_true rfl h
  · rw [mkB, ite_eq_right h]; exact iff_of_false WithBot.coe_ne_bot h

theorem mkB_congr {f g : I → WithBot ℝ} (e : f =ᶠ[U] g) : mkB U f = mkB U g := by
  have hfg : (∀ᶠ i in U, f i = ⊥) ↔ (∀ᶠ i in U, g i = ⊥) :=
    eventually_congr (e.mono fun i he => by simp [he])
  by_cases h : ∀ᶠ i in U, f i = ⊥
  · rw [mkB_bot_iff.mpr h, mkB_bot_iff.mpr (hfg.mp h)]
  · rw [mkB, ite_eq_right h, mkB, ite_eq_right (h.imp hfg.mpr)]
    exact congrArg _ (mk_congr (e.mono fun _ he => congrArg _ he))

@[simp]
theorem mkB_coe (U : Ultrafilter I) (f : I → ℝ) :
    mkB U (fun i => (f i : WithBot ℝ)) = ↑(mk U f) := by
  simp [mkB, NeBot.ne]

theorem mkB_bot (U : Ultrafilter I) :
    mkB U (fun _ => ⊥) = ⊥ := mkB_bot_iff.mpr (.of_forall fun _ => rfl)

/-- If not bottom, coefficient array can be taken real along the filter. -/
theorem mkB_exists_coe {f : I → WithBot ℝ} (h : mkB U f ≠ ⊥) :
    ∃ g : I → ℝ, f =ᶠ[U] (fun i => (g i : WithBot ℝ)) := by
  refine ⟨fun i => (f i).unbotD 0, ?_⟩
  rw [Ne, mkB_bot_iff, ← Ultrafilter.eventually_not] at h
  filter_upwards [h] with i hi
  cases hf : f i
  case bot => contradiction
  case coe => rfl

theorem mkB_le_mkB {f g : I → WithBot ℝ} :
    mkB U f ≤ mkB U g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, f i ≤ g i + ↑ε := by
  by_cases hf : mkB U f = ⊥
  · refine iff_of_true (hf.trans_le bot_le) (fun _ _ => ?_)
    filter_upwards [mkB_bot_iff.mp hf] with i hi
    exact hi.trans_le bot_le
  by_cases hg : mkB U g = ⊥
  · rw [hg, le_bot_iff]
    refine iff_of_false hf (fun h => hf <| mkB_bot_iff.mpr ?_)
    filter_upwards [mkB_bot_iff.mp hg, h 1 one_pos] with i hi hfi
    simpa [hi] using hfi
  obtain ⟨f', ef⟩ := mkB_exists_coe hf
  obtain ⟨g', eg⟩ := mkB_exists_coe hg
  rw [mkB_congr ef, mkB_congr eg, mkB_coe, mkB_coe, WithBot.coe_le_coe, mk_le_mk]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro
  apply eventually_congr
  filter_upwards [ef, eg] with i ei ej
  rw [ei, ej, ← WithBot.coe_add, WithBot.coe_le_coe]

theorem mkB_mono {f g : I → WithBot ℝ} (h : ∀ᶠ i in U, f i ≤ g i) :
    mkB U f ≤ mkB U g :=
  mkB_le_mkB.mpr fun _ hε => h.mono fun _ p =>
    p.trans (le_add_of_nonneg_right (WithBot.coe_le_coe.mpr hε.le))

theorem mkB_add (U : Ultrafilter I) (f g : I → WithBot ℝ) :
    mkB U (fun i => f i + g i) = mkB U f + mkB U g := by
  by_cases hf : mkB U f = ⊥
  · rw [hf, WithBot.bot_add, mkB_bot_iff]
    filter_upwards [mkB_bot_iff.mp hf] with i hi
    rw [hi, WithBot.bot_add]
  by_cases hg : mkB U g = ⊥
  · rw [hg, WithBot.add_bot, mkB_bot_iff]
    filter_upwards [mkB_bot_iff.mp hg] with i hi
    rw [hi, WithBot.add_bot]
  obtain ⟨f', ef⟩ := mkB_exists_coe hf
  obtain ⟨g', eg⟩ := mkB_exists_coe hg
  rw [mkB_congr ef, mkB_congr eg, mkB_coe, mkB_coe, ← WithBot.coe_add, ← map_add, ← mkB_coe]
  apply mkB_congr
  filter_upwards [ef, eg] with i ei ej
  rw [ei, ej, ← WithBot.coe_add]; rfl

def reprB : WithBot (Cost U) → I → WithBot ℝ
  | ⊥ => fun _ => ⊥
  | (x : Cost U) => fun i => ↑(x.repr i)

@[simp]
theorem mkB_reprB (x : WithBot (Cost U)) : mkB U (reprB x) = x := by
  cases x
  · exact mkB_bot _
  · simp [reprB]

def stB : WithBot (Cost U) → EReal
  | ⊥ => ⊥
  | (x : Cost U) => x.st

@[simp] theorem stB_bot : stB (⊥ : WithBot (Cost U)) = ⊥ := by simp [stB]

@[simp] theorem stB_coe (x : Cost U) : stB (↑x : WithBot (Cost U)) = x.st := by simp [stB]

theorem stB_mono : Monotone (stB (U := U)) := by
  intro x y h
  cases x
  · simp
  cases y
  · simp at h
  simpa using st_mono (WithBot.coe_le_coe.mp h)

theorem stB_eq_iff {x : WithBot (Cost U)} {c : ℝ} :
    stB x = c ↔ x = ↑(real U c) := by
  cases x
  · simp
  · simp [st_eq_iff]

def toE : WithBot ℝ → EReal
  | ⊥ => ⊥
  | (x : ℝ) => x

@[simp] theorem toE_bot : toE ⊥ = ⊥ := by simp [toE]
@[simp] theorem toE_coe (x : ℝ) : toE x = x := by simp [toE]

theorem tendsto_stB_mkB (U : Ultrafilter I) (f : I → WithBot ℝ) :
    Tendsto (fun i => toE (f i)) U (𝓝 (stB (mkB U f))) := by
  by_cases hf : mkB U f = ⊥
  · rw [hf, stB_bot]
    exact tendsto_const_nhds.congr'
      ((mkB_bot_iff.mp hf).mono fun _ h => (congrArg toE h).trans toE_bot |>.symm)
  obtain ⟨f', ef⟩ := mkB_exists_coe hf
  rw [mkB_congr ef, mkB_coe, stB_coe]
  exact (tendsto_st_mk U f').congr'
    (ef.mono fun _ h => ((congrArg toE h).trans (toE_coe _)).symm)

/-- Average with annihilating bottom; used for convexity inequalities with strictly
positive weights. -/
def mixB {G : Type*} [Add G] [SMul ℝ G] (a b : ℝ)
    (x y : WithBot G) : WithBot G :=
  -- `WithBot` addition
  WithBot.map (a • ·) x + WithBot.map (b • ·) y

@[simp]
theorem mixB_coe {G : Type*} [Add G] [SMul ℝ G] (a b : ℝ) (x y : G) :
    mixB a b (↑x : WithBot G) ↑y = ↑(a • x + b • y) := by
  simp [mixB]

@[simp]
theorem mixB_left_bot {G : Type*} [Add G] [SMul ℝ G] (a b : ℝ) (y : WithBot G) :
    mixB a b ⊥ y = ⊥ := by
  simp [mixB]

@[simp]
theorem mixB_right_bot {G : Type*} [Add G] [SMul ℝ G] (a b : ℝ) (x : WithBot G) :
    mixB a b x ⊥ = ⊥ := by
  simp [mixB]

theorem mkB_map_smul (U : Ultrafilter I) (a : ℝ) (f : I → WithBot ℝ) :
    mkB U (fun i => WithBot.map (a • ·) (f i)) =
      WithBot.map (a • ·) (mkB U f) := by
  by_cases hf : mkB U f = ⊥
  · rw [hf, WithBot.map_bot, mkB_bot_iff]
    filter_upwards [mkB_bot_iff.mp hf] with i hi
    rw [hi, WithBot.map_bot]
  obtain ⟨f', ef⟩ := mkB_exists_coe hf
  rw [mkB_congr ef, mkB_coe, WithBot.map_coe, ← map_smul, ← mkB_coe]
  apply mkB_congr
  filter_upwards [ef] with i ei
  rw [ei]
  rfl

theorem mkB_mixB (U : Ultrafilter I) (a b : ℝ) (f g : I → WithBot ℝ) :
    mkB U (fun i => mixB a b (f i) (g i)) =
      mixB a b (mkB U f) (mkB U g) := by
  simp only [mixB, mkB_add, mkB_map_smul]

end Bot
end Cost
end OAI.NumberTheory.BSD.C02
