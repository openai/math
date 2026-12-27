module
public import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Currency for total volumes

Real sequence modulo o(1) at the fixed ultrafilter.
Its finite part is just ℝ, but the presentation calculus needs possibly
very large volumes before subtracting.

`Place` collects numerical parameters of a cloud: the price scale
`lam` tending to zero at `u` (typically block size ^ (-1/2)).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Filter Topology

structure Place where
  u : Ultrafilter ℕ
  lam : ℕ → ℝ
  pos : ∀ i, 0 < lam i
  tendsto : Tendsto lam u (𝓝 0)

namespace Place

open scoped Classical

variable (p : Place)

def ideal : AddSubgroup (ℕ → ℝ) where
  carrier := {f | Tendsto f p.u (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    simpa only [add_zero] using! Tendsto.add (a:=0) (b:=0) hf hg
  neg_mem' := by
    intro f hf
    simpa only [neg_zero] using! Tendsto.neg (y:=0) hf

def Z := (ℕ → ℝ) ⧸ p.ideal

instance : AddCommGroup p.Z := by unfold Z; infer_instance

def ζ : (ℕ → ℝ) →+ p.Z := QuotientAddGroup.mk' _

theorem surj : Function.Surjective p.ζ := QuotientAddGroup.mk'_surjective _

variable {f g : ℕ → ℝ}

theorem ζ_eq : p.ζ f = p.ζ g ↔ Tendsto (fun i => f i - g i) p.u (𝓝 0) :=
  QuotientAddGroup.eq_iff_sub_mem

theorem ζ_zero : p.ζ f = 0 ↔ Tendsto f p.u (𝓝 0) := by
  simpa using p.ζ_eq (f:=f) (g:=0)

def Rel (f g : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in p.u, f i < g i + ε

private theorem rel_ζ : p.Rel f g ∧ p.Rel g f ↔ p.ζ f = p.ζ g := by
  rw [ζ_eq, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · rintro ⟨fg, gf⟩ ε hε
    filter_upwards [fg ε hε, gf ε hε] with i h k
    constructor <;> linarith
  · intro h
    constructor <;> intro ε hε <;> filter_upwards [h ε hε] with i hi <;> linarith

private theorem rel_trans {h} (h₁ : p.Rel f g) (h₂ : p.Rel g h) : p.Rel f h := by
  intro ε hε
  filter_upwards [h₁ _ (half_pos hε), h₂ _ (half_pos hε)] with i hi ki
  linarith

instance : LE p.Z :=
  ⟨fun x y => ∃ f g, p.ζ f = x ∧ p.ζ g = y ∧ p.Rel f g⟩

theorem ζ_le : p.ζ f ≤ p.ζ g ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in p.u, f i < g i + ε := by
  constructor
  · rintro ⟨f', g', hf, hg, h⟩
    exact p.rel_trans (p.rel_ζ.mpr hf).2 (p.rel_trans h (p.rel_ζ.mpr hg).1)
  · exact fun h => ⟨_, _, rfl, rfl, h⟩

theorem ζ_mono (h : ∀ᶠ i in p.u, f i ≤ g i) : p.ζ f ≤ p.ζ g :=
  p.ζ_le.mpr fun _ hε => h.mono fun _ hi => hi.trans_lt (lt_add_of_pos_right _ hε)

instance : LinearOrder p.Z where
  le_refl x := by
    obtain ⟨_, rfl⟩ := p.surj x
    exact p.ζ_mono (Eventually.of_forall fun _ => le_rfl)
  le_trans x y z := by
    obtain ⟨_, rfl⟩ := p.surj x
    obtain ⟨_, rfl⟩ := p.surj y
    obtain ⟨_, rfl⟩ := p.surj z
    rw [ζ_le, ζ_le, ζ_le]
    exact p.rel_trans
  le_antisymm x y := by
    obtain ⟨_, rfl⟩ := p.surj x
    obtain ⟨_, rfl⟩ := p.surj y
    rw [ζ_le, ζ_le]
    exact fun h k => p.rel_ζ.mp ⟨h, k⟩
  le_total x y := by
    obtain ⟨f, rfl⟩ := p.surj x
    obtain ⟨g, rfl⟩ := p.surj y
    have h : ∀ᶠ i in p.u, f i ≤ g i ∨ g i ≤ f i :=
      Eventually.of_forall fun i => le_total ..
    exact (Ultrafilter.eventually_or.mp h).imp p.ζ_mono p.ζ_mono
  toDecidableLE := Classical.decRel _

theorem eventually_lt (h : p.ζ f < p.ζ g) : ∀ᶠ i in p.u, f i < g i := by
  by_contra! e
  exact h.not_ge (p.ζ_mono e)

instance : IsOrderedAddMonoid p.Z where
  add_le_add_left x y h z := by
    obtain ⟨_, rfl⟩ := p.surj x
    obtain ⟨_, rfl⟩ := p.surj y
    obtain ⟨_, rfl⟩ := p.surj z
    rw [← map_add, ← map_add]
    rcases h.eq_or_lt with h | h
    · rw [map_add, map_add, h]
    · exact p.ζ_mono ((p.eventually_lt h).mono fun _ hi => add_le_add_left hi.le _)

theorem ζ_congr (h : ∀ᶠ i in p.u, f i = g i) : p.ζ f = p.ζ g :=
  le_antisymm (p.ζ_mono (h.mono fun _ => le_of_eq)) (p.ζ_mono (h.mono fun _ => ge_of_eq))

def cash : ℝ →+ p.Z where
  toFun x := p.ζ (fun _ => x)
  map_zero' := map_zero p.ζ
  map_add' _ _ := map_add p.ζ _ _

variable {a b : ℝ}

theorem ζ_cash : p.ζ f = p.cash a ↔ Tendsto f p.u (𝓝 a) :=
  p.ζ_eq.trans tendsto_sub_nhds_zero_iff

@[simp] theorem cash_le : p.cash a ≤ p.cash b ↔ a ≤ b := by
  refine ⟨fun h => le_of_forall_pos_lt_add fun ε hε => ?_, fun h =>
    p.ζ_mono (Eventually.of_forall fun _ => h)⟩
  exact (p.ζ_le.mp h ε hε).exists.choose_spec

@[simp] theorem cash_lt : p.cash a < p.cash b ↔ a < b := by
  rw [← not_le, cash_le, not_le]

@[simp] theorem cash_nonneg : 0 ≤ p.cash a ↔ 0 ≤ a := by
  simpa using p.cash_le (a:=0) (b:=a)

@[simp] theorem cash_pos : 0 < p.cash a ↔ 0 < a := by
  simpa using p.cash_lt (a:=0) (b:=a)

theorem cash_mono : StrictMono p.cash := fun _ _ => p.cash_lt.mpr

@[simp] theorem cash_inj : p.cash a = p.cash b ↔ a = b := p.cash_mono.injective.eq_iff

variable {p}

theorem le_of_cash {x y : p.Z} (h : ∀ ε : ℝ, 0 < ε → x ≤ y + p.cash ε) : x ≤ y := by
  obtain ⟨f, rfl⟩ := p.surj x
  obtain ⟨g, rfl⟩ := p.surj y
  refine p.ζ_le.mpr fun ε hε => ?_
  have k : p.ζ f < p.ζ (g + fun _ => ε) := by
    rw [map_add]
    exact (h _ (half_pos hε)).trans_lt (by gcongr; exact p.cash_lt.mpr (half_lt_self hε))
  exact p.eventually_lt k

namespace Z

def Finite (x : p.Z) : Prop := ∃ a, x = p.cash a

def std (x : p.Z) : ℝ := if h : x.Finite then h.choose else 0

variable {x y : p.Z}

theorem Finite.cash_std (h : x.Finite) : p.cash x.std = x := by
  rw [std, _root_.dite_eq_left h]; exact h.choose_spec.symm

@[simp] theorem finite_cash : (p.cash a).Finite := ⟨_, rfl⟩

@[simp] theorem std_cash : (p.cash a).std = a := p.cash_inj.mp finite_cash.cash_std

@[simp] theorem finite_zero : (0 : p.Z).Finite := ⟨0, by simp⟩

@[simp] theorem std_zero : (0 : p.Z).std = 0 := by
  simpa using std_cash (p:=p) (a:=0)

theorem Finite.tendsto (h : (p.ζ f).Finite) : Tendsto f p.u (𝓝 (p.ζ f).std) :=
  p.ζ_cash.mp h.cash_std.symm

theorem finite_of_bounds (hx : p.cash a ≤ x) (hy : x ≤ p.cash b) : x.Finite := by
  obtain ⟨f, rfl⟩ := p.surj x
  have h : ∀ᶠ i in p.u, f i ∈ Set.Icc (a-1) (b + 1) := by
    filter_upwards [p.ζ_le.mp hx 1 one_pos, p.ζ_le.mp hy 1 one_pos] with i hi ki
    exact ⟨(sub_lt_iff_lt_add.mpr hi).le, ki.le⟩
  obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (p.u.map f) h
  exact ⟨_, p.ζ_cash.mpr hc⟩

theorem finite_of_mem {z : p.Z} (hy : y.Finite) (hz : z.Finite)
    (hyx : y ≤ x) (hxz : x ≤ z) : x.Finite := by
  obtain ⟨_, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := hz
  exact finite_of_bounds hyx hxz

theorem Finite.add (hx : x.Finite) (hy : y.Finite) : (x + y).Finite :=
  ⟨x.std + y.std, by rw [map_add, hx.cash_std, hy.cash_std]⟩

theorem Finite.neg (hx : x.Finite) : (-x).Finite :=
  ⟨-x.std, by rw [map_neg, hx.cash_std]⟩

theorem Finite.sub (hx : x.Finite) (hy : y.Finite) : (x-y).Finite := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Finite.std_add (hx : x.Finite) (hy : y.Finite) : (x + y).std = x.std + y.std := by
  rw [← p.cash_inj, map_add, (hx.add hy).cash_std, hx.cash_std, hy.cash_std]

theorem Finite.std_sub (hx : x.Finite) (hy : y.Finite) : (x-y).std = x.std-y.std := by
  rw [← p.cash_inj, map_sub, (hx.sub hy).cash_std, hx.cash_std, hy.cash_std]

theorem Finite.std_le (hx : x.Finite) (hy : y.Finite) : x.std ≤ y.std ↔ x ≤ y := by
  rw [← p.cash_le, hx.cash_std, hy.cash_std]

theorem Finite.std_nonneg (hx : x.Finite) : 0 ≤ x.std ↔ 0 ≤ x := by
  rw [← p.cash_nonneg, hx.cash_std]

end Z

theorem finite_mul (hf : (p.ζ f).Finite) (hg : (p.ζ g).Finite) :
    (p.ζ (f * g)).Finite :=
  ⟨_, p.ζ_cash.mpr (hf.tendsto.mul hg.tendsto)⟩

/-- Multiplication by a bounded real sequence (or zero otherwise). -/
def scale (p : Place) (f : ℕ → ℝ) : p.Z →+ p.Z :=
  if hf : (p.ζ f).Finite then
    QuotientAddGroup.lift p.ideal (p.ζ.comp (AddMonoidHom.mulLeft f)) (by
      intro g hg
      have h := hf.tendsto.mul (show Tendsto g p.u (𝓝 0) from hg)
      rw [mul_zero] at h
      exact p.ζ_zero.mpr h)
  else 0

theorem scale_ζ (hf : (p.ζ f).Finite) (g : ℕ → ℝ) :
    p.scale f (p.ζ g) = p.ζ (f * g) := by rw [scale, _root_.dite_eq_left hf]; rfl

theorem scale_mono (p : Place) (hf : ∀ᶠ i in p.u, 0 ≤ f i) : Monotone (p.scale f) := by
  by_cases h : (p.ζ f).Finite
  · intro x y hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    obtain ⟨a, rfl⟩ := p.surj x
    obtain ⟨b, rfl⟩ := p.surj y
    rw [scale_ζ h, scale_ζ h]
    apply p.ζ_mono
    filter_upwards [hf, p.eventually_lt hxy] with i hi ki
    exact mul_le_mul_of_nonneg_left ki.le hi
  · rw [scale, _root_.dite_eq_right h]
    exact fun _ _ _ => le_rfl

@[simp] theorem scale_cash (f : ℕ → ℝ) (a : ℝ) :
    p.scale f (p.cash a) = p.cash ((p.ζ f).std * a) := by
  by_cases hf : (p.ζ f).Finite
  · change p.scale f (p.ζ (fun _ => a)) = _
    rw [scale_ζ hf]
    exact p.ζ_cash.mpr (hf.tendsto.mul tendsto_const_nhds)
  · simp [scale, hf, Z.std]

theorem Z.Finite.scale {x : p.Z} (hx : x.Finite) (f) : (p.scale f x).Finite := by
  obtain ⟨_, rfl⟩ := hx
  simp

end Place
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
