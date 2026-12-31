module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Brew
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real

/-!
# Hyperreal scalar action on transferred tames

`T.dose` is conveniently expressed as a function on ambient vectors.
We don't care about its behavior outside the transferred tame
submodule.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

variable {E : Point} (T : Zoom E)
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ACloud E (X n))

/-- Scaling on transferred tames by a hyperreal factor. -/
def dose (a : HR) : T.Obj X → T.Obj X :=
  T.brew A A (fun n => (A n).action (a.rep n))

variable {x y : T.Obj X}

theorem rep_dose (a) (hx : x ∈ T.tame A) :
    ∀ᶠ ω in T.env, ∃ h, T.rep (T.dose A a x) ω =
      ((A (T.idx ω)).act (a.rep (T.idx ω)) ⟨T.rep x ω, h⟩).val :=
  T.rep_brew A A _ hx

theorem dose_unique {a} {g : ℕ → ℝ} (hg : uf.cls g = a)
    (hy : ∀ᶠ ω in T.env, ∃ h, T.rep y ω =
      ((A (T.idx ω)).act (g (T.idx ω)) ⟨T.rep x ω, h⟩).val) :
    T.dose A a x = y := by
  apply T.brew_unique
  filter_upwards [hy, T.eventually (uf_read hg)] with _ h e
  rwa [e]

theorem dose_tame (a) (hx : x ∈ T.tame A) : T.dose A a x ∈ T.tame A :=
  T.brew_tame _ _ _ hx

theorem dose_zero (a) : T.dose A a 0 = 0 :=
  T.brew_zero _ _ _

theorem dose_add (a) (hx : x ∈ T.tame A) (hy : y ∈ T.tame A) :
    T.dose A a (x+y) = T.dose A a x + T.dose A a y :=
  T.brew_add _ _ _ hx hy

theorem dose_sub (a) (hx : x ∈ T.tame A) (hy : y ∈ T.tame A) :
    T.dose A a (x-y) = T.dose A a x - T.dose A a y :=
  T.brew_sub _ _ _ hx hy

theorem dose_smul (a) (b : T.target.R) (hx : x ∈ T.tame A) :
    T.dose A a (b • x) = b • T.dose A a x :=
  T.brew_smul _ _ _ b hx

theorem one_dose (hx : x ∈ T.tame A) : T.dose A 1 x = x := by
  apply T.dose_unique A (show uf.cls (fun _ => (1:ℝ)) = 1 by ultra; simp)
  filter_upwards [(T.mem_tame A).mp hx] with _ h
  exact ⟨h, by rw [ACloud.one_act]⟩

theorem mul_dose (a b) (hx : x ∈ T.tame A) :
    T.dose A (a*b) x = T.dose A a (T.dose A b x) := by
  apply T.dose_unique A (show uf.cls (fun n => a.rep n * b.rep n) = a*b by ultra; simp)
  filter_upwards [T.rep_dose A b hx, T.rep_dose A a (T.dose_tame A b hx)] with _ ⟨h, u⟩ v
  refine ⟨h, ?_⟩
  rw [u] at v
  rw [ACloud.mul_act]
  exact v.choose_spec

theorem add_dose (a b) (hx : x ∈ T.tame A) :
    T.dose A (a+b) x = T.dose A a x + T.dose A b x := by
  apply T.dose_unique A (show uf.cls (fun n => a.rep n + b.rep n) = a+b by ultra; simp)
  filter_upwards [T.rep_dose A a hx, T.rep_dose A b hx, T.rep_add (T.dose A a x) (T.dose A b x)]
    with _ ⟨h, u⟩ ⟨_, v⟩ e
  refine ⟨h, ?_⟩
  rw [ACloud.add_act, e, u, v]
  rfl

theorem zero_dose (hx : x ∈ T.tame A) : T.dose A 0 x = 0 := by
  simpa using (T.add_dose A 0 0 hx).symm

private lemma act_int (n : ℕ) (z : ℤ) (u : (A n).tame) :
    (A n).act z u = z • u := by
  let := (A n).real
  change (z : ℝ) • u = _
  rw [Int.cast_smul_eq_zsmul]

theorem dose_hz (z : HZ) (hx : x ∈ T.tame A) :
    T.dose A z.intReal x = T.hz X z x := by
  apply T.dose_unique A (show uf.cls (fun n => (z.rep n : ℝ)) = z.intReal by ultra; simp)
  filter_upwards [(T.mem_tame A).mp hx, T.rep_hz z.cls_rep x] with _ h e
  refine ⟨h, ?_⟩
  rw [act_int, e]
  simp

variable {r : HR}

theorem dose_floe (a) (hx : x ∈ T.floe A r) :
    T.dose A a x ∈ T.floe A (|a| * r) := by
  rw [T.floe_as A (show uf.cls (fun n => |a.rep n| * r.rep n) = |a| * r by ultra; simp), T.mem_set]
  filter_upwards [T.rep_dose A a (T.floe_tame A hx), (T.mem_floe A).mp hx] with _ ⟨_, e⟩ h
  rw [Real.toNNReal_mul (abs_nonneg _), e]
  exact (A _).act_mem (by rw [Real.coe_toNNReal _ (abs_nonneg _)]) h

theorem dose_ice (a) (hx : x ∈ T.ice A r) :
    T.dose A a x ∈ T.ice A (|a| * r) := by
  obtain ⟨k, p, q, t⟩ := hx
  refine ⟨k, p, q, ?_⟩
  rw [mul_left_comm]
  exact T.dose_floe A a t

theorem dose_ice_iff {a} (ha : a ≠ 0) (hx : x ∈ T.tame A) :
    T.dose A a x ∈ T.ice A (|a| * r) ↔ x ∈ T.ice A r := by
  refine ⟨fun h => ?_, T.dose_ice A a⟩
  have m := T.dose_ice A a⁻¹ h
  rwa [← T.mul_dose A _ _ hx, inv_mul_cancel₀ ha, T.one_dose A hx, ← mul_assoc,
    ← abs_mul, inv_mul_cancel₀ ha, abs_one, one_mul] at m

theorem dose_bijOn_ice {a} (ha : a ≠ 0) (r : HR) :
    BijOn (T.dose A a) (T.ice A r) (T.ice A (|a| * r)) := by
  refine InvOn.bijOn (f' := T.dose A a⁻¹) ⟨?_, ?_⟩ (fun _ => T.dose_ice A a) ?_
  · intro x hx
    have ht := T.ice_tame A _ hx
    rw [← T.mul_dose A _ _ ht, inv_mul_cancel₀ ha, T.one_dose A ht]
  · intro x hx
    have ht := T.ice_tame A _ hx
    rw [← T.mul_dose A _ _ ht, mul_inv_cancel₀ ha, T.one_dose A ht]
  · intro x hx
    have hm := T.dose_ice A a⁻¹ hx
    rwa [← mul_assoc, ← abs_mul, inv_mul_cancel₀ ha, abs_one, one_mul] at hm

theorem hz_bijOn_ice {z : HZ} (hz : 0 < z.intReal) (r : HR) :
    BijOn (T.hz X z) (T.ice A r) (T.ice A (z.intReal * r)) := by
  have h := T.dose_bijOn_ice A hz.ne' r
  rw [abs_of_pos hz] at h
  exact h.congr fun _ hx => T.dose_hz A z (T.ice_tame A _ hx)

variable
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  (B : ∀ n, ACloud E (Y n))

theorem brew_dose (f : ∀ n, (A n).tame →ₗ[E.R] (B n).tame)
    (a) (hx : x ∈ T.tame A) :
    T.brew A B f (T.dose A a x) = T.dose B a (T.brew A B f x) := by
  rw [dose, ← T.brew_comp _ _ _ _ _ hx, dose, ← T.brew_comp _ _ _ _ _ hx]
  congr 2
  funext n
  exact LinearMap.ext fun u => (A n).map_act _ _ _ u

theorem lin_dose (g : ∀ n, X n →ₗ[E.R] Y n)
    (h : ∀ᶠ n in uf.f, ∀ z ∈ (A n).tame, g n z ∈ (B n).tame)
    (a) (hx : x ∈ T.tame A) :
    T.lin g (T.dose A a x) = T.dose B a (T.lin g x) := by
  symm
  apply T.dose_unique B a.cls_rep
  filter_upwards [T.eventually h, T.rep_lin g x, T.rep_lin g (T.dose A a x),
    T.rep_dose A a hx] with ω h u v ⟨p, e⟩
  let n := T.idx ω
  let f : (A n).tame →ₗ[E.R] (B n).tame :=
    (g n).restrict (fun z hz => h z hz)
  rw [u, v, e]
  exact ⟨h _ p, congrArg Subtype.val
    ((A n).map_act _ f (a.rep n) ⟨T.rep x ω, p⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
