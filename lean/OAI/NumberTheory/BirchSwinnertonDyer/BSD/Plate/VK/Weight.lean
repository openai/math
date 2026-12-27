module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageExp

/-!
# Smooth scalar multipliers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open Module Filter
open scoped ComplexConjugate Topology

variable {X : Type} [TopologicalSpace X]

/-- Complex smooth scalar. -/
structure Scalar (M : Stage X) where
  val : X → ℂ
  smooth : M.Smooth (Room ℂ) val

/-- Real smooth scalar. -/
structure Weight (M : Stage X) where
  val : X → ℝ
  smooth : M.Smooth (Room ℝ) val

variable {M : Stage X}

namespace Scalar
instance : CoeFun (Scalar M) (fun _ ↦ X → ℂ) := ⟨val⟩

@[ext] lemma ext {s t : Scalar M} (e : ∀ x, s x = t x) : s = t := by
  cases s; cases t
  cases funext e; rfl

variable (s t : Scalar M)

def form : M.dR := ⟨M.fn s, fun x ↦ (s.smooth x).good_fn⟩

lemma form_val : s.form.val = M.fn s := rfl

lemma form_apply (x) : s.form.val x = s x • 1 := M.fn_apply ..

lemma deg : M.dR.Deg 0 s.form := M.dR_deg.mpr (M.deg_fn _)

lemma odd : M.dR.odd s.form = s.form := by simp [s.deg.odd]

lemma comm (a) : s.form * a = a * s.form := M.dR_ext (M.fn_comm ..)

def act : End ℂ M.dR := LinearMap.mulLeft ℂ s.form

lemma act_def (a) : s.act a = s.form * a := rfl

lemma act_val (a) : (s.act a).val = s.val • a.val := M.fn_mul ..

lemma act_apply (a x) : (s.act a).val x = s x • a.val x := congrFun (s.act_val a) x

lemma act_mul (a b) : s.act (a * b) = s.act a * b := (mul_assoc ..).symm

lemma mul_act (a b) : a * s.act b = s.act (a * b) := by
  rw [act_def, ← mul_assoc, ← comm, mul_assoc, act_def]

lemma short : Short s.act := .mulLeft _

lemma test {a} (ha : Test a) : Test (s.act a) := s.short.test ha

lemma act_comm (a) : s.act (t.act a) = t.act (s.act a) :=
  (s.mul_act _ _).symm

lemma part_act (a k) : M.dR.part k (s.act a) = s.act (M.dR.part k a) := by
  apply M.dR_ext
  funext x
  simp [act_val, M.part_apply, Pi.smul_apply']

lemma deg_act {a k} (ha : M.dR.Deg k a) : M.dR.Deg k (s.act a) := by
  rw [DG.Deg, part_act, ha.eq]

lemma act_id {a} (h : ∀ x ∈ M.supp a.val, s x = 1) : s.act a = a := by
  apply M.dR_ext; funext x
  rw [act_apply]
  by_cases hx : x ∈ M.supp a.val
  · rw [h x hx, one_smul]
  · rw [M.eq_zero_of_notMem_supp hx, smul_zero]

def bar : Scalar M := ⟨_, s.smooth.conj⟩

@[simp] lemma bar_apply (x) : s.bar x = conj (s x) := rfl

lemma bar_form : M.dRBar s.form = s.bar.form := M.dR_ext (M.bar_fn _)

def exp : Scalar M := ⟨_, s.smooth.cexp⟩

@[simp] lemma exp_apply (x) : s.exp x = Complex.exp (s x) := rfl

lemma d_exp : M.dR.d s.exp.form = s.exp.act (M.dR.d s.form) := by
  apply M.dR_ext; funext x; rw [act_apply]
  change M.df (fun x ↦ Complex.exp (s x)) x = Complex.exp (s x) • M.df s x
  rw [(s.smooth x).cexp.df_apply, (s.smooth x).dv_cexp, (s.smooth x).df_apply,
    map_smul]

def times (z : ℂ) : Scalar M :=
  ⟨fun x ↦ z * s x, (M.smooth_const _).mul s.smooth⟩

@[simp] lemma times_apply (z x) : s.times z x = z * s x := rfl

lemma times_form (z) : (s.times z).form = z • s.form :=
  M.dR_ext (map_smul M.fn z s.val)

end Scalar

namespace Weight
instance : CoeFun (Weight M) (fun _ ↦ X → ℝ) := ⟨val⟩

@[ext] lemma ext {s t : Weight M} (e : ∀ x, s x = t x) : s = t := by
  cases s; cases t
  cases funext e; rfl

variable (w u : Weight M)

def c : Scalar M := ⟨_, w.smooth.ofReal⟩

@[simp] lemma c_apply (x) : w.c x = w x := rfl

lemma bar_c : w.c.bar = w.c := by ext; simp

lemma bar_form : M.dRBar w.c.form = w.c.form := by rw [w.c.bar_form, w.bar_c]

instance : Zero (Weight M) := ⟨⟨_, M.smooth_const (c := 0) _⟩⟩
instance : One (Weight M) := ⟨⟨_, M.smooth_const (c := 1) _⟩⟩
instance : Add (Weight M) := ⟨fun x y ↦ ⟨_, x.smooth.add y.smooth⟩⟩
instance : Neg (Weight M) := ⟨fun x ↦ ⟨_, x.smooth.neg⟩⟩
instance : Mul (Weight M) := ⟨fun x y ↦ ⟨_, x.smooth.mul y.smooth⟩⟩
instance : SMul ℝ (Weight M) := ⟨fun r x ↦ ⟨_, (M.smooth_const (c := r) _).mul x.smooth⟩⟩
instance : Pow (Weight M) ℕ := ⟨fun x n ↦ ⟨_, x.smooth.pow n⟩⟩

@[simp] lemma zero_apply (x) : (0 : Weight M) x = 0 := rfl
@[simp] lemma one_apply (x) : (1 : Weight M) x = 1 := rfl
@[simp] lemma add_apply (x) : (w + u) x = w x + u x := rfl
@[simp] lemma neg_apply (x) : (-w) x = -w x := rfl
@[simp] lemma mul_apply (x) : (w*u) x = w x * u x := rfl
@[simp] lemma smul_apply (r : ℝ) (x) : (r • w) x = r * w x := rfl
@[simp] lemma pow_apply (n : ℕ) (x) : (w^n) x = w x ^ n := rfl

lemma form_zero : (0 : Weight M).c.form = 0 := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply]

lemma form_one : (1 : Weight M).c.form = 1 := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply]

lemma form_add : (w + u).c.form = w.c.form + u.c.form := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply, add_smul]

lemma form_neg : (-w).c.form = -w.c.form := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply]

lemma form_smul (r : ℝ) : (r • w).c.form = (r : ℂ) • w.c.form := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply, mul_smul]

lemma form_mul : (w*u).c.form = w.c.form * u.c.form := by
  apply M.dR_ext; funext x; simp [Scalar.form_apply, mul_smul]
  rw [smul_comm]

lemma act_zero : (0 : Weight M).c.act = 0 := by
  ext a : 1; rw [Scalar.act_def, form_zero, zero_mul]; rfl

lemma act_one : (1 : Weight M).c.act = 1 := by
  ext a : 1; rw [Scalar.act_def, form_one, one_mul]; rfl

lemma act_add : (w + u).c.act = w.c.act + u.c.act := by
  ext a : 1; rw [Scalar.act_def, form_add, add_mul]; rfl

lemma act_mul : (w*u).c.act = w.c.act * u.c.act := by
  ext a : 1; rw [Scalar.act_def, form_mul, mul_assoc]; rfl

lemma act_pow (n : ℕ) : (w^n).c.act = w.c.act ^ n := by
  induction n with
  | zero => rw [show w^(0 : ℕ) = 1 by ext; simp, act_one, pow_zero]
  | succ n ih =>
    rw [show w^(n+1) = w^n*w by ext; simp [pow_succ], act_mul, ih, pow_succ]

def exp : Weight M := ⟨_, w.smooth.exp⟩

@[simp] lemma exp_apply (x) : w.exp x = Real.exp (w x) := rfl

lemma exp_c : w.exp.c = w.c.exp := by ext; simp

lemma exp_zero : (0 : Weight M).exp = 1 := by ext; simp

lemma exp_add : (w + u).exp = w.exp * u.exp := by ext; simp [Real.exp_add]

lemma exp_neg_mul : (-w).exp * w.exp = 1 := by ext; simp [← Real.exp_add]
lemma exp_mul_neg : w.exp * (-w).exp = 1 := by ext; simp [← Real.exp_add]

lemma d_exp : M.dR.d w.exp.c.form = w.exp.c.act (M.dR.d w.c.form) := by
  rw [exp_c, Scalar.d_exp]

lemma supp_form : M.supp w.c.form.val = tsupport w := by
  rw [Scalar.form_val, M.supp_fn]
  unfold tsupport
  congr 1; ext; simp [Function.mem_support]

lemma supp_act (a) : M.supp (w.c.act a).val ⊆ tsupport w :=
  (M.supp_mul_left ..).trans w.supp_form.subset

lemma test_form : Test w.c.form ↔ HasCompactSupport w := by
  rw [Test, supp_form]; rfl

lemma test_act (h : HasCompactSupport w) (a) : Test (w.c.act a) :=
  Test.of_supp h (w.supp_act _)

lemma act_id {a : M.dR} (h : ∀ x ∈ M.supp a.val, w x = 1) :
    w.c.act a = a :=
  w.c.act_id (fun x hx ↦ by simp [h x hx])

/-- Nonnegative cutoff. -/
structure Cut (w : Weight M) : Prop where
  small (x) : w x ∈ Set.Icc (0 : ℝ) 1
  compact : HasCompactSupport w

variable {w u}

lemma Cut.norm (h : Cut w) (x) : ‖w.c x‖ ≤ 1 := by
  rw [c_apply, Complex.norm_real, Real.norm_of_nonneg (h.small x).1]
  exact (h.small x).2

lemma Cut.test (h : Cut w) (a) : Test (w.c.act a) := w.test_act h.compact a

lemma Cut.mul (h : Cut w) (hu : Cut u) : Cut (w*u) where
  small x :=
    let ⟨aw,bw⟩ := h.small x
    let ⟨au,bu⟩ := hu.small x
    ⟨mul_nonneg aw au, _root_.le_trans (_root_.mul_le_of_le_one_left au bw) bu⟩
  compact := hu.compact.mul_left

variable (M)

lemma cutoff {K U : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, U ∈ 𝓝 x) :
    ∃ w : Weight M, Cut w ∧ tsupport w ⊆ U ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, w y = 1 := by
  obtain ⟨w, hw, hc, hp, hs, he⟩ := M.cutoff_compact hK h
  exact ⟨⟨_, hw⟩, ⟨hc, hp⟩, hs, he⟩

lemma one_on {K : Set X} (hK : IsCompact K) :
    ∃ w : Weight M, Cut w ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, w y = 1 :=
  (cutoff M hK (fun _ _ ↦ univ_mem)).imp fun _ h ↦ ⟨h.1, h.2.2⟩

lemma one_at (x : X) : ∃ w : Weight M, Cut w ∧ ∀ᶠ y in 𝓝 x, w y = 1 := by
  simpa using one_on M (isCompact_singleton (x := x))

variable {M}

/-- Support induction via partitions of unity. -/
theorem localize (P : Weight M → Prop)
    (zero : P 0) (add : ∀ w u, P w → P u → P (w + u))
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ w : Weight M, HasCompactSupport w → tsupport w ⊆ U → P w)
    {w : Weight M} (hw : HasCompactSupport w) : P w := by
  classical
  choose U hU hp using loc
  obtain ⟨r, hr, hs⟩ := M.partition (fun x ↦ interior (U x)) (fun _ ↦ isOpen_interior)
    (fun x ↦ ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  have hf := hr.finite.finite_nonempty_inter_compact hw
  let z x : Weight M := (⟨_, hr.smooth x⟩ : Weight M) * w
  have hz x : P (z x) := hp x _ hw.mul_left
    ((tsupport_mul_subset_left ..).trans ((hs x).trans interior_subset))
  have s (t : Finset X) : ∃ v : Weight M, P v ∧ ∀ x, v x = ∑ i ∈ t, r i x * w x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, zero, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨v, h, e⟩ := ih
      exact ⟨_, add _ _ (hz i) h, fun x ↦ by rw [Finset.sum_insert hi, add_apply, e]; rfl⟩
  obtain ⟨v, h, e⟩ := s hf.toFinset
  suffices v = w from this ▸ h
  ext x; rw [e x, ← Finset.sum_mul]
  by_cases hx : w x = 0
  · rw [hx, mul_zero]
  · rw [hr.sum_of_active, one_mul]
    exact fun i hi ↦ hf.mem_toFinset.mpr ⟨x, hi, subset_closure hx⟩

lemma ext_of_cut {a b : M.dR} (e : ∀ w : Weight M, Cut w → w.c.act a = w.c.act b) :
    a = b := by
  apply M.dR_ext; funext x
  obtain ⟨w, hw, hx⟩ := one_at M x
  have t := congrFun (congrArg Subtype.val (e w hw)) x
  simpa [Scalar.act_apply, hx.self_of_nhds] using t

lemma dual_unique (p : M.dR → M.dR → ℂ)
    (bal : ∀ (w : Weight M) a b, p (w.c.act a) b = p a (w.c.act b))
    (sep : ∀ x y, Test x → Test y → p (x-y) x = p (x-y) y → x = y)
    (x y : M.dR) (e : ∀ v, Test v → p v x = p v y) :
    x = y := by
  refine ext_of_cut fun w hw ↦ sep _ _ (hw.test _) (hw.test _) ?_
  rw [← bal, ← bal]
  exact e _ (hw.test _)

/-- Gluing an inner product representative from solutions for cutoff data. -/
lemma dual_glue (p : M.dR → M.dR → ℂ)
    (bal : ∀ (w : Weight M) a b, p (w.c.act a) b = p a (w.c.act b))
    (uniq : ∀ x y, (∀ v, Test v → p v x = p v y) → x = y)
    (U : M.dR → ℂ)
    (h : ∀ w : Weight M, Cut w → ∃ a, ∀ v, Test v → p v a = U (w.c.act v)) :
    ∃ a, ∀ v, Test v → U v = p v a := by
  choose r hr using h
  have e (w u : Weight M) hw hu : u.c.act (r w hw) = w.c.act (r u hu) := by
    refine uniq _ _ fun v _ ↦ ?_
    rw [← bal, ← bal, hr w hw _ (hu.test _), hr u hu _ (hw.test _), w.c.act_comm]
  choose u hu h1 using one_at M
  let b : M.Form := fun x ↦ (r (u x) (hu x)).val x
  have scale w hw x : (r w hw).val x = w.c x • b x := by
    simpa [Scalar.act_apply, (h1 x).self_of_nhds, b] using
      congrFun (congrArg Subtype.val (e w _ hw (hu x))) x
  have good x : M.Good b x := by
    refine (M.dR_good (r _ (hu x)) x).congr ?_
    filter_upwards [h1 x] with y hy
    simp [scale, hy]
  let a : M.dR := ⟨b, good⟩
  refine ⟨a, fun v hv ↦ ?_⟩
  obtain ⟨w, hw, h1⟩ := one_on M hv
  have ha : r w hw = w.c.act a := by
    apply M.dR_ext
    funext x; rw [scale, Scalar.act_apply]
  have ev : w.c.act v = v := w.act_id fun x hx ↦ (h1 x hx).self_of_nhds
  have t := hr w hw v hv
  rw [ha, ← bal, ev] at t
  exact t.symm

end Weight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
