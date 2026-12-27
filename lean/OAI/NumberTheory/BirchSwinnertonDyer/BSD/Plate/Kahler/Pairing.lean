module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positivity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Space

/-!
# Kähler L² pairing

Uses the volume form of the metric, normalized as ω^d / d!,
and the pointwise Hermitian product on forms.

The pairing `ip` makes sense on smooth forms if at least one
has compact support (and has a total extension as does the integral).
It is linear in the first argument.
`L2` is the resulting norm for test forms.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler

open Filter Function
open scoped ComplexConjugate Topology ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Scene X} {D : Scene Y} (g : Kahler C)

/-- Integrated pairing. -/
@[expose] def ip (a b : C.Form) : ℂ := C.integral (g.pair a b)

/-- L² norm. -/
@[expose] def L2 (a : C.Form) : ℝ := Real.sqrt (g.ip a a).re

lemma L2_def (a) : g.L2 a = Real.sqrt (C.integral (g.density a)).re := rfl

lemma pos_vol (x) : C.orientation.Pos x (g.vol x) := by
  rw [Scene.orientation_pos_iff]
  exact ⟨List.ofFn (g.herm x).frame, List.length_ofFn,
    lt_of_lt_of_eq zero_lt_one (g.herm x).eval_vol.symm⟩

lemma nonneg_density (a x) : C.orientation.Nonneg x (g.density a x) := by
  rw [density_vol]
  exact (g.pos_vol x).nonneg.smul ⟨sq_nonneg _,rfl⟩

lemma pos_density {a : C.Form} {x} (ha : a x ≠ 0) :
    C.orientation.Pos x (g.density a x) := by
  rw [density_vol]
  apply (g.pos_vol x).smul
  exact ⟨sq_pos_of_pos ((g.herm x).length_pos ha),rfl⟩

variable {a b : C.Form}

lemma test_pair (ha : C.Test a) (hb : ∀ x ∈ C.supp a, C.Good b x) :
    C.Test (g.pair a b) :=
  Stage.test_of_subset ha.compact (g.supp_pair_left ..)
    (fun x hx ↦ g.good_pair (ha.good x) (hb x hx))

lemma test_density (ha : C.Test a) : C.Test (g.density a) :=
  g.test_pair ha (fun x _ ↦ ha.good x)

lemma ip_pos (ha : C.Test a) (h : a ≠ 0) : 0 < g.ip a a := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  exact C.orientation.integral_pos (g.test_density ha) (g.nonneg_density a) (g.pos_density hx)

lemma pair_add_left (a b c) : g.pair (a+b) c = g.pair a c + g.pair b c :=
  funext fun x ↦ (g.herm x).pair_add_left ..

lemma pair_smul_left (z : ℂ) (a b) : g.pair (z • a) b = z • g.pair a b :=
  funext fun x ↦ (g.herm x).pair_smul_left ..

lemma ip_add_left (a b c) : g.ip (a+b) c = g.ip a c + g.ip b c := by
  unfold ip; rw [pair_add_left, map_add]

lemma ip_smul_left (z : ℂ) (a b) : g.ip (z • a) b = z * g.ip a b := by
  unfold ip; rw [pair_smul_left, map_smul, smul_eq_mul]

lemma conj_ip (a b) : conj (g.ip a b) = g.ip b a := by
  unfold ip Scene.integral
  rw [← C.orientation.integral_bar, bar_pair]

lemma ip_add_right (a b c) : g.ip a (b+c) = g.ip a b + g.ip a c := by
  rw [← conj_ip, ip_add_left, map_add, conj_ip, conj_ip]

lemma ip_smul_right (z : ℂ) (a b) : g.ip a (z • b) = conj z * g.ip a b := by
  rw [← conj_ip, ip_smul_left, map_mul, conj_ip]

private lemma inner : VK.IP C.tests g.ip where
  add_left := g.ip_add_left
  add_right := g.ip_add_right
  smul_left := g.ip_smul_left
  smul_right := g.ip_smul_right
  flip a b _ := g.conj_ip a b
  pos := g.ip_pos

lemma ip_zero_left (a) : g.ip 0 a = 0 := g.inner.zero_left _

lemma ip_zero_right (a) : g.ip a 0 = 0 := g.inner.zero_right _

lemma L2_nonneg (a) : 0 ≤ g.L2 a := Real.sqrt_nonneg _

lemma L2_zero : g.L2 0 = 0 := g.inner.size_zero

lemma L2_pos (ha : C.Test a) (hn : a ≠ 0) : 0 < g.L2 a :=
  g.inner.size_pos ha hn

lemma L2_sq (ha : C.Test a) : g.L2 a ^ 2 = (g.ip a a).re :=
  g.inner.size_sq ha

lemma ip_self (ha : C.Test a) : g.ip a a = ((g.L2 a ^ 2 : ℝ) : ℂ) :=
  g.inner.self ha

lemma cs (ha : C.Test a) (hb : C.Test b) : ‖g.ip a b‖ ≤ g.L2 a * g.L2 b :=
  g.inner.cs ha hb

lemma L2_add (ha : C.Test a) (hb : C.Test b) :
    g.L2 (a + b) ≤ g.L2 a + g.L2 b :=
  g.inner.size_add ha hb

lemma L2_smul (ha : C.Test a) (z : ℂ) : g.L2 (z • a) = ‖z‖ * g.L2 a :=
  g.inner.size_smul ha z

lemma density_bar (a) : g.density (C.bar a) = g.density a := by
  funext x
  rw [density_vol, length_bar, ← density_vol]

lemma L2_bar (a) : g.L2 (C.bar a) = g.L2 a := by
  rw [L2_def, density_bar, ← L2_def]

lemma L2_mono (ha : C.Test a) (hb : C.Test b)
    (h : ∀ x, g.length a x ≤ g.length b x) :
    g.L2 a ≤ g.L2 b := by
  have h' : g.ip a a ≤ g.ip b b := by
    apply C.orientation.integral_mono (g.test_density ha) (g.test_density hb)
    intro x
    rw [density_vol, density_vol, ← sub_smul, ← Complex.ofReal_sub]
    exact (g.pos_vol x).nonneg.smul
      ⟨sub_nonneg.mpr (pow_le_pow_left₀ (g.length_nonneg a x) (h x) 2), rfl⟩
  exact Real.sqrt_le_sqrt h'.1

lemma L2_bound (ha : C.Test a) (hb : C.Test b)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, g.length a x ≤ B * g.length b x) :
    g.L2 a ≤ B * g.L2 b := by
  have hr : ‖(B : ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_of_nonneg hB]
  have h' : g.L2 a ≤ g.L2 ((B : ℂ) • b) :=
    g.L2_mono ha (hb.smul _) (fun x ↦ by rw [length_smul, hr]; exact h x)
  rwa [g.L2_smul hb, hr] at h'

/-! ### Local comparison -/

section

variable (g' : Kahler D)
  {U : Set X} (hu : IsOpen U) {f : X → Y}
  (hi : Set.InjOn f U)
  (hf : ∀ x ∈ U, C.HolAt D f x)
  (hd : ∀ x ∈ U, Bijective (C.D D f x))
include hu hi hf hd

private lemma transfer (ha : C.Test a) (hs : C.supp a ⊆ U) :
    ∃ c, D.Test c ∧ D.supp c ⊆ f '' U ∧ ∀ x ∈ U, C.pull D f c x = a x := by
  let V : TopologicalSpace.Opens X := ⟨U,hu⟩
  have w : (C.toStage.cut V).Window D (fun x ↦ f x) := by
    refine ⟨fun x y e ↦ Subtype.ext (hi x.prop y.prop e), fun x ↦ ?_⟩
    exact ((C.orientation.preserves_cut V x).trans
      ((hf x x.prop).preservesAt (hd x x.prop))).localIso
  let c := fun x : V ↦ a x
  refine ⟨w.push c, w.test_push (ha.cut V hs), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := w.supp_push_subset (ha.cut V hs) hy
    exact ⟨x,x.prop,rfl⟩
  · have e := w.pull_push c
    rw [Stage.pull_fromCut] at e
    exact fun x hx ↦ congrFun e ⟨x,hx⟩

lemma ip_change (ha : C.Test a) (hs : C.supp a ⊆ U)
    (iso : ∀ x ∈ C.supp a, g.Iso g' f x)
    {c : D.Form} (hc : D.Test c) (ht : D.supp c ⊆ f '' U)
    (he : ∀ x ∈ U, C.pull D f c x = a x)
    (hb : ∀ x ∈ C.supp a, C.Good b x)
    {d : D.Form} (hy : ∀ y, D.Good d y)
    (he' : ∀ x ∈ C.supp a, C.pull D f d x = b x) :
    g.ip a b = g'.ip c d := by
  refine C.integral_change D hu hi hf hd (g.test_pair ha hb) (g'.test_pair hc (fun y _ ↦ hy y))
    ((g.supp_pair_left ..).trans hs) ((g'.supp_pair_left ..).trans ht) ?_
  intro x hx
  by_cases h : x ∈ C.supp a
  · rw [(iso x h).pull_pair]; unfold pair; rw [he x hx, he' x h]
  · have z := C.eq_zero_of_notMem_supp h
    have z' : c (f x) = 0 := by
      change c (f x) = (0 : D.Form) (f x)
      rw [← C.pull_eq_iff D.toStage (f := f) (x := x) (hd x hx).surjective, he x hx, z, map_zero]; rfl
    rw [Stage.pull_apply]
    simp [pair, z, z']

lemma L2_change (ha : C.Test a) (hs : C.supp a ⊆ U)
    (iso : ∀ x ∈ C.supp a, g.Iso g' f x)
    {c : D.Form} (hc : D.Test c) (ht : D.supp c ⊆ f '' U)
    (he : ∀ x ∈ U, C.pull D f c x = a x) :
    g.L2 a = g'.L2 c :=
  congrArg (fun z : ℂ ↦ Real.sqrt z.re)
    (g.ip_change g' hu hi hf hd ha hs iso hc ht he (fun x _ ↦ ha.good x)
      hc.good (fun x hx ↦ he x (hs hx)))

/-- Exact local estimate. The map need only be an open holomorphic
embedding on U, and a local isometry (on tangent spaces) at the
support of a. -/
lemma cs_local (ha : C.Test a) (hs : C.supp a ⊆ U)
    (iso : ∀ x ∈ C.supp a, g.Iso g' f x)
    {d : D.Form} (htest : D.Test d) :
    ‖g.ip a (C.pull D f d)‖ ≤ g.L2 a * g'.L2 d := by
  obtain ⟨c,hc,ht,he⟩ := transfer hu hi hf hd ha hs
  rw [g.ip_change g' hu hi hf hd ha hs iso hc ht he
    (fun x hx ↦ (htest.good _).pull (hf x (hs hx)).smooth) htest.good (fun _ _ ↦ rfl)]
  rw [g.L2_change g' hu hi hf hd ha hs iso hc ht he]
  exact g'.cs hc htest

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler
