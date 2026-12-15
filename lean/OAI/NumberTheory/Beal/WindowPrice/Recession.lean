module

public import OAI.NumberTheory.Beal.WindowPrice.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter

variable {X : Type} {A : Env X}

/-! ## Dropping denominators -/

@[simps] def Win.strip (w : Win K A) : Win K A :=
  { w with d := 1, ne := one_ne_zero, tau := 0, nonneg := le_rfl }

@[simp] def Cmd.strip : Cmd K A → Cmd K A
  | .tap t => .tap t
  | .win w D => .win w.strip D

@[simp] def Cmd.premium (v : FinPlace K) (κ : ℝ) : Cmd K A → ℝ
  | .tap _ => 0
  | .win w D => w.cut.J.mass * (w.slope v κ * D.width)

namespace Test

def strip : Test K A →+ Test K A :=
  Multiset.mapAddMonoidHom fun ch => (ch.1.strip, ch.2)

def premium (v : FinPlace K) (κ : ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ch => ch.1.premium v κ)

@[simp] theorem strip_run (c : Cmd K A) (h : ℝ) :
    (run c h).strip = run c.strip h := by simp [run, strip]

@[simp] theorem pure_strip (x : Test K A) : x.strip.Pure := by
  induction x using Test.induct2 <;> simp_all

@[simp] theorem premium_run (c : Cmd K A) (h : ℝ) :
    (run c h).premium v κ = c.premium v κ := by simp [run, premium]

theorem premium_of {x : Test K A} (hx : x.All (fun w => w.slope v κ = 0)) :
    x.premium v κ = 0 := by
  induction x using Test.induct2 <;> simp_all

theorem Mix.premium {a b : ℝ} {x y z : Test K A} (h : Mix a b x y z)
    (v : FinPlace K) (κ : ℝ) :
    z.premium v κ = x.premium v κ := by
  induction h <;> simp_all

variable [Finite X] [Nonempty X]

theorem read_strip (L : ScaledModel v 0) (x : Test K A) :
    read L x.strip = read L x := by
  induction x using Test.induct2 <;> simp_all
  rfl

theorem read_ub_strip [L.WindowLaws] (x : Test K A) :
    (x.read L).UB (read L x.strip) (Asymptotic.const L.U (x.premium v κ)) := by
  induction x using Test.induct2 with
  | zero =>
    simp only [map_zero]; exact Read.ub_refl _
  | tap =>
    simp; exact Read.ub_refl _
  | win w D h =>
    have hn : 0 ≤ w.slope v κ := (L.val_glob w.ne).nonneg
    have h' := w.read_ub_excess L (h := h) (h' := h) (s := w.slope v κ) (s' := 0)
      (a := 0) (b := w.slope v κ) (D := D)
      (fun _ hr => add_nonneg le_rfl (div_nonneg hn (D.mem_pos hr).le)) (by simp)
    simpa using! h'
  | add _ _ hx hy => simpa using hx.sup hy

end Test

/-! ## Recession -/

omit [NumberField K] in
private theorem extrapolate {x y z : Test K A} (h : Test.Mix 1 1 x y z)
    {t : ℝ} (ht : 0 < t) :
    ∃ r, Test.Mix (1-t) t x r z ∧ Test.Mix 1 t⁻¹ x y r := by
  induction h with
  | zero => exact ⟨0, .zero, .zero⟩
  | run h =>
    refine ⟨_, .run (h.trans ?_), .run le_rfl⟩
    rw [mul_add, mul_inv_cancel_left₀ ht.ne']
    exact le_of_eq (by ring)
  | add _ _ hr hr' =>
    obtain ⟨r, h, hh⟩ := hr
    obtain ⟨r', h', hh'⟩ := hr'
    exact ⟨r+r', h.add h', hh.add hh'⟩

namespace System

variable [Finite X] [Nonempty X]

theorem C_strip (P : System K) (x : Test K A) :
    P.C.cost x.strip = P.C.cost x :=
  P.C_transfer.cost_congr (fun _ => x.read_strip _)

variable [Profiles] (P : System K) (v : FinPlace K) (hκ : 0 < κ)
include hκ

theorem dom_premium (x : Test K A) :
    (P.W v κ).cost x ≤ P.C.cost x + x.premium v κ :=
  ((P.W_transfer v hκ).cost_le_of_ub (fun _ => x.read_ub_strip _)).trans
    (add_le_add_left ((P.dom v hκ x.pure_strip).trans_eq (P.C_strip x)) _)

theorem dom_unit {x : Test K A} (hx : x.All (fun w => v.abv w.d = 1)) :
    (P.W v κ).cost x ≤ P.C.cost x := by
  have e : x.premium v κ = 0 :=
    Test.premium_of fun _ _ _ hw => by simp [Win.slope, hx _ _ _ hw]
  simpa [e] using P.dom_premium v hκ x

open scoped Topology in
theorem recession {x y z : Test K A} (h : Test.Mix 1 1 x y z) :
    (P.W v κ).cost z ≤ (P.W v κ).cost x + P.C.cost y := by
  let f (t : ℝ) := (1-t)*(P.W v κ).cost x + P.C.cost y +
    t*(P.C.cost x + x.premium v κ)
  have hf : Continuous f := by unfold f; fun_prop
  have e : f 0 = (P.W v κ).cost x + P.C.cost y := by simp [f]
  rw [← e]
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  obtain ⟨r, hz, hr⟩ := extrapolate h ht.1
  have er : (P.W v κ).cost r ≤ 1 * P.C.cost x + t⁻¹ * P.C.cost y + x.premium v κ :=
    (P.dom_premium v hκ r).trans (add_le_add
      (P.C_mix zero_le_one (inv_nonneg.mpr ht.1.le) hr) (hr.premium v κ).le)
  refine ((P.W_transfer v hκ).mix ⟨ht.1.le, ht.2⟩ hz).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left er ht.1.le) _).trans_eq ?_
  unfold f
  rw [mul_add t, mul_add t, mul_inv_cancel_left₀ ht.1.ne']
  ring

theorem recession_scale {s : ℝ} (hs : s ≤ 1) (t : Test K A) :
    (P.W v κ).cost t ≤ (P.W v κ).cost (t.scale s) + (1-s)*P.C.cost t := by
  rw [← P.C_scale_nonneg (sub_nonneg.mpr hs)]
  apply P.recession v hκ
  simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) t (by ring))

/-- Retain smaller tops on one part of the test (e.g. markers).
Only need purity on the other part. -/
theorem recession_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t : Test K A} (ht : t.Pure)
    (m : Test K A) :
    (P.W v κ).cost (t+m) ≤
      (P.W v κ).cost (m.scale s) + (1-s)*P.C.cost (t+m) + s*P.C.cost t := by
  have h : Test.Mix 1 1 (m.scale s) (m.scale (1-s)) m := by
    simpa using (Test.Mix.scale (r := s) (s := 1-s) (t := 1) (a := 1) (b := 1) m (by ring))
  refine (P.recession v hκ ((Test.Mix.pad_left t).add h)).trans ?_
  have e : (P.W v κ).cost (t.scale 0 + m.scale s) = (P.W v κ).cost (m.scale s) :=
    (P.W_transfer v hκ).cost_congr (fun L => by
      rw [Test.read_add, ht.read_scale_zero, bot_sup_eq])
  rw [e, add_assoc]
  refine add_le_add_right ?_ _
  rw [← P.C_add_scale_zero t m]
  apply P.C_transfer.mix hs
  refine (Test.Mix.refl t s).add ?_
  simpa using (Test.Mix.scale (r := 1) (s := 0) (t := 1-s) (a := 1-s) (b := s) m (by ring))

end System
end WindowPrice
end OAI.NumberTheory.Beal
