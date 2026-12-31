module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact

/-!
# Standard-class operator algebra

A convenient subcalculus of the general pseudodifferential calculus here,
using no losses on the symbol derivatives. Also covers dyadic multipliers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {b : Budget} {m l : ℝ}
variable {T U : Hy (FOp n I J)} {S : Hy (FOp n J K)}
variable {a c : Hy (MSym n I J)} {d : Hy (MSym n J K)}

theorem QTGood.standard : QTGood 1 0 :=
  ⟨le_rfl, zero_lt_one, le_rfl⟩

/-! ## Elementary algebra -/

namespace StdOp

theorem mono_order (h : StdOp b m T) (hle : m ≤ l) : StdOp b l T :=
  fun r => let ⟨a, ha, e⟩ := h r; ⟨a, ha.mono_order hle, e⟩

theorem cong_order (h : StdOp b m T) (he : m = l) : StdOp b l T := he ▸ h

theorem mono_budget (h : StdOp b m T) {b' : Budget} (hb : b ≤ b') : StdOp b' m T :=
  fun r => let ⟨a, ha, e⟩ := h r; ⟨a, ha.mono_budget hb, e.mono_budget hb⟩

theorem of_smoothing (h : ∀ r, OrdOp b r T) : StdOp b m T :=
  fun r => ⟨0, .zero, by simpa only [map_zero, sub_zero] using h r⟩

theorem zero : StdOp b m (0 : Hy (FOp n I J)) := .of_smoothing fun _ => .zero

theorem add (h : StdOp b m T) (g : StdOp b m U) : StdOp b m (T + U) := by
  intro r
  obtain ⟨a, ha, e⟩ := h r
  obtain ⟨c, hc, f⟩ := g r
  refine ⟨_, ha.add hc, ?_⟩
  simp only [map_add, add_sub_add_comm]
  exact e.add f

theorem neg (h : StdOp b m T) : StdOp b m (-T) := by
  intro r
  obtain ⟨a, ha, e⟩ := h r
  exact ⟨_, ha.neg, by simpa only [map_neg, neg_sub_neg, neg_sub] using e.neg⟩

theorem sub (h : StdOp b m T) (g : StdOp b m U) : StdOp b m (T - U) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sub_trans {V : Hy (FOp n I J)} (h : StdOp b m (T - U)) (g : StdOp b m (U - V)) :
    StdOp b m (T - V) := by simpa using h.add g

theorem sub_symm (h : StdOp b m (T - U)) : StdOp b m (U - T) := by simpa using h.neg

theorem of_sub (h : StdOp b m U) (e : StdOp b m (T - U)) : StdOp b m T := by
  simpa using e.add h

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FOp n I J)}
    (h : ∀ i ∈ s, StdOp b m (f i)) : StdOp b m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem smul (h : StdOp b m T) {r : Hy ℂ} (hr : ‖r‖ ≲[b] 1) :
    StdOp b m (r • T) := by
  intro l
  obtain ⟨a, ha, e⟩ := h l
  exact ⟨_, ha.const_smul_of_bound hr,
    by simpa only [map_smul, smul_sub] using e.smul hr⟩

theorem rsmul (h : StdOp b m T) {r : Hy ℝ} (hr : r ≲[b] 1) :
    StdOp b m (r • T) :=
  h.smul (r := Complex.ofReal r) (by simpa using hr.abs)

theorem congr_fits (h : StdOp b m T) (e : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = U x)) :
    StdOp b m U :=
  h.of_sub (.sub_symm (.of_smoothing fun _ => .diff_fits e))

theorem congr (h : StdOp b m T) (e : Ev (T = U)) : StdOp b m U :=
  h.congr_fits fun _ => e.mono fun e x _ => by rw [e]

theorem of_approx (h : ∀ r, ∃ S : Hy (FOp n I J), StdOp b m S ∧ OrdOp b r (T - S)) :
    StdOp b m T := by
  intro r
  obtain ⟨S, hS, e⟩ := h r
  obtain ⟨a, ha, f⟩ := hS r
  exact ⟨a, ha, e.sub_trans f⟩

theorem qt_left (h : Symb b 1 0 m a) : StdOp b m (qt 0 a) :=
  fun _ => ⟨_, h, by simp only [sub_self]; exact .zero⟩

end StdOp

namespace Leading

theorem std (h : Leading b m T a) : StdOp b m T :=
  (.of_sub (.qt_left h.sym) (h.sub_qt.mono_order (sub_le_self _ zero_le_one)))

theorem qt_left (h : Symb b 1 0 m a) : Leading b m (qt 0 a) a :=
  ⟨h, by simp only [sub_self]; exact .zero⟩

theorem mono_order (h : Leading b m T a) (hle : m ≤ l) : Leading b l T a :=
  ⟨h.sym.mono_order hle, h.sub_qt.mono_order (by gcongr)⟩

theorem cong_order (h : Leading b m T a) (he : m = l) : Leading b l T a := he ▸ h

theorem mono_budget (h : Leading b m T a) {b' : Budget} (hb : b ≤ b') : Leading b' m T a :=
  ⟨h.sym.mono_budget hb, h.sub_qt.mono_budget hb⟩

theorem of_lower (h : StdOp b (m-1) T) : Leading b m T 0 :=
  ⟨.zero, by simpa using h⟩

theorem zero : Leading b m (0 : Hy (FOp n I J)) 0 := of_lower .zero

theorem add (h : Leading b m T a) (g : Leading b m U c) :
    Leading b m (T + U) (a + c) :=
  ⟨h.sym.add g.sym, by simpa only [map_add, add_sub_add_comm] using h.sub_qt.add g.sub_qt⟩

theorem neg (h : Leading b m T a) : Leading b m (-T) (-a) :=
  ⟨h.sym.neg, by simpa only [map_neg, neg_sub_neg] using h.sub_qt.sub_symm⟩

theorem sub (h : Leading b m T a) (g : Leading b m U c) :
    Leading b m (T - U) (a - c) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → FOp n I J)} {a : Hy (ι → MSym n I J)}
    (h : ∀ i ∈ s, Leading b m (f i) (a i)) :
    Leading b m (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  refine ⟨.sum fun i hi => (h i hi).sym, ?_⟩
  simp only [map_sum, ← Finset.sum_sub_distrib]
  exact .sum fun i hi => (h i hi).sub_qt

theorem smul (h : Leading b m T a) {r : Hy ℂ} (hr : ‖r‖ ≲[b] 1) :
    Leading b m (r • T) (r • a) :=
  ⟨h.sym.const_smul_of_bound hr, by simpa only [map_smul, smul_sub] using h.sub_qt.smul hr⟩

theorem rsmul (h : Leading b m T a) {r : Hy ℝ} (hr : r ≲[b] 1) :
    Leading b m (r • T) (r • a) :=
  h.smul (r := Complex.ofReal r) (by simpa using hr.abs)

theorem perturb (h : Leading b m T a) (e : StdOp b (m-1) (U - T)) :
    Leading b m U a :=
  ⟨h.sym, e.sub_trans h.sub_qt⟩

theorem congr_fits (h : Leading b m T a)
    (e : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = U x)) : Leading b m U a :=
  h.perturb (.sub_symm (.of_smoothing fun _ => .diff_fits e))

theorem congr_op (h : Leading b m T a) (e : Ev (T = U)) : Leading b m U a :=
  h.congr_fits fun _ => e.mono fun e x _ => by rw [e]

theorem congr_sym (h : Leading b m T a) (e : Ev (a = c)) : Leading b m T c :=
  ⟨h.sym.congr e, h.sub_qt.congr (e.mono fun e => by rw [e])⟩

theorem congr (h : Leading b m T a) (e : Ev (T = U)) (he : Ev (a = c)) :
    Leading b m U c :=
  (h.congr_op e).congr_sym he

theorem change_sym (h : Leading b m T a)
    (he : Symb b 1 0 (m-1) (a - c)) :
    Leading b m T c := by
  refine ⟨?_, h.sub_qt.sub_trans ?_⟩
  · simpa using h.sym.sub (he.mono_order (sub_le_self _ zero_le_one))
  · simpa only [map_sub] using StdOp.qt_left he

theorem change_high (h : Leading b m T a) (hc : Symb b 1 0 m c)
    (he : HighJet b 1 0 (m-1) ⊤ (a - c)) :
    Leading b m T c :=
  h.change_sym ((h.sym.sub hc).change_high he)

theorem congr_high (h : Leading b m T a) (hc : Symb b 1 0 m c)
    (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = c z)) :
    Leading b m T c :=
  h.change_high hc (SymOn.zero.congr_high fun z hz =>
    (he z hz).mono fun he => (sub_eq_zero.mpr he).symm)

theorem cancel (h : Leading b m T a)
    (he : HighJet b 1 0 (m-1) ⊤ a) : StdOp b (m-1) T :=
  .of_sub (.qt_left (h.sym.change_high he)) h.sub_qt

theorem cancel_zero (h : Leading b m T a)
    (he : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a z = 0)) :
    StdOp b (m-1) T :=
  h.cancel (SymOn.zero.congr_high fun z hz => (he z hz).mono Eq.symm)

end Leading

/-- To prove a leading-symbol claim, it suffices to approximate
to arbitrary order by operators with that symbol. -/
theorem Leading.of_approx
    (h : ∀ r, ∃ S : Hy (FOp n I J), Leading b m S a ∧ OrdOp b r (T - S)) :
    Leading b m T a :=
  ⟨let ⟨_, hs, _⟩ := h 0; hs.sym,
    .of_approx fun r => let ⟨_, hs, e⟩ := h r; ⟨_, hs.sub_qt, by simpa using e⟩⟩

/-! ## Symbolic calculus -/

section

variable [QTAPI]

theorem StdOp.ord (h : StdOp b m T) : OrdOp b m T := by
  obtain ⟨_, ha, e⟩ := h m
  simpa using e.add (ha.qt_order .standard 0)

theorem Leading.ord (h : Leading b m T a) : OrdOp b m T := h.std.ord

theorem StdOp.congr_mat (h : StdOp b m T) (hr : ∀ s, Ev (ByRows (vsob s) U))
    (he : Ev (mat T = mat U)) :
    StdOp b m U :=
  h.congr_fits (h.ord.eq_of_mat hr he)

theorem Leading.congr_mat (h : Leading b m T a) (hr : ∀ s, Ev (ByRows (vsob s) U))
    (he : Ev (mat T = mat U)) :
    Leading b m U a :=
  h.congr_fits (h.ord.eq_of_mat hr he)

omit [QTAPI] in
private theorem of_tail
    (h : ∀ r, ∃ c : Hy (MSym n I J), Symb b 1 0 l c ∧ OrdOp b r (T - qt 0 (a + c))) :
    StdOp b l (T - qt 0 a) :=
  fun r => let ⟨c, hc, e⟩ := h r; ⟨c, hc, by simpa only [map_add, ← sub_sub] using e⟩

theorem SymOn.leading (ha : Symb b 1 0 m a) (t) : Leading b m (qt t a) a :=
  ⟨ha, of_tail fun r => by
    simpa only [sub_zero] using ha.qt_change_asymp .standard t 0 r⟩

theorem SymOn.std (ha : Symb b 1 0 m a) (t) : StdOp b m (qt t a) :=
  (ha.leading t).std

theorem Leading.sub_quant (h : Leading b m T a) (t) :
    StdOp b (m-1) (T - qt t a) :=
  h.sub_qt.sub_trans (h.sym.leading t).sub_qt.sub_symm

theorem StdOp.expand (h : StdOp b m T) (t r) :
    ∃ a : Hy (MSym n I J), Symb b 1 0 m a ∧ OrdOp b r (T - qt t a) := by
  obtain ⟨_, ha, e⟩ := h r
  obtain ⟨_, hc, e'⟩ := ha.qt_change_asymp .standard 0 t r
  exact ⟨_, ha.add (hc.mono_order (by simp)), e.sub_trans e'⟩

private theorem of_tail' {t : ℝ}
    (h : ∀ r, ∃ c : Hy (MSym n I J), Symb b 1 0 l c ∧ OrdOp b r (T - qt t (a + c))) :
    StdOp b l (T - qt t a) :=
  .of_approx fun r =>
    let ⟨_, hc, e⟩ := h r
    ⟨_, hc.std t, by simpa only [map_add, ← sub_sub] using e⟩

theorem SymOn.std_comp (hd : Symb b 1 0 m d) (ha : Symb b 1 0 l a)
    (s t h) (N : ℕ) :
    StdOp b (m + l - N) ((qt s d ∘ₗ qt t a) -
      qt h (∑ j ∈ Finset.range N, Micro.mixTerm (.comp s t h) j d a)) :=
  of_tail' fun r => by
    simpa only [sub_zero, mul_one] using hd.qt_asymp ha .standard s t h N r

theorem SymOn.std_change2 (ha : Symb b 1 0 m a) (s t : ℝ) :
    StdOp b (m-2)
      (qt s a - qt t (a + (((s-t : ℝ) : ℂ) / Complex.I) • Micro.crossD a)) :=
  of_tail' fun r => by
    simpa only [sub_zero, mul_one] using ha.qt_change_asymp2 .standard s t r

theorem SymOn.std_weyl2 (hd : Symb b 1 0 m d) (ha : Symb b 1 0 l a) :
    StdOp b (m+l-2) ((weyl d ∘ₗ weyl a) - weyl ((fun z => d z * a z) +
      (2 * Complex.I)⁻¹ • Micro.pbracket d a)) :=
  of_tail' fun r => by
    simpa only [sub_zero, mul_one] using hd.weyl_asymp2 ha .standard r

theorem SymOn.leading_comp (hd : Symb b 1 0 m d) (ha : Symb b 1 0 l a) (s t) :
    Leading b (m+l) (qt s d ∘ₗ qt t a) (fun z => d z * a z) :=
  ⟨hd.mat_mul ha, of_tail fun r => by
    simpa only [sub_zero] using hd.qt_asymp1 ha .standard s t 0 r⟩

theorem StdOp.comp (h : StdOp b m S) (g : StdOp b l T) :
    StdOp b (m+l) (S ∘ₗ T) := by
  refine .of_approx fun r => ?_
  obtain ⟨_, hd, e⟩ := h (r-l)
  obtain ⟨_, ha, f⟩ := g (r-m)
  exact ⟨_, (hd.leading_comp ha 0 0).std,
    h.ord.comp_sub_comp (ha.qt_order .standard 0) e f (by simp) (by simp)⟩

theorem Leading.comp (h : Leading b m S d) (g : Leading b l T a) :
    Leading b (m+l) (S ∘ₗ T) (fun z => d z * a z) := by
  refine (h.sym.leading_comp g.sym 0 0).perturb ?_
  have h₁ := h.std.comp g.sub_qt
  have h₂ := h.sub_qt.comp (g.sym.std 0)
  simp only [LinearMap.comp_sub] at h₁
  simp only [LinearMap.sub_comp] at h₂
  exact StdOp.sub_trans (h₁.cong_order (by abel)) (h₂.cong_order (by abel))

theorem StdOp.adj (h : StdOp b m T) : StdOp b m (Micro.adj T) := by
  intro r
  obtain ⟨_, ha, e⟩ := h.expand 1 r
  exact ⟨_, ha.conjTranspose, by simpa using e.adj_sub_qt (ha.qt_order .standard 1)⟩

theorem Leading.adj (h : Leading b m T a) :
    Leading b m (Micro.adj T) (fun z => (a z)ᴴ) := by
  have h₁ := (h.sub_quant 1).adj
  simp only [adj_sub] at h₁
  refine ⟨h.sym.conjTranspose, h₁.congr_fits fun s => ?_⟩
  have e := (h.sym.qt_order .standard 1).adj_qt s
  simp only [sub_self] at e
  exact e.mono fun e x hx => by simp only [LinearMap.sub_apply, e x hx]

/-- Commuting a scalar-principal operator through a standard operator.
We allow different input/output bundles. -/
theorem StdOp.comm_scalar [DecidableEq I] [DecidableEq J]
    {R : Hy (FOp n I I)} {L : Hy (FOp n J J)} {q : Hy (PS n → ℂ)}
    (h : StdOp b m T)
    (hR : Leading b l R (fun z => q z • 1))
    (hL : Leading b l L (fun z => q z • 1)) :
    StdOp b (m+l-1) ((T ∘ₗ R) - (L ∘ₗ T)) := by
  refine .of_approx fun r => ?_
  obtain ⟨_, ha, e⟩ := h (r-l)
  have h₁ := ha.leading 0
  refine ⟨_, ((h₁.comp hR).sub ((hL.comp h₁).cong_order (add_comm ..))).cancel_zero ?_, ?_⟩
  · exact fun z _ => .of_forall (by simp [Matrix.mul_smul, Matrix.smul_mul])
  · have f := (e.comp hR.ord).sub ((hL.ord.comp e).cong_order (add_comm ..))
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, sub_add_cancel] at f
    exact f.congr (.of_forall (sub_sub_sub_comm ..))

theorem Leading.garding {T : Hy (FOp n I I)} {a : Hy (MSym n I I)}
    (h : Leading b m T a)
    (hl : m - 1 ≤ l)
    (upper : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      max 0 (star v ⬝ᵥ (a z *ᵥ v)).re ≲[b] brk z.2 ^ l * ‖v‖ ^ 2) :
    FormUpper b (vsob (m/2)) (vsob (l/2)) T :=
  h.sym.garding_perturb .standard (by simpa using hl) upper (h.sub_qt.ord.mono_order hl)

end

/-! ## Examples -/

namespace Leading

theorem vmul {f : Hy (V n → Matrix J I ℂ)}
    (h : Symb b 1 0 m (fun z => f z.1)) :
    Leading b m (vmulOp f) (fun z => f z.1) :=
  (qt_left h).congr_op (.of_forall (qt_position ..))

theorem position {f : Hy (V n → Matrix J I ℂ)} (hp : Ev (TPer f))
    (hf : ∀ x : Hy (V n), AllJetAt b 1 f x) :
    Leading b 0 (vmulOp f) (fun z => f z.1) :=
  vmul (.position le_rfl (fun _ => hp) fun x j _ => hf x j)

theorem freq_mul {f : Hy (V n → Matrix J I ℂ)}
    (h : Symb b 1 0 m (fun z => f z.2)) :
    Leading b m (mmulOp (fun k => f (freq k))) (fun z => f z.2) :=
  (qt_left h).congr_op (.of_forall (qt_freq ..))

theorem matrix {A : Hy (Matrix J I ℂ)} (h : ‖A‖ ≲[b] 1) :
    Leading b 0 (mmulOp (fun _ => A) : Hy (FOp n I J)) (fun _ => A) :=
  freq_mul (f := fun _ => A) (.const_bound h)

variable [DecidableEq I]

theorem id : Leading b 0 (LinearMap.id : Hy (FOp n I I)) 1 :=
  (qt_left .matrix_one).congr_op (.of_forall (qt_one ..))

theorem diag {q : Hy (V n → ℂ)}
    (h : Symb b 1 0 m (fun z => q z.2)) :
    Leading b m (diagOp (fun k => q (freq k.1)) : Hy (FOp n I I)) (fun z => q z.2 • 1) :=
  (qt_left ((h.smul .matrix_one).cong_order (add_zero _))).congr_op (.of_forall (qt_diag ..))

theorem weight (m : ℝ) :
    Leading b m (weightOp (vsob m) : Hy (FOp n I I)) (fun z => brk z.2 ^ m • 1) :=
  diag (q := fun ξ => Complex.ofReal (brk ξ ^ m))
    ((SymOn.brk_power le_rfl m).map Complex.ofRealCLM)

theorem diff (i : Fin n) :
    Leading b 1 (vdiffOp i : Hy (FOp n I I)) (fun z => (Complex.I * z.2 i) • 1) :=
  diag (q := fun ξ => Complex.I * ξ i)
    ((((SymOn.frequency le_rfl).apply i).map Complex.ofRealCLM).const_smul Complex.I)

end Leading

theorem StdOp.id : StdOp b 0 (LinearMap.id : Hy (FOp n I I)) := by
  classical exact Leading.id.std

theorem StdOp.weight (m : ℝ) : StdOp b m (weightOp (vsob m) : Hy (FOp n I I)) := by
  classical exact (Leading.weight m).std

theorem StdOp.diff (i : Fin n) : StdOp b 1 (vdiffOp i : Hy (FOp n I I)) := by
  classical exact (Leading.diff i).std

/-! ## Dyadic cutoffs -/

open scoped ContDiff

theorem symb_freq_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {t : Hy ℝ} (ht : t ≲[b] 1) :
    Symb b 1 0 0 (fun z => f (t • z.2)) := by
  refine ⟨fun _ => .of_forall (by intros; intro; intros; rfl), fun z _ j _ => ?_⟩
  simp only [Real.rpow_zero]
  by_cases hz : Ev (t • (symZoom 1 0 z 0).2 ∈ tsupport f)
  · have hs := AllJetAt.of_compact (b := b) hc (fun _ _ => hf.contDiffAt) hz
    exact AllJetAt.comp_left (f := fun y => t • (symZoom 1 0 z y).2) (by
      refine (((SymOn.frequency le_rfl).allJet z).const_smul .rfl).mono ?_
      have he : Continuous (@eucl n) := by unfold eucl; fun_prop
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn he.continuousOn
      refine Budget.Bound.trans (.of_abs_le ?_) (ht.abs.add (.const C))
      simp only [symZoom_zero] at hz
      filter_upwards [hz] with i hi
      rw [Real.rpow_one, abs_mul, abs_of_pos (brk_pos _)]
      apply le_trans (mul_le_mul_of_nonneg_left (brk_le_one_add_eucl _) (abs_nonneg _))
      rw [mul_add, mul_one, ← eucl_smul]
      exact (add_le_add le_rfl ((le_abs_self _).trans (hC _ hi))).trans (le_abs_self _)) hs j
  · refine JetAt.zero.congr ((ev_not.mpr hz).mono fun hz => ?_)
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      ((symZoom_cd (k := 0)).continuous.snd.continuousAt.const_smul t)

variable {p : Hy ℝ}

private theorem lp_radius (hp : 1 ≲[b] p) : p⁻¹ ≲[b] 1 := by
  have h := hp.mul (show p⁻¹ ≲[b] p⁻¹ from .rfl)
  simp only [one_mul] at h
  exact h.trans (.of_abs_le ((hp.nz (.of_forall one_ne_zero)).mono fun h => by
    rw [mul_inv_cancel₀ h]))

private theorem compact_low : HasCompactSupport (lpLowRoot (n := n) 1) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 2) (fun ξ h => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_eucl ξ).trans (le_of_not_ge ?_)
  intro h'
  apply h
  rw [lpLowRoot, lpAngle_one_large h', Real.cos_pi_div_two]

theorem symb_lpLowRoot (hp : 1 ≲[b] p) :
    Symb b 1 0 0 (fun z : PS n => lpLowRoot p z.2) :=
  (symb_freq_bump (contDiff_lpLowRoot 1) compact_low (lp_radius hp)).congr
    (.of_forall (funext fun _ => (lpLowRoot_dilate ..).symm))

theorem symb_lpBandRoot (hp : 1 ≲[b] p) :
    Symb b 1 0 0 (fun z : PS n => lpBandRoot p z.2) := by
  by_cases he : Ev (p = 1)
  · exact (symb_lpLowRoot hp).congr (he.mono fun h => funext fun z => by
      simp [h, lpBandRoot])
  · have hc : HasCompactSupport (lpMother (n := n)) := compact_low.mul_right
    exact (symb_freq_bump contDiff_lpMother hc (lp_radius hp)).congr
      ((ev_not.mpr he).mono fun h => funext fun z => by simp [h, lpBandRoot])

theorem symb_lpLow (hp : 1 ≲[b] p) :
    Symb b 1 0 0 (fun z : PS n => lpLowSym p z.2) := by
  simp only [lpLowSym, sq]
  exact ((symb_lpLowRoot hp).mul (symb_lpLowRoot hp)).cong_order (zero_add _)

theorem Leading.lpLow [DecidableEq I] (hp : 1 ≲[b] p) :
    Leading b 0 (lpLow p : Hy (FOp n I I)) (fun z => lpLowSym p z.2 • 1) :=
  Leading.diag (q := fun ξ => Complex.ofReal (lpLowSym p ξ))
    ((symb_lpLow hp).map Complex.ofRealCLM)

theorem StdOp.lpLow (hp : 1 ≲[b] p) : StdOp b 0 (lpLow p : Hy (FOp n I I)) := by
  classical exact (Leading.lpLow hp).std

theorem symb_lpBand (hp : 1 ≲[b] p) :
    Symb b 1 0 0 (fun z : PS n => lpBandSym p z.2) := by
  simp only [lpBandSym, sq]
  exact ((symb_lpBandRoot hp).mul (symb_lpBandRoot hp)).cong_order (zero_add _)

theorem Leading.lpBand [DecidableEq I] (hp : 1 ≲[b] p) :
    Leading b 0 (lpBand p : Hy (FOp n I I)) (fun z => lpBandSym p z.2 • 1) :=
  Leading.diag (q := fun ξ => Complex.ofReal (lpBandSym p ξ))
    ((symb_lpBand hp).map Complex.ofRealCLM)

theorem StdOp.lpBand (hp : 1 ≲[b] p) : StdOp b 0 (lpBand p : Hy (FOp n I I)) := by
  classical exact (Leading.lpBand hp).std

/-! ## Block operators -/

section
variable {A B : Type} [Fintype A] [Fintype B]
variable {T : Hy (FOp n (I × A) (J × B))}
variable {a : Hy (MSym n (I × A) (J × B))}
variable {V : Hy (J → I → FOp n A B)}

theorem StdOp.bentry (h : StdOp b m T) (j : J) (i : I) :
    StdOp b m (Micro.bentry T j i) := by
  intro r
  obtain ⟨a, ha, e⟩ := h r
  refine ⟨fun z => (a z).submatrix (Prod.mk j) (Prod.mk i),
    .matrix (fun _ _ => ha.entry ..), ?_⟩
  simpa only [bentry_sub, bentry_qt] using e.bentry j i

theorem StdOp.of_bentry (h : ∀ (j : J) (i : I), StdOp b m (Micro.bentry T j i)) :
    StdOp b m T := by
  intro r
  choose a ha e using fun j i => h j i r
  refine ⟨fun z => Matrix.of fun j i => a j.1 i.1 z j.2 i.2,
    .matrix (fun j i => (ha j.1 i.1).entry ..), .of_bentry fun j i => ?_⟩
  simp only [bentry_sub, bentry_qt]
  exact e j i

theorem StdOp.bblock (h : ∀ (j : J) (i : I), StdOp b m (V j i)) :
    StdOp b m (Micro.bblock V) :=
  .of_bentry fun j i => by simpa only [bentry_bblock] using h j i

theorem Leading.bentry (h : Leading b m T a) (j : J) (i : I) :
    Leading b m (Micro.bentry T j i)
      (fun z => (a z).submatrix (Prod.mk j) (Prod.mk i)) := by
  refine ⟨.matrix fun _ _ => h.sym.entry .., ?_⟩
  simpa only [bentry_sub, bentry_qt] using h.sub_qt.bentry j i

theorem Leading.of_bentry (h : ∀ (j : J) (i : I),
    Leading b m (Micro.bentry T j i)
      (fun z => (a z).submatrix (Prod.mk j) (Prod.mk i))) :
    Leading b m T a := by
  refine ⟨.matrix fun j i => (h j.1 i.1).sym.entry j.2 i.2, .of_bentry fun j i => ?_⟩
  simpa only [bentry_sub, bentry_qt] using (h j i).sub_qt

theorem Leading.bblock {c : Hy (J → I → MSym n A B)}
    (h : ∀ (j : J) (i : I), Leading b m (V j i) (c j i)) :
    Leading b m (Micro.bblock V)
      (fun z => Matrix.of fun j i => c j.1 i.1 z j.2 i.2) := by
  refine .of_bentry fun j i => ?_
  simp only [bentry_bblock]
  exact h j i

end

/-! ## Almost-diagonal property -/

theorem sob_peetre_budget (s) (k l : Hy (Λ n)) :
    sob s k ≲[b] sob |s| (k-l) * sob s l :=
  Budget.Bound.trans (.of_le (.of_forall ((sob s).nonneg k)) (.of_forall (sob_peetre ..)))
    (.mul (.mul_left (.const _) .rfl) .rfl)

omit [Fintype I] [Fintype J] in
theorem OrdOp.mat_decay {D : ℝ} (h : OrdOp b (m-D-D) T) (hD : 0 ≤ D)
    (k : Hy (Λ n × J)) (l : Hy (Λ n × I)) :
    ‖mat T k l‖ * sob D (k.1-l.1) ≲[b] vsob m l := by
  have h₁ := sob_peetre_budget (b := b) D (k.1 - l.1) (-l.1)
  simp only [sub_neg_eq_add, sub_add_cancel, sob_at_neg, abs_of_nonneg hD] at h₁
  refine Budget.Bound.trans (.mul .rfl h₁) ?_
  simp only [← mul_assoc]
  have h₂ : ‖mat T k l‖ * sob D k.1 ≲[b] vsob (m-D) l := by
    simp only [mul_comm ‖_‖]
    simpa using h.mat_le D k l
  have h₃ := h₂.mul (show vsob D l ≲[b] vsob D l from .rfl)
  simp only [← Wt.mul_apply, ← vsob_add, sub_add_cancel] at h₃
  exact h₃

theorem StdOp.mat_decay [QTAPI] (h : StdOp b m T)
    (k : Hy (Λ n × J)) (l : Hy (Λ n × I)) (D : ℝ) :
    ‖mat T k l‖ * sob D (k.1-l.1) ≲[b] vsob m l := by
  wlog hD : 0 ≤ D generalizing D
  · exact Budget.Bound.trans
      (.mul .rfl (.of_le (.of_forall ((sob D).nonneg _))
        (.of_forall (sob_mono (not_le.mp hD).le _)))) (this 0 le_rfl)
  obtain ⟨a, ha, e⟩ := h (m-D-D)
  have hd : ‖mat (qt 0 a) k l‖ * sob D (k.1-l.1) ≲[b] vsob m l := by
    have h₁ := QTAPI.xhat_decay ha .standard (k.1-l.1) (freq l.1) hD
    simp only [zero_mul, add_zero] at h₁
    refine Budget.Bound.trans (.mul (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) .rfl) h₁
    intro
    rw [show mat (qt 0 a) k l = _ from mat_qt _ a k.1 k.2 l.1 l.2, qtCenter_zero]
    exact Matrix.norm_entry_le_entrywise_sup_norm _
  refine Budget.Bound.trans (.of_le (.of_forall
    (mul_nonneg (norm_nonneg _) ((sob D).nonneg _))) (.of_forall ?_))
    ((e.mat_decay hD k l).add hd)
  intro
  rw [← add_mul, mat_sub]
  exact mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ _) ((sob D).nonneg _)

/-! ## Decay and leakage -/

theorem summable_vsob_aux {s : ℝ} (hs : s < -(n : ℝ)) :
    Summable (fun k : Λ n × I => sob s k.1) := by
  have h : Summable (fun _ : I => (1 : ℝ)) := (hasSum_fintype _).summable
  have h' := (summable_sob hs).mul_of_nonneg h
    (fun i => (sob s).nonneg i) (fun _ => zero_le_one)
  simp only [mul_one] at h'
  exact h'

theorem sum_vsob_equiv_le {s : ℝ} (hs : s < -(n : ℝ))
    (e : Λ n ≃ Λ n) (p : Finset (Λ n × I)) :
    ∑ i ∈ p, sob s (e i.1) ≤ ∑' i : Λ n × I, sob s i.1 := by
  have h := (summable_vsob_aux hs).sum_le_tsum
    (p.map (e.prodCongr (Equiv.refl I)).toEmbedding)
    (fun i _ => (sob s).nonneg _)
  rw [Finset.sum_map] at h
  exact h

theorem osum_vsob_equiv {s : ℝ} (hs : s < -(n : ℝ))
    (e : Hy (Λ n ≃ Λ n)) (p : Hy (Finset (Λ n × I))) :
    ∑ i ∈ p, |sob s (e i.1)| ≲[b] 1 := by
  simp only [abs_of_nonneg ((sob s).nonneg _)]
  exact Budget.Bound.trans
    (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => (sob s).nonneg _))
      (.of_forall (sum_vsob_equiv_le hs e p))) (.const _)

theorem oSchur_sob_shift {s : ℝ} (hs : s < -(n : ℝ)) :
    OSchur b (fun k : Λ n × J => fun l : Λ n × I => sob s (k.1-l.1)) 1 :=
  .of_row_col (fun k p => osum_vsob_equiv hs (Equiv.subLeft k.1) p)
    (fun l p => osum_vsob_equiv hs (Equiv.subRight l.1) p)

theorem rTestBd_of_mat_decay {C : Hy ℝ} {s m D : ℝ} (hD : |s| + n < D)
    (h : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)),
      ‖mat T k l‖ * sob D (k.1-l.1) ≲[b] C * vsob m l) :
    RTestBd b.Bound (vsob (s+m)) (vsob s) T C := by
  suffices RTestBd b.Bound (vsob (s+m)) (vsob s) T (C * 1) by simpa
  refine .of_schur_mul (oSchur_sob_shift (show |s| - D < -(n : ℝ) by linarith)) fun k l => ?_
  change sob s k.1 * ‖mat T k l‖ / sob (s+m) l.1 ≲[b] C * sob (|s|-D) (k.1-l.1)
  simp only [div_eq_mul_inv]
  refine Budget.Bound.trans (.mul (.mul (sob_peetre_budget s k.1 l.1) .rfl) .rfl) ?_
  have z := (h k l).mul (Budget.Bound.refl (b := b)
    (sob (|s|-D) (k.1-l.1) * (sob m l.1)⁻¹))
  convert z using 1
  · funext
    rw [mul_right_comm _ (sob s _), mul_assoc,
      mul_comm ‖mat T k l‖, mul_mul_mul_comm (sob D _)]
    simp only [← Wt.inv_apply, ← sob_neg, ← Wt.mul_apply, ← sob_add]
    rw [show s + -(s+m) = -m by abel, add_sub_cancel .., mul_assoc]
  · funext
    rw [mul_mul_mul_comm C (vsob m _)]
    rw [show vsob m l * (sob m l.1)⁻¹ = 1 from mul_inv_cancel₀ ((vsob m).pos l).ne', mul_one]

theorem OrdOp.of_mat_decay
    (hr : ∀ s, Ev (ByRows (vsob s) T))
    (h : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)) (D : ℝ),
      ‖mat T k l‖ * sob D (k.1-l.1) ≲[b] vsob m l) :
    OrdOp b m T :=
  .of_test hr fun s =>
    rTestBd_of_mat_decay (lt_add_one _) (fun k l => by simpa using h k l _)

/-- A piece supported where the frequency shift is at least the order
of the input frequency (hence also of output) is smoothing. The piece
can have merely dominated coefficients. -/
theorem StdOp.leakage [QTAPI] (h : StdOp b m T)
    (hr : ∀ s, Ev (ByRows (vsob s) U))
    (hoff : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)), Ev (mat U k l ≠ 0) →
      ‖mat U k l‖ ≲[b] ‖mat T k l‖ ∧ brk (freq l.1) ≲[b] brk (freq (k.1-l.1)))
    (r : ℝ) :
    OrdOp b r U := by
  wlog hle : r ≤ m generalizing r
  · exact (this m le_rfl).mono_order (not_le.mp hle).le
  refine .of_mat_decay hr fun k l D => ?_
  by_cases he : Ev (mat U k l = 0)
  · exact .of_abs_le (he.mono fun he => by simp [he])
  obtain ⟨hU, hsep⟩ := hoff k l (ev_not.mpr he)
  let d := m-r
  have hrp : vsob d l ≲[b] sob d (k.1-l.1) :=
    rpow_bound hsep (.of_forall (brk_nonneg _)) (sub_nonneg.mpr hle)
  have hh := ((hU.mul (show sob D (k.1-l.1) ≲[b] _ from .rfl)).mul hrp).trans
    (by simpa only [mul_assoc, sob_add, Wt.mul_apply] using h.mat_decay k l (D+d))
  have g := hh.mul (Budget.Bound.refl (vsob (-d) l))
  simpa only [mul_assoc, ← Wt.mul_apply, ← vsob_add, show m + -d = r by dsimp [d]; abel,
    add_neg_cancel, vsob_zero, Wt.one_apply, mul_one] using g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
