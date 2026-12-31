module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecScreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Exec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD

/-!
# Computability of instantaneous slot operations and screen

Providers of `ExecScreen`, `SlotExecAPI`. For computing the slot factory,
plug in the polynomial metric determined by the input tape. This reduces
to computing Taylor coefficients from evaluations in regular YY shadows.
We also develop some shadow/transfer tools (`Track`) used throughout,
including for dependent spaces as the frame degree varies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Ultra Feas CPU
open Param (YY ReaderLvl TicketLvl)
open Ultra.Budget (level)

variable [Session] {p : Precision} {W : Work} {a : Hy ℕ}

local notation "C" => Comp (plan p) W
local notation "YYb" => level YY

lemma c_tx {n : ℕ} {t : Var ℝ} {x : Var (V n)} (ht : C t) (hx : C x) : C (tx t x) := by
  apply Comp.pi_fixed
  rintro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact hx.app i

lemma c_sp {n : ℕ} {x : Var (V (n+1))} (hx : C x) : C (sp x) :=
  .pi_fixed fun i => hx.app i.succ

omit [Session] in
theorem provider_screen : ExecScreen where
  comp_screen hG hq hφ h := by
    simp_rw [screen_rot, basis_eq]
    refine Spin.comp_rot (Spin.comp_std hG (c_tx .one hq) ?_) (Spin.comp_cis hφ)
    intro _ a
    obtain ⟨⟨G₀, g, ng⟩, q, _⟩ := h a
    obtain ⟨q₀, nq⟩ := NearStd.of_bounded q
    exact ⟨(G₀, tx 1 q₀), filter_all _ => ⟨¡g, by simp⟩,
      ng.prod (nq.map_const (continuous_const.tx continuous_id))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Compute.provider_screen

/-! ## Slot algebra -/

open Taylor

abbrev Keys (n a : ℕ) := ↥(through (Fin n) a)

scoped instance (n a : ℕ) : Nonempty (Keys n a) := ⟨0, by simp⟩

omit [Session] in
lemma std_key {n l : ℕ} (ha : Std l a) (s : Family (Keys n a)) : Std l s.val :=
  (ha.map fun a => ↑(through (Fin n) a)).of_mem_finite (filter_all _ => Finset.finite_toSet _)
    (filter_all _ => s.property)

lemma c_powMon {n : ℕ} {k : Hy (Multiset (Fin n))} {x : Var (V n)}
    (hk : Std ReaderLvl k) (hx : C x) : C (powMon k x) := by
  simp only [powMon_eq_prod]
  exact Comp.product _ _ fun i _ => (hx.app i).pow_std ((hk.map _).mono p.min)

lemma r_le (p : Precision) : ReaderLvl ≤ (plan p).stage :=
  p.min.trans (plan p).early.le

lemma c_unpack {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Coords E] [CoordSpace E] (ha : Std ReaderLvl a)
    {k : Vars (Keys n a → E)} (hk : C k) {x : Var (V n)} (hx : C x) :
    C (unpack k x) := by
  apply Comp.sum_univ_std ((ha.map (fun a => Fintype.card (Keys n a))).mono (r_le _))
  intro i
  have hs := std_key ha i
  refine Comp.smul (.mul ?_ (c_powMon hs hx)) (hk.app i)
  simpa using Comp.rat_std (P := plan p) (W := W)
    ((hs.map (fun s => (fact s : ℚ)⁻¹)).mono (r_le _))

section
variable {s : Vars (Slot a)} {θ : Var (V 2)} {x : Var (V 3)}

lemma c_P (ha : Std ReaderLvl a) (hs : C s) (hθ : C θ) : C (s.P θ) :=
  c_unpack ha (.pi fun i => hs.app (.ang i)) hθ

lemma c_coeff (hs : C s) (k : Hy (Multiset (Fin 2))) : C (coeff s.P k) := by
  by_cases h : Ev (k ∈ through (Fin 2) a)
  · have e : Ev (∃ m : Keys 2 a, m.val = k) := filter_all _ => ⟨⟨k, ¡h⟩, rfl⟩
    obtain ⟨m, hm⟩ := ev_exists'.mp e
    exact (hs.app (.ang m)).congr (here_all (by dsimp only at *; rw [← ¡hm, Slot.P, coeff_unpack]))
  replace h := ev_not.mpr h
  exact Comp.zero.congr (here_all (IsPolyOn.coeff_zero s.poly_P ¡h).symm)

lemma c_grad (ha : Std ReaderLvl a) (hs : C s) (hθ : C θ) : C (grad s.P θ) := by
  refine .pi_fixed fun i => ?_
  have cp : C (pack (through (Fin 2) a) (pd i s.P)) :=
    .pi fun m => (c_coeff hs (i ::ₘ m.val)).congr (here_all (coeff_pd i s.poly_P.contDiffAt).symm)
  exact (c_unpack ha cp hθ).congr (here_all congrFun (IsPolyOn.unpack_pack
    (IsPoly.pd (s.poly_P.mono (Nat.le_add_right a 1)) i)) _)

lemma c_col {n : ℕ} {A : Var (Mat n n)} (h : C A) (j : Fin n) : C (A.col j) :=
  .pi_fixed fun i => h.entry i j

lemma c_diag {n : ℕ} {x : Var (V n)} (h : C x) : C (Matrix.diagonal x) := by
  refine .matrix_fixed fun i j => ?_
  simp only [Matrix.diagonal_apply]
  split_ifs
  · exact h.app i
  · exact .zero

lemma c_A (hs : C s) : C s.A := .matrix_fixed fun i j => hs.app (.mat i j)
lemma c_B (hs : C s) : C s.B := .pi_fixed fun i => hs.app (.move i)
lemma c_c (hs : C s) : C s.c := hs.app .scale

lemma c_y (hs : C s) (hθ : C θ) : C (s.y θ) :=
  (c_B hs).add ((c_A hs).mulVec hθ)

lemma c_X (ha : Std ReaderLvl a) (hs : C s) (hx : C x) : C (s.X x) :=
  c_tx ((c_P ha hs (c_sp hx)).add ((c_c hs).mul (hx.app 0))) (c_y hs (c_sp hx))

lemma c_DX (ha : Std ReaderLvl a) (hs : C s) (hx : C x) : C (s.DX x) := by
  refine .matrix_fixed fun i j => ?_
  cases j using Fin.cases with
  | zero => simp_rw [Slot.DX_i0]; exact (c_tx (c_c hs) .zero).app i
  | succ j =>
    simp_rw [Slot.DX_is]
    exact (c_tx ((c_grad ha hs (c_sp hx)).app j) (c_col (c_A hs) _)).app i

lemma c_iA (hs : C s) (h : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.A.det) : C s.A⁻¹ :=
  (c_A hs).mat_inv (fun a => by ugrow [h a])

lemma c_q (ha : Std ReaderLvl a) (hs : C s) (hθ : C θ)
    (h : ∀ [Point], Active W → 1 ≲[(plan p).poly] s.A.det) : C (s.q θ) := by
  have ci : C s.A⁻¹ᵀ := .matrix_fixed fun i j => (c_iA hs h).entry j i
  exact (ci.mulVec (c_grad ha hs hθ)).neg

scoped instance (a : ℕ) : Nonempty (Mode a) := ⟨.spin⟩

lemma c_make {P : Var (V 2 → ℝ)} {c z : Var ℝ} {B : Var (V 2)} {A : Var (Mat 2 2)}
    (hP : ∀ k : Family (Keys 2 a), C (coeff P k.val))
    (hc : C c) (hB : C B) (hA : C A) (hz : C z) :
    C (Slot.mk (a := a) P c B A z) := by
  refine .pi fun m => ?_
  have cases' (a : ℕ) (m : Mode a) : m = .spin ∨ m = .scale ∨ (∃ i, m = .move i) ∨
      (∃ i j, m = .mat i j) ∨ (∃ k : Keys 2 a, m = .ang k) := by cases m <;> simp
  have h : Ev (m = .spin ∨ m = .scale ∨ (∃ i, m = .move i) ∨ (∃ i j, m = .mat i j) ∨
      ∃ k : Keys 2 a, m = .ang k) := filter_all _ => cases' a m
  simp only [ev_or, ev_exists'] at h
  rcases h with h|h|⟨i, h⟩|⟨i, j, h⟩|⟨k, h⟩
  · refine hz.congr (here_all by dsimp only at *; rw [¡h]; rfl)
  · refine hc.congr (here_all by dsimp only at *; rw [¡h]; rfl)
  · refine (hB.app i).congr (here_all by dsimp only at *; rw [¡h]; rfl)
  · refine (hA.entry i j).congr (here_all by dsimp only at *; rw [¡h]; rfl)
  · refine (hP k).congr (here_all by dsimp only at *; rw [¡h]; rfl)

lemma c_slot (ha : Std ReaderLvl a) (hs : C s) : CompSlot p W a s where
  P := c_P ha hs
  A := c_A hs
  B := c_B hs
  norms := .prod (c_c hs) (.prod (.pi_fixed fun i => (c_A hs).entry i i) (hs.app .spin))
  X := c_X ha hs
  DX := c_DX ha hs
  Xjet hu _ hx := by
    refine .matrix_fixed fun i j => ?_
    cases j using Fin.cases with
    | zero => exact (c_tx .one (c_X ha hu hx)).app i
    | succ j => exact (c_tx .zero (c_col (c_DX ha hs hx) j)).app i
  q := c_q ha hs
  ray hc hA := .prod (c_X ha hs .zero)
    (((c_c hs).inv hc).smul (c_tx .one (c_q ha hs .zero hA)))
  inv hx hc hA := by
    have h := (c_iA hs hA).mulVec ((c_sp hx).sub (c_B hs))
    exact c_tx (((hx.app 0).sub (c_P ha hs h)).div (c_c hs) hc) h
  dilate hd := by
    refine c_make (fun k => ?_) ((c_c hs).mul hd.fst) (c_B hs)
      ((c_A hs).mat_mul (c_diag hd.snd.fst)) ((hs.app .spin).add hd.snd.snd)
    exact ((c_powMon (std_key ha k) hd.snd.fst).smul (c_coeff hs k.val)).congr
      (here_all (coeff_diag _ s.poly_P.contDiffAt).symm)

end

/-! ## YY shadows with dependent spaces

A fixed family of classical filters `F r`; `r` contains standard
reference data (notably a degree, indexing slot spaces). -/

section
omit [Session]

variable {R X : Type} {I J : R → Type} {ρ : Hy R}

structure Track {R : Type} {I : R → Type} (ρ : Hy R) (F : ∀ r, Filter (I r))
    (i : Family (I ρ)) : Prop where
  std : Std YY ρ
  test : ∀ {f : Hy (∀ r, I r → Prop)}, Std YY f →
    Ev (∀ᶠ i in F ρ, f ρ i) → Ev (f ρ i)

namespace Track

variable {F : ∀ r, Filter (I r)} {i : Family (I ρ)}
variable {G : ∀ r, Filter (J r)} {j : Family (J ρ)}

lemma ev (h : Track ρ F i) (f : ∀ r, I r → Prop) (he : Ev (∀ᶠ i in F ρ, f ρ i)) : Ev (f ρ i) :=
  h.test (.const f) he

lemma halo (h : Track ρ F i) (φ : ∀ r, I r → X) :
    InHalo YY ((F ρ).map (φ ρ)) (φ ρ i) :=
  ⟨h.std.map (fun r => (F r).map (φ r)), fun _ hs => h.test (hs.map (fun s r i => φ r i ∈ s))⟩

lemma near [TopologicalSpace X] (h : Track ρ F i) (φ : ∀ r, I r → X) (x : R → X)
    (t : Ev (Tendsto (φ ρ) (F ρ) (𝓝 (x ρ)))) : NearStd YY (x ρ) (φ ρ i) :=
  ⟨h.std.map x, ((h.halo φ).mono (h.std.map fun r => 𝓝 (x r)) t).near⟩

lemma map (h : Track ρ F i) (φ : ∀ r, I r → J r)
    (t : Ev (Tendsto (φ ρ) (F ρ) (G ρ))) : Track ρ G (φ ρ i) :=
  ⟨h.std, fun hf he => h.test (hf.map fun f r i => f r (φ r i))
    (filter_all _ => (¡t).eventually ¡he)⟩

lemma prod (h : Track ρ F i) (k : Track ρ G j) :
    Track ρ (fun r => F r ×ˢ G r) (i, j) := by
  classical
  have m (r : R) (f : I r × J r → Prop) : ∃ p : Set (I r), ∃ q : Set (J r),
      (∀ᶠ z in F r ×ˢ G r, f z) → p ∈ F r ∧ q ∈ G r ∧ p ×ˢ q ⊆ {z | f z} := by
    by_cases h : ∀ᶠ z in F r ×ˢ G r, f z
    · obtain ⟨p, hp, q, hq, h⟩ := mem_prod_iff.mp h
      exact ⟨p, q, fun _ => ⟨hp, hq, h⟩⟩
    · exact ⟨∅, ∅, fun e => (h e).elim⟩
  choose p q s using m
  refine ⟨h.std, ?_⟩
  intro f hf he
  have a := h.test (hf.map fun f r i => i ∈ p r (f r)) (filter_all _ => (s _ _ ¡he).1)
  have b := k.test (hf.map fun f r j => j ∈ q r (f r)) (filter_all _ => (s _ _ ¡he).2.1)
  exact filter_all _ => (s _ _ ¡he).2.2 ⟨¡a, ¡b⟩

lemma lift (h : Track ρ F i) {x : Hy X} (hx : Std YY x) :
    Track (ρ, x) (fun r : R × X => F r.1) i :=
  ⟨h.std.map₂ hx Prod.mk, fun hf => h.test (hf.map₂ hx (fun f x r => f (r, x)))⟩

lemma fixed {x : Hy X} (G : R → Filter X) (hr : Std YY ρ) (h : InHalo YY (G ρ) x) :
    Track ρ G x :=
  ⟨hr, fun hf => h.ev (hf.app hr)⟩

lemma extra [TopologicalSpace X] (h : Track ρ F i) {x y : Hy X} (k : NearStd YY x y) :
    Track (ρ, x) (fun r : R × X => F r.1 ×ˢ 𝓝 r.2) (i, y) :=
  (h.lift k.std).prod (.fixed _ (h.lift k.std).std k.halo)

section
variable {E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma map_id_conv {ι : Type} {n : ℕ∞ω} {l : Filter ι} {f : ι → E → X}
    {g : E → X} {x : E} (h : TendsCAt n l f g x) : TendsCAt n (l.map f) id g x := by
  refine ⟨h.contDiffAt, fun hk e => ?_, fun k hk => ?_⟩
  · rw [prod_map_left, eventually_map]
    exact h.eventually_contDiffAt hk e
  · rw [prod_map_left, tendsto_map'_iff]
    exact h.tendsto_jet k hk

lemma jet (h : Track ρ F i) (n : R → ℕ) (f : ∀ r, I r → E → X) (g : R → E → X)
    {x y : Hy E} (hy : NearStd YY x y)
    (e : Ev (TendsCAt (n ρ) (F ρ) (f ρ) (g ρ) x)) :
    NearStdJet YY (n ρ) (g ρ) x (f ρ i) y :=
  (h.halo f).nearJet (h.std.map n) (.const id) (h.std.map g) hy
    (filter_all _ => map_id_conv ¡e)

end

lemma of_dist [∀ r, PseudoMetricSpace (I r)] (hr : Std YY ρ) (x : ∀ r, I r)
    (e : dist i (x ρ) ≺[YYb] 1) : Track ρ (fun r => 𝓝 (x r)) i := by
  refine ⟨hr, ?_⟩
  intro f hf he
  have hp := hr.map₂ hf fun r f d => ∀ j, dist j (x r) = d → f r j
  have hv : Ev (∀ᶠ d in 𝓝 (0 : ℝ), ∀ j, dist j (x ρ) = d → f ρ j) := filter_all _ => by
    obtain ⟨ε, hε, b⟩ := Metric.eventually_nhds_iff.mp ¡he
    exact (gt_mem_nhds hε).mono fun d hd j hj => b (hj.trans_lt hd)
  have n := (nearAt_real_iff (.const 0)).mpr (by simpa using e)
  exact filter_all _ => (¡(n.ev hp hv)) i rfl

lemma of_bounded [∀ r, NormedAddCommGroup (I r)] [∀ r, ProperSpace (I r)]
    (hr : Std YY ρ) (e : ‖i‖ ≲[YYb] 1) :
    ∃ x : Hy (∀ r, I r), Track (ρ, x) (fun z : R × (∀ r, I r) => 𝓝 (z.2 z.1)) i := by
  classical
  obtain ⟨b, hb, eb⟩ := (Budget.bound_one _).mp e
  let y : Hy (∀ r, I r) := Pi.single ρ i
  have k := NearStd.of_compact (hb.map fun b =>
    univ.pi fun r => Metric.closedBall (0 : I r) b) (x := y)
    (filter_all _ => isCompact_univ_pi fun r => isCompact_closedBall _ _)
  obtain ⟨x, _, hx⟩ := k (filter_all _ => by
    have h : ‖i‖ ≤ b := by simpa using ¡eb
    intro r _
    by_cases e : r = ρ
    · subst r; simpa [y] using h
    · simpa [y, e] using ((norm_nonneg _).trans h))
  refine ⟨x, of_dist (hr.map₂ hx.std Prod.mk) (fun z => z.2 z.1) ?_⟩
  have hd := hx.map (hr.map₂ hx.std fun r x (y : ∀ r, I r) => dist (y r) (x r))
    (filter_all _ => ((continuous_apply ρ).dist continuous_const).continuousAt)
  simpa [y] using (nearAt_real_iff hd.std).mp hd.near

end Track

lemma shadow_unique [MetricSpace X] {a b x : Hy X}
    (ha : NearStd YY a x) (hb : NearStd YY b x) : Ev (a = b) := by
  by_contra h
  have d := (ha.prod hb).map_const (continuous_fst.dist continuous_snd)
  have nz := d.ev (.const (· ≠ 0)) (filter_all _ =>
    isOpen_ne.mem_nhds (dist_ne_zero.mpr ¡(ev_not.mpr h)))
  simp [ev_const] at nz

end

lemma stage (p : Precision) : YYb ≤ level (plan p).stage :=
  Budget.level_mono Param.YY_le_TicketLvl

lemma poly (p : Precision) [Point] : YYb ≤ (plan p).poly :=
  (stage p).trans (plan p).stage_le_poly

section
variable {E X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Around (n : Hy ℕ) (f : Hy (E → X)) (x : Hy E) : Prop :=
  ∀ δ : Hy E, ‖δ‖ ≺[YYb] 1 → JetAt YYb n 1 f (x + δ)

omit [Session] [NormedSpace ℝ E] in
lemma inc {x y δ : Hy E} (h : NearStd YY x y) (e : ‖δ‖ ≺[YYb] 1) :
    NearStd YY x (y+δ) :=
  h.of_close (by simpa [dist_eq_norm] using e)

lemma c_fderiv [Coords E] [CoordSpace E] [Coords X] [CoordSpace X]
    (f : Var (E → X)) {x v : Var E} (hv : C v)
    (h : ∀ [Point], Active W → Around 2 f x)
    (b : ∀ δ : Var E, C δ → (∀ [Point], Active W → ‖δ‖ ≺[YYb] 1) → C (f (x+δ))) :
    C (fderiv ℝ f x v) :=
  .fderiv f hv (fun a δ e => (h a δ (fun k => e (k.mono (stage p)))).mono_budget (poly p))
    (fun δ c e => b δ c (fun a => fun k => (e a) (k.mono (stage p))))

lemma c_coeffs [Coords X] [CoordSpace X] {m : ℕ}
    (ha : Std ReaderLvl a) (f : Var (V m → X))
    (h : ∀ [Point], Active W → Around (a+1) f 0)
    (b : ∀ δ : Var (V m), C δ → (∀ [Point], Active W → ‖δ‖ ≺[YYb] 1) → C (f δ))
    (k : Family (Keys m a)) : C (coeff f k.val) := by
  have ord (a : ℕ) (k : Keys m a) := mem_through.mp k.property
  refine Comp.taylor_coeff f ((std_key ha k).mono (r_le _)) (.const 1)
    ⟨a, ha.mono p.min, filter_all _ => by simpa using ord a k⟩ ?_
    (fun δ c e => b δ c (fun a => fun k => (e a).1 (k.mono (stage p))))
  intro _ act y e _
  have t := h act y (fun k => e (k.mono (stage p)))
  simp only [zero_add] at t
  replace t := t.mono_budget (poly p)
  exact ⟨(t.of_le (filter_all _ => Nat.succ_le_succ (ord a k))).cd,
    t.iter (filter_all _ => Nat.succ_le_succ (ord a k))⟩

end

/-! ## Factory -/

abbrev Inp (a : ℕ) := Tape a × Rates × Slot a

namespace Inp
section
omit [Session]
variable {a : ℕ} (u : Inp a)
abbrev s := u.2.2
abbrev reg := Sliced (fake u.1 0) ∧ u.s.A.det ≠ 0
def g (z : V 4) := fake u.1 (z - u.s.pt 0)
abbrev loc (θ) := tx 0 (u.s.profile θ)
def testPair (θ : V 2) := (u.g (u.loc θ), tx 1 (u.s.q θ))
abbrev G := u.s.G u.g 0
abbrev A := jacmat u.G 0 - u.s.A * Matrix.diagonal u.2.1.b
abbrev H (θ : V 2) := u.s.h u.g 0 θ - u.s.q θ ⬝ᵥ (u.G 0 + u.A *ᵥ θ)

variable {k : ℕ∞ω} {u : Inp a}

lemma cd_fake {z : Tape a × V 4} :
    ContDiffAt ℝ k (fun x => fake x.1 x.2) z :=
  (contDiff_uncurry_unpack.contDiffAt.comp z (contDiffAt_fst.fst.prodMk contDiffAt_snd.sp)).add
    ((show ContDiffAt ℝ k (fun x => x.2 0) z from contDiffAt_pi.mp contDiffAt_snd _).smul contDiffAt_fst.snd)

attribute [local irreducible] ContDiffAt fake

lemma cd_g {z} : ContDiffAt ℝ k (fun x : Inp a × V 4 => x.1.g x.2) (u, z) := by
  unfold g
  exact cd_fake.fun_comp (f := fun y => (y.1.1, y.2-y.1.s.pt 0)) (u, z)
    (contDiffAt_fst.fst.prodMk (contDiffAt_snd.sub
    (Slot.cd_pt contDiffAt_fst.snd.snd contDiffAt_const)))

lemma cd_pt : ContDiffAt ℝ k (fun v : Inp a => v.s.pt 0) u :=
  Slot.cd_pt contDiffAt_snd.snd contDiffAt_const

lemma cd_q (h : u.reg) : ContDiffAt ℝ k (fun z => z.1.s.q z.2) (u, 0) :=
  (((Slot.contDiff_A.contDiffAt.comp (u, 0) contDiffAt_fst.snd.snd).matrix_inv
    h.2).matrix_transpose.matrix_mulVec (Slot.cd_grad_P contDiffAt_fst.snd.snd contDiffAt_snd)).neg

lemma cd_pair (h : u.reg) : ContDiffAt ℝ k (fun x : Inp a × V 2 => x.1.testPair x.2) (u, 0) := by
  unfold testPair
  exact (cd_g.fun_comp (f := fun y => (y.1, y.1.loc y.2)) (u, 0)
    (contDiffAt_fst.prodMk (contDiffAt_const.tx
    (Slot.cd_profile contDiffAt_fst.snd.snd contDiffAt_snd)))).prodMk (contDiffAt_const.tx (cd_q h))

lemma lp (u : Inp a) : u.loc 0 = u.s.pt 0 := by simp [loc, Slot.pt]

lemma slice (h : u.reg) : Sliced (u.testPair 0).1 := by simpa [testPair, lp, g] using h.1
lemma nz : (u.testPair 0).2 ≠ 0 := fun h => by simpa [testPair] using congrFun h 0

lemma cd_G (h : u.reg) : ContDiffAt ℝ k (fun x : Inp a × V 2 => x.1.G x.2) (u, 0) := by
  change ContDiffAt ℝ k (fun x : Inp a × V 2 =>
    sp (Bichar.vel (x.1.testPair x.2).1 (x.1.testPair x.2).2)) _
  exact ((cd_vel (slice h) nz).fun_comp (u, 0) (cd_pair h)).sp

lemma cd_A (h : u.reg) : ContDiffAt ℝ k A u := by
  unfold A
  refine ContDiffAt.sub ?_ ((Slot.contDiff_A.contDiffAt.fun_comp u contDiffAt_snd.snd).matrix_mul ?_)
  · have d := ContDiffAt.fderiv (f := (G (a := a))) (g := fun _ => 0)
      (cd_G h) contDiffAt_const (le_refl (k+1))
    exact contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp
      (d.clm_apply (contDiffAt_const (c := Pi.single j 1))) i
  · refine contDiffAt_matrix.mpr fun i j => ?_
    simp_rw [Matrix.diagonal_apply]
    split
    · exact contDiffAt_pi.mp contDiffAt_snd.fst.snd.fst i
    · exact contDiffAt_const

lemma cd_H (h : u.reg) : ContDiffAt ℝ k (fun x : Inp a × V 2 => x.1.H x.2) (u, 0) := by
  unfold H
  have v := (cd_ham (slice h) nz).fun_comp (u, 0) (cd_pair (k := k) h)
  have w := (cd_A (k := k) h).fun_comp (u, (0 : V 2)) contDiffAt_fst
  exact v.sub ((cd_q h).dotProduct (((cd_G h).fun_comp (u, 0) (contDiffAt_fst.prodMk
    contDiffAt_const)).add (w.matrix_mulVec contDiffAt_snd)))

lemma to_tends {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Inp a → E → X} {x : E}
    (h : ContDiffAt ℝ k (fun y => f y.1 y.2) (u, x)) :
    TendsCAt k (𝓝 u) f (f u) x :=
  ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen h.tendsCAt

end

structure Ready {a : Hy ℕ} (u : Family (Inp a)) : Prop where
  patch (δ : Hy (V 2)) (e : ‖δ‖ ≺[YYb] 1) :
    Spin.SafePatch 0 (u.testPair δ).1 (u.testPair δ).2
  G : Around 2 u.G 0
  g : Around 2 u.g (u.s.pt 0)
  H : Around (a+1) u.H 0

attribute [local irreducible] fake

omit [Session] in
lemma ready (ha : Std YY a) (u : Family (Inp a))
    (b : ‖u‖ ≲[YYb] 1) (sl : SafeSlice (fake u.1 0)) (sep : 1 ≲[YYb] u.s.A.det) :
    Ready u := by
  obtain ⟨x, t⟩ := Track.of_bounded (I := Inp) ha b
  have hx : Ev (x a).reg := by
    obtain ⟨_, h, n⟩ := sl.shadow
    refine ev_and.mpr ⟨?_, ?_⟩
    · have m := t.near (fun _ u => fake u.1 0) (fun r => fake (r.2 r.1).1 0)
        (filter_all _ => (Inp.cd_fake (k := 1)).continuousAt.comp
          (continuous_fst.prodMk continuous_const).continuousAt)
      exact filter_all _ => by dsimp only at *; rw [¡(shadow_unique m n)]; exact ¡h
    · have m := t.near (fun _ u => u.s.A.det) (fun r => (r.2 r.1).s.A.det)
        (filter_all _ =>
          (((Slot.contDiff_A (k := 1)).continuous.comp continuous_snd.snd).matrix_det).continuousAt)
      rw [ev_not]
      intro e
      have : u.s.A.det ≺[YYb] 1 := by ugrow [e, (nearAt_real_iff m.std).mp m.near]
      exact this sep
  have npt := t.near (fun _ u => u.s.pt 0) (fun r => (r.2 r.1).s.pt 0)
    (filter_all _ => (cd_pt (k := 1)).continuousAt)
  constructor <;> intro δ e
  · have n : NearStd YY (0 : Hy (V 2)) δ := (NearStd.iff_dist (.const _)).mpr (by simpa using e)
    refine ⟨_, ?_, (t.prod (Track.fixed (fun _ => 𝓝 0) t.std n.halo)).near (fun _ v => v.1.testPair v.2)
      (fun r => (r.2 r.1).testPair 0) (filter_all _ => by
        dsimp only; rw [← nhds_prod_eq]
        exact (cd_pair (k := 1) ¡hx).continuousAt)⟩
    exact filter_all _ => ⟨slice ¡hx, by simp [testPair]⟩
  · exact (t.jet (fun _ => 2) (fun _ => G) (fun r => (r.2 r.1).G) (inc (.const 0) e)
      (filter_all _ => to_tends (cd_G ¡hx))).jet
  · exact (t.jet (fun _ => 2) (fun _ => g) (fun r => (r.2 r.1).g) (inc npt e)
      (filter_all _ => to_tends cd_g)).jet
  · exact (t.jet (fun r => r.1+1) (fun _ => H) (fun r => (r.2 r.1).H) (inc (.const 0) e)
      (filter_all _ => to_tends (cd_H ¡hx))).jet

end Inp

section
variable {u : Vars (Inp a)} (ha : Std ReaderLvl a) (cu : Comp (plan p) W u)
  (sep : ∀ [Point], Active W → 1 ≲[(plan p).poly] u.s.A.det)
  (r : ∀ [Point], Active W → Inp.Ready u)
include ha cu

lemma c_pt : C (u.s.pt 0) := c_tx .zero (c_X ha cu.snd.snd .zero)

lemma c_loc {θ : Var (V 2)} (h : C θ) : C (u.loc θ) :=
  c_tx .zero (c_tx (c_P ha cu.snd.snd h) (c_y cu.snd.snd h))

lemma c_g {z : Var (V 4)} (h : C z) : C (u.g z) := by
  have x := h.sub (c_pt ha cu)
  unfold Inp.g fake
  exact (c_unpack ha cu.fst.fst (c_sp x)).add ((x.app 0).smul cu.fst.snd)

lemma c_g' (r : ∀ [Point], Active W → Inp.Ready u) (v : Var (V 4)) (h : C v) :
    C (fderiv ℝ u.g (u.s.pt 0) v) :=
  c_fderiv _ h (fun a => (r a).g) fun _ h _ => c_g ha cu ((c_pt ha cu).add h)

include sep r

lemma c_G {θ : Var (V 2)} (h : C θ) (e : ∀ [Point], Active W → ‖θ‖ ≺[YYb] 1) :
    C (u.G θ) := by
  have t := Spin.comp_tang (c_g ha cu (c_loc ha cu h)) (c_tx .one (c_q ha cu.snd.snd h sep))
    (fun a => ((r a).patch θ (e a)).beam)
  have s := c_sp t
  simp only [tang, sp_tx] at s
  exact c_sp s

lemma c_A' : C u.A := by
  refine Comp.sub (.matrix_fixed fun i j => ?_)
    ((c_A cu.snd.snd).mat_mul (c_diag cu.snd.fst.snd.fst))
  exact (c_fderiv u.G (Spin.comp_single j .one) (fun a => (r a).G)
    (fun _ h e => by simp only [zero_add]; exact c_G ha cu sep r h e)).app i

lemma c_H {θ : Var (V 2)} (h : C θ) (e : ∀ [Point], Active W → ‖θ‖ ≺[YYb] 1) :
    C (u.H θ) := by
  have q := c_q ha cu.snd.snd h sep
  have hv := Spin.comp_ham (c_g ha cu (c_loc ha cu h)) (c_tx .one q)
    (fun a => ((r a).patch θ (e a)).beam.slice)
  exact hv.sub (q.dot ((c_G ha cu sep r .zero (fun _ => by simp only [norm_zero]; ugrow [])).add
    ((c_A' ha cu sep r).mulVec h)))

lemma c_factory : C (factory u) := by
  have patch : ∀ [Point], Active W → Spin.SafePatch 0 (u.g (u.s.pt 0)) (tx 1 u.s.slope) := by
    intro _ a
    simpa only [Inp.testPair, Inp.lp, Slot.slope] using (r a).patch 0 (by simp only [norm_zero]; ugrow [])
  have dg {a} (v : Inp a) : DifferentiableAt ℝ v.g (v.s.pt 0) :=
    (((Inp.cd_g (k := 1)).fun_comp (v.s.pt 0) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by decide))
  have q : C (tx 1 u.s.slope) := c_tx .one (c_q ha cu.snd.snd .zero sep)
  have m := c_g ha cu (c_pt ha cu)
  have w : C (turnVel u.g (u.s.pt 0) u.s.slope) :=
    (Spin.comp_turnJet m q (c_g' ha cu r) patch).congr (.of fun a =>
      filter_all _ => (turnVel_jet (dg u) ¡((patch a).patch)).symm)
  have f : C (force u.g (u.s.pt 0) (tx 1 u.s.slope)) :=
    (Spin.comp_kick m q (c_g' ha cu r) (fun a => (patch a).beam)).congr (.of fun a =>
      filter_all _ => (Spin.force_eq_kick (dg u)
        ((¡((patch a).patch)).ham.differentiableAt (by decide))).symm)
  have z : C (u.s.hv u.g 0 0) := by
    simp only [Slot.hv, Slot.profile_zero]
    exact (f.app 0).neg
  exact c_make (c_coeffs ha u.H (fun a => (r a).H) (fun _ => c_H ha cu sep r))
    ((c_c cu.snd.snd).mul (z.sub cu.snd.fst.fst))
    (c_G ha cu sep r .zero (fun _ => by simp only [norm_zero]; ugrow []))
    (c_A' ha cu sep r) (w.sub cu.snd.fst.snd.snd)

end

omit [Session] in
theorem provider_slot : SlotExecAPI where
  comp_slot := c_slot
  comp_factory ha _ hT hr hs h := by
    refine c_factory ha (.prod hT (.prod hr hs))
      (fun a => (h a).2.2.2.2.mono (poly _)) ?_
    intro _ a
    obtain ⟨sl, b, c, d, e⟩ := h a
    refine Inp.ready (ha.mono (by decide)) _ ?_ sl e
    simpa only [Prod.norm_def] using b.max (c.max d)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.Compute.provider_slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Compute
