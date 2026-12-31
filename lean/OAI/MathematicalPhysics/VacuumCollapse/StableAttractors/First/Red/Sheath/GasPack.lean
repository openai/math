module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasChart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.Solid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymLength -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported

-- internal

/-!
# Packing gas fields

Regularity, convergence and estimates pass through packing, by
homogeneity of the momenta. We work with a chart to the active conical
strip and a section through the interior of the packing window.

* `GasChart`: coordinate geometry. Here add analytic properties and
  work with `pack` itself (i.e., `packWith` for the standard window).
* `pack_converges`, `unpack_converges`: relate jet convergence of
  packed and unpacked fields, on their natural nonsingular domains.
* Hyper symbol estimates for packed and unpacked fields. Packed:
  `Solid` (in file Solid), which relates to uniform-local Sobolev estimates by
  embeddings. Unpacked: `Raw`.
* `Raw.pack` and `Solid.unpack`: transfer symbol estimates. This
  essentially uses the chain rule: in the strip, the derivative fees
  match up since `|x|` is comparable to the whole size `|y|`, and
  the momentum stays in the shell.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Est

open Function Filter

variable {d : ℕ}

/-! ## Support and extraction -/

/-- Support cone, including the origin. -/
@[expose] def strip : Set (X (d+3)) :=
  {y | len (spac y) ≤ len (last y)} ∩ {y | len (last y) ≤ 2 * len (spac y)}

variable {y : X (d+3)} {x : X d} {p : X 3} {w : ℕ} {b : X d → X 3 → ℝ} {R : ℝ}

theorem strip_eq : strip (d := d) = neck 1 2 := /-impl-/ by simp only [strip, neck, one_mul]

theorem isClosed_strip : IsClosed (strip (d := d)) := /-impl-/ by
  rw [strip_eq]; exact neck_closed ..

theorem len_sq : len y ^ 2 = len (spac y)^2 + len (last y)^2 := /-impl-/ by
  rw [StableAttractors.len_sq, StableAttractors.len_sq, StableAttractors.len_sq, Fin.sum_univ_add]
  rfl

theorem spac_le (y : X (d+3)) : len (spac y) ≤ len y := /-impl-/
  le_of_sq_le_sq (by rw [len_sq (y := y)]; exact le_add_of_nonneg_right (sq_nonneg _))
    (len_nonneg _)

theorem le_spac (hy : y ∈ strip) : len y ≤ 3 * len (spac y) := /-impl-/ by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (len_nonneg _))
  rw [len_sq]
  have h := pow_le_pow_left₀ (len_nonneg _) hy.2 2
  linarith [sq_nonneg (len (spac y))]

theorem spac_ne (hy : y ∈ strip) (hne : y ≠ 0) : spac y ≠ 0 := /-impl-/ by
  rw [strip_eq] at hy
  exact spac_of_neck hy hne

theorem mom_shell (hy : y ∈ strip) (hne : y ≠ 0) : len (mom y) ∈ Set.Icc 1 2 := /-impl-/ by
  rw [strip_eq] at hy
  exact rad_of_neck hy hne

theorem mom_ne (hy : y ∈ strip) (hne : y ≠ 0) : mom y ≠ 0 := /-impl-/
  len_pos.mp (lt_of_lt_of_le zero_lt_one (mom_shell hy hne).1)

-- begin internal

private theorem ws : Function.support window ⊆ Set.Icc 1 2 :=
  fun _ h => Set.Ioo_subset_Icc_self (window_spec.2.1 _ h)

-- end internal

theorem support (h : pack b y ≠ 0) : y ∈ strip ∧ y ≠ 0 := /-impl-/ by
  rw [strip_eq]
  exact support_packWith zero_lt_one ws h

theorem off_strip (b : X d → X 3 → ℝ) (hy : y ∉ strip) :
    pack b =ᶠ[nhds y] fun _ => 0 := /-impl-/ by
  filter_upwards [isClosed_strip.isOpen_compl.mem_nhds hy] with x hx
  exact not_ne_iff.mp (fun h => hx (support h).1)

theorem pack_origin (b : X d → X 3 → ℝ) : pack b 0 = 0 := /-impl-/
  not_ne_iff.mp fun h => (support h).2 rfl

theorem lift_strip (hp : p ≠ 0) (hR : R ∈ Set.Icc 1 2) :
    lift R (x, p) ∈ strip := /-impl-/ by
  rw [strip_eq]
  rcases eq_or_ne x 0 with e | hx
  · subst x
    convert neck_zero (d := d) 1 2 using 1
    exact ext _ _ spac_lift (by rw [last_lift, len_zero, zero_smul]; rfl)
  exact (neck_of_rad zero_lt_one (by rw [rad_lift (zero_lt_one.trans_le hR.1) hx hp]; exact hR)).1

/-- Recover from a nonvanishing window radius. -/
theorem unpack (hb : RepGas w b) (hR : window R ≠ 0) (hx : x ≠ 0) (hp : p ≠ 0) :
    b x p = ((R / len p)^w / window R) * pack b (lift R (x, p)) := /-impl-/ by
  have e := unpackAt_pack hb (zero_lt_one.trans (window_spec.2.1 _ hR).1)
  apply mul_left_cancel₀ hR
  rw [← mul_assoc, mul_div_cancel₀ _ hR, ← unpackAt_eq hx hp, e]; rfl

/-! ## Regularity -/

variable {n : ℕ∞}

theorem mom_reg (h : spac y ≠ 0) : CAt n mom y := /-impl-/ by
  unfold mom spac last
  est
  · exact len_ne_zero.mpr h
  · exact h

theorem spac_reg : ContDiff ℝ n (spac (d := d)) := /-impl-/
  X.contDiff_fst

theorem unfurl_reg (h : spac y ≠ 0) : CAt n unfurl y := /-impl-/
  spac_reg.contDiffAt.prodMk (mom_reg h)

theorem furl_reg {z : X d × X 3} (h : z.1 ≠ 0) : CAt n furl z := /-impl-/ by
  have g : CAt n (fun z => (z.1, len z.1 • z.2)) z := by est
  exact X.contDiff_append.contDiffAt.comp z g

-- begin internal

private theorem factor_reg (hp : p ≠ 0) :
    CAt n (fun z => R / len z.2) (x, p) := by
  est
  exact len_ne_zero.mpr hp

-- end internal

theorem lift_joint (hx : x ≠ 0) (hp : p ≠ 0) :
    CAt n (uncurry lift) (R, x, p) := /-impl-/ by
  rw [show uncurry (lift (d := d)) = _ from funext fun z => lift_eq z.1 z.2]
  refine (furl_reg hx).comp _ ?_
  change CAt n _ _
  est
  exact len_ne_zero.mpr hp

theorem lift_reg (hx : x ≠ 0) (hp : p ≠ 0) : CAt n (lift R) (x, p) := /-impl-/
  (lift_joint hx hp).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem rad_reg (hx : spac y ≠ 0) (hp : mom y ≠ 0) : CAt ⊤ rad y := /-impl-/
  (contDiffAt_len hp).comp y (mom_reg hx)

section
variable {ρ : ℝ} {f : X (d+3) → ℝ}

theorem unpackAt_glaze {n : ℕ∞} (h : COn n f {0}ᶜ) :
    Glaze n (unpackAt w ρ f) := /-impl-/ by
  intro x p hx hp
  have u := (factor_reg (x := x) (R := ρ) (n := n) hp).pow w
  refine CAt.congr (u.mul ((h _ (lift_ne (R := ρ) hx)).comp _ (lift_reg hx hp))) ?_
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hx),
    continuousAt_snd.eventually (eventually_ne_nhds hp)] with y h1 h2
  exact unpackAt_eq h1 h2

theorem unpackAt_gas (h : COn 1 f {0}ᶜ) {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ y, y ≠ 0 → |f y| ≤ c) :
    Gas w (unpackAt w ρ f) := /-impl-/ by
  have r := unpackAt_rep f w ρ
  refine ⟨r.zeroX, r.zeroP, r.hom, unpackAt_glaze h, |ρ^w| * c, fun x p hlen => ?_⟩
  by_cases hx : x = 0
  · rw [hx, r.zeroX, abs_zero]; positivity
  have hp : p ≠ 0 := len_pos.mp (by rw [hlen]; norm_num)
  rw [unpackAt_eq hx hp, hlen, div_one, abs_mul]
  exact mul_le_mul_of_nonneg_left (bd _ (lift_ne hx)) (abs_nonneg _)

@[expose] section

/-- Generalized packing window. -/
structure Adaptor (φ : ℝ → ℝ) : Prop where
  reg : COn ⊤ φ .univ
  range : ∃ a b : ℝ, 0 < a ∧ Function.support φ ⊆ Set.Icc a b

end

variable {φ : ℝ → ℝ}

theorem window_adaptor : Adaptor window := /-impl-/
  ⟨fun _ _ => window_spec.1.contDiffAt, 1, 2, zero_lt_one, ws⟩

theorem Adaptor.rad_reg (h : Adaptor φ) :
    COn ⊤ (fun y : X (d+3) => φ (rad y)) {0}ᶜ := /-impl-/ by
  obtain ⟨a, c, ha, e⟩ := h.range
  intro y hy
  refine contDiffAt_of_tsupport fun hz => ?_
  have hn := closure_minimal (fun _ u => (neck_of_rad ha (e u)).1) (neck_closed a c) hz
  exact (h.reg _ trivial).comp _ (Sheath.rad_reg (spac_of_neck hn hy) (mom_of_neck ha hn hy))

end

/-! ## Transfer of convergence -/

section convergence

variable {b : ℋ (X d → X 3 → ℝ)} {b₀ : X d → X 3 → ℝ}

theorem pack_converges (h : Thaws n b b₀) : Frost n (pack b) (pack b₀) := /-impl-/ by
  intro y hy z c
  by_cases hs : y ∈ strip
  · have hx := spac_ne hs hy
    have hp := mom_ne hs hy
    have jet := CvJet.fixed (unfurl_reg (n := n) hx) c
    have t : CAt n (fun y => window (rad y)) y := (window_adaptor.rad_reg y hy).lower le_top
    have e := h _ _ hx hp (spac z) (mom z) jet.val.fst_nhds jet.val.snd_nhds
    exact (CvJet.fixed t c).mul (e.comp (f := unfurl) (f₀ := unfurl) jet)
  · have vz : Ev (z ∉ strip) := c (isClosed_strip.isOpen_compl.mem_nhds hs)
    exact (CvJet.fixed (show CAt n (fun _ => (0 : ℝ)) y from contDiffAt_const) c).congr
      (vz.mono fun hz => off_strip _ hz) (off_strip _ hs)

theorem unpack_germ {b : X d → X 3 → ℝ} (hb : RepGas w b) (hR : window R ≠ 0)
    (hx : x ≠ 0) (hp : p ≠ 0) :
    uncurry b =ᶠ[nhds (x, p)] fun z =>
      ((R / len z.2)^w / window R) * pack b (lift R z) := /-impl-/ by
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hx),
    continuousAt_snd.eventually (eventually_ne_nhds hp)] with z h1 h2
  exact unpack hb hR h1 h2

theorem unpack_converges (hb : Ev (RepGas w b)) (hb₀ : RepGas w b₀)
    (h : Frost n (pack b) (pack b₀)) : Thaws n b b₀ := /-impl-/ by
  intro x p hx hp y q c e
  obtain ⟨R, _, hR⟩ := exists_window
  have l : CAt n (lift R) (x, p) := lift_reg hx hp
  have t : CAt n (fun z => (R / len z.2)^w / window R) (x, p) :=
    ((factor_reg hp).pow w).div_const _
  have c' : Cv (y, q) (x, p) := c.prodMk_nhds e
  refine ((CvJet.fixed t c').mul ((h _ (lift_ne hx) (lift R (y, q))
    (l.continuousAt.tendsto.comp c')).comp (CvJet.fixed l c'))).congr ?_
    (unpack_germ hb₀ hR hx hp)
  have hy : Ev (y ≠ 0) := c (eventually_ne_nhds hx)
  have hq : Ev (q ≠ 0) := e (eventually_ne_nhds hp)
  evt [hb, hy, hq]
  exact unpack_germ hb hR hy hq

end convergence

/-! ## Transfer of symbol bounds -/

/-- Derivative fees in joint spacetime-momentum variables. -/
@[expose] def fees (x : X d) (p : X 3) : Fin d ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => (len x)⁻¹) (fun _ => (len p)⁻¹)

/-- Symbol estimates for an unpacked field, with separate fees for position and momentum. -/
@[expose] def Raw (g : Gauge) (w : ℕ) (n : ℕ∞) (b : ℋ (X d → X 3 → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ (x : ℋ (X d)) (p : ℋ (X 3)), Ev (x ≠ 0) → Ev (p ≠ 0) →
    g.Sym n (uncurry b) (x, p) (fees x p) (s * (len p)⁻¹^w)

variable {s : ℋ ℝ} {G : Gauge}

open Gauge

-- begin internal

private theorem pos {x : ℋ (X d)} (hx : Ev (x ≠ 0)) : Ev (0 < len x) :=
  hx.mono fun h => len_pos.mpr h

private theorem id_sym {x : ℋ (X d)} (hx : Ev (x ≠ 0)) :
    G.Sym n id x (fun _ => (len x)⁻¹) (len x) := by
  refine Drift.sym ?_ (.of_le (Ev.all ((norm_le_len x).trans (le_abs_self _))))
  apply Drift.pi
  intro i
  exact Drift.coord_self i (by dominance only [pos hx])

private theorem snd_sym (x : ℋ (X d)) {p : ℋ (X 3)} (hp : Ev (p ≠ 0)) :
    G.Sym n Prod.snd (x, p) (fees x p) (len p) := (id_sym hp).liftRight

private theorem factor_sym (x : ℋ (X d)) {p : ℋ (X 3)} (hp : Ev (p ≠ 0)) (R : ℝ) :
    G.Sym n (fun z => R / len z.2) (x, p) (fees x p) ((len p)⁻¹) := by
  have h : G.Sym n (fun z => len z.2) (x, p) (fees x p) (len p) :=
    (snd_sym x hp).length .refl (pos hp)
  have h' : G.Sym n (fun _ => R) (x, p) (fees x p) 1 := .fixed _
  simpa only [one_div] using h'.div h .self_norm ((pos hp).mono fun i => i.ne')

-- end internal

theorem lift_sym {x : ℋ (X d)} {p : ℋ (X 3)}
    (hx : Ev (x ≠ 0)) (hp : Ev (p ≠ 0)) (R : ℝ) :
    G.Sym n (lift R) (x, p) (fees x p) (len x) := /-impl-/ by
  have a : G.Sym n Prod.fst (x, p) (fees x p) (len x) := (id_sym hx).liftLeft
  have b := snd_sym (G := G) (n := n) x hp
  have l := a.length .refl (pos hx)
  have c := l.smul ((factor_sym _ hp R).smul b)
  exact (a.prodMk (c.mono (by dominance only [pos hp]))).clm
    (X.appendEquiv d 3).toLinearIsometry.toContinuousLinearMap

variable {b : ℋ (X d → X 3 → ℝ)}

theorem Solid.unpack (h : Solid G n (pack b) s) (hb : Ev (RepGas w b)) :
    Raw G w n b s := /-impl-/ by
  intro x p hx hp
  obtain ⟨R, _, hR⟩ := exists_window
  have y := h (lift R (x, p)) (hx.mono fun e => lift_ne e)
  have c : G.Sym n (fun z => pack b (lift R z)) (x, p) (fees x p) s := by
    refine y.comp ((lift_sym hx hp R).drift.fits fun _ => ?_)
    have lo : Ev (len x ≤ len (lift R (x, p))) := Ev.all (by
      intro; simpa only [spac_lift] using spac_le (lift R (x, p)))
    dominance only [lo, pos hx]
  have inv : G.Sym n (fun _ => (window R)⁻¹) (x, p) (fees x p) 1 := .fixed _
  have val := (((factor_sym _ hp R).pow w).mul inv).mul c
  refine (val.congr ?_).mono ?_
  · evt [hx, hp, hb]
    simpa only [div_eq_mul_inv] using unpack_germ hb hR hx hp
  · dominance only

variable {y : ℋ (X (d+3))}

-- begin internal

private theorem spac_dom (hy : Ev (y ∈ strip)) :
    G.Dom (len y) (len (spac y)) :=
  Gauge.Dom.of_ordinary ⟨3, by
    evt [hy]
    rw [Real.norm_eq_abs, abs_of_nonneg (len_nonneg y), abs_of_nonneg (len_nonneg _)]
    exact le_spac hy⟩

-- end internal

theorem spac_sym (hy : Ev (y ∈ strip)) (hne : Ev (y ≠ 0)) :
    G.Sym n spac y (fun _ => (len y)⁻¹) (len (spac y)) := /-impl-/
  ((id_sym hne).clm (X.fstL ..)).mono (spac_dom hy)

theorem mom_sym (hy : Ev (y ∈ strip)) (hne : Ev (y ≠ 0)) :
    G.Sym n mom y (fun _ => (len y)⁻¹) 1 := /-impl-/ by
  have h : Ev (spac y ≠ 0) := by evt [hy, hne]; exact spac_ne hy hne
  have pos' := pos h
  have v : G.Sym n last y (fun _ => (len y)⁻¹) (len (spac y)) :=
    ((id_sym hne).clm (X.sndL ..)).mono (spac_dom hy)
  have r := (spac_sym (G := G) (n := n) hy hne).length .refl pos'
  exact ((r.inv .self_norm (pos'.mono fun i => i.ne')).smul v).mono (by dominance only [pos'])

theorem Raw.pack (h : Raw G w n b s) : Solid G n (pack b) s := /-impl-/ by
  intro y hne
  by_cases hy : Ev (y ∈ strip)
  swap
  · have off := Ev.not_iff.mpr hy
    exact Sym.zero.congr (off.mono fun e => off_strip _ e)
  have x : Ev (spac y ≠ 0) := by evt [hy, hne]; exact spac_ne hy hne
  have p : Ev (mom y ≠ 0) := by evt [hy, hne]; exact mom_ne hy hne
  have shell : Ev (len (mom y) ∈ Set.Icc 1 2) := by evt [hy, hne]; exact mom_shell hy hne
  have lo : Ev (1 ≤ len (mom y)) := shell.mono fun e => e.1
  have v := h _ _ x p
  have M := mom_sym (G := G) (n := n) hy hne
  have joint : G.Sym n (fun y => b (spac y) (mom y)) y (fun _ => (len y)⁻¹) s := by
    refine (Sym.comp (f := unfurl) v ?_).mono ?_
    · refine Fits.prodMk ((spac_sym hy hne).drift.fits fun _ => ?_)
        (M.drift.fits fun _ => ?_)
      · dominance only [pos x]
      · dominance only [lo]
    · dominance only [lo]
  have l := M.length (by dominance only [lo]) (pos p)
  have wreg : COn n window (Set.Icc 1 2) := fun _ _ =>
    (window_adaptor.reg _ trivial).lower le_top
  exact ((l.smooth wreg (.of_compact isCompact_Icc shell)).mul joint).mono (by dominance only)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath
