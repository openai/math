module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Emboss
public import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Sheet

/-!
# Templates and common frame

## Charts on the pillowcase

We work upstairs (the eigenplane). Place each swatch there;
`H` is the reference placement. Place duos of coordinates
(`p` or `x`: ξ and through-parameter) in the full strip;
paste quantities supported on an inner panel modulo deck shifts
(`Pattern`, `paste`).

Then construct `slope`, the common line field, and descend
estimates (`Pattern.cheap`). In particular, prove the slope
estimates (`wash`) by testing in the strip, and off the tracing
of the panel.
-/

open OAI.Analysis.AsymptoticField ConormalBounds
open SeparatedParameters
open SmoothRepresentative
open scoped StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian Press

variable [Scale]

local notation "H" => film.ref.place

section

variable [Setting] [Params]

abbrev panel := (univ : Set 𝓡) ×ˢ spine

theorem panel_strip : panel ⊆ strip := fun _ h => ⟨trivial, spine_sub h.2⟩

private abbrev tile := Icc (0 : 𝓡) 1 ×ˢ spine

private theorem tile_panel : tile ⊆ panel := fun _ h => ⟨trivial, h.2⟩

private theorem k_tile : KSet tile := kSet_Icc.prod kSet_Icc

variable [MovingLoop] [Canal]

def Swatch.place (s : Swatch) (p : Plane) := Z (s.label p)

/-- Open: all copies of H. -/
def sheet := saturate (H '' strip)

/-- Closed: the part from the inner panel; compact (`KSet`) modulo deck. -/
def fabric := saturate (H '' panel)

theorem fabric_sub : fabric ⊆ sheet := by
  rintro _ ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨d, _, ⟨p, panel_strip hp, rfl⟩, rfl⟩

theorem fabric_induction {P : Plane → Prop}
    (shift : ∀ (d : Shift) (y), P y → P (d.act y))
    (stamp : ∀ p ∈ strip, P (H p))
    (dry : ∀ y, y ∉ fabric → P y) (y) : P y := by
  by_cases hy : y ∈ fabric
  · obtain ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩ := fabric_sub hy
    exact shift d _ (stamp p hp)
  exact dry y hy

variable [MovingLoop.Wind] [Rich] [Dug]

namespace Band.OK

variable {s : Swatch}

omit [Canal] [Dug] in
theorem out_banks (hs : film.OK s) {p} (hp : p ∈ strip) : s.label p ∈ banks :=
  thin_banks (hs.out_thin hp)

theorem place_reg (hs : film.OK s) : RegularOn s.place strip :=
  Dug.reg.comp hs.label_reg (fun _ => hs.out_banks)

theorem place_at (hs : film.OK s) {p} (hp : p ∈ strip) : RegularAt s.place p :=
  hs.place_reg.regAt (strip_nhds hp)

theorem place_high (hs : film.OK s) {p} (hp : p ∈ strip) : 90 ≤ mark (s.place p) :=
  Dug.high (hs.out_banks hp)

theorem place_jac (hs : film.OK s) {p} (hp : p ∈ strip) :
    jac s.place p = -gg p.1 / density * s.rise p := by
  unfold Swatch.place
  rw [jac_comp (Dug.reg.regAt (banks_nhds (hs.out_banks hp))).diff
    (hs.label_reg.regAt (strip_nhds hp)).diff,
    Dug.jac (hs.out_banks hp), hs.jac_label hp]
  rfl

theorem jac_ne [Tour] (hs : film.OK s) {p} (hp : p ∈ strip) :
    jac s.place p ≠ 0 := by
  rw [hs.place_jac hp]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (g_ne _)) density_pos.ne') (hs.rise_ne hp)

/-- Place periodically with the same shift for every swatch. -/
theorem circuit {k} (hk : k ∈ cInt) :
    ∃ l, Lattice l ∧ ∀ ⦃s⦄, film.OK s → ∀ p ∈ strip, s.place (p + (k, 0)) = s.place p + l := by
  obtain ⟨l, hl, h⟩ := Dug.period hk
  refine ⟨l, hl, fun s hs p hp => ?_⟩
  rw [Swatch.place, hs.label_slide hk hp]
  exact h _ (hs.out_banks hp)

/-- Injectivity modulo periods. -/
theorem place_same (hs : film.OK s) {p q} {d : Shift} (hp : p ∈ strip) (hq : q ∈ strip)
    (h : s.place p = d.act (s.place q)) :
    d.s = 1 ∧ ∃ k ∈ cInt, p = q + (k, 0) := by
  obtain ⟨he, k, hk, e⟩ := Dug.same (hs.out_thin hp) (hs.out_thin hq) h
  exact ⟨he, k, hk, hs.label_inj hp (strip_add hq k) (e.trans (hs.label_slide hk hq).symm)⟩

/-- No return with zero deck shift (keel injective). -/
theorem place_inj [Stripe] [Striped] (hs : film.OK s) : InjOn s.place strip := by
  intro p hp q hq h
  obtain ⟨_, k, hk, rfl⟩ := hs.place_same hp hq (h.trans (Shift.one_act _).symm)
  obtain ⟨l, _, per⟩ := Dug.period hk
  unfold Swatch.place at h
  rw [hs.label_slide hk hq, per _ (hs.out_banks hq)] at h
  have e : l = 0 := add_eq_left.mp h
  have z : k = 0 := Striped.inj (by
    simpa [keel, e] using per _ (banks_zero 0))
  rw [z, Prod.mk_zero_zero, add_zero]

end Band.OK

variable [Tour]

theorem sheet_high {y} (hy : y ∈ sheet) : 90 ≤ mark y := by
  rcases hy with ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩
  rw [mark_fixed d]
  exact ref_ok.place_high hp

theorem low_dry {y} (h : mark y < 90) : y ∉ fabric :=
  fun hy => h.not_ge (sheet_high (fabric_sub hy))

theorem chart_bij : ∀ p ∈ strip, Function.Bijective (fderiv 𝓡 H p) :=
  fun _ hp => bijective_of_jac (ref_ok.jac_ne hp)

theorem open_chart : OpenRep (H '' strip) :=
  OpenRep.image_of_reg strip_open ref_ok.place_reg chart_bij

theorem open_sheet : OpenRep sheet := open_saturate open_chart

private theorem fabric_eq :
    fabricᶜ = (mark ⁻¹' Iio 90) ∪ (world ⁻¹' ((world ∘ H) '' tile)ᶜ) := by
  ext y
  constructor
  · intro h
    rcases lt_or_ge (mark y) 90 with m | m
    · exact Or.inl m
    right
    rintro ⟨p, hp, e⟩
    have m' := ref_ok.place_high (panel_strip (tile_panel hp))
    have one : (1 : 𝓡) ≤ 90 := by norm_num
    obtain ⟨d, hd⟩ := world_inj (one.trans m') (one.trans m) e
    exact h ⟨d, _, ⟨p, tile_panel hp, rfl⟩, hd⟩
  · rintro (m | h)
    · exact low_dry m
    rintro ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩
    let k := -cfloor p.1
    obtain ⟨l, hl, e⟩ := Band.OK.circuit (show k ∈ cInt from neg_mem (cfloor_mem _))
    refine h ⟨p + (k, 0), ⟨Ico_subset_Icc_self (sub_cfloor_mem _), by simpa using hp.2⟩, ?_⟩
    rw [Function.comp_apply, e ref_ok p (panel_strip hp), world_fixed.repeats _ _ hl, world_fixed d]

theorem open_dry : OpenRep fabricᶜ := by
  have k := k_tile.image
    (world_regular.after (ref_ok.place_reg.mono (tile_panel.trans panel_strip))).ni
  rw [fabric_eq]
  exact ((OpenRep.Iio _).preimage mark_regular.ni).union
    (k.cSet.openRep_compl.preimage world_regular.ni)

theorem dry_event {y} (h : y ∉ fabric) : ∀ᶠ z in 𝓝 y, z ∉ fabric :=
  open_dry.isOpen.eventually_mem h

end

/-! ### Equivariant pasting on the reference chart -/

section

variable [Setting] [Params] [MovingLoop] [Canal]

/-- A pattern for pasting (either parity). -/
structure Pattern {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (f : Plane → Y) : Prop where
  reg : RegularOn f strip
  loops : Loops f
  zero {p} (hp : p ∈ strip) (h : p.2 ∉ spine) : f p = 0

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem pick {y} (h : y ∈ sheet) :
    ∃ r : Shift × Plane, r.2 ∈ strip ∧ r.1.act (H r.2) = y := by
  rcases h with ⟨d, _, ⟨p, hp, rfl⟩, e⟩
  exact ⟨(d, p), hp, e⟩

open Classical in
/-- Paste: zero off-sheet; consistent on-sheet for `Pattern`s by
injectivity modulo periods. Then we also have dry vanishing (off
the closed fabric), allowing global regularity. -/
def paste (c : Tint) (f : Plane → Y) (y : Plane) : Y :=
  if h : y ∈ sheet then
    c.sign (pick h).choose.1 • f (pick h).choose.2
  else 0

theorem paste_off (c : Tint) (f : Plane → Y) {y} (hy : y ∉ sheet) :
    paste c f y = 0 := dite_eq_right hy

theorem paste_on (c : Tint) {y} (hy : y ∈ sheet) :
    ∃ d : Shift, ∃ p ∈ strip, d.act (H p) = y ∧
      ∀ f : Plane → Y, paste c f y = c.sign d • f p :=
  ⟨_, _, (pick hy).choose_spec.1, (pick hy).choose_spec.2, fun _ => by rw [paste, dite_eq_left hy]⟩

variable {Y₀ : ℕ → Type} [Model Y Y₀] {f : Plane → Y}

namespace Pattern

variable [MovingLoop.Wind] [Rich] [Dug]

theorem print_shift (hf : Pattern f) (c : Tint) (d : Shift) {p} (hp : p ∈ strip) :
    paste c f (d.act (H p)) = c.sign d • f p := by
  obtain ⟨e, q, hq, he, h⟩ := paste_on (Y := Y) c ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩
  have eq : H q = (e⁻¹ * d).act (H p) := by rw [Shift.mul_act, ← he, e.inv_act]
  obtain ⟨hs, k, hk, rfl⟩ := ref_ok.place_same hq hp eq
  have t : c.sign (e⁻¹ * d) = 1 := by cases c; rfl; exact hs
  have u : c.sign d = c.sign e := by
    simpa [t] using c.sign_mul e (e⁻¹ * d)
  rw [h f, hf.loops hk hp, u]

theorem stamp (hf : Pattern f) (c : Tint) {p} (hp : p ∈ strip) :
    paste c f (H p) = f p := by simpa using hf.print_shift c 1 hp

theorem hue (hf : Pattern f) (c) : Hue c (paste c f) := by
  intro d y
  by_cases h : y ∈ sheet
  · rcases h with ⟨e, _, ⟨p, hp, rfl⟩, rfl⟩
    rw [← Shift.mul_act, hf.print_shift _ _ hp, hf.print_shift _ _ hp, Tint.sign_mul, mul_smul]
  have k : d.act y ∉ sheet := fun k => h (d.inv_act y ▸ d⁻¹.act_mem k)
  rw [paste_off _ _ h, paste_off _ _ k, smul_zero]

theorem dry (hf : Pattern f) (c) {y} (hy : y ∉ fabric) : paste c f y = 0 := by
  by_cases h : y ∈ sheet
  · rcases h with ⟨d, _, ⟨p, hp, rfl⟩, rfl⟩
    have k : p.2 ∉ spine := fun k => hy ⟨d, _, ⟨p, ⟨trivial, k⟩, rfl⟩, rfl⟩
    rw [hf.print_shift _ _ hp, hf.zero hp k, smul_zero]
  exact paste_off _ _ h

variable [Tour]

theorem empty (hf : Pattern f) (c) {y} (hy : y ∉ fabric) :
    paste c f =ᶠ[𝓝 y] (fun _ => 0) :=
  (dry_event hy).mono (fun _ hz => hf.dry c hz)

theorem smooth [ModelVectorSpace Y Y₀] (hf : Pattern f) (c) : Regular (paste c f) := by
  have h : RegularOn (paste c f) (H '' strip) :=
    ref_ok.place_reg.descend (hf.reg.congr (fun _ => hf.stamp c)) strip_open chart_bij
  have s : RegularOn (paste c f) sheet := by
    cases c
    · exact (hf.hue _).fixed.extend open_chart h
    · exact (hf.hue _).signed.extend open_chart h
  have d : RegularOn (paste c f) fabricᶜ := (RegularOn.const _).congr (fun _ => hf.dry c)
  refine (s.union d open_sheet open_dry).mono (fun y _ => ?_)
  by_cases hy : y ∈ fabric
  · exact Or.inl (fabric_sub hy)
  · exact Or.inr hy

end Pattern

end

/-! ### An inset estimate

A test with bounded ordinary jets (except possibly value)
keeps bounded jets of its offset difference quotient; this
lifts to an estimate in our strip.
-/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

private theorem inset_map {p} (hp : p ∈ banks) {t} (ht : t ∈ uIcc (0 : 𝓡) 1) :
    (p.1, t * p.2) ∈ banks := by
  change ‖p.2‖ < 1 at hp
  change ‖t * p.2‖ < 1
  trop [hp, col_unit_le' ht]

private def factor (f : Plane → Y) (p : Plane) :=
  intervalIntegral 0 1 (fun t => dirDerivWithin univ dy f (p.1, t * p.2))

variable [ModelVectorSpace Y Y₀] {f : Plane → Y} (r : RegularOn f banks)

include r

private theorem inset {p} (hp : p ∈ banks) :
    f p - f (p.1, 0) = p.2 • factor f p := by
  have m : MapsTo (fun t => (p.1, t)) (uIcc 0 p.2) banks :=
    fun _ ht => lt_of_le_of_lt (dc_norm_step ht) hp
  have rt : RegularOn (fun t => (p.1, t)) (uIcc 0 p.2) := by fun_prop
  have e : intervalIntegral 0 p.2 (fun t => dirDerivWithin univ dy f (p.1, t)) = _ :=
    intervalIntegral_eq_sub (r.comp rt m).ni fun _ ht =>
      (hasDerivAt_dirDerivWithin_right (r.regAt (banks_nhds (m ht))).diff).hasDerivWithinAt
  have rq : RegularOn (dirDerivWithin univ dy f) banks := r.cds_univ banks_open.isOpen [dy]
  rw [intervalIntegral_unit (rq.comp rt m).ni] at e
  simpa [factor] using e.symm

variable [MovingLoop] (j : ∀ {p}, p ∈ banks → PositiveOrderJetBound (cap2 p.1) f p (costs 1))
include j

private theorem inset_jet {p} (hp : p ∈ banks) :
    JetBound (cap2 p.1) (factor f) p 1 := by
  refine (JetBound.ci ?_ banks_open.isOpen hp (A := 1) ?_).mono (by simp)
  · exact (r.cds_univ banks_open.isOpen [dy]).comp
      (RegularOn.id.fst.fst.prod (RegularOn.id.snd.mul RegularOn.id.fst.snd))
      (fun _ hx => inset_map hx.1 hx.2)
  intro t ht
  have i : PositiveOrderJetBound (cap2 p.1) (fun p => p) p (cap2 p.1) :=
    .id ⟨zero_cap1 _, unit_zero⟩ Subset.rfl
  exact ((j (inset_map hp ht)).cjet_dirDerivWithin (vertical _)).comp
    (f := fun q : Plane => (q.1, t * q.2))
    (i.fst.prod (i.snd.const_smul t (fun y (hy : ‖y‖ ≤ 1) => show ‖t • y‖ ≤ 1 by
      trop [hy, col_unit_le' ht])))

variable [Setting] [Params] [MovingLoop.Wind] [Rich] {s : Swatch}

private theorem inset_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p (fun x => f (s.label x) - f (x.1, 0)) ‖spare p‖ := by
  have j := (inset_jet r j (hs.out_banks hp)).comp (hs.label_map hp)
  exact (((hs.out_fine hp).smul j).mono (mul_one _).le).congr
    (Eventually.mono (strip_nhds hp) (fun _ hy => inset r (hs.out_banks hy)))

end

/-! ### Chart derivatives -/

section
variable [Setting] [Params] [MovingLoop]

omit [Setting] [Params] in
theorem spare_lt (p) : ‖spare p‖ < 1 := by trop [spare_norm p, g_low p.1]

omit [Setting] in
theorem film_dx (x) : (gg x)⁻¹ • dx ∈ filmCap x := by
  simp [filmCap]
  positivity

omit [Setting] in
theorem fine_dx {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : Plane → Y} {p A} (h : Fine p f A) :
    Fine p (dirDerivWithin univ dx f) (A * ‖gg p.1‖) := by
  simpa only [norm_inv, div_inv_eq_mul] using
    h.dirDerivWithin_of_smul_mem (inv_ne_zero (g_ne _)) (film_dx p.1)

variable [MovingLoop.Wind] [Rich] [Canal] [Dug]

namespace Swatch
variable (s : Swatch)

/-- Chart derivative in ξ. -/
abbrev warp := dirDerivWithin univ dx s.place

/-- Through derivative normalised by the rise. -/
def weft (p : Plane) := dirDerivWithin univ dy Z (s.label p)

end Swatch

namespace Band.OK
variable {s : Swatch}

theorem place_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p (fun x => s.place x - keel x.1) ‖spare p‖ :=
  inset_fine Dug.reg Dug.jet hs hp

theorem weft_reg (hs : film.OK s) : RegularOn s.weft strip :=
  (Dug.reg.cds_univ banks_open.isOpen [dy]).comp hs.label_reg (fun _ => hs.out_banks)

theorem weft_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p s.weft 1 :=
  ((Dug.jet (hs.out_banks hp)).cjet_dirDerivWithin (vertical _)).comp (hs.label_map hp)

theorem weft_inset (hs : film.OK s) {p} (hp : p ∈ strip) :
    ‖s.weft p - dirDerivWithin univ dy Z (p.1, 0)‖ ≤ ‖spare p‖ :=
  (banks_dirDerivWithin Dug.reg Dug.jet (vertical _) (hs.out_banks hp)).trans (hs.out_fine hp).norm

theorem weft_loops (hs : film.OK s) : Loops s.weft := by
  intro k hk p hp
  obtain ⟨l, _, e⟩ := Dug.period hk
  rw [Swatch.weft, hs.label_slide hk hp]
  exact dirDerivWithin_slide (Eventually.mono (banks_nhds (hs.out_banks hp)) e) dy

theorem place_q (hs : film.OK s) {p} (hp : p ∈ strip) :
    HasRegularDerivAlongAt p dy s.place (s.rise p • s.weft p) := by
  have e : HasRegularDerivAlongAt p dy s.label (s.rise p • dy) :=
    (hs.dlabel hp dy).of_eq (by simp [dy, Swatch.rise, dq])
  exact (e.after _ (Dug.reg.regAt (banks_nhds (hs.out_banks hp)))).of_eq
    (dirDerivWithin_smul_dir ..)

theorem q_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p (dirDerivWithin univ dy s.place) ‖s.rise p‖ :=
  (((hs.rise_fine hp).smul (hs.weft_fine hp)).mono (mul_one _).le).congr
    (Eventually.mono (strip_nhds hp) (fun _ hy => (hs.place_q hy).eqn))

theorem warp_reg (hs : film.OK s) : RegularOn s.warp strip :=
  hs.place_reg.cds_univ strip_open.isOpen [dx]

theorem warp_fine (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p s.warp ‖gg p.1‖ :=
  (((Dug.jet (hs.out_banks hp)).comp (hs.label_map hp) cost_add).dirDerivWithin_of_smul_mem
    (inv_ne_zero (g_ne _)) (film_dx p.1)).mono (by simp)

theorem place_dirDerivWithin_loops (hs : film.OK s) (v) : Loops (dirDerivWithin univ v s.place) := by
  intro k hk p hp
  obtain ⟨l, _, e⟩ := circuit hk
  exact dirDerivWithin_slide (Eventually.mono (strip_nhds hp) (e hs)) v

/-- Key through estimate at the local compression scale, by
commuting. -/
theorem warp_q (hs : film.OK s) {p} (hp : p ∈ strip) :
    Fine p (dirDerivWithin univ dy s.warp) (‖s.rise p‖ * ‖gg p.1‖) :=
  (fine_dx (hs.q_fine hp)).congr
    (Eventually.mono (strip_nhds hp) (fun _ hy => (hs.place_at hy).dirDerivWithin_comm _ _))

theorem warp_speed (hs : film.OK s) {p} (hp : p ∈ strip) :
    ‖(s.warp p).1‖ = ‖gg p.1‖ := by
  have d : HasRegularDerivAlongAt p dx (fun x => keel x.1) (deriv keel p.1) := by
    rw [deriv_as_dirDerivWithin]
    exact HasRegularDerivAlongAt.id.fst.after _ keel_regular.atPoint
  have h := (fine_dx (hs.place_fine hp)).norm
  rw [(((hs.place_at hp).cdat dx).sub d).eqn] at h
  have l : ‖(s.warp p).1 - (deriv keel p.1).1‖ ≤ ‖spare p‖ * ‖gg p.1‖ :=
    (norm_fst_le _).trans h
  trop [Dug.speed p.1, l, spare_lt p]

theorem warp_ne (hs : film.OK s) {p} (hp : p ∈ strip) :
    (s.warp p).1 ≠ 0 :=
  norm_ne_zero_iff.mp ((hs.warp_speed hp).trans_ne (norm_ne_zero_iff.mpr (g_ne _)))

end Band.OK

end

/-!
## Common frame

`slope` is the common tangent slope for all swatches.
On the narrower part of the reference chart it follows
the warp direction exactly. On the broad fringe we can
switch back to our baseline at no expense. This allows
all chart-based estimates to descend in that frame (`send_chart`).

The slope itself satisfies the Wash estimates: a conormal frame with
conormal cost one, including its vertical derivative.
-/

/-! ### Components in chart coordinates

The chart basis columns have cost curve speed G (warp),
respectively rise. The determinant's sharp norm at the
point is exactly the product of these costs.
-/

variable [Setting] [Params] [MovingLoop] [Canal]
local notation "W" => film.ref.warp
local notation "r" => film.ref.rise

namespace Loom

def first (p v : Plane) := wedge v (dirDerivWithin univ dy H p) / jac H p

def second (p v : Plane) := wedge (W p) v / jac H p

variable [MovingLoop.Wind] [Rich] [Dug] [Tour]

omit [MovingLoop.Wind] [Rich] [Dug] [Tour] in
private theorem det (p) : jac H p = wedge (W p) (dirDerivWithin univ dy H p) := by
  rw [Swatch.warp, dirDerivWithin_univ, dirDerivWithin_univ]
  rfl

theorem basis {p} (hp : p ∈ strip) (v) :
    first p v • W p + second p v • dirDerivWithin univ dy H p = v := by
  rw [first, second, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add,
    wedge_coords, ← det, inv_smul_smul₀ (ref_ok.jac_ne hp)]

open MovingLoop.Sheet (jet_wedge)

private theorem div_fine {p} (hp : p ∈ strip) {f A} (h : Fine p f A) :
    Fine p (fun x => f x / jac H x) (A / (‖gg p.1‖ * ‖r p‖)) := by
  refine h.div ?_ (ref_ok.jac_ne hp) ?_
  · rw [funext det]
    exact jet_wedge (ref_ok.warp_fine hp) (ref_ok.q_fine hp)
  · rw [ref_ok.place_jac hp]
    trop [norm_density]

theorem first_fine {p} (hp : p ∈ strip) {v} (h : Fine p v 1) :
    Fine p (fun x => first x (v x)) ‖gg p.1‖⁻¹ :=
  (div_fine hp (jet_wedge h (ref_ok.q_fine hp))).mono (by trop [])

theorem second_fine {p} (hp : p ∈ strip) {v} (h : Fine p v 1) :
    Fine p (fun x => second x (v x)) ‖r p‖⁻¹ :=
  (div_fine hp (jet_wedge (ref_ok.warp_fine hp) h)).mono (by trop [])

omit [Dug] [MovingLoop.Wind] [Rich] [Tour] in
private theorem span_dirDerivWithin {p : Plane} {d} {a : 𝓡} (ha : a ≠ 0) (hd : a • d ∈ filmCap p.1)
    {f : Plane → 𝓡} (h : Fine p f ‖a‖) :
    Spanned (constFields (filmCap p.1)) H p (fun x => f x • dirDerivWithin univ d H x) := by
  have i : Fine p (fun x => f x * a⁻¹) 1 := (h.mul (JetBound.const _)).mono (by trop [])
  refine (CoSpan.smul (CJet.coAt i) (spans ⟨_, hd, rfl⟩)).congr ?_
  filter_upwards with x
  rw [cv_dirDerivWithin, dirDerivWithin_smul_dir, mul_smul, inv_smul_smul₀ ha]

/-- A letter on the eigenplane, viewed in-chart, is spanned
by pushes of the film letters, provided it is cheap, with through
component cheap even upon scaling. -/
theorem span {p} (hp : p ∈ strip) {v} (h : Fine p v 1)
    (b : Fine p (fun x => wedge (W x) (v x)) (‖toll‖ * ‖r p‖ * ‖gg p.1‖)) :
    Spanned (constFields (filmCap p.1)) H p v := by
  have x := span_dirDerivWithin (inv_ne_zero (g_ne _)) (film_dx _)
    ((first_fine hp h).mono (by rw [norm_inv]))
  have y := span_dirDerivWithin toll_ne (toll_dy _) ((div_fine hp b).mono (by trop []))
  exact (x.add y).congr (Eventually.mono (strip_nhds hp) (fun _ hz => (basis hz _).symm))

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Plane → Y}

theorem target_dirDerivWithin (hf : Regular f) {p} (hp : p ∈ strip) (v) :
    dirDerivWithin univ v f (H p) =
      first p v • dirDerivWithin univ dx (fun x => f (H x)) p +
      second p v • dirDerivWithin univ dy (fun x => f (H x)) p := by
  have d := hf.atPoint.cdr.dirDerivWithin_after (ref_ok.place_at hp).cdr
  rw [d, d, ← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir
    (f := f), ← dirDerivWithin_add_dir, basis hp]

theorem target_fine [ModelVectorSpace Y Y₀] (hf : Regular f) {p} (hp : p ∈ strip) {A}
    (h : Fine p (fun x => f (H x)) A)
    (b : Fine p (dirDerivWithin univ dy (fun x => f (H x))) (A * ‖r p‖))
    {v} (hv : ‖v‖ ≤ 1) :
    Fine p (fun x => dirDerivWithin univ v f (H x)) A :=
  have c : Fine p (fun _ => v) 1 := (JetBound.const _).mono hv
  have d := ((first_fine hp c).smul (fine_dx h)).add ((second_fine hp c).smul b)
  (d.mono (by trop [h.nonneg])).congr
    (Eventually.mono (strip_nhds hp) (fun _ hx => target_dirDerivWithin hf hx _))

theorem target_point [ModelVectorSpace Y Y₀] (hf : Regular f) {p} (hp : p ∈ strip) {A}
    (h : Fine p (fun x => f (H x)) A)
    (b : ‖dirDerivWithin univ dy (fun x => f (H x)) p‖ ≤ A * ‖r p‖)
    {v} (hv : ‖v‖ ≤ 1) :
    ‖dirDerivWithin univ v f (H p)‖ ≤ A := by
  rw [target_dirDerivWithin hf hp]
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have c : Fine p (fun _ => v) 1 := (JetBound.const _).mono hv
  trop [(first_fine hp c).norm, (second_fine hp c).norm, b, (fine_dx h).norm, h.nonneg]

end
end Loom

/-! ### Blending back to baseline -/

variable [Stripe]

namespace Loom

/-- Detuning of baseline from warp (cross-multiplied). -/
def detuning (p : Plane) := (W p).2 - (W p).1 * baseline (H p)

/-- Mask it off before pasting. -/
def tint (p : Plane) := mask p.2 * detuning p / (W p).1

end Loom

/-- The common slope: baseline, corrected to the warp's slope in
the reference chart with a cutoff before its edge. -/
def slope (y : Plane) := baseline y + paste .even Loom.tint y

namespace Loom

variable [MovingLoop.Wind] [Rich] [Dug] [Striped]

theorem tint_pattern : Pattern tint where
  reg := ((mask_regular.after RegularOn.id.snd).mul
      (ref_ok.warp_reg.snd.sub (ref_ok.warp_reg.fst.mul
        (Striped.wash.cheap.reg.after ref_ok.place_reg)))).div
    ref_ok.warp_reg.fst (fun _ => ref_ok.warp_ne)
  loops := by
    intro k hk p hp
    obtain ⟨l, hl, e⟩ := Band.OK.circuit hk
    simp only [tint, Prod.snd_add, add_zero, detuning, Swatch.warp,
      ref_ok.place_dirDerivWithin_loops dx hk hp, e ref_ok p hp, Striped.wash.fixed.repeats _ _ hl]
  zero _ h := by rw [tint, mask_far h, zero_mul, zero_div]

/-! The reference chart is inset close to the keel graph. Apply the
inset estimate to the height from that graph, then differentiate
in ξ: this gives the detuning. -/

private theorem height_fine {p} (hp : p ∈ strip) :
    Fine p (fun x => (H x).2 - trace (H x).1) ‖spare p‖ := by
  have zero (t) : (Z (t, 0)).2 - trace (Z (t, 0)).1 = 0 :=
    sub_eq_zero.mpr (Striped.keel t)
  have eq := Dug.reg.snd.sub (Striped.reg.after Dug.reg.fst)
  suffices ∀ {x}, x ∈ banks → PositiveOrderJetBound (cap2 x.1)
    (fun x => (Z x).2 - trace (Z x).1) x (costs 1) by
    simpa only [zero, sub_zero, Swatch.place] using inset_fine eq this ref_ok hp
  intro x hx
  have z := Dug.jet hx
  rw [cost_plane] at z
  exact z.snd.sub ((Striped.jet _).comp z.fst cost_add) cost_sub

theorem detuning_fine {p} (hp : p ∈ strip) :
    Fine p detuning (‖spare p‖ * ‖gg p.1‖) := by
  refine (fine_dx (height_fine hp)).congr ?_
  filter_upwards [strip_nhds hp] with z hz
  have h := (ref_ok.place_at hz).cdat dx
  have d := h.snd.sub (h.fst.after _ Striped.reg.atPoint)
  have e : baseline (H z) = deriv trace (H z).1 := Striped.exact (ref_ok.out_thin hz)
  rw [detuning, e, d.eqn, dirDerivWithin_as_smul_deriv, smul_eq_mul]

/-- Residual detuning after blend (opposite sign convention to
`detuning`): wedge of warp with the sloped letter. -/
def err (p : Plane) := (W p).1 * slope (H p) - (W p).2

theorem err_eq {p} (hp : p ∈ strip) : err p = (mask p.2 - 1) * detuning p := by
  have h : paste .even tint (H p) = tint p := tint_pattern.stamp _ hp
  rw [err, slope, h, tint, mul_add, mul_div_cancel₀ _ (ref_ok.warp_ne hp), detuning]
  ring

/-- The blending error is affordable, even relative to our cheap
through scale, since blending happens only in the wide zone. -/
theorem err_fine {p} (hp : p ∈ strip) : Fine p err (‖toll‖ * ‖r p‖ * ‖gg p.1‖) := by
  by_cases w : p.2 ∈ narrow
  · refine (JetBound.zero (by trop [])).congr ?_
    filter_upwards [strip_nhds hp, continuous_snd.continuousAt.eventually (mask_flat w)]
      with z hz hw
    change mask z.2 = 1 at hw
    rw [err_eq hz, hw, sub_self, zero_mul]
  · refine ((((mask_fine p).sub (JetBound.const 1)).mul (detuning_fine hp)).mono ?_).congr
      (Eventually.mono (strip_nhds hp) (fun _ => err_eq))
    rw [ref_ok.rise_wide hp w]
    trop []

omit [Striped] [Stripe] in
private theorem cancel_warp {p} (hp : p ∈ strip) {f A}
    (h : Fine p (fun x => (W x).1 * f x) (A * ‖gg p.1‖)) : Fine p f A := by
  refine ((h.div (ref_ok.warp_fine hp).fst
    (ref_ok.warp_ne hp) (ref_ok.warp_speed hp).ge).mono
    (mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (g_ne _))).le).congr ?_
  filter_upwards [strip_nhds hp] with z hz
  rw [mul_div_cancel_left₀ _ (ref_ok.warp_ne hz)]

theorem slope_fine {p} (hp : p ∈ strip) : Fine p (fun x => slope (H x)) 1 := by
  apply cancel_warp hp
  have l : ‖toll‖ * ‖r p‖ * ‖gg p.1‖ ≤ ‖gg p.1‖ := by
    unfold Swatch.rise
    trop [(fine_dq (ref_ok.out_fine hp)).norm, spare_lt p]
  simpa only [one_mul, err, sub_add_cancel] using
    ((err_fine hp).mono l).add_same (ref_ok.warp_fine hp).snd

theorem slope_q {p} (hp : p ∈ strip) :
    Fine p (dq (fun x => slope (H x))) ‖r p‖ := by
  -- Differentiate the defining identity of err, estimating all other terms.
  have b : Fine p (dq err) (‖r p‖ * ‖gg p.1‖) := (fine_dq (err_fine hp)).mono (by trop [])
  have d := ref_ok.warp_q hp
  have j := (b.add_same d.snd).sub (d.fst.mul (slope_fine hp))
  apply cancel_warp hp
  refine (j.mono (by simp)).congr ?_
  filter_upwards [strip_nhds hp] with z hz
  have e := (ref_ok.warp_reg.regAt (strip_nhds hz)).cdat dy
  have s := (slope_fine hz).reg.cdat dy
  unfold err
  rw [dq, ((e.fst.mul s).sub e.snd).eqn, sub_add_cancel, add_sub_cancel_left]

end Loom

open Loom

variable [MovingLoop.Wind] [Rich] [Dug] [Striped]

theorem slope_fixed : Fixed slope := by
  intro d y
  rw [slope, Striped.wash.fixed d, (tint_pattern.hue .even).fixed d]; rfl

variable [Tour]

theorem slope_regular : Regular slope :=
  Striped.wash.cheap.reg.add (tint_pattern.smooth _)

theorem slope_dry {y} (hy : y ∉ fabric) : slope =ᶠ[𝓝 y] baseline := by
  filter_upwards [dry_event hy] with z hz
  rw [slope, tint_pattern.dry _ hz, add_zero]

variable [MovingLoop.Room] [FarApart]

/-- Conormal estimates push from H to the plane with the common frame:
we can afford both the final sloped letter (just `err_fine` for the
through component) and the very reduced vertical letter. -/
theorem send_chart {p} (hp : p ∈ strip) :
    CoSubmersion (constFields (filmCap p.1)) (glyphs slope) H p := by
  refine ⟨ref_ok.place_at hp, ?_, ?_⟩
  · have inv := ref_ok.place_inj.leftInvOn_invFunOn
    have n := open_chart.isOpen.mem_nhds (mem_image_of_mem H hp)
    exact ⟨_, (ref_ok.place_reg.leftInv strip_open chart_bij inv).regAt n, inv hp,
      mem_of_superset n (fun _ hx => inv.rightInvOn_image hx)⟩
  rintro v (rfl | hv)
  · apply span hp
    · exact ((JetBound.const 1).prod (slope_fine hp)).mono (by simp)
    simp only [wedge, Function.comp_apply, along, mul_one]
    exact err_fine hp
  rw [mem_singleton_iff.mp hv]
  have d : Fine p (fun _ => fee⁻¹ • dy) ‖fee‖⁻¹ :=
    (JetBound.const _).mono (by rw [norm_smul, norm_dy, norm_inv, mul_one])
  exact span hp (d.mono (by trop [fee_low]))
    ((MovingLoop.Sheet.jet_wedge (ref_ok.warp_fine hp) d).mono
      (by trop [norm_fee, ref_ok.rise_low hp]))

/-! ### Checking estimates and identities -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : Plane → Y} {c : Tint} {A : ℝ}

theorem Hue.cheap (hf : Hue c f) (hr : Regular f)
    (stamp : ∀ p ∈ strip, Fine p (fun x => f (H x)) A)
    (dry : ∀ y, y ∉ fabric → CoAt (glyphs slope) f y A) :
    Cheap slope f A :=
  ⟨hr, fabric_induction (fun d _ h => hf.shift_co slope_fixed h d)
    (fun p hp => CoAt.of_comp (CJet.coAt (stamp p hp)) (send_chart hp)) dry⟩

theorem Pattern.cheap (hf : Pattern f) (c : Tint) (hA : 0 ≤ A)
    (stamp : ∀ p ∈ strip, Fine p f A) : Cheap slope (paste c f) A :=
  (hf.hue c).cheap (hf.smooth c)
    (fun p hp => (stamp p hp).congr (Eventually.mono (strip_nhds hp)
      (fun _ hx => hf.stamp c hx)))
    (fun _ hy => (CoAt.zero.mono hA).congr (hf.empty c hy))

end

theorem wash : Wash slope where
  fixed := slope_fixed
  cheap :=
    slope_fixed.hue.cheap slope_regular (fun _ => slope_fine)
      (fun y hy => co_change (slope_dry hy) ((Striped.wash.cheap.co y).congr (slope_dry hy)))
  vertical := (slope_fixed.cd slope_regular dy).hue.cheap
    (slope_regular.cd uniqueDiffOn_univ dy)
    (fun _ hp => target_fine slope_regular hp (slope_fine hp) (by rw [one_mul]; exact slope_q hp)
      norm_dy.le)
    (fun y hy => co_change (slope_dry hy)
      ((Striped.wash.vertical.co y).congr ((eventually_eventually_nhds.mpr (slope_dry hy)).mono
        fun _ e => dirDerivWithin_congr_near e dy)))

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
