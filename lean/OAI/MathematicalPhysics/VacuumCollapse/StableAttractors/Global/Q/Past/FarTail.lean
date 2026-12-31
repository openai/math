module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past.FarCompact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Match
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Scale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CNear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharRectangle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Long past rectangles ([V] Q4.5)

Comparing scaled rectangles to Schwarzschild, the quadratic face
discrepancies give quadratic control throughout. We then glue all
available rectangles to get the reference DN state.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open DN Radiation

/-! ## Twin tools -/

section

variable {E F P ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : ℋ P} {x : ℋ E} {p₀ : P} {x₀ : E} {ε : ℋ ℝ} {k : ℕ}

/-- Uniform regularity in the active variables by regularity with parameters. -/
lemma freeze (G : P × E → F) (hp : Cv p p₀) (hx : Cv x x₀)
    (hf : CAt (k + 1 : ℕ) G (p₀, x₀)) :
    Twin k ε (fun z => G (p, z)) (fun z => G (p, z)) x x :=
  ((Twin.const (Close.refl hp)).prod (Twin.id (Close.refl hx))).smooth G
    (hp.prodMk_nhds hx) hf

lemma freeze_small (G : P × E → F) (he : Cv ε 0) (hp : Cv p p₀) (hx : Cv x x₀)
    (hf : CAt (k + 1 : ℕ) G (p₀, x₀)) :
    OB k (fun z => ε • G (p, z)) x ε := by
  have hc : Close ε ε 0 := Close.of_error cv_const he (by
    simp only [sub_zero]
    exact Gauge.Dom.refl)
  have h := ((Twin.const hc).prod (freeze G hp hx hf)).smooth_all
    (fun q : ℝ × F => q.1 • q.2) (fun _ => contDiffAt_fst.smul contDiffAt_snd)
  simpa only [zero_smul, sub_zero] using h.error

/-- Replace left twin by a function agreeing even on a one-sided neighborhood. -/
lemma twin_replace {f g w : ℋ (E → F)} {y : ℋ E}
    (h : Twin k ε f g x y) (hw : Ev (CAt k w x)) (s : ℋ (Set E))
    (hx : Ev (x ∈ closure (interior s))) (he : Ev (f =ᶠ[𝓝[s] x] w)) :
    Twin k ε w g x y := by
  refine ⟨hw, h.reg', fun l hl => (h.jet l hl).congr ?_ (Ev.all rfl)⟩
  evt [hw, hx, he, h.reg] with hw hx he hf
  exact pds_eq_boundary hx he l (hf.lower (by exact_mod_cast hl))
    (hw.lower (by exact_mod_cast hl))

end

/-! ## PDE comparison -/

section

variable {M R y : ℝ} {v : DN.Field} {D : ℋ ℝ} {x : ℋ Shell} {x₀ : Shell}

lemma large_window (hr : 0 < R) (hd : Follows D atTop) : Ev (Window R D) := by
  evt [hd.ev (eventually_ge_atTop (8 / R))] with h
  refine ⟨hr, (div_pos (by norm_num) hr).trans_le h, ?_⟩
  rw [neg_mul, neg_le_neg_iff]
  exact (div_le_iff₀' hr).mp h

lemma inv_cv (hd : Follows D atTop) : Cv (D⁻¹) 0 := tendsto_inv_atTop_zero.comp hd

lemma div_cv (hd : Follows D atTop) (a : ℝ) : Cv (a / D) 0 :=
  hd.const_div_atTop a

lemma quad_cv (hd : Follows D atTop) : Cv ((D⁻¹) ^ 2) 0 := by
  simpa using (inv_cv hd).pow 2

lemma compact_box : IsCompact (box (-R) 0 R) := isCompact_Icc.prod isCompact_Icc

lemma rect_cv (h : Ev (Window R D)) (hx : Ev (x ∈ tube (chartRect R D).region)) :
    ∃ x₀ ∈ tube (box (-R) 0 R), Cv x x₀ :=
  exists_cv_mem (isCompact_tube compact_box) (by
    evt [h, hx]
    exact tube_mono h.subset hx)

lemma ok_past {p : Plane} (hu : p.1 ≤ 0) (hy : 0 ≤ p.2) : Schwarz.Ok (0, p) :=
  Schwarz.ok_flat ((mul_nonpos_of_nonpos_of_nonneg hu hy).trans_lt (by norm_num))

lemma schwarz_sat (M) (h : Ev (Window R D)) (hd : Follows D atTop) :
    Ev (∀ x ∈ tube (chartRect R D).region, Sat (Schwarz.field (M / D)) x) := by
  rw [Ev.forall_iff]
  intro x
  rw [Ev.imp_iff]
  intro hx
  obtain ⟨x₀, hx₀, hc⟩ := rect_cv h hx
  have hok := ok_past hx₀.1.1.2 hx₀.1.2.1
  have ho := Cv.ev ((div_cv hd M).prodMk_nhds (hc.post continuousAt_fst)) hok.local_ok
  evt [ho]
  exact Schwarz.field_sat ho

lemma schwarz_ob (M k) (hd : Follows D atTop) (hx : Cv x x₀) (ho : Schwarz.Ok (0, x₀.1)) :
    OB (k : ℕ) (Schwarz.field (M / D)) x 1 :=
  (freeze (k := k) (ε := 1) (fun p : ℝ × Shell => Schwarz.state (p.1, p.2.1))
    (div_cv hd M) hx
    ((ho.reg_state.comp (f := fun p : ℝ × Shell => (p.1, p.2.1)) (0, x₀)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).of_le (WithTop.coe_le_coe.mpr le_top))).ob

def Compared (R : ℝ) (D : ℋ ℝ) (M : ℝ) (p : ℋ DN.Field) : Prop :=
  ∀ x : ℋ Shell, Ev (x ∈ tube (chartRect R D).region) →
    Twin 4000 ((D⁻¹) ^ 2) p (Schwarz.field (M / D)) x x

/-- Arbitrarily long tails, now of width a specified multiple of the inverse scale,
with quadratic Schwarzschild approximation. -/
theorem Seed.compare (hv : Seed v y M) (hr : 0 < R) (hd : Follows D atTop) :
    ∃ p : ℋ DN.Field,
      Ev (Window R D ∧ Radial p ∧
        Tail v M (rescale D⁻¹ p) ((-R) * D) (R / D)) ∧
      Compared R D M p := by
  have h := large_window hr hd
  have hy := (div_cv hd R).ev (ge_mem_nhds hv.pos)
  -- Choose a skinny tail to provide the incoming face.
  have hex : Ev (∃ w z, Tail v M w ((-R) * D) z) := by
    evt [h]
    exact hv.long h.start
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp hex
  obtain ⟨z, ht⟩ := Ev.exists_iff.mp hw
  obtain ⟨C, hC⟩ := (compact_box (R := R)).isBounded.exists_norm_le
  have hok := h.mono fun h => h.ok
  have hb : Ev (∀ p ∈ (chartRect R D).region, ‖p‖ ≤ C) := by
    evt [h]
    exact fun p hp => hC p (h.subset hp)
  have hf : Ev (Faces (chartRect R D) (rescale D v) (rescale D w)) := by
    evt [h, hy, ht]
    exact h.faces hv hy ht
  have hδ : Char.Small ((D⁻¹) ^ 2) := by
    refine ⟨?_, fun _ ha => (quad_cv hd).ev (gt_mem_nhds ha)⟩
    evt [h]
    exact pow_pos (inv_pos.mpr h.Dpos) _
  have refob (k : ℕ) (x : ℋ Shell) (hx : Ev (x ∈ tube (chartRect R D).region)) :
      OB k (Schwarz.field (M / D)) x 1 := by
    obtain ⟨_, hx₀, hc⟩ := rect_cv h hx
    exact schwarz_ob M k hd hc (ok_past hx₀.1.1.2 hx₀.1.2.1)
  -- PDE comparison. The face representatives use the regular quotients from Compact.
  refine Exists.elim (exists_on_compare (k := 4000) hok hb hf hδ (by decide)
    (schwarz_sat M h hd) (refob _)
    (a := fun x => D⁻¹ ^ 2 • outQ v M (D⁻¹, x))
    (b := fun x => D⁻¹ ^ 2 • inQ v (D⁻¹, x)) ?_ ?_ ?_ ?_) ?_
  · evt [h]
    exact fun _ hx => h.out_scaled hv hx
  · evt [h, ht]
    exact fun _ hx => h.in_scaled ht hx
  · intro x hx
    obtain ⟨_, hx₀, hc⟩ := rect_cv h (x := x) (hx.mono fun hx => ⟨hx.1.1, hx.2⟩)
    exact freeze_small _ (quad_cv hd) (inv_cv hd) hc
      ((hv.reg_outQ hx₀.2).lower (by decide))
  · intro x hx
    obtain ⟨_, hx₀, hc⟩ := rect_cv h (x := x) (hx.mono fun hx => ⟨hx.1.1, hx.2⟩)
    exact freeze_small _ (quad_cv hd) (inv_cv hd) hc
      ((hv.reg_inQ hx₀.2).lower (by decide))
  · rintro p ⟨hp, herr⟩
    refine ⟨p, ?_, fun x hx =>
      Twin.of_error (quad_cv hd) (refob _ x hx) (herr x hx)⟩
    evt [h, ht, hp]
    exact ⟨h, hp.2 (Schwarz.radial_field _), h.unscale hv ht hp.1⟩

end

/-! ## Gluing -/

/-- Relative interior (in `y ≥ 0`). -/
def inside (a b y : ℝ) : Set Plane := Ioo a b ×ˢ Ico 0 y

variable {a b y : ℝ}

lemma inside_sub : inside a b y ⊆ box a b y :=
  Set.prod_mono Ioo_subset_Icc_self Ico_subset_Icc_self

lemma inside_dense (hab : a < b) (hy : 0 < y) :
    inside a b y ⊆ closure (interior (inside a b y)) := by
  simp only [inside, interior_prod_eq, interior_Ioo, interior_Ico, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hy.ne]
  exact inside_sub

lemma inside_rel {p} (hp : p ∈ inside a b y) :
    ∀ᶠ q in 𝓝 p, 0 ≤ q.2 → q ∈ inside a b y := by
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hp.1),
    continuous_snd.continuousAt.eventually (gt_mem_nhds hp.2.2)] with q hu hy
  exact fun h0 => ⟨hu, h0, hy⟩

structure Domain (s : Set Plane) (V : DN.Field) : Prop where
  region : Region s
  rel {p} : p ∈ s → ∀ᶠ q in 𝓝 p, 0 ≤ q.2 → q ∈ s
  sol : Sol 4000 V s
  radial : Radial V
  gauge {x} : x ∈ tube s → x.1.2 = 0 → DN.Gauge x.1.1 (V x)

def Contains (s : Set Plane) (V w : DN.Field) (a b y : ℝ) : Prop :=
  inside a b y ⊆ s ∧ EqOn V w (tube (inside a b y))

/-- Glue a compatible family of patches. -/
private theorem glue (P : DN.Field → ℝ → ℝ → ℝ → Prop)
    (patch : ∀ {w a b y}, P w a b y → Patch 4000 w a b y ∧ b < 0)
    (compat : ∀ {w w' a b y c d z x}, P w a b y → P w' c d z →
      x ∈ tube (box a b y) → x ∈ tube (box c d z) → w x = w' x) :
    ∃ s V, Domain s V ∧ ∀ {w a b y}, P w a b y → Contains s V w a b y := by
  let s : Set Plane := {p | ∃ w a b y, P w a b y ∧ p ∈ inside a b y}
  have sub {w a b y} (hw : P w a b y) : inside a b y ⊆ s :=
    fun _ hp => ⟨_, _, _, _, hw, hp⟩
  have region : Region s := by
    constructor
    · rintro p ⟨w, a, b, y, hw, hp⟩
      have h := (patch hw).1
      exact closure_mono (interior_mono (sub hw)) (inside_dense h.lt h.pos hp)
    · rintro p ⟨w, a, b, y, hw, hp⟩
      exact ⟨hp.1.2.trans (patch hw).2, hp.2.1⟩
  -- Pointwise gluing: can always pick a value giving agreement on every patch through x.
  let good (x : Shell) (z : State) :=
    ∀ {w a b y}, P w a b y → x ∈ tube (inside a b y) → w x = z
  let f (x : Shell) := Classical.epsilon (good x)
  have eqf {w a b y} (hw : P w a b y) : EqOn w f (tube (inside a b y)) := by
    intro x hx
    have hg : good x (w x) := fun hw' hx' =>
      compat hw' hw (tube_mono inside_sub hx') (tube_mono inside_sub hx)
    exact Classical.epsilon_spec (p := good x) ⟨_, hg⟩ hw hx

  -- Local regularity gives one ambient extension; radialize.
  have near : CNear 4000 f (tube s) := by
    rintro x ⟨⟨w, a, b, y, hw, hx⟩, _⟩
    have hi : ∀ᶠ z in 𝓝[tube s] x, z ∈ tube (inside a b y) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [continuous_fst.continuousAt.eventually (inside_rel hx)] with z h hz
      exact ⟨h (region.2 _ hz.1).2, hz.2⟩
    exact ⟨w, hi.mono (fun _ hz => eqf hw hz), hi.mono (fun _ hz =>
      (patch hw).1.smooth _ (tube_mono inside_sub hz))⟩
  obtain ⟨g, eqg, regg⟩ := near.extension
  let V := radial g
  have reg : COn 4000 V (tube s) := regg.radial
  have eq {w a b y} (hw : P w a b y) : EqOn V w (tube (inside a b y)) :=
    fun _ hx => (radial_eq hx.2).trans
      ((eqg (tube_mono (sub hw) hx)).trans (eqf hw hx).symm)
  -- Solution transfers locally since the traces agree.
  refine ⟨s, V, ⟨region, ?_, ⟨reg, ?_⟩, radial_radial g, ?_⟩, fun hw => ⟨sub hw, eq hw⟩⟩
  · rintro p ⟨w, a, b, y, hw, hp⟩
    exact (inside_rel hp).mono fun _ h h0 => sub hw (h h0)
  · rintro x ⟨⟨w, a, b, y, hw, hx⟩, hg⟩
    have h := (patch hw).1
    exact (perfect_congr (inside_dense h.lt h.pos)
      (fun _ hz => (reg _ (tube_mono (sub hw) hz)).lower (by decide))
      (fun _ hz => h.reg1 (tube_mono inside_sub hz)) (eq hw) ⟨hx, hg⟩).mpr
        (h.perfect _ (tube_mono inside_sub ⟨hx, hg⟩))
  · rintro x ⟨⟨w, a, b, y, hw, hx⟩, hg⟩ h0
    rw [eq hw ⟨hx, hg⟩]
    exact (patch hw).1.gauge ⟨⟨(inside_sub hx).1, h0⟩, hg⟩

variable {M : ℝ} {v : DN.Field} {s : Set Plane} {V : DN.Field}

def AllTails (s : Set Plane) (V v : DN.Field) (M : ℝ) : Prop :=
  ∀ {w d z}, Tail v M w d z → Contains s V w d (-7) z

private inductive Piece (v₀ : DN.Field) (a b y₀ : ℝ) (v : DN.Field) (y M : ℝ) :
    DN.Field → ℝ → ℝ → ℝ → Prop where
  | collar : Piece v₀ a b y₀ v y M v₀ a b y₀
  | compact : Piece v₀ a b y₀ v y M v (-8) b y
  | tail {w d z} (h : Tail v M w d z) : Piece v₀ a b y₀ v y M w d (-7) z

/-- Glue trimmed collar, compact solution and *all* tails. -/
private theorem glue_tail {v₀ : DN.Field} {y₀ : ℝ}
    (h₀ : Patch 45000 v₀ a b y₀) (ha : -7 < a) (hb : b < 0)
    (h : Patch 18000 v (-8) b y) (seed : Seed v y M)
    (he : EqOn v v₀ (tube (box a b y))) :
    ∃ s V, Domain s V ∧ AllTails s V v M ∧ Contains s V v (-8) b y ∧
      Contains s V v₀ a b y₀ := by
  have sep {x d z} (h1 : x ∈ tube (box a b y₀)) (h2 : x ∈ tube (box d (-7) z)) : False :=
    ha.not_ge (h1.1.1.1.trans h2.1.1.2)
  have pair {x} (h1 : x ∈ tube (box a b y₀)) (h2 : x ∈ tube (box (-8) b y)) : v x = v₀ x :=
    he ⟨⟨h1.1.1, h2.1.2⟩, h1.2⟩
  have matchTail {w d z x} (hw : Tail v M w d z) (h1 : x ∈ tube (box (-8) b y))
      (h2 : x ∈ tube (box d (-7) z)) : v x = w x :=
    seed.tail.compat hw ⟨⟨⟨h1.1.1.1, h2.1.1.2⟩, h1.1.2⟩, h1.2⟩ h2
  refine Exists.elim (glue (Piece v₀ a b y₀ v y M) ?_ ?_) ?_
  · rintro w d e z (_ | _ | ⟨hw⟩)
    · exact ⟨h₀.lower (by decide) (by decide), hb⟩
    · exact ⟨h.lower (by decide) (by decide), hb⟩
    · exact ⟨hw.toPatch, by norm_num⟩
  · rintro w w' d e z d' e' z' x (_ | _ | ⟨hw⟩) (_ | _ | ⟨hw'⟩) hx hx'
    · rfl
    · exact (pair hx hx').symm
    · exact (sep hx hx').elim
    · exact pair hx' hx
    · rfl
    · exact matchTail hw' hx hx'
    · exact (sep hx' hx).elim
    · exact (matchTail hw hx' hx).symm
    · exact hw.compat hw' hx hx'
  · rintro s ⟨V, hV, eq⟩
    exact ⟨s, V, hV, fun hw => eq (.tail hw), eq .compact, eq .collar⟩

/-! ## Zoom asymptotics -/

private lemma Window.interior {R D : ℝ} (h : Window R D) {p}
    (hp : p ∈ inside (-R) (-7 / D) R) :
    zoomPlane D p ∈ inside ((-R) * D) (-7) (R / D) :=
  ⟨⟨by rw [mul_comm]; exact (mul_lt_mul_iff_right₀ h.Dpos).mpr hp.1.1,
    (lt_div_iff₀' h.Dpos).mp hp.1.2⟩,
    div_nonneg hp.2.1 h.Dpos.le, (div_lt_div_iff_of_pos_right h.Dpos).mpr hp.2.2⟩

/-- Agreement extended in the radial (quaternion) variable. -/
private lemma Window.rad_eq {R D : ℝ} (h : Window R D) {p : DN.Field} (hp : Radial p)
    (hv : Radial V)
    (hc : Contains s V (rescale D⁻¹ p) ((-R) * D) (-7) (R / D)) :
    EqOn p (rescale D V) (inside (-R) (-7 / D) R ×ˢ {0}ᶜ) := by
  have einv : rescale D (rescale D⁻¹ p) = p := by
    rw [rescale_mul, mul_inv_cancel₀ h.Dpos.ne', rescale_one]
  intro x hx
  rw [← hp.rad, ← (rescale_radial _ hv).rad x, ← einv]
  exact congrArg (scale D) (hc.2.symm ⟨h.interior hx.1, (rad_mem hx.1 hx.2).2⟩)

/-- Quadratic asymptotics throughout compact ranges of `u < 0`, `y ≥ 0` after zoom. -/
def Asymptotic (s : Set Plane) (V : DN.Field) (M : ℝ) : Prop :=
  ∀ {D : ℋ ℝ} {x : ℋ Shell} {x₀ : Shell},
    Follows D atTop → Cv x x₀ → x₀.1.1 < 0 → Ev (0 ≤ x.1.2 ∧ ‖x.2‖ = 1) →
    Ev (zoomShell D x ∈ tube s) ∧
      Twin 4000 ((D⁻¹) ^ 2) (rescale D V) (Schwarz.field (M / D)) x x

/-- The glued solution has these asymptotics. -/
theorem AllTails.asymptotic (ha : AllTails s V v M) (h : Domain s V) (seed : Seed v y M) :
    Asymptotic s V M := by
  intro D x x₀ hd hc h0 hx
  have hcu : Cv x.1.1 x₀.1.1 := hc.post continuousAt_fst.fst
  have hcy : Cv x.1.2 x₀.1.2 := hc.post continuousAt_fst.snd
  -- Choose R large enough that x₀ is strictly inside the limiting window in u
  -- and away from its upper boundary in y.
  obtain ⟨R, hR⟩ := exists_gt (max (-x₀.1.1) x₀.1.2)
  obtain ⟨hru, hry⟩ := max_lt_iff.mp hR
  have hi : Ev (x ∈ tube (inside (-R) (-7 / D) R)) := by
    have hlo := hcu.ev (lt_mem_nhds (neg_lt.mp hru))
    evt [hlo, hcu.eventually_lt (div_cv hd (-7)) h0, hcy.ev (gt_mem_nhds hry), hx]
      with hlo hhi hy hx
    exact ⟨⟨⟨hlo, hhi⟩, hx.1, hy⟩, hx.2⟩
  obtain ⟨p, hp, hcmp⟩ := seed.compare ((neg_pos.mpr h0).trans hru) hd
  have hz : Ev (zoomShell D x ∈ tube s) := by
    evt [hp, hi]
    exact ⟨(ha hp.2.2).1 (hp.1.interior hi.1), hi.2⟩
  have hm : Ev (x ∈ tube (chartRect R D).region) := by
    evt [hp, hi]
    rw [hp.1.region_eq]
    exact tube_mono inside_sub hi
  -- Transfer estimates since jets agree (both fields radial).
  refine ⟨hz, twin_replace (hcmp x hm) ?_ (inside (-R) (-7 / D) R ×ˢ {0}ᶜ) ?_ ?_⟩
  · evt [hz]
    exact cAt_rescale (h.sol.smooth _ hz)
  · evt [hp, hi]
    rw [interior_prod_eq, isClosed_singleton.isOpen_compl.interior_eq, closure_prod_eq]
    exact ⟨inside_dense hp.1.clt hp.1.Rpos hi.1, subset_closure
      (show x.2 ≠ 0 by simpa using (show ‖x.2‖ ≠ 0 from hi.2.symm ▸ one_ne_zero))⟩
  · evt [hp]
    exact (hp.1.rad_eq hp.2.1 h.radial (ha hp.2.2)).eventuallyEq_nhdsWithin

/-! ## Coverage and reference DN state -/

theorem AllTails.cover (ha : AllTails s V v M) (seed : Seed v y M) :
    ∀ᶠ D : ℝ in atTop, inside ((-10) * D) (-7) (10 / D) ⊆ s := by
  apply eventually_of_follows
  intro D hd
  obtain ⟨p, hp, _⟩ := seed.compare (R := 10) (by norm_num) hd
  evt [hp]
  exact (ha hp.2.2).1

private lemma end_strip {T : ℝ} (hT : 10 < T)
    (ht : ∀ D : ℝ, T ≤ D → inside ((-10) * D) (-7) (10 / D) ⊆ s)
    {p : Plane} (hu : p.1 ≤ -T) (hy : -p.1 * p.2 ∈ Icc 0 6) : p ∈ s := by
  have hd : T ≤ -p.1 := le_neg.mpr hu
  have hd0 : 0 < -p.1 := by linarith only [hd, hT]
  exact ht _ hd ⟨⟨by linarith only [hd0], by linarith only [hd, hT]⟩,
    nonneg_of_mul_nonneg_right hy.1 hd0, (lt_div_iff₀' hd0).mpr (hy.2.trans_lt (by norm_num))⟩

private lemma strip {T w r : ℝ} (hT : 10 < T)
    (ht : ∀ D : ℝ, T ≤ D → inside ((-10) * D) (-7) (10 / D) ⊆ s)
    (hc : inside (-8) (-1 + r) y ⊆ s)
    (hw : w < 1 / 2) (hr : w < r) (hy : w < y / 2) (ht' : w < (10 / T) / 2)
    {p : Plane} (hu : p.1 ≤ -1 + w) (hp : -p.1 * p.2 ∈ Icc 0 w) : p ∈ s := by
  rcases le_total p.1 (-T) with hh | hh
  · exact end_strip hT ht hh ⟨hp.1, hp.2.trans (by linarith only [hw])⟩
  have hd : 1 / 2 ≤ -p.1 := by linarith only [hu, hw]
  have hy0 := nonneg_of_mul_nonneg_right hp.1 (one_half_pos.trans_le hd)
  have hy' : p.2 / 2 ≤ w := by
    rw [show p.2 / 2 = 1 / 2 * p.2 by ring]
    exact (mul_le_mul_of_nonneg_right hd hy0).trans hp.2
  rcases lt_or_ge p.1 (-7) with hl | hl
  · exact ht T le_rfl ⟨⟨by linarith only [hh, hT], hl⟩, hy0,
      (div_lt_div_iff_of_pos_right zero_lt_two).mp (hy'.trans_lt ht')⟩
  · exact hc ⟨⟨by linarith only [hl], hu.trans_lt (add_lt_add_right hr _)⟩, hy0,
      (div_lt_div_iff_of_pos_right zero_lt_two).mp (hy'.trans_lt hy)⟩

/-- Reference state over a domain `s` (for flexibility) covering the desired region
of width `w` and start `T`. -/
structure World (s : Set Plane) (V : DN.Field) (w T M : ℝ) : Prop extends Domain s V where
  width_pos : 0 < w
  width_lt : w < 1 / 2
  start_gt : 1 < T
  mass_pos : 0 < M
  covers : Exterior.region w T ⊆ s
  asym : Asymptotic s V M

theorem reference_world {r : ℝ} (r_pos : 0 < r) (r_lt : r < 1)
    {v₀ : DN.Field} (h₀ : Patch 45000 v₀ (-1 - r) (-1 + r) (1 + r)) :
    ∃ s V w T M, World s V w T M ∧ w ≤ r ∧ EqOn V v₀ (tube (Opt.band w)) := by
  let c := -1 - r / 2
  have hac : -1 - r < c := sub_lt_sub_left (half_lt_self r_pos) _
  have hcb : c < -1 + r := by unfold c; linarith only [r_pos]
  obtain ⟨M, hM, y, _, v, hv, seed, he⟩ := h₀.compact (by linarith only [r_lt]) hac hcb
  obtain ⟨s, V, h, ha, hc, hcol⟩ := glue_tail
    (h₀.restrict hac.le le_rfl le_rfl hcb h₀.pos)
    (by linarith only [r_lt, hac]) (by linarith only [r_lt]) hv seed he
  -- All scales from T give rectangles; take width small to cover the required strips.
  obtain ⟨T, ht'⟩ := eventually_atTop.mp ((eventually_gt_atTop 10).and (ha.cover seed))
  have hT := (ht' T le_rfl).1
  have ht := fun D hd => (ht' D hd).2
  have hmin : 0 < min (r / 2) (min (y / 2) ((10 / T) / 2)) := by
    have := hv.pos
    positivity
  obtain ⟨w, hw, hw'⟩ := exists_between hmin
  obtain ⟨wr, hwy⟩ := lt_min_iff.mp hw'
  obtain ⟨wy, wt⟩ := lt_min_iff.mp hwy
  have wh := wr.trans (div_lt_div_of_pos_right r_lt zero_lt_two)
  have wl := wr.trans (half_lt_self r_pos)
  have sub : Opt.band w ⊆ inside c (-1 + r) (1 + r) := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨(sub_lt_sub_left wr _).trans_le h1, h2.trans_lt (add_lt_add_right wl _)⟩,
      h3, h4.trans_lt (add_lt_add_right wl _)⟩
  refine ⟨s, V, w, T, M, ⟨h, hw, wh, by linarith only [hT], hM, ?_, ha.asymptotic h seed⟩,
    wl.le, hcol.2.mono (tube_mono sub)⟩
  rintro p ((hp | hp) | hp)
  · exact hcol.1 (sub hp)
  · exact strip hT ht hc.1 wh wl wy wt hp.1 hp.2
  · exact end_strip hT ht hp.1 hp.2

/-! ## Bounded zooms and metric interface -/

lemma closed_region (w T) : IsClosed (Exterior.region w T) :=
  ((isClosed_Icc.prod isClosed_Icc).union
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_Icc.preimage (continuous_fst.neg.mul continuous_snd)))).union
    ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_Icc.preimage (continuous_fst.neg.mul continuous_snd)))

lemma cv_or_top {D : ℋ ℝ} {a : ℝ} (hd : Ev (a ≤ D)) :
    (∃ d, a ≤ d ∧ Cv D d) ∨ Follows D atTop := by
  by_cases h : Follows D atTop
  · exact .inr h
  left
  rw [Follows, tendsto_atTop] at h
  obtain ⟨b, hb⟩ := not_forall.mp h
  have hx : Ev (D ∈ Icc a b) := by
    evt [hd, @Ev.not_iff (b ≤ D) |>.mpr hb] with h₁ h₂
    exact ⟨h₁, le_of_not_ge h₂⟩
  obtain ⟨d, hd', hc⟩ := exists_cv_mem isCompact_Icc hx
  exact ⟨d, hd'.1, hc⟩

lemma zoomShell_reg {d : ℝ} (hd : d ≠ 0) (p : Shell) :
    CAt ⊤ (fun q : ℝ × Shell => zoomShell q.1 q.2) (d, p) := by
  unfold CAt zoomShell zoomPlane
  fun_prop (disch := exact hd)

lemma scale_reg {d : ℝ} (hd : d ≠ 0) (p : State) :
    CAt ⊤ (fun q : ℝ × State => scale q.1 q.2) (d, p) :=
  have hp (n : ℤ) : CAt ⊤ (fun q : ℝ × State => q.1 ^ n) (d, p) := by
    cases n with
    | ofNat n => exact contDiffAt_fst.pow n
    | negSucc n => exact (contDiffAt_fst.pow (n + 1)).inv (pow_ne_zero _ hd)
  ContDiffAt.prodMk (contDiffAt_pi.mpr fun i =>
    (hp (-i.p)).mul
      (contDiffAt_pi.mp contDiffAt_snd.fst i))
    (contDiffAt_pi.mpr fun i =>
      (hp (-i.p)).mul
        (contDiffAt_pi.mp contDiffAt_snd.snd i))

lemma det_cont : Continuous det := by unfold det E; fun_prop

lemma rescale_reg {d : ℝ} (hd : d ≠ 0) {p : Shell} {k : ℕ∞}
    (hf : CAt k v (zoomShell d p)) :
    CAt k (fun q : ℝ × Shell => rescale q.1 v q.2) (d, p) :=
  have hb : CAt k (fun q : ℝ × Shell => (q.1, v (zoomShell q.1 q.2))) (d, p) :=
    contDiffAt_fst.prodMk (hf.comp (d, p) ((zoomShell_reg hd p).lower le_top))
  have hs := (scale_reg hd (v (zoomShell d p))).lower (show k ≤ ⊤ from le_top)
  hs.comp (f := fun q : ℝ × Shell => (q.1, v (zoomShell q.1 q.2))) (d, p) hb

lemma schwarz_cv (M) {D : ℋ ℝ} {x : ℋ Shell} {x₀ : Shell}
    (hd : Follows D atTop) (hc : Cv x x₀) (ho : Schwarz.Ok (0, x₀.1)) :
    Cv (Schwarz.field (M / D) x) (Schwarz.field 0 x₀) :=
  Cv.post ((div_cv hd M).prodMk_nhds (hc.post continuousAt_fst)) ho.reg_state.continuousAt

lemma schwarz_det {x : Shell} (ho : Schwarz.Ok (0, x.1)) : 0 < det (Schwarz.field 0 x) := by
  rw [Schwarz.field, Schwarz.det_eq]
  exact pow_pos ho.invR_pos _

variable {w T : ℝ}

namespace World

variable (h : World s V w T M)
include h

lemma bounded_Y {p} (hp : p ∈ Exterior.region w T) : -p.1 * p.2 ≤ 6 := by
  have hw := h.width_lt
  rcases hp with ((⟨hu, hy⟩ | hp) | hp)
  · calc
      _ ≤ 2 * 2 := mul_le_mul (by linarith only [hw, hu.1])
        (by linarith only [hw, hy.2]) hy.1 (by norm_num)
      _ ≤ 6 := by norm_num
  · exact hp.2.2.trans (by linarith only [hw])
  · exact hp.2.2

private lemma in_box {d : ℝ} {x : Shell} (hd : 0 < d)
    (hu : -x.1.1 ∈ Icc (1 / 2) 2) (hx : zoomShell d x ∈ tube (Exterior.region w T)) :
    x ∈ tube (box (-2) (-1 / 2) 12) := by
  have hp := (h.region.2 _ (h.covers hx.1)).2
  change 0 ≤ x.1.2 / d at hp
  rw [le_div_iff₀ hd, zero_mul] at hp
  have hle : (1 / 2) * x.1.2 ≤ 6 := calc
    _ ≤ -x.1.1 * x.1.2 := mul_le_mul_of_nonneg_right hu.1 hp
    _ = -(d * x.1.1) * (x.1.2 / d) := by field_simp
    _ ≤ 6 := h.bounded_Y hx.1
  exact ⟨⟨⟨neg_le.mp hu.2, by rw [neg_div]; exact le_neg.mp hu.1⟩,
    hp, by linarith only [hle]⟩, hx.2⟩

/-- Combined uniform zoom bounds. Either scale converges to a positive real, so this is
just regularity on a compact region; or scale → ∞ and we use Schwarzschild asymptotics. -/
theorem bounds {D : ℋ ℝ} {x : ℋ Shell}
    (hx : Ev (1 / 2 ≤ D ∧ -x.1.1 ∈ Icc (1 / 2) 2 ∧
      zoomShell D x ∈ tube (Exterior.region w T))) :
    OB 3000 (rescale D V) x 1 ∧ ∃ a : ℝ, 0 < a ∧ Ev (a ≤ det (rescale D V x)) := by
  have hb : Ev (x ∈ tube (box (-2) (-1 / 2) 12)) := by
    evt [hx]
    exact h.in_box (one_half_pos.trans_le hx.1) hx.2.1 hx.2.2
  obtain ⟨x₀, hx₀, hc⟩ := exists_cv_mem (isCompact_tube (isCompact_Icc.prod isCompact_Icc)) hb
  suffices OB 3000 (rescale D V) x 1 ∧
      ∃ z, Cv (rescale D V x) z ∧ 0 < det z by
    obtain ⟨hob, z, hcv, hz⟩ := this
    obtain ⟨a, ha, haz⟩ := exists_between hz
    exact ⟨hob, a, ha, (hcv.post det_cont.continuousAt).ev (le_mem_nhds haz)⟩
  rcases cv_or_top (hx.mono fun hx => hx.1) with ⟨d, hde, hd⟩ | hd
  · have hn := one_half_pos.trans_le hde
    have hzoom := Cv.post (hd.prodMk_nhds hc) (zoomShell_reg hn.ne' x₀).continuousAt
    have hz := tube_mono h.covers (hzoom.mem_closed (isClosed_tube (closed_region w T))
      (hx.mono fun hx => hx.2.2))
    have hv := h.sol.smooth _ hz
    have hr := rescale_reg hn.ne' hv
    have t := freeze (k := 3000) (ε := 1) (fun p => rescale p.1 V p.2) hd hc
      (hr.lower (by decide))
    have cv := Cv.post (hd.prodMk_nhds hc) hr.continuousAt
    exact ⟨t.ob, _, cv, ((h.sol.perfect _ hz).rescale hn (hv.lower (by decide))).inc.det_pos⟩
  · have hu := hx₀.1.1.2.trans_lt (by norm_num : (-1 : ℝ) / 2 < 0)
    have ho := ok_past hu.le hx₀.1.2.1
    have ht := (h.asym hd hc hu (hb.mono fun hb => ⟨hb.1.2.1, hb.2⟩)).2
    exact ⟨(ht.lower (m := 3000) (by decide)).ob, _,
      ht.val.left (schwarz_cv M hd hc ho), schwarz_det ho⟩

end World

structure MetricWorld (s : Set Plane) (V : DN.Field) (w T M : ℝ) (g : X 4 → Mat 4) : Prop
    extends World s V w T M where
  metrics : Matches V g s
  dn : Opt.DNOn 4000 g s

/-- From collar metric to reference state with metric. -/
theorem metric_world {r : ℝ} (r_pos : 0 < r) (r_lt : r < 1)
    {h : X 4 → Mat 4} (dn : Opt.DNOn 50000 h (Opt.band r))
    (normal : ∀ x ∈ base (Opt.band r), uncY x = 0 → Opt.Normal h x) :
    ∃ s V w T M g, MetricWorld s V w T M g ∧ w ≤ r ∧ EqOn g h (base (Opt.band w)) := by
  have ha : -1 - r < -1 := sub_lt_self _ r_pos
  have hb : -1 < -1 + r := lt_add_of_pos_right _ r_pos
  have hab := ha.trans hb
  have hy : 0 < 1 + r := by positivity
  have hs : Region (Opt.band r) :=
    ⟨box_dense hab hy, fun _ hp => ⟨hp.1.2.trans_lt (by linarith only [r_lt]), hp.2.1⟩⟩
  obtain ⟨v, hv, hm, hgau⟩ :=
    extract_gauge (n := 49990) hs rfl ⟨ha.le, hb.le⟩ (by decide) dn normal
  have hp : Patch 49990 v (-1 - r) (-1 + r) (1 + r) :=
    ⟨hv, by decide, hab, hy, fun hx => hgau _ (seg_sub hy hx) hx.1.2⟩
  obtain ⟨s, V, w, T, M, hworld, hw, he⟩ :=
    reference_world r_pos r_lt (hp.lower (by decide) (by decide))
  obtain ⟨g, hg, hgd⟩ := hworld.sol.existsMetric (by decide) hworld.region
  refine ⟨s, V, w, T, M, g, ⟨hworld, hg, hgd⟩, hw, ?_⟩
  have sub : Opt.band w ⊆ Opt.band r :=
    box_mono (sub_le_sub_left hw _) (add_le_add_right hw _) (add_le_add_right hw _)
  have sub' : Opt.band w ⊆ s := fun _ hp => hworld.covers (.inl (.inl hp))
  intro z hz
  obtain ⟨x, hx, rfl⟩ := surjOn_project (fun p hp => (hs.2 p (sub hp)).1) hz
  rw [hg x (tube_mono sub' hx), hm x (tube_mono sub hx), he hx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past
