module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagDiagonalCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieKernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWideRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Diagonal replacement for ties; evaluation of ray blocks

See ADS Xray.

1. `Cell`: verify `Snap` for the operator in the high variables.
   Here the exchange frequency `k` is low locally: `kR` for tile
   radius `R` is not very big (cf. `Board.slow`). With frequency
   normalized to the unit scale, we show the needed jet estimates
   for `tieAmp` by first measuring in smaller frequency increments
   `1/(kR)`, where the `bridge` factor behaves well by
   `Diagonal.Close`. Then apply the single-cell criterion and
   handle reflection in the two high variables.
2. `PairRun.source`: tie replacement estimate before the final
   frequency cut on the exchange leg. In the tall regime apply
   the pairing rule from `Scales` with the root algebra from
   `Algebra`; otherwise apply the slice bounds.
3. Apply Fubini to the emission from a frame. The pre-cut comparison
   then gives the comparison of ties and emissions, both in L² and
   tested against a field. See `Balanced`.
4. Conclude the evaluation of the blocks in the ray regime, using
   also the results of `Cube` and applying the estimates on the ray
   interactions via `Scales`. The result is `readAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow Ultra.VPrice.Fall

section

open Ultra Micro RM Years Action Matrix RayPrice Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

namespace Cell

/-! ## A local profile criterion -/

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
variable {A B D K : Hy ℝ}

abbrev Germ (A : Hy ℝ) (f : Hy (V 4 → E)) := AllJetAt .base A f 0

/-- Two nearby jets and cost of their difference. -/
structure Duo (D A : Hy ℝ) (f g : Hy (V 4 → E)) : Prop where
  fst : Germ A f
  snd : Germ A g
  diff : Germ (A * D) (f - g)

namespace Duo

variable {f g : Hy (V 4 → E)}

lemma congr {f' g' : Hy (V 4 → E)} (h : Duo D A f g)
    (s : Ev (f' =ᶠ[𝓝 0] f ∧ g' =ᶠ[𝓝 0] g)) : Duo D A f' g' :=
  ⟨h.fst.congr (s.mono (·.1)), h.snd.congr (s.mono (·.2)),
    h.diff.congr (s.mono fun h => h.1.sub h.2)⟩

lemma same (h : Germ A f) : Duo D A f f :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

lemma zero : Duo (E := E) D A 0 0 := same .zero

lemma bi (L : E →L[ℝ] F →L[ℝ] G) {a b : Hy (V 4 → F)}
    (h : Duo D A f g) (j : Duo D B a b) :
    Duo D (A * B) (fun x => L (f x) (a x)) (fun x => L (g x) (b x)) := by
  refine ⟨h.fst.bilinear L j.fst, h.snd.bilinear L j.snd, ?_⟩
  refine (((h.diff.bilinear L j.fst).mono ?_).add
    ((h.snd.bilinear L j.diff).mono ?_)).congr (.of_forall (.of_eq ?_))
  · exact .of_ev_eq (.of_forall (mul_right_comm ..))
  · simp only [mul_assoc]; exact .rfl
  funext x
  simp only [Pi.sub_apply, map_sub, _root_.sub_apply, sub_add_sub_cancel]

end Duo

lemma large_comp {n : ℕ} {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (h : JetAt .base n B g (f x)) (j : JetAt .base n K f x) (hk : Ev (1 ≤ K)) :
    JetAt .base n (B * K ^ n) (fun v => g (f v)) x := by
  refine JetAt.of_bound ?_ ((h.cd.and j.cd).mono fun ⟨hg, hf⟩ =>
    ⟨hg.comp _ hf, jnorm_comp hg hf⟩)
  refine .mul (.mul_left (.const _) h.bound) ?_
  exact (Budget.Bound.max (.of_le (.of_forall zero_le_one) hk) j.bound).pow n

def move (K : ℝ) (ξ u : V 4) : V 4 := ξ + K⁻¹ • u

lemma fleet {n : ℕ} {a : Hy (V 4 → E)} (hk : Ev (1 ≤ K)) (hb : A * K ^ n ≲ B)
    (hs : Ev (∀ ξ, wideRing ξ = 0 → a ξ = 0))
    (hg : ∀ ξ : Hy (V 4), ‖ξ‖ ≐ 1 → Germ A (fun u => a (move K ξ u))) :
    Fleet .base B n a := by
  intro ξ
  by_cases near : Ev (rad ξ ∈ Set.Icc (1 / 8) 6)
  · have hx : ‖ξ‖ ≐ 1 := by
      change Ev (1 / 8 ≤ rad ξ ∧ rad ξ ≤ 6) at near
      aprice [near, show Ev (‖ξ‖ ≤ rad ξ) from .of_forall (norm_le_rad _),
        show Ev (rad ξ ≤ Real.sqrt ↑(4 : ℕ) * ‖ξ‖) from .of_forall (rad_le _)]
    let g : Hy (V 4 → V 4) := fun ζ => K • (ζ - ξ)
    have j : JetAt .base n K g ξ := by
      refine (.sub (.id (Budget.bound_base.mpr hx.1)) (.const (Budget.bound_base.mpr hx.1))
        : JetAt .base n 1 _ _).const_smul (B := K) .rfl |>.mono ?_
      simp only [mul_one]; exact .rfl
    refine ((large_comp (f := g) ((hg ξ hx n).congr_point ?_) j hk).mono
      (.trans (Budget.bound_base.mpr hb) ?_)).congr ?_
    · exact .of_forall (by simp [g])
    · aprice [hx]
    filter_upwards [hk] with _ hk
    exact .of_forall fun ζ => by simp [g, move, inv_smul_smul₀ (by positivity : K ≠ 0)]
  refine JetAt.zero.congr ?_
  filter_upwards [hs, ev_not.mpr near] with _ hs hn
  filter_upwards [continuous_rad.continuousAt.eventually
    (isClosed_Icc.isOpen_compl.eventually_mem hn)] with ζ hζ
  refine hs ζ (?_)
  by_contra ne
  exact hζ (Set.Ioo_subset_Icc_self (wideRing_support ne))

/-- Increment-coordinate estimates give a `Profile`. Far
differences can be bounded by addition alone. -/
lemma profile [HPeriod] [LocalGeoAPI] {a : Hy (ESU → V 4 → E)} {n : ℕ} {R : Hy ℝ}
    (hr : Ev (0 < R)) (hk : Ev (1 ≤ K)) (hb : A * K ^ n ≲ B)
    (hs : Ev (∀ y ξ, wideRing ξ = 0 → a y ξ = 0))
    (hg : ∀ y z : Hy ESU, cdist y z ≺ R → ∀ ξ : Hy (V 4), ‖ξ‖ ≐ 1 →
      Duo (cdist y z / R) A (fun u => a y (move K ξ u)) (fun u => a z (move K ξ u))) :
    Profile .cyl .base B R⁻¹ n 1 a := by
  have fy (y : Hy ESU) : Fleet .base B n (a y) :=
    fleet hk hb (hs.mono fun h => h y) fun ξ hξ =>
      (hg y y (by simp only [cdist_self]; aprice [hr]) ξ hξ).fst
  refine ⟨fy, ?_, fun h => by omega, fun h => by omega⟩
  intro y z
  change Fleet .base (B * R⁻¹ * cdist y z) n _
  by_cases h : cdist y z ≺ R
  · exact fleet hk (by aprice [hb]) (hs.mono fun h ξ hr => by
      simp only [Pi.sub_apply, h _ _ hr, sub_self]) fun ξ hξ => (hg y z h ξ hξ).diff
  exact ((fy y).sub (fy z)).mono (by aprice [hr, h])

/-! ## Compact-symbol part -/

section

abbrev Triple := V 4 × Mat 4 4 × V 4

def smoothGram [TieSym] (v : Triple) :=
  wideRing v.2.2 • rayGram (sph.toSph v.1) v.2.1 v.2.2

lemma gramDuo [KitSym] [TieSym] [TieSymOK] {v w : Hy (V 4 → Triple)}
    (h : Duo D 1 v w) {q : S3} {ξ : V 4} (hx : ξ ≠ 0)
    (hy : Ultra.Near (𝓝 (q.1, 1, ξ)) (v 0))
    (hz : Ultra.Near (𝓝 (q.1, 1, ξ)) (w 0)) :
    Duo D 1 (fun u => smoothGram (v u)) (fun u => smoothGram (w u)) := by
  have sm : ContDiffAt ℝ ∞ smoothGram (q.1, 1, ξ) :=
    (wideRing_contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.smul
      ((Filter.Eventually.self_of_nhds TieSymOK.gram q ξ hx).1)
  exact ⟨h.fst.comp_left (.of_near sm hy), h.snd.comp_left (.of_near sm hz),
    AllJetAt.comp_sub_of_near h.diff h.fst h.snd sm hy hz⟩

def triple [StagePt] (y : ESU) (ξ : V 4) : Triple :=
  (y.2.val, bothSolder pump y, ξ)

lemma triple_gram [StagePt] [TieSym] (y : ESU) (ξ : V 4) :
    smoothGram (triple y ξ) = wideRing ξ • rayGram y.2 (bothSolder pump y) ξ := by
  simp only [triple, smoothGram, show sph.toSph y.2.val = y.2 from sph.toSph_incl _]

lemma freq_near {ξ : Hy (V 4)} (hx : ‖ξ‖ ≐ 1) :
    ∃ ζ, ζ ≠ 0 ∧ Ultra.Near (𝓝 ζ) ξ := by
  obtain ⟨C, hc⟩ := bound_one_iff.mp hx.1
  obtain ⟨ζ, h⟩ := exists_near_of_norm_le (hc.mono fun h => (le_abs_self _).trans h)
  refine ⟨ζ, ?_, h⟩
  rintro rfl
  have t := near_nhds_iff.mp h
  simp only [dist_zero_right] at t
  aprice [hx, t]

variable [Request] [Design] [Scene] [Stage] [StageCost] [StageDuo] [Kit] [ReflectionAPI]

lemma tiny (y : Hy ESU) : ‖bothSolder pump y - 1‖ ≺ 1 :=
  backdrop_actual.tiny y

lemma solderNear (y : Hy ESU) : Ultra.Near (𝓝 1) (bothSolder pump y) :=
  near_nhds_iff.mpr (by simp only [dist_eq_norm]; exact tiny y)

lemma gram [KitSym] [TieSym] [TieSymOK] {y z : Hy ESU} {ξ : Hy (V 4)}
    (hd : D ≺ 1) (hl : cdist y z ≲ D) (hk : Ev (1 ≤ K)) (hx : ‖ξ‖ ≐ 1) :
    Duo D 1 (fun u => smoothGram (triple y (move K ξ u)))
            (fun u => smoothGram (triple z (move K ξ u))) := by
  obtain ⟨ζ, hn, hζ⟩ := freq_near hx
  obtain ⟨q, h⟩ := exists_near_of_compactSpace y.2
  have self (y : Hy ESU) : Germ 1 (fun u => triple y (move K ξ u)) := by
    refine .prodMk (.const (Budget.bound_base.mpr (Joint.unit_snd y).1)) (.prodMk
      (.const ?_) (.add (.const (Budget.bound_base.mpr hx.1))
        (((.id (.const _) : Germ 1 _).const_smul (c := K⁻¹) .rfl).mono ?_)))
    · vgrow! [tiny y]
    · aprice [hk]
  have hs : dist y.2 z.2 ≲ D :=
    .trans (.of_le (.of_forall dist_nonneg) (.of_forall (le_max_right ..))) hl
  refine gramDuo (q := q) ⟨self y, self z, ?_⟩ hn ?_ ?_

  · change Germ _ (fun u => triple .. - triple ..)
    simp only [triple, Prod.mk_sub_mk, sub_self, one_mul]
    refine .prodMk (.const ?_) (.prodMk (.const ?_) .zero)
    · simp only [← dist_eq_norm, ← Subtype.dist_eq, Budget.bound_base]; exact hs
    · simp only [← dist_eq_norm, Budget.bound_base]; exact (solder_lip y z).trans hl
  · simp only [move, smul_zero, add_zero]
    exact (h.map continuous_subtype_val.continuousAt).prodMk ((solderNear y).prodMk hζ)
  · have hz : Ultra.Near (𝓝 q) z.2 :=
      h.trans_dist (near_zero_iff.mpr (by aprice [hs, hd]))
    simp only [move, smul_zero, add_zero]
    exact (hz.map continuous_subtype_val.continuousAt).prodMk ((solderNear z).prodMk hζ)

end

end Cell

/-! ## Local tie symbol -/

/-- Same event, but with no reflection. -/
def plain (e : Event) : Event := {e with flip := false}

/-- Exchange kernel size envelope at output point `x` (in the original
tile's coordinates, before any output reflection). -/
abbrev pot [Period] (e : Event) (x : ESU) : ℝ :=
  e.k ^ 3 * dye 8 e.R x e.tile.center

/-- Envelope with small loss. -/
abbrev purse [Period] (e : Event) (x : ESU) : ℝ :=
  pot e x * e.load ^ (0.0001 : ℝ)

variable [Request] [Design]

section
variable [Scene] {e : Hy Event}

lemma Board.shape (b : Board e) : Joint.Shape e.tile e.k :=
  ⟨b.one, b.freq, b.radius_le⟩

lemma Board.plain_board [Mosaic] [Pace] [SiteAPI] (b : Board e)
    (ht : Ev (e.tile ∈ tiles e.k)) :
    Board (plain e) := by
  obtain ⟨C, hc, h⟩ := SiteAPI.sites
  exact ⟨⟨C, hc, (h.and (b.one.and ht)).mono fun ⟨s, ho, ht⟩ =>
    s.2.1 (plain e) ho ht⟩, b.band, b.fine⟩

end

namespace Cell

variable {e : Hy Event}

variable {y z : Hy ESU}

section
variable [Scene] [Span]

lemma entry (b : Board e) (y z : Hy ESU) :
    Duo (cdist y z / e.R) e.fuse (fun _ => gate e y) (fun _ => gate e z) := by
  obtain ⟨C, _, h⟩ := b.site
  have v (x : Hy ESU) : ‖gate e x‖ ≲[.base] e.fuse := by
    aprice [b.slow_fuse, b.gate_size x]
  refine ⟨.const (v y), .const (v z), ?_⟩
  change Germ _ (fun _ => gate e y - gate e z)
  refine .const ?_
  aprice [show Ev (|gate e y - gate e z| ≤ C * e.fuse / e.R * cdist y z)
    from h.mono fun s => s.signed_lip y z]

lemma same_tile [LocalGeoAPI] (b : Board e) (hd : cdist y z ≲ e.R)
    (hg : ¬Ev (gate e y = 0 ∧ gate e z = 0)) :
    cdist y e.center ≲ e.R ∧ cdist z e.center ≲ e.R := by
  obtain ⟨_, _, h⟩ := b.site
  have hv : Ev (cdist y e.center ≤ cdist y z + 0.000001 * e.R ∧
      cdist z e.center ≤ cdist y z + 0.000001 * e.R) := by
    filter_upwards [h, ev_not.mpr hg] with _ s hg
    simp only [gate, mul_eq_zero, not_and_or, not_or] at hg
    rcases hg with hg | hg
    · refine ⟨(s.support hg.1).trans (le_add_of_nonneg_left (cdist_nonneg ..)), ?_⟩
      rw [cdist_comm y z]
      exact (cdist_triangle ..).trans (add_le_add le_rfl (s.support hg.1))
    · exact ⟨(cdist_triangle ..).trans (add_le_add le_rfl (s.support hg.1)),
        (s.support hg.1).trans (le_add_of_nonneg_left (cdist_nonneg ..))⟩
  have nn (w : Hy ESU) : Ev (0 ≤ cdist w e.center) := .of_forall (cdist_nonneg ..)
  price [nn y, nn z, hv, hd]

end

def part [Period] [StagePt] [TieSym] (e : Event) (x : ESU) (i : Ix.State)
    (y : ESU) (ξ : V 4) :=
  bridge e.tile e.k (bothSolder pump y) x y ξ i

/-- Local symbol in unit frequency coordinates (component i of
the tie). This uses `plain` here; the actual symbol, if the event has
a flip, will include reflection of y and rotation of ξ. -/
def normSym [Moment] [StagePt] [TieSym] [Horizon] (e : Event) (x : ESU) (i : Ix.State)
    (y : ESU) (ξ : V 4) :=
  gate (plain e) y • part e x i y ξ • smoothGram (triple y ξ)

section
variable [Scene] [Stage] [TieSym] [LocalGeoAPI] [StageCost] [StageDuo] [ReflectionAPI] [Kit]
variable [PhysicalBeamAPI]

lemma kernel_part (b : Board e) {ξ : Hy (V 4)} (hx : ‖ξ‖ ≐ 1)
    (hy : cdist y e.tile.center ≲ e.R) (hz : cdist z e.tile.center ≲ e.R)
    (x : Hy ESU) (i : Ix.State) :
    Duo (cdist y z / e.R) (pot e x * e.shift)
      (fun u => part e x i y (move e.shift ξ u))
      (fun u => part e x i z (move e.shift ξ u)) := by
  have wy := Joint.dye_transport 8 b.radius x hy
  have wz := Joint.dye_transport 8 b.radius x hz
  refine ⟨((b.shape.spray_jet 8 (tiny y) hx x y).apply i).jet.mono ?_,
    ((b.shape.spray_jet 8 (tiny z) hx x z).apply i).jet.mono ?_, ?_⟩
  · aprice [wy, b.freq]
  · aprice [wz, b.freq]
  · refine ((b.shape.spray_diff 8 (tiny y) (tiny z) hx hx x y z).apply i).jet.mono ?_
    simp only [sub_self, norm_zero, ← dist_eq_norm]
    aprice [wy, wz, b.radius, b.one, solder_lip y z]

variable [Span] [KitSym] [TieSymOK]

/-- Profile after normalizing the frequency in each factor. -/
lemma ready (b : Board e) (b' : Board (plain e)) (x : Hy ESU) (i : Ix.State) :
    Profile .cyl .base (purse e x) e.R⁻¹ (128 + 32 + 64) 1 (normSym e x i) := by
  refine profile (A := e.fuse * (pot e x * e.shift * 1)) b.radius b.freq ?_ ?_ ?_
  · aprice [b.slow, b.slow_fuse, b.big, b.basic]
  · exact .of_forall fun _ _ h => by simp only [normSym, triple_gram, h, zero_smul, smul_zero]
  intro y z hd ξ hx
  by_cases hg : Ev (gate (plain e) y = 0 ∧ gate (plain e) z = 0)
  · refine Duo.zero.congr (hg.mono fun h => ?_)
    simp only [normSym, h, zero_smul]
    exact ⟨.rfl, .rfl⟩
  obtain ⟨hy, hz⟩ := same_tile b' hd.bound hg
  exact (entry b' y z).bi (ContinuousLinearMap.lsmul ℝ ℝ)
    ((kernel_part b hx hy hz x i).bi (ContinuousLinearMap.lsmul ℝ ℂ)
      (gram (by aprice [hd, b.radius]) (by aprice [b.radius_le, b.radius]) b.freq hx))

variable [BeamAPI]

omit [PhysicalBeamAPI] [Span] [KitSym] [TieSymOK] [LocalGeoAPI] in
lemma agrees (b : Board e) : Ev (Agrees e) :=
  ev_agrees tiny e (b.shape.cap.a_pos.and b.shape.cap.a_le)

lemma ready_expand (b : Board e) (b' : Board (plain e))
    {p : Hy ℝ} (hp : Ev (0 < p)) (x : Hy ESU) (i : Ix.State) :
    Profile .cyl .base (purse e x) e.R⁻¹ (128 + 32 + 64) 1
      (expand p (page (plain e) p x i)) := by
  refine (ready b b' x i).congr ?_
  suffices h : Ev (∀ y ξ, normSym e x i y ξ = tieAmp e.tile e.k p x y (p • ξ) i)
    from h.mono fun h => funext fun y => funext (h y)
  refine ev_forall.mpr fun y => ?_
  filter_upwards [hp, (solderNear y).ev TieSymOK.gram, agrees b] with _ hp g s ξ
  simp only [normSym, part, triple_gram, tieAmp, inv_smul_smul₀ hp.ne']
  rw [smul_comm _ (wideRing _), ← mul_smul]
  by_cases hz : ξ = 0
  · rw [hz, smul_zero]; rfl
  · rw [s x y ξ hz _ hp.ne', (g _ _ hz).2 p hp, Real.rpow_zero, one_smul]
    rfl

end

/-! ## Kernel identification and the Snap estimates -/

section
variable [Moment] [StagePt] [TieSym] [Horizon]

def pageKernel (e : Event) (p : ℝ) (x : ESU) (i : Ix.State) (y z : ESU) :=
  tieKernel e.tile e.k p x (e.turn y) (e.turn z) i

def pageOp (e : Event) (p : ℝ) (x : ESU) (i : Ix.State) :=
  kernelOp .cyl (pageKernel e p x i)

lemma local_eq (e : Event) {p : ℝ} (hp : p ≠ 0) (x : ESU) (i : Ix.State) :
    cellKernel .cyl e.tile.chart meshCap meshCap
      (fun y ξ => expand p (page (plain e) p x i) y (p⁻¹ • ξ)) =
    pageKernel (plain e) p x i := by
  have curtain (y : ESU) : e.tile.curtain y =
      e.tile.chart.weight meshCap y / e.tile.chart.half (e.tile.chart.focus y) := by
    simp only [Tile.curtain, Patch.weight, Patch.pushFn]
    split <;> simp
  simp only [expand, smul_inv_smul₀ hp]
  funext y z
  change _ = tieKernel e.tile e.k p x y z i
  rw [cellKernel, tieKernel, curtain, curtain]
  rfl

lemma inside [LocalGeoAPI] {e : Event} (h : e.tile.Shape e.k)
    {y : ESU} (hy : e.tile.chart.weight meshCap y ≠ 1)
    (p : ℝ) (x : ESU) (i : Ix.State) :
    expand p (page (plain e) p x i) y = 0 := by
  have hn : e.tile.bump y = 0 := by
    by_contra hn
    apply hy
    obtain ⟨v, f⟩ := h.chart y ((h.supp y hn).trans (by linarith only [h.hi]))
    rw [Patch.weight, ite_eq_left v, meshCap_eq_one (f.trans (by norm_num))]
  funext ξ
  change tieAmp e.tile e.k p x y (p • ξ) i = 0
  simp only [tieAmp, Tile.weight, hn, mul_zero, zero_mul, zero_smul]

end

section
variable {I J : Type} [Fintype I] [Fintype J] [HPeriod]

/-- A snap statement for a given kernel. -/
def Done (A p r : Hy ℝ) (n : ℕ)
    (K : Hy (ESU → ESU → Matrix J I ℂ)) (a : Hy (FSym I J)) : Prop :=
  Snap .cyl .base A p r n 1 (kernelOp .cyl K) a ∧ Ev (kernel .cyl (kernelOp .cyl K) = K)

variable [SnapAPI] {A p r : Hy ℝ} {n : ℕ} {K : Hy (ESU → ESU → Matrix J I ℂ)} {a : Hy (FSym I J)}

omit [Request] [Design]

lemma Done.congr {K' : Hy (ESU → ESU → Matrix J I ℂ)} {a' : Hy (FSym I J)}
    (h : Done A p r n K a) (hs : Ev (K = K' ∧ a = a')) :
    Done A p r n K' a' := by
  refine ⟨h.1.congr (hs.mono fun h => congrArg (kernelOp .cyl) h.1) (hs.mono (·.2)), ?_⟩
  filter_upwards [hs, h.2] with _ hs hk
  rwa [← hs.1]

lemma Done.reflect (h : Done A p r (n + 32) K a) (g : SnapRange .base p r) :
    Done A p r n (fun y z => K (ESU.mirror y) (ESU.mirror z))
      (fun y ξ => a (ESU.mirror y) (Reflection.rot4 y.2 *ᵥ ξ)) := by
  refine Done.congr (h.1.reflect_cyl g .wall) (h.2.mono fun hk => ⟨?_, rfl⟩)
  rw [hk]
  rfl

end

variable [Scene] [Span] [Stage] [Kit] [KitSym] [TieSym]

/-- Snap and exact kernel identification in the high variables. -/
lemma done [LocalGeoAPI] [StageCost] [StageDuo] [ReflectionAPI]
    [BeamAPI] [PhysicalBeamAPI] [TieSymOK] [SnapAPI]
    (b : Board e) (b' : Board (plain e))
    {p : Hy ℝ} (hp : Ev (e.k ≤ p)) (x : Hy ESU) (i : Ix.State) :
    Done (purse e x) p e.R⁻¹ 128 (pageKernel e p x i) (expand p (page e p x i)) := by
  have g : SnapRange .base p e.R⁻¹ := by
    constructor <;> aprice [hp, b.basic]
  have h : Done (purse e x) p e.R⁻¹ (128 + 32) (pageKernel (plain e) p x i)
      (expand p (page (plain e) p x i)) := by
    refine Done.congr (Snap.of_cell (ready_expand b b' g.ppos x i) g e.tile.chart ?_) ?_
    · obtain ⟨_, _, hs⟩ := b.site
      exact hs.mono fun s _ hy => inside s.toShape hy ..
    · exact g.ppos.mono fun hp => ⟨local_eq e hp.ne' x i, rfl⟩
  by_cases f : Ev (e.flip = true)
  · refine (h.reflect g).congr (f.mono fun hf => ⟨?_, ?_⟩)
    · funext y z
      simp [pageKernel, plain, Event.turn, hf]
    · funext y ξ
      simp [expand, page, plain, Event.turn, turnFreq, hf, mulVec_smul]
  · refine Done.congr ⟨h.1.lower g.hp (by decide), h.2⟩ ((ev_not.mpr f).mono fun hf => ?_)
    have he : plain e = e := by
      rw [plain, ← show e.flip = false by simpa using hf]
    rw [he]
    exact ⟨rfl, rfl⟩

end Cell
end

section

open Ultra Micro RM Years Action Matrix RayPrice MeasureTheory Cell Gauge
open scoped Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Turning fields -/

section
variable [Period]

lemma turnMat_per (e : Event) : Per (turnMat e) := by
  intro y
  unfold turnMat
  split <;> rfl

structure Coherent : Prop where
  via : Continuous (fun y : ESU => viaStateMat .wall y.2)

variable [ReflectionAPI]

omit [Period] in
lemma Coherent.cont (h : Coherent) (e : Event) : Continuous (turnMat e) := by
  unfold turnMat
  split
  · exact h.via.comp (ReflectionAPI.map_smooth .wall).continuous
  · exact continuous_const

variable [MirrorOK] [BaseAPI]

lemma Coherent.turned (h : Coherent) (e : Event) {v : RawField} (hv : Lit v) :
    Lit (e.turnRaw v) ∧
    ∀ y, toFn (e.turnRaw v) (e.turn y) = turnMat e y *ᵥ toFn v y := by
  unfold Event.turnRaw Event.turn turnMat
  split
  · have hr := MirrorOK.state.rep .wall hv.rep
    have hc := h.via.matrix_mulVec (hv.cont.comp (ReflectionAPI.map_smooth .wall).continuous)
    refine ⟨⟨hr.fits, ?_⟩, fun y => ?_⟩
    · rw [hr.toFn_eq hc]; exact hc
    · rw [hr.toFn_eq hc]
      change _ *ᵥ toFn v (Reflection.wall.map (Reflection.wall.map y)) = _
      rw [ReflectionAPI.map_inv]
  · exact ⟨hv, fun y => (one_mulVec _).symm⟩

end

section
variable [MirrorOK]

lemma coherent [HPeriod] : Coherent := by
  exact ⟨(MirrorOK.state.coef .wall |>.cm 0).exists.choose_spec.continuous⟩

variable [Request] [Design] [Scene]

lemma Board.turn_patch {e : Hy Event} (b : Board e) : PatchLip e.R 1 (turnMat e) := by
  by_cases f : Ev (e.flip = true)
  · obtain ⟨_, _, s⟩ := b.site
    have w := MirrorOK.state.coef .wall
    have eq : Ev (turnMat e = fun y => viaStateMat .wall (e.turn y).2) :=
      f.mono fun h => by funext y; simp [turnMat, Event.turn, h]
    refine ⟨.of_forall (turnMat_per _), fun y => ?_, fun y z => ?_⟩
    · refine .trans (.of_ev_eq ?_) ((w.bound [] (e.turn y)).mono (Budget.base_le _))
      exact eq.mono fun h => by rw [h]; rfl
    · have hc : Ev (0 ≤ cdist (e.turn y) (e.turn z) ∧
          cdist (e.turn y) (e.turn z) ≤ dist y z) := by
        filter_upwards [s] with _ s
        rw [s.turn]
        exact ⟨dist_nonneg.trans (le_max_right ..), max_le_max (arc_le ..) le_rfl⟩
      have h := periodic_lip (w.cm 1) w.per (fun j p => w.bound [j] p) (e.turn y) (e.turn z)
      refine .trans (.of_ev_eq ?_) ((h.mono (Budget.base_le _)).trans ?_)
      · exact eq.mono fun h => by rw [h]
      · aprice [hc, b.radius_le, b.radius]
  refine ⟨.of_forall (turnMat_per _), fun y => ?_, fun y z => ?_⟩
  · refine .trans (.of_ev_eq ?_) (.const ‖(1 : Matrix Ix.State Ix.State ℂ)‖)
    exact (ev_not.mpr f).mono fun h => by rw [turnMat, ite_eq_right h]
  refine .trans (.of_ev_eq ?_) .zero
  exact (ev_not.mpr f).mono fun h => by simp only [turnMat, ite_eq_right h, sub_self, norm_zero]

end

/-! ## Exact source field -/

section
variable [Period] [KitPt]

/-- Input to the tie kernel. -/
def feed (e : Event) (p : ℝ) (u : RunField) :=
  cutT p (e.turnRaw (injectPair u))

/-- Expressing `feed` in the coordinates of the event. -/
def feedHere (e : Event) (p : ℝ) (u : RunField) :=
  matrixOp (turnMat e) (cutT p (injectPair u))

structure Matches (e : Event) (p : ℝ) (u : RunField) : Prop where
  lit : Lit (feed e p u)
  here : Lit (feedHere e p u)
  eq (y : ESU) : toFn (feed e p u) (e.turn y) = toFn (feedHere e p u) y
  via (y : ESU) : toFn (feedHere e p u) y =
    turnMat e y *ᵥ toFn (cutT p (injectPair u)) y

lemma Coherent.matches_feed [CutAPI] [MirrorOK] [BaseAPI] [ReflectionAPI]
    (h : Coherent) (e : Event) {p : ℝ} (hp : 1 ≤ p) {u : RunField}
    (hu : Lit (cutT p (injectPair u))) :
    Matches e p u := by
  have he : feed e p u = e.turnRaw (cutT p (injectPair u)) := by
    unfold feed Event.turnRaw
    split
    · rw [← (cutT_laws hp).rowFin.mul_ap, (cutT_laws hp).mirror,
        (MirrorOK.state.rowFin _).mul_ap]
    · rfl
  obtain ⟨hl, ht⟩ := h.turned e hu
  rw [← he] at hl ht
  have hr := hu.rep.mat (turnMat_per e) (memLp_cylVol (h.cont e))
  have hc := (h.cont e).matrix_mulVec hu.cont

  have hv := congrFun (hr.toFn_eq hc)
  exact ⟨hl, ⟨hr.fits, (hr.toFn_eq hc).symm ▸ hc⟩,
    fun y => (ht y).trans (hv y).symm, hv⟩
end

section
variable [Period] [BaseAPI] {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  [LocallyCompactSpace X]

lemma cont_hcyl {f : X → ESU → ℂ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => hintegral cylVol (f x)) := by
  refine (continuous_cyl_integral hf).congr fun x => (hintegral_eq _ ?_).symm
  exact (memLp_cylVol (hf.comp (continuous_const.prodMk continuous_id))).integrable le_rfl

lemma hcyl_turn (e : Event) {f : ESU → ℂ} (hf : Continuous f) :
    hintegral cylVol f = ∫ y, f (e.turn y) ∂cylVol := by
  rw [hintegral_eq _ ((memLp_cylVol hf).integrable le_rfl)]
  unfold Event.turn
  split
  · simpa only [(cylVol_reflection .wall).map_eq] using!
      integral_map (μ := cylVol) (cylVol_reflection .wall).measurable.aemeasurable
        hf.aestronglyMeasurable
  · rfl

lemma dot_cyl {I : Type} [Fintype I] (v : I → ℂ) {f : ESU → (I → ℂ)}
    (hf : Continuous f) :
    v ⬝ᵥ (∫ y, f y ∂cylVol) = ∫ y, v ⬝ᵥ f y ∂cylVol :=
  ((dotProductBilin ℝ ℝ v).toContinuousLinearMap.integral_comp_comm
    ((memLp_cylVol hf).integrable le_rfl)).symm

end

def turnLin (e : Event) : RawField →ₗ[ℂ] RawField where
  toFun := e.turnRaw
  map_add' := by intro x y; unfold Event.turnRaw; split; exact map_add ..; rfl
  map_smul' := by intro c x; unfold Event.turnRaw; split; exact map_smul ..; rfl

/-- The final cut and reflection on the output. -/
def finish [Period] (e : Event) : (ESU → Ix.State → ℂ) →ₗ[ℂ] RawField :=
  turnLin e ∘ₗ (cut e.k).run ∘ₗ coeff

lemma midpoint {V : Type} [AddCommGroup V] [Module ℂ V] (a b c : V) :
    (2 : ℂ)⁻¹ • (a + b) - c = (2 : ℂ)⁻¹ • ((a - c) + (b - c)) := by
  rw [sub_add_sub_comm, ← two_smul ℂ, smul_sub, inv_smul_smul₀ (by norm_num)]

variable [Request] [Design]

section
variable [Moment] [Horizon] [StagePt] [TieSym] [KitPt]

/-- The physical-kernel bilinear source in a tie, **before** cutting in x. -/
def rawSeed (e : Event) (p q : ℝ) (u v : RunField) :=
  tieKernelOp e.tile e.k p (toFn (feed e p u)) (toFn (feed e q v))

/-- Put the kernel operator on one of the two high legs. -/
def tip (e : Event) (p : ℝ) (u : RunField) (x : ESU) (i : Ix.State) :=
  pageOp e p x i (feedHere e p u)

variable {e : Event} {p q : ℝ} {u v : RunField}

lemma rawSeed_per (k : KernelExact e.tile e.k p) :
    Per (rawSeed e p q u v) := by
  intro x
  funext i
  unfold rawSeed tieKernelOp
  rw [show tieKernel e.tile e.k p (ESU.shift Period.len x) = _ from
    funext fun y => funext fun z => k.per_x y z x]

def coat (e : Event) (p q : ℝ) (u v : RunField) (i : Ix.State)
    (x y z : ESU) : ℂ :=
  toFn (feed e q v) y ⬝ᵥ
    (tieKernel e.tile e.k p x y z i *ᵥ toFn (feed e p u) z)

variable (k : KernelExact e.tile e.k p)
variable (hu : Matches e p u) (hv : Matches e q v)

include k hu hv

lemma cont_coat (i : Ix.State) {X : Type} [TopologicalSpace X]
    {x y z : X → ESU} (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => coat e p q u v i (x t) (y t) (z t)) :=
  (hv.lit.cont.comp hy).dotProduct (((continuous_apply i).comp
    (k.continuous.comp (hx.prodMk (hy.prodMk hz)))).matrix_mulVec (hu.lit.cont.comp hz))

variable [BaseAPI]

lemma rawSeed_cont : Continuous (rawSeed e p q u v) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun x => hintegral cylVol fun y => hintegral cylVol (coat e p q u v i x y))
  refine cont_hcyl ?_
  exact cont_hcyl (cont_coat k hu hv i (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_fst) continuous_snd)

variable [RM.KernelAPI] (x : ESU) (i : Ix.State)
  (r : RegularKernel .cyl (pageOp e p x i))
  (s : kernel .cyl (pageOp e p x i) = pageKernel e p x i)
include r s

omit k hv [BaseAPI] in
lemma tip_eval (y : ESU) :
    toFn (tip e p u x i) y = ∫ z,
      pageKernel e p x i y z *ᵥ toFn (feedHere e p u) z ∂cylVol := by
  rw [← s]
  exact r.eval hu.here.fits y

omit hv [BaseAPI] in
lemma tip_dark (y : ESU) (hy : e.weight y = 0) :
    toFn (tip e p u x i) y = 0 := by
  have hz (z : ESU) : pageKernel e p x i y z = 0 := by
    have hz : tieKernel e.tile e.k p x (e.turn y) (e.turn z) = 0 :=
      not_ne_iff.mp fun h => (k.support h).1 (by rw [Event.weight] at hy; rw [hy, zero_mul])
    rw [pageKernel, hz]
    rfl
  rw [tip_eval hu x i r s]
  simp only [hz, zero_mulVec, integral_zero]

/-- The exact formula we'll demodulate. Here y is in actual
coordinates: the field inputs are `feedHere`, not `feed`. -/
lemma rawSeed_pair :
    rawSeed e p q u v x i =
      ∫ y, toFn (tip e p u x i) y ⬝ᵥ toFn (feedHere e q v) y ∂cylVol := by
  change hintegral cylVol (fun y => hintegral cylVol (coat e p q u v i x y)) = _
  rw [hcyl_turn e]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    have hc : Continuous (coat e p q u v i x (e.turn y)) :=
      cont_coat k hu hv i continuous_const continuous_const continuous_id
    beta_reduce
    rw [hcyl_turn e hc,
      dotProduct_comm, tip_eval hu x i r s, dot_cyl]
    · refine integral_congr_ae (.of_forall fun z => ?_)
      beta_reduce
      rw [coat, hu.eq, hv.eq]
      rfl
    · rw [← s]
      exact (r.cont.comp (continuous_const.prodMk continuous_id)).matrix_mulVec hu.here.cont
  · exact cont_hcyl (cont_coat k hu hv i continuous_const continuous_fst continuous_snd)

end

omit [Request] [Design] in
theorem pi_bound {I : Type} [Fintype I] {b : Budget} {x : Hy (I → ℂ)} {A : Hy ℝ}
    (h : ∀ i, ‖x i‖ ≲[b] A) : ‖x‖ ≲[b] A :=
  -- use the pi lemma from jets (for a constant function)
  (AllJetAt.pi (p := fun _ : ℝ => x) (x := 0) (fun i => .const (h i))).val

/-- Pre-cut ray source for a net. -/
def deposit [Moment] [Horizon] [StagePt] [KitPt] [TieSym] (e : Event) (n : Net)
    (x : ESU) (i : Ix.State) : ℂ :=
  n.integral (fun y a => reach e x y a i)

/-- Error envelope at a point. -/
abbrev mist [Period] (e : Event) (x : ESU) : ℝ :=
  pot e x * e.load ^ (0.97 : ℝ)

/-! ## Slice prices -/

variable [Scene]

section
variable [BaseAPI] [TimeAPI] {I : Type} [Fintype I] {v w : Hy (CField I)}
  {A B : Hy ℝ}

/-- Slice bounds (the lit property will be given separately). -/
def sliced {I : Type} (A : Hy ℝ) (v : Hy (CField I)) : Prop :=
  ∀ t : Hy ℝ, wnorm 1 (atTime v t) ≲[faint] A

lemma sliced.of_point (hv : Ev (Lit v)) (hw : Ev (Lit w)) (h : sliced A v)
    (hf : ∀ y : Hy ESU, ‖toFn w y‖ ≲[faint] ‖toFn v y‖) :
    sliced A w := by
  intro t
  refine RBall.iff.mp ((gbound_iff_srep (hw.mono fun h => h.slice t)).mp ?_) |>.2
  majorize₂ [slice_gauge hv t (h t)] with q S hp
  exact (hf (t, q)).trans hp

lemma Board.slice_dot [Span] {e : Hy Event} (b : Board e)
    (hv : Ev (Lit v)) (hw : Ev (Lit w)) (h : sliced A v) (j : sliced B w)
    (hs : Ev (∀ y, e.weight y = 0 → toFn v y = 0)) :
    ‖∫ y, toFn v y ⬝ᵥ toFn w y ∂cylVol‖ ≲[faint] A * B * e.R := by
  refine GBound.lintegral (gbound_major_one.mpr ?_)
  majorize [b.slice_major hv h, b.slice_major hw j] with y S hv hw

  by_cases hz : Ev (e.weight y = 0)
  · refine .trans (.of_ev_eq ?_) .zero
    filter_upwards [hz, hs] with _ h s
    rw [s y h, zero_dotProduct, norm_zero]
  have hn := ev_not.mpr hz
  mvbound [hv hn, hw hn]
  aprice [b.radius]

end

/-! ## Replacement in a kernel term -/

open Front

section
variable [KitSym] [Stage] [Kit] [RakeData]

/-- The relevant pieces of the analysis on each leg. -/
structure LiveLeg (e : Hy Event) (p : Hy ℝ) (u : Hy RunField) : Prop where
  modest : Modest u
  matchFeed : Ev (Matches e p u)
  price : sliced √p (feedHere e p u)
  sends : Broadcast e p 1 u (feedHere e p u) (tieSide e p)

variable {e : Hy Event} {p q : Hy ℝ} {u v : Hy RunField}

lemma LiveLeg.here (h : LiveLeg e p u) : Ev (Lit (feedHere e p u)) :=
  h.matchFeed.mono Matches.here

lemma Board.liveLeg [MirrorOK] [BaseAPI] [TimeAPI] [CutAPI] [ReflectionAPI] [BandsAPI]
    [SlotAPI] [ExposeAPI] [DemodAPI]
    (b : Board e) (hp : Ev (1 ≤ p)) (hp' : p ≲[coarse] 1) (hu : Modest u) :
    LiveLeg e p u := by
  have sel := BandsAPI.cutT hp
  have z := SlotAPI.price hu sel hp' .plain
  have ht : Ev (Matches e p u) :=
    (hp.and z.lit).mono fun h => coherent.matches_feed e h.1 h.2
  refine ⟨hu, ht, ?_, ?_⟩
  · change SlotPrice p (cutT p (injectPair u)) at z
    refine sliced.of_point z.lit (ht.mono Matches.here)
      (fun t => (z.slice t).trans (by aprice [hp])) ?_
    intro y
    refine .trans (.of_ev_eq (ht.mono fun h => congrArg _ (h.via y))) ?_
    mvbound [b.turn_patch.bound y]
  · simpa only [one_mul] using! (start_broadcast e hu sel).mul b.turn_patch

end

variable [Stage] [Kit] [TieSym] [Span] [KitSym]
variable [StageCost] [StageDuo] [ReflectionAPI] [BeamAPI] [TieSymOK] [PhysicalBeamAPI]
variable {e : Hy Event} {p q : Hy ℝ} {u v : Hy RunField}

lemma Board.cont_reach (b : Board e) :
    Ev (Continuous (fun z : ESU × ESU × S2 => reach e z.1 z.2.1 z.2.2)) := by
  obtain ⟨_, _, s⟩ := b.site
  filter_upwards [s, b.lens] with _ s l
  exact ((signed_cont s).comp (continuous_fst.comp continuous_snd)).smul
    (l.reach_cont.comp (continuous_fst.prodMk ((((turn_cont e).comp continuous_fst).prodMk
      (turnAngle_cont e)).comp continuous_snd)))

omit [PhysicalBeamAPI] in
lemma Board.reads [KitSymOK] [CovarianceAPI] [CutAPI] [MirrorOK]
    (b : Board e) (hp : Ev (1 ≤ p)) (hq : Ev (1 ≤ q)) (x : Hy ESU) (i : Ix.State) :
    Ev (Reads p q (tieHead e p x i) (tieSide e q) (fun y n => reach e x y n i)) := by
  filter_upwards [faced_actual, ev_fiber tiny, agrees b, hp, hq] with _ hf g a hp hq
  refine tie_reads (fun hp => wideRing_one_scale hp) ⟨hf.map, ?_⟩ g a
    (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq) x i
  intro e y n
  unfold turnFreq Event.turn
  split
  next he => rw [hf.cov he]
  next he => rw [Event.turnAngle, ite_eq_right he]

variable [LocalGeoAPI]

variable [RawKit] [CloseAPI]

lemma Board.scans (b : Board e) (x : Hy ESU) (i : Ix.State) :
    ScanTest (purse e x) (fun y n => reach e x y n i) ∧
    Supported e (fun y n => reach e x y n i) := by
  refine ⟨⟨?_, ?_⟩, .of_forall fun y hy _ => by simp [reach, Event.signed, hy]⟩
  · filter_upwards [b.cont_reach] with _ h
    have hy := h.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hz := (continuous_apply i).comp hy
    exact hz
  · intro y n
    obtain ⟨_, _, s⟩ := b.site
    by_cases hz : Ev (e.weight y = 0)
    · refine .trans (.of_ev_eq ?_) .zero
      exact hz.mono fun h => by simp [reach, Event.signed, h]
    have hy : cdist (e.turn y) e.tile.center ≲ e.R := by
      have ht : Ev (cdist (e.turn y) e.tile.center ≤ 0.000001 * e.R) := by
        filter_upwards [ev_not.mpr hz, s] with _ hz s
        exact s.supp _ (right_ne_zero_of_mul hz)
      aprice [ht, show Ev (0 ≤ cdist (e.turn y) e.tile.center) from .of_forall (cdist_nonneg ..)]
    have hr : ‖RayBG.actual.reach e.tile e.k x (e.turn y) (e.turnAngle y n)‖ ≲ pot e x :=
      (CloseAPI.bridge_price b.one b.freq b.radius_le 8 (tiny _) (beam_actual.cov_size ..) x _).trans
        (.mul .rfl (Joint.dye_transport 8 b.radius x hy))
    have hs : ‖e.signed y‖ ≲ 1 := by
      unfold Event.signed
      aprice [s.mono (fun s => s.range y), s.mono (fun s => s.sign.le (e.turn y))]
    unfold reach
    mvbound [hr, hs]
    aprice [b.basic, b.big]

variable [CutAPI] [RakeData] [Mosaic] [Pace] [SiteAPI] [SlotAPI]
variable [MirrorOK] [KitSymOK] [CovarianceAPI]
variable [BaseAPI] [TimeAPI] [RM.KernelAPI] [SnapAPI] [BandsAPI] [LampAPI]
variable [TieKernelAPI] [LabelAPI] [AlphaAPI] [ExposeAPI] [DemodAPI]

/-- Comparison targeted *before* `finish`: error has pointwise
decay in x. Compare `Loss` below, after the final cut (and reflection
if applicable). -/
structure SeedComparison (e : Hy Event) (s : Hy (ESU → Ix.State → ℂ)) (n : Hy Net) : Prop where
  ok : Ev (Continuous s ∧ Per s)
  error (x : Hy ESU) : ‖s x - deposit e n x‖ ≲[faint] mist e x

/-- Comparison with the ray source, for each ordering in the kernel. -/
theorem PairRun.seed {j : HPane} (c : PairRun j e p q u v)
    (ht : Ev (e.tile.Ties e.k p q))
    {n : Hy Net} (hr : Reports e p q u v n) :
    SeedComparison e (rawSeed e p q u v) n := by
  have b := c.board
  have h1 : Ev (2 ^ 20 * e.k ≤ min p q) := ht.mono (·.2.1)
  have h2 := ht.mono fun h => max_le_iff.mp h.2.2.1
  have kp : Ev (e.k ≤ p) := by aprice [h1, b.one]
  have hp : Ev (1 ≤ p) := by aprice [kp, b.one]
  have hq : Ev (1 ≤ q) := by aprice [h1, b.one]
  have l := b.liveLeg hp (poly_of_band (b.dyad_of_le c.bands.left h2.left)) c.left.modest
  have r := b.liveLeg hq (poly_of_band (b.dyad_of_le c.bands.right h2.right)) c.right.modest
  have k := kernel_exact (b.one.and (kp.and c.tile))
  refine ⟨?_, fun x => pi_bound fun i => ?_⟩
  · filter_upwards [k, l.matchFeed, r.matchFeed] with _ k l r
    exact ⟨rawSeed_cont k l r, rawSeed_per k⟩
  -- Operator placed on the left leg
  obtain ⟨s, hs⟩ := done b (b.plain_board c.tile) kp x i
  have dark : Ev (∀ y, e.weight y = 0 → toFn (tip e p u x i) y = 0) := by
    filter_upwards [k, l.matchFeed, hs, s.swift.reg] with _ k l h r
    exact tip_dark k l x i r h
  have eq : Ev (rawSeed e p q u v x i = ∫ y,
      toFn (tip e p u x i) y ⬝ᵥ toFn (feedHere e q v) y ∂cylVol) := by
    filter_upwards [k, l.matchFeed, r.matchFeed, hs, s.swift.reg] with _ k l r h g
    exact rawSeed_pair k l r x i g h
  replace s := s.mono_budget faint.base_le
  have lamp := LampAPI.swift s.swift hp (by decide)
  have lit : Ev (Lit (tip e p u x i)) := lamp.lit (l.here.mono Lit.fits)
  simp only [Pi.sub_apply, deposit]
  -- Tall regime: the pairing rule
  by_cases h : Tall e p ∧ Tall e q
  · have cost : Ev (0 ≤ purse e x) := by
      filter_upwards [b.basic] with _ b
      obtain ⟨hp', hr, -, hg, -⟩ := b
      have := cdist_nonneg x e.tile.center
      unfold purse pot dye Event.load
      positivity
    obtain ⟨sc, su⟩ := b.scans x i
    have sends : Broadcast e p (purse e x * 1) u (tip e p u x i) (tieHead e p x i) :=
      l.sends.snap s cost hp
    have gap := hr.strip b h.1 h.2 l.modest r.modest sends r.sends sc su
      (by simp only [mul_one]; exact .rfl) (b.reads hp hq x i)
    refine rebase_norm (gap.trans ?_) ?_
    · aprice [b.big, b.basic]
    filter_upwards [eq, b.on_strip lit r.here dark] with _ he hs
    rw [he, hs]
  -- Otherwise the net is empty; pay for the whole pairing by slice costs
  have slice : sliced (purse e x * √p) (tip e p u x i) :=
    lamp.slice l.here l.price
  refine rebase_norm ((b.slice_dot lit r.here slice r.price dark).trans ?_) ?_
  · rcases not_and_or.mp h with h | h
    · aprice [b.small c.bands.left h2.left h, h2.right, hp, hq, b.big, b.basic]
    · aprice [b.small c.bands.right h2.right h, h2.left, hp, hq, b.big, b.basic]
  filter_upwards [eq, hr.off (fun hl => h ⟨hl.left, hl.right⟩)] with _ he hn
  rw [he, hn, Net.integral]
  exact sub_zero _

/-- Combine both orderings (or none, if inactive). -/
theorem PairRun.source [WGeo.Yard] [EntryAPI] {j : HPane}
    (c : PairRun j e p q u v) :
    ∃ s : Hy (ESU → Ix.State → ℂ),
      SeedComparison e s (live e p q u v) ∧
      Ev (e.correction p q u v = finish e s) := by
  have b := c.board
  by_cases ht : Ev (e.tile.Ties e.k p q)
  · have ho := live_on (p := p) (q := q) (x := u) (y := v) (ht.mono (·.1))
    have c' : PairRun j e q p v u :=
      ⟨⟨c.toPlaying, c.fine, c.bands.mono And.symm⟩, c.right, c.left⟩
    have ht' : Ev (e.tile.Ties e.k q p) := ht.mono fun h => by
      rw [Tile.Ties, min_comm, max_comm]
      exact h
    -- Same net reports correctly in both orders
    have hr := b.reports p q c.left.modest c.right.modest
    have a := c.seed ht hr
    have d := c'.seed ht' (hr.symm b)
    refine ⟨(2 : ℂ)⁻¹ • (rawSeed e p q u v + rawSeed e q p v u), ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [a.ok, d.ok] with _ s t
      refine ⟨(s.1.add t.1).const_smul _, fun x => ?_⟩
      simp only [Pi.smul_apply, Pi.add_apply, s.2 x, t.2 x]
    · intro x
      refine rebase_norm (x := (2 : ℂ)⁻¹ • ((rawSeed e p q u v x - deposit e (sent e p q u v) x)
        + (rawSeed e q p v u x - deposit e (sent e p q u v) x))) ?_ ?_
      · vgrow [a.error x, d.error x]
      · exact ho.mono fun h => by rw [h]; exact midpoint ..
    · have hu := ht.mono fun h => max_le_iff.mp h.2.2.1
      filter_upwards [ht, b.dyad, b.dyad_of_le c.bands.left hu.left,
        b.dyad_of_le c.bands.right hu.right] with _ ht hk hp hq
      rw [Event.correction, ite_eq_left ⟨hk, hp, hq⟩, tieBlock, ite_eq_left ht]
      change _ = e.turnRaw (cut e.k (coeff _))
      rw [map_smul, map_smul, map_add, map_add]
      rfl
  have nil : Ev (live e p q u v = []) := by
    by_cases ac : Ev (e.tile.Active e.k)
    · exact ((live_on ac).and (sent_off (fun t => ht (t.ties b ac)))).mono fun h =>
        h.1.trans h.2
    exact live_off ac
  refine ⟨0, ⟨.of_forall ⟨continuous_const, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro x
    refine rebase .zero (nil.mono fun h => ?_)
    rw [h, show deposit e [] x = 0 from by funext i; rw [deposit, Net.integral]; rfl]
    exact norm_eq_zero.mpr (sub_self _)
  · filter_upwards [ev_not.mpr ht] with _ hn
    rw [map_zero, Event.correction]
    split
    · rw [tieBlock, ite_eq_right hn]
      exact map_zero (turnLin _)
    · rfl

end

section

open Ultra Micro RM Years Action Matrix RayPrice MeasureTheory Gauge
open scoped Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Fubini -/

section
open Set Front
variable [Period]

/-- Joint continuity suffices when one variable is integrated
over a compact interval and the other over the cylinder. -/
lemma swap_cyl {f : ESU → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {s : Set ℝ} (hs : IsCompact s) :
    ∫ x, ∫ t in s, f x t ∂volume ∂cylVol = ∫ t in s, ∫ x, f x t ∂cylVol ∂volume := by
  apply integral_integral_swap
  have h : ∀ᵐ t ∂timeVol, t ∈ Ioc 0 Period.len := ae_restrict_mem measurableSet_Ioc
  have ha : ∀ᵐ x ∂cylVol, x ∈ Icc 0 Period.len ×ˢ univ :=
    (Measure.quasiMeasurePreserving_fst.ae h).mono fun x hx => ⟨Ioc_subset_Icc_self hx, trivial⟩
  rw [← Measure.restrict_eq_self_of_ae_mem ha, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_univ).prod hs)

/-- Good integration on strands. -/
structure Runs (s : Set ℝ) (w : Strand) : Prop where
  path : Continuous w.path
  weight : Continuous w.weight
  supp : Function.support w.weight ⊆ s

variable {s : Set ℝ} {w : Strand}

omit [Period] in
lemma Runs.formula (hs : IsCompact s) (hw : Runs s w)
    {g : ESU → S2 → ℂ} (hg : Continuous (Function.uncurry g)) :
    w.integral g = ∫ t in s, w.weight t * g (t, (w.path t).1) (w.path t).2 := by
  let f (t : ℝ) := w.weight t * g (t, (w.path t).1) (w.path t).2
  have hc : Continuous f :=
    hw.weight.mul (hg.comp ((continuous_id.prodMk hw.path.fst).prodMk hw.path.snd))
  have he : s.indicator f = f :=
    indicator_eq_self.mpr fun _ ht => hw.supp (left_ne_zero_of_mul ht)
  change hintegral volume f = _
  rw [← he, hintegral_eq, integral_indicator hs.measurableSet]
  exact (integrable_indicator_iff hs.measurableSet).mpr (hc.continuousOn.integrableOn_compact hs)

def CanSwap (L : (ESU → S2 → ℂ) → ℂ) : Prop :=
  ∀ {g : ESU → ESU → S2 → ℂ}, Continuous (fun z : ESU × ESU × S2 => g z.1 z.2.1 z.2.2) →
    Continuous (fun x => L (g x)) ∧
    ∫ x, L (g x) ∂cylVol = L (fun y a => ∫ x, g x y a ∂cylVol)

lemma Runs.can (hs : IsCompact s) (hw : Runs s w) :
    CanSwap w.integral := by
  intro g hg
  let f (x : ESU) (t : ℝ) := w.weight t * g x (t, (w.path t).1) (w.path t).2
  have he x : w.integral (g x) = ∫ t in s, f x t :=
    hw.formula hs (hg.comp (continuous_const.prodMk continuous_id))
  have hc : Continuous (Function.uncurry f) :=
    (hw.weight.comp continuous_snd).mul (hg.comp (continuous_fst.prodMk
      (((continuous_id.prodMk hw.path.fst).prodMk hw.path.snd).comp continuous_snd)))
  simp only [he]
  refine ⟨continuous_parametric_integral_of_continuous hc hs, ?_⟩
  rw [swap_cyl hc hs, hw.formula hs]
  · simp only [f, integral_const_mul]
  · exact continuous_cyl_integral (hg.comp continuous_swap)

/-- All strands run continuously with weights supported
in a common compact set. -/
def Sound (n : Net) := ∃ s : Set ℝ, IsCompact s ∧ ∀ w ∈ n, Runs s w

lemma Sound.can [BaseAPI] {n : Net} (hn : Sound n) : CanSwap n.integral := by
  induction n with
  | nil =>
    intro g _
    simp [Net.integral, continuous_const]
  | cons w n ih =>
    intro g hg
    obtain ⟨s, hs, h⟩ := hn
    obtain ⟨cw, ew⟩ := (h w List.mem_cons_self).can hs hg
    obtain ⟨cn, en⟩ := ih ⟨s, hs, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩ hg
    have e f : Net.integral (w :: n) f = w.integral f + Net.integral n f := by
      simp [Net.integral]
    simp only [e]
    refine ⟨cw.add cn, ?_⟩
    rw [integral_add ((memLp_cylVol cw).integrable le_rfl)
      ((memLp_cylVol cn).integrable le_rfl), ew, en]

omit [Period] in
lemma Sound.nil : Sound [] :=
  ⟨_, isCompact_empty, by simp⟩

end

variable [Request] [Design]

section
open Front
variable [Moment]

lemma Sound.leaf [RakePt] [StagePt] {e : Event} {p q : ℝ} {x y : RunField}
    {flow : VFlow} (h : (leaf e p q x y).Good e flow)
    (hl : GoodLabels p e.R e.center.1 ((patch e).frame p)) :
    Sound (leaf e p q x y) := by
  refine ⟨(patch e).time, isCompact_dTime .., fun w hw =>
    ⟨?_, (h w hw).c1.continuous, (h w hw).supp⟩⟩
  rw [Diag.leaf, entry] at hw
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hw
  let r := (patch e).frame p
  let s := l.2.1
  let j := l.1
  have ha : Continuous fun t => direction s (r.freq t s j) :=
    continuous_iff_continuousAt.mpr fun t =>
      (direction_cont s (hl.freq_ne t s j)).comp (f := fun t => r.freq t s j)
        (hl.freq_cont s j).continuousAt
  exact (hl.pos_cont s j).prodMk ha

variable [BaseAPI] [CutAPI] [MirrorOK]
variable {e : Event}

lemma finish_pair (hk : 1 ≤ e.k) {s : ESU → Ix.State → ℂ}
    (hc : Continuous s) (hp : Per s) (v : RawField) :
    cbra (finish e s) v = ∫ x, s x ⬝ᵥ toFn (e.turnRaw (cut e.k v)) x ∂cylVol := by
  have k := cut_laws hk
  change cbra (e.turnRaw (cut e.k (coeff s))) v = _
  rw [turn_cbra, k.cbra, turn_cut e hk]
  · exact state_pair (.of_continuous hp hc) (.to_fn ((k.finite.ap _).fits _))
  · rw [← k.bar_ap]
    exact k.finite.ap _

variable [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

/-- The pre-cut ray source (`deposit`) indeed gives the emission
itself, by Fubini. We do this weakly, applying `emit_through` and the
testing identities. -/
lemma emit_finish (hk : 1 ≤ e.k) (ho : Optics e .actual)
    (hc : Continuous (fun z : ESU × ESU × S2 => reach e z.1 z.2.1 z.2.2))
    {n : Net} (hn : Sound n) :
    Continuous (deposit e n) ∧ Per (deposit e n) ∧ emit e n = finish e (deposit e n) := by
  have d : Continuous (deposit e n) := continuous_pi fun i =>
    (hn.can ((continuous_apply i).comp hc)).1
  have hp : Per (deposit e n) := by
    intro x
    funext i
    simp only [deposit, reach, ho.reach_per x]
  refine ⟨d, hp, ?_⟩
  suffices h : ∀ v, cbra (emit e n) v = cbra (finish e (deposit e n)) v by
    suffices h : cbar (emit e n) = cbar (finish e (deposit e n)) by
      simpa only [cbar_cbar] using congrArg cbar h
    funext i
    apply (starRingEnd ℂ).injective
    simpa only [cbra, pair_unit_right] using h (Micro.unit i)
  intro v
  refine (emit_through hk ho n _ (leftPair v).isLinear).trans ?_
  rw [finish_pair hk d hp, turn_cut e hk]
  let f := toFn (cut e.k (e.turnRaw v))
  have cf : Continuous f := (cm_toFn_fin ((cut_laws hk).finite.ap _)).continuous
  have rhs (x : ESU) : deposit e n x ⬝ᵥ f x =
      n.integral fun y a => reach e x y a ⬝ᵥ f x := by
    simp only [deposit, dotProduct, Net.integral_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [smul_eq_mul, mul_comm (f x i)] using
      (n.integral_smul (fun y a => reach e x y a i) (f x i)).symm
  change n.integral (fun y a => cbra (e.response .actual y a) v) =
    ∫ x, deposit e n x ⬝ᵥ f x ∂cylVol
  simp only [rhs]
  rw [(hn.can (hc.dotProduct (cf.comp continuous_fst))).2]
  refine n.integral_congr fun y a => ?_
  simp only [ho.response_test, reach, smul_dotProduct, integral_smul, f]

end

section
variable [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

lemma ask_sub (e : Event) (n : Net) (v w : RawField) :
    ask e n (v - w) = ask e n v - ask e n w := by
  simp only [ask, Event.current, map_sub, Pi.sub_apply, dotProduct_sub, smul_sub]
  rw [n.integral_sub]

lemma probe_eq [CutAPI] {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
    (n : Net) (v : RawField) :
    crossA e n v = ask e n (cut e.k v) + cbra (emit e n) (opK v) := by
  simp only [crossA, Event.probe, Net.integral_add]
  exact congrArg (_ + ·) (emit_through hk ho n _ (leftPair _).isLinear).symm

end

/-! ## Cost of the error in a source -/

variable [Scene]
variable {e : Hy Event}

/-- Both L¹ and L² costs follow from integrability of a tail. -/
lemma Board.mist_major [RM.KernelAPI] [LocalGeoAPI] (b : Board e) :
    Major cylVol fun x S =>
      (mist e x ≲[faint] (e.G * e.load ^ (-0.02 : ℝ) / e.k ^ 2) * S ^ 2) ∧
      (mist e x ≲[faint] (e.G * e.load ^ (-0.02 : ℝ)) * S) := by
  let y : Hy ESU := e.tile.center
  let p : Hy ℝ := e.R⁻¹
  let t : Hy (ESU → ℝ) := fun x => p ^ 4 / (1 + p * cdist y x) ^ 8
  have hp : Ev (0 < p) := b.radius.mono fun hr => inv_pos.mpr hr
  have h : GBound faint.Bound (L1 cylVol) t 1 := by
    refine .lof_integral ?_ ?_
    · exact (RM.KernelAPI.Decay.integrable_tail .cyl y hp 8).mono fun h => h.norm
    · have h : (∫ x, t x ∂cylVol) ≲ 1 :=
        RM.KernelAPI.Decay.integral_tail .cyl y hp (n := 8) (by decide)
      refine rebase (faint.of_bound h) ?_
      filter_upwards [hp] with _ hp
      refine integral_congr_ae (.of_forall fun x => Real.norm_of_nonneg ?_)
      have := cdist_nonneg y x
      unfold t
      positivity
  majorize [h.major1] with x S ht
  unfold mist pot dye
  unfold t p at ht
  have yc : Ev (cdist x e.tile.center = cdist y x) := .of_forall (cdist_comm ..)
  have yn : Ev (0 ≤ cdist y x) := .of_forall (cdist_nonneg ..)
  aprice [ht, yc, yn, b.basic, b.slow, b.big]

abbrev fee (e : Hy Event) : Hy ℝ :=
  e.G * e.load ^ (-0.02 : ℝ)

/-- The error is in the range of `cut`, small in L² and cheap
tested against fields with pointwise cost. -/
structure Loss (e : Hy Event) (r : Hy RawField) : Prop where
  band : Ev (∃ v, cut e.k v = r)
  volume : OBall faint 1 r (fee e)
  test {A : Hy ℝ} (v : Hy RawField) (h : ∀ x : Hy ESU, ‖toFn (cut e.k v) x‖ ≲[faint] A) :
    ‖cbra r v‖ ≲[faint] (fee e / e.k ^ 2) * A

section

variable [BaseAPI] [CutAPI] [MirrorOK] [ReflectionAPI]

lemma Board.turned_price (b : Board e) {A : Hy ℝ} {v : Hy RawField}
    (h : ∀ x : Hy ESU, ‖toFn (cut e.k v) x‖ ≲[faint] A) (x : Hy ESU) :
    ‖toFn (e.turnRaw (cut e.k v)) x‖ ≲[faint] A := by
  let y : Hy ESU := e.turn x
  refine rebase_norm (x := turnMat e y *ᵥ toFn (cut e.k v) y) ?_ ?_
  · mvbound [b.turn_patch.bound y, h y]
  filter_upwards [b.one] with _ hk
  have hf := (cut_laws hk).finite.ap v
  have hv : Lit (cut e.k v) := ⟨hf.fits _, (cm_toFn_fin hf).continuous⟩
  rw [← (coherent.turned e hv).2]
  suffices e.turn y = x by rw [this]
  unfold y Event.turn
  split
  · exact ReflectionAPI.map_inv .wall x
  · rfl

/-- Error cost after the final cut and reflection: `mist_major`
gives the L² cost, and gives the testing cost by L¹ × L∞. -/
lemma Board.loss [RM.KernelAPI] [LocalGeoAPI] (b : Board e)
    {r : Hy RawField} {s : Hy (ESU → Ix.State → ℂ)}
    (h : Ev (r = finish e s ∧ Continuous s ∧ Per s))
    (herr : ∀ x : Hy ESU, ‖s x‖ ≲[faint] mist e x) :
    Loss e r where
  band := by
    filter_upwards [h, b.one] with _ h hk
    rw [h.1]
    exact ⟨_, (turn_cut e hk (coeff s)).symm⟩
  volume := by
    have g : GBound faint.Bound (L2 cylVol) s (fee e) := by
      refine gbound_major_two.mpr ?_
      majorize [b.mist_major] with x S h
      exact (herr x).trans h.2
    obtain ⟨A, hc, ha⟩ := g.lcoeff (h.mono fun h => h.2.1.aestronglyMeasurable)
    refine ⟨_, ?_, ha⟩
    filter_upwards [h, hc, b.one] with _ h hc hk
    have hp := (cut_laws hk).mbd.ap hc
    rw [one_mul] at hp
    rw [h.1]
    change Ball 1 (e.turnRaw (cut e.k (coeff s))) A
    unfold Event.turnRaw
    split
    · simpa only [one_mul] using (MirrorOK.state.mbd .wall).ap hp
    · exact hp
  test v hp := by
    refine rebase_norm (x := ∫ x, s x ⬝ᵥ toFn (e.turnRaw (cut e.k v)) x ∂cylVol) ?_ ?_
    · refine GBound.lintegral (gbound_major_one.mpr ?_)
      majorize [b.mist_major] with x S h
      mvbound [(herr x).trans h.1, b.turned_price hp x]
      aprice []
    filter_upwards [h, b.one] with _ h hk
    rw [h.1, finish_pair hk h.2.1 h.2.2]

end

/-! ## Some auxiliary estimates -/

lemma Short.token [BaseAPI] [TimeAPI] [RawKit]
    {k : Hy ℝ} (hk : Ev (1 ≤ k)) {x : Hy RawField} (h : Short k 1 x) :
    TokenBound (k := k) x where
  point z := by
    unfold fieldMag
    aprice [h.point z, h.phase_point z, h.conn_point z]
  slice t := by
    apply GBound.llpNorm
    majorize₂ [slice_gauge h.lit t (h.slice t), slice_gauge h.phase_lit t (h.phase_slice t),
      slice_gauge h.conn_lit t (h.conn_slice t)] with q S a b c
    unfold fieldMag realizePhase
    aprice [hk, a, b, c]

lemma pairK [BaseAPI] [Kit] [KitCost] {x y : Hy RawField} {A B : Hy ℝ}
    (hx : OBall faint 1 x A) (hy : OBall faint 1 y B) :
    ‖cbra x (opK y)‖ ≲[faint] A * B := by
  have k : OMB faint 1 1 opK 1 := by
    simpa [gainWord, Lane.wt] using!
      (KitCost.k.test faint.base_le [] (by simp)).bound 0
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := k.ap hy
  have h : Ev (‖cbra x (opK y)‖ ≤ a * b) := by
    filter_upwards [ha, hb] with _ ha hb
    exact Ball.cbra_le_one ha hb
  aprice [h, ha', hb']

/-- Size for a quadratic correction or idealized correction.
Slice corresponds to the requirement in token estimates. -/
structure Size (e : Hy Event) (v : Hy RawField) : Prop where
  band : Ev (∃ w, cut e.k w = v)
  volume : OBall faint 1 v (e.G * √e.shift)
  slice (t : Hy ℝ) : OBall faint 1 (atTime v t) (√e.k * e.G)

section
variable {v w : Hy RawField} {k : Hy ℝ}

lemma Size.of_sub (h : Size e (v - w)) (g : Size e w) : Size e v where
  band := by
    filter_upwards [h.band, g.band] with _ hv hw
    obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy⟩ := hw
    exact ⟨x+y, by rw [map_add, hx, hy, sub_add_cancel]⟩
  volume := (h.volume.add g.volume).congr (.of_forall (sub_add_cancel ..))
  slice t := ((h.slice t).add (g.slice t)).congr
    (.of_forall (by intro; rw [map_sub, Pi.sub_apply, sub_add_cancel]))

lemma size_of [BaseAPI] [TimeAPI] [CutAPI] (b : Board e)
    (band : Ev (∃ w, cut e.k w = v))
    (vol : wnorm 1 v ≲[faint] e.G * √e.shift)
    (sl : sliced (√e.k * e.G) v) :
    Size e v := by
  have l : Ev (Lit v) := by
    filter_upwards [b.one, band] with _ hk hv
    obtain ⟨w, hw⟩ := hv
    have hf := (cut_laws hk).finite.ap w
    rw [hw] at hf
    exact ⟨hf.fits _, (cm_toFn_fin hf).continuous⟩
  refine ⟨band, RBall.iff.mpr ⟨l.mono Lit.fits, vol⟩, fun t =>
    RBall.iff.mpr ⟨l.mono (fun h => (h.slice t).fits), sl t⟩⟩

variable [Kit] [RawKit] [TieSym] [CloseAPI]

lemma Size.short (h : Size e v) (hk : Ev (1 ≤ k)) (he : Ev (k = e.k)) :
    Short k e.G v := by
  refine CloseAPI.of_slice hk ?_ (fun t =>
    (RBall.iff.mp (h.slice t)).2.trans (by aprice [he]))
  filter_upwards [h.band, he] with _ hb he
  rwa [he]

lemma Loss.short (h : Loss e v) (hk : Ev (1 ≤ k)) (he : Ev (k = e.k)) :
    Short k (fee e) v := by
  refine CloseAPI.of_l2 hk ?_ (RBall.iff.mp h.volume).2
  filter_upwards [h.band, he] with _ hb he
  rwa [he]

variable [BaseAPI] [TimeAPI]

lemma Loss.size [CutAPI] (h : Loss e v) (b : Board e) : Size e v := by
  refine size_of b h.band ((RBall.iff.mp h.volume).2.trans ?_)
    (fun t => ((h.short b.one (.of_forall rfl)).slice t).trans ?_)
  all_goals aprice [b.basic, b.big]

lemma Size.token (h : Size e v) (b : Board e)
    {Q : Hy ℝ} (hq : e.G ≲[faint] Q) :
    TokenBound e.k (Q⁻¹ • v) := by
  refine Short.token b.one (CloseAPI.of_slice b.one ?_ ?_)
  · filter_upwards [h.band] with _ hl
    obtain ⟨w, hw⟩ := hl
    exact ⟨Q⁻¹ • w, by rw [LinearMap.map_smul_of_tower, hw]⟩
  intro t
  simp only [LinearMap.map_smul_of_tower, Pi.smul_apply]
  exact (RBall.iff.mp ((h.slice t).rsmul .rfl)).2.trans (by aprice [hq])

end

open Front WGeo

variable [Pace] [Span] [Mosaic] {i : HPane} {p q r s : Hy ℝ} {f : Hy Event}

section
variable [SiteAPI]

/-- Comparable loads. -/
lemma Readable.loads [GoodSpan] (c : Readable i e p q) (d : Readable i f r s)
    (hn : Ev (Neighbors e f)) :
    e.load ≐[faint] f.load := by
  unfold Neighbors NearRadius at hn
  aprice [hn, c.gear, d.gear, c.board.basic, d.board.basic]

/-- Absorb any modest local-load gain. -/
lemma Readable.saving (c : Readable i e p q) :
    e.load ^ (-0.001 : ℝ) ≲[faint] N ^ (-10 * nullGain) := by
  unfold nullGain
  price [positive_N, big_N, c.board.freq_floor]

end

variable [Stage] [Kit] [RakeData] [SiteAPI] [CutAPI] {x y z t : Hy RunField}

lemma Deployed.sound [Yard] [EntryAPI] [LabelAPI]
    {n : Hy Net} (c : Deployed i e p q x y n) : Ev (Sound n) := by
  rcases c.either with h | ⟨t, h⟩
  · exact h.mono fun h => by rw [h]; exact .nil
  · filter_upwards [h, c.paid.good, LabelAPI.labels (t.left.rake c.board) e.center.1]
      with _ h hg hl
    rw [h] at *
    exact Sound.leaf hg hl

variable [TieSym] [RawKit]

omit [RakeData] in
lemma PairRun.view [OpticsAPI] (c : PairRun i e p q x y) : Ev (Optics e .actual) := by
  filter_upwards [OpticsAPI.actual, c.board.dyad, c.tile] with _ h hk ht
  exact h e ((mem_events _).mpr ⟨hk, ht⟩)

/-- Idealized tie. -/
abbrev ideal (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) : Hy RawField :=
  emit e (live e p q x y)

/-- Comparison package for a pair of legs: actual and ideal ties
have size bounds, and differ by a cheap field. Both size bounds
will follow from the size estimate on ray emissions, given the
difference estimate. -/
structure Balanced (i : HPane) (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) :
    Prop extends PairRun i e p q x y where
  gap : Loss e (e.correction p q x y - ideal e p q x y)
  priced : Size e (ideal e p q x y)
  actual : Size e (e.correction p q x y)

variable [Yard] [EntryAPI] [RayAPI] [GoodSpan]

section
variable [BaseAPI] [TimeAPI] [OpticsAPI] [CloseAPI]

lemma balanced_of (c : PairRun i e p q x y)
    (g : Loss e (e.correction p q x y - ideal e p q x y)) :
    Balanced i e p q x y := by
  have b := c.board
  have h := RayAPI.emission c.ready c.deploy.paid
  have hp : spent e p q ≲[faint] e.G :=
    c.spent_bound.trans (by aprice [c.gear, b.basic])
  have z : Size e (ideal e p q x y) :=
    size_of b ((b.one.and c.view).mono fun h => emit_range h.1 h.2 _)
      (h.volume.trans (by aprice [hp]))
      (fun t => (h.slice t).trans (by aprice [hp]))
  exact ⟨c, g, z, .of_sub (g.size b) z⟩

end

/-! ## Comparison of blocks -/

namespace Balanced

lemma force (c : Balanced i e p q x y) {F : Hy RawField} (h : GoodForce F) :
    Capture (cbra (e.correction p q x y) F) (traceF e p q F x y)
      (P (mark i) * m) (Ev (Keep e p q)) True := by
  apply (c.deploy.captureF h).via
  have hc := c.gap.test F (h.bound e.k c.board.dyad)
  simp only [cbra_sub_left] at hc
  exact hc.trans (by aprice [c.saving, c.gear, c.board.basic, c.board.big])

variable [BaseAPI]

/-- Compare C blocks by L² cost alone. -/
lemma pair_c [KitCost] (c : Balanced i e p q x y) (d : Balanced i f r s z t)
    (hm : Ev (MaskC e f)) :
    Capture (blockC e p q f r s x y z t) (traceC e p q f r s x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f r s))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) := by
  apply (c.deploy.captureC d.deploy hm).via
  have cmp := c.loads d.toReadable (hm.mono And.left)
  have g := pairK d.actual.volume c.gap.volume
  have h := pairK d.gap.volume c.priced.volume
  simp only [map_sub, cbra_sub_right] at g
  simp only [cbra_sub_left] at h
  refine join_gap (g.trans ?_) (h.trans ?_)
  all_goals
    aprice [cmp, c.gear, d.gear, c.saving, c.board.slow, d.board.slow,
      c.board.big, c.board.basic, d.board.basic]

end Balanced

variable [BaseAPI] [TimeAPI] [CloseAPI] [KitSym] [StageCost] [StageDuo]
  [ReflectionAPI] [BeamAPI] [PhysicalBeamAPI] [TieSymOK] [KitSymOK]
  [LabelAPI] [AlphaAPI] [BandsAPI] [ExposeAPI] [DemodAPI]

section
variable [Primitive] [Pencil.API] [KitPencil] [ExtractionBandsAPI]
  [ExtractionCost] [BreachAPI] [RawBasic]

/-- In B, evaluate the vertex with the actual tie as the low
leg; then pass to the ideal tie by a bound on `ask` on cheap inputs. -/
lemma PairRun.pair_b (c : PairRun i e p q x y) (d : Balanced i f r s z t)
    (hm : Ev (MaskB e f)) (ho : Ev (e.k ≤ min p q)) :
    Capture (blockB e p q f r s true x y z t) (traceB e p q f r s x y z t)
      (P (mark i) ^ 2) (Ev (Keep e p q ∧ Keep f r s))
      (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t) := by
  apply (c.send.captureB d.deploy hm).via
  have cmp := c.loads d.toReadable (hm.mono And.left)
  have g := c.cube_gap ho (d.actual.short c.board.one hm.right)
  have hx := c.left.modest
  have hy := c.right.modest
  have h := (c.board.reports p q hx hy).ask_bound c.board hx hy (d.gap.short c.board.one hm.right)
  simp only [ask_sub] at h
  refine join_gap (g.trans ?_) (h.trans ?_)
  all_goals aprice [cmp, c.gear, d.gear, c.saving, c.board.big, c.board.basic, d.board.basic]

/-- In A, replace the vertex; replace the correction using
`Loss.test`, paying for the cut Hessian field pointwise. -/
lemma Balanced.solo_a [OpticsAPI] [SlotAPI] (c : Balanced i e p q x y)
    (ha : Ev (e.tile.Active e.k)) (ho : Ev (e.k ≤ min p q)) (hz : Tested i z) :
    Capture (blockA e p q true z x y) (traceA e p q z x y)
      (P (mark i)) (Ev (Keep e p q)) (Lively i z ∨ Lively i x ∨ Lively i y) := by
  apply (c.deploy.captureA hz).via
  let v : Hy RawField := injectPair z
  let n : Hy Net := live e p q x y
  have b := c.board
  have g := c.vote_gap ho (CloseAPI.short hz.modest b.one b.poly)
  have pr := hz.modest.price (BandsAPI.cut b.one) b.poly .struck
  have h := c.gap.test (opK v) pr.point
  refine rebase_norm (x :=
    (vote e.k p q • e.cube true (cut e.k v) (band p x) (band q y) -
      ask e (sent e p q x y) (cut e.k v)) +
    cbra (e.correction p q x y - emit e n) (opK v)) ?_ ?_
  · dsimp only [v] at h ⊢
    mvbound [g, h]
    aprice [c.gear, c.saving, b.big, b.basic]
  have hn : Ev (n = sent e p q x y) := live_on ha
  filter_upwards [b.dyad, b.one, c.view, hn] with _ hd hk ho hn
  change blockA _ _ _ _ _ _ _ - crossA e n v = _
  rw [← hn, probe_eq hk ho, cbra_sub_left, blockA, add_sub_add_comm, band, cutTop_eq hd]

end

variable [CovarianceAPI] [MirrorOK] [RM.KernelAPI] [LocalGeoAPI] [SnapAPI] [LampAPI] [TieKernelAPI]
  [OpticsAPI] [SlotAPI]

/-- Assemble comparison: pre-cut estimate, Fubini,
error transfer, emission volume and slice estimates. -/
lemma Readable.balance (h : Readable i e p q) (hx : Tested i x) (hy : Tested i y) :
    Balanced i e p q x y := by
  have c : PairRun i e p q x y := ⟨h, hx, hy⟩
  have b := c.board
  obtain ⟨s, hs, eq⟩ := c.source
  refine balanced_of c
    (b.loss (s := s - deposit e (live e p q x y)) ?_ hs.error)
  filter_upwards [hs.ok, eq, b.one, c.view, b.cont_reach, c.deploy.sound] with _ ok eq hk ho hc hn
  obtain ⟨d, p, he⟩ := emit_finish hk ho hc hn
  refine ⟨?_, ok.1.sub d, fun x => ?_⟩
  · rw [eq, map_sub, ← he]
  · simp only [Pi.sub_apply, ok.2 x, p x]

variable [Primitive] [Pencil.API] [KitPencil] [ExtractionBandsAPI]
  [ExtractionCost] [BreachAPI] [RawBasic]
  [KitCost]

omit [Span] [GoodSpan] in
public theorem readAPI : ReadAPI where
  token h _ _ hx hy :=
    (h.balance hx hy).actual.token h.board (by aprice [h.gear, h.board.basic])
  a h ha ho _ _ _ hx hy hz := (h.balance hy hz).solo_a ha ho hx
  b h g hm ho _ _ _ _ hx hy hz ht := PairRun.pair_b ⟨h, hx, hy⟩ (g.balance hz ht) hm ho
  c h g hm _ _ _ _ hx hy hz ht := (h.balance hx hy).pair_c (g.balance hz ht) hm
  force h _ hf _ _ hx hy := (h.balance hx hy).force hf

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.readAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
