module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Rooms
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Carrier
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.MVT

/-!
# Budgeting the aperture scripts

For the tilted islands, common way of budgeting a lane script
and explaining the widths. Applies to any of the rosters.
* well-spaced modes at the clock and probe;
* room and rate prices even *before* narrowing the spatial widths;
* comparative cost across workspace caps.

In P the same score is rendered in two widths. The price of comparison
is much smaller than the tilt scales because even the clock phase
varies very little. A similar price holds even in K, though the lane
markers and rates come from vertical sectors and pose geometry.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open LeadingFrame NonlinearStack Material

variable {n J : ℕ} {I : Type}

lemma norm_key {m : Orr.Mesh} {j} (hj : j ∈ m.keys) : ‖j‖ ≤ ‖m.J‖ := by
  exact norm_le_norm_of_abs_le_abs ((abs_le.mpr hj.2).trans (le_abs_self _))

lemma Scenery.lit [Params] [Farm] [Fintype I] [DecidableEq I]
    {P shore : Set AsymptoticVector3} {c : Script n} {t}
    (h : Scenery P shore c t) {a : Angles I n} {q z} (hq : c.Use q)
    (hl : (c.wick a q).lit z) :
    z.1 ∈ shore := by
  rcases h.legal.place hq hl with ⟨hr, h₁⟩ | ⟨i, h₁⟩
  · exact h.shore_room hr z.1 (by rw [h₁]; exact one_ne_zero)
  · exact h.shore_lane i z.1 (by rw [h₁]; exact one_ne_zero)

variable {c : Script n} {a : Angles I n} {B : Banner I J}
  {P shore : Set AsymptoticVector3} {r : 𝓡} {t : ℝ}

section
variable [Params] [Farm]

/-- Spatial budgeting even before complete gates.
`P` is a through-direction for the **rooms**, wider by a factor r than
the Banner directions. -/
structure Canopy (B : Banner I J) (P : Set AsymptoticVector3) (r : 𝓡) : Prop where
  land : B.W ⊆ yard 8
  thick : B.Thick
  small : 1 < ‖r‖
  wider : ∀ v ∈ B.xdirs, r • v ∈ P
  rooms : B.xdirs ⊆ P
  through : P ⊆ broad
  da (k) : 1 ≤ ‖B.da k‖

/-- Pure mode spelling requirements. -/
structure Key (slot : I → Slot J) (k : I) (m : I → 𝓡) (cost : ℝ) : Prop where
  tick : m k = 1
  here (i) : m i = 0 ∨ slot i = slot k ∧ m i ∈ cInt ∧ ‖m i‖ ≤ cost

structure Spelling (c : Script n) (a : Angles I n) (slot : I → Slot J) : Prop where
  clearance : c.rinse →
    slot a.one < slot a.two ∧ slot a.two < slot a.clkTick
  later : slot a.clkTick < slot a.probeTick
  clock (i) : Key slot a.clkTick (a.clock i) 1
  probe (i) : ∀ j ∈ c.mesh.keys, Key slot a.probeTick (a.probe i j) ‖c.mesh.J‖
  ni (i) : NearlyInternalOn (a.probe i) c.mesh.keys

/-- Readiness at the Banner widths, without reference to gate assembly. -/
structure Stand (B : Banner I J) (c : Script n) (a : Angles I n)
    (shore P : Set AsymptoticVector3) (r : 𝓡) (t : ℝ) : Prop where
  canopy : Canopy B P r
  meter : Spelling c a B.slot
  pace : ∀ q, c.Use q → ∀ k, B.slot k = B.slot (a.tick q) → ‖r‖ ≤ ‖B.da k‖
  keys : ‖c.mesh.J‖ ≤ ‖r‖
  scenery : Scenery P shore c t
  price : 1 ≤ t
  dew (s) : s ≤ 15 → c.GridCost B (c.dew s) 1

lemma Canopy.stamp (h : Canopy B P r) {f} (hf : Modest P f) : Script.Stamp B f 1 :=
  ⟨hf.reg.mono (subset_univ _), fun x _ => (hf.jet x).mono_set h.rooms⟩

namespace Stand

variable (h : Stand B c a shore P r t)
include h

private lemma mark {q} (hq : c.Use q) {m A} (hk : Key B.slot (a.tick q) m A)
    {d : ℝ} (hd : 0 ≤ d) (hb : A * d ≤ ‖r‖) : Banner.TickMark B (a.tick q) m d where
  one := hk.tick
  integer k := by
    rcases hk.here k with hz | ⟨_, hi, _⟩
    · simp [hz]
    · exact hi
  here k e := (hk.here k).resolve_right fun h => e h.1
  bound k := by
    rcases hk.here k with hz | ⟨e, _, hv⟩
    · rw [hz, norm_zero, zero_mul]; exact norm_nonneg _
    · exact (mul_le_mul_of_nonneg_right hv hd).trans (hb.trans (h.pace q hq k e))

lemma cellar : c.Cellar a B where
  legal := h.scenery.legal
  w_add := fun hx hy => h.canopy.thick hx hy
  da := h.canopy.da
  clearance := h.meter.clearance
  later := h.meter.later
  clock i := h.mark (q := .clock) trivial (h.meter.clock i)
    (norm_nonneg _) (by simpa using h.keys)
  probe i j hj := h.mark (q := .probe) trivial (h.meter.probe i j hj)
    zero_le_one (by simpa using h.keys)
  probe_ni := h.meter.ni
  room s _ := h.canopy.stamp (h.scenery.room.modest s)
  lane s _ i := h.canopy.stamp ((h.scenery.lane i).modest s)
  dew := h.dew

private lemma rate (i) (b) (hb : b ∈ (c.lane i).keys) :
    RegularOn ((c.lane i).rate b) B.W ∧ ∀ x ∈ B.W, JetBound P ((c.lane i).rate b) x t := by
  have hc := h.scenery.menu i
  exact ⟨(hc.reg b hb).mono h.canopy.land, fun x hx =>
    (hc.fees b hb x (h.canopy.land hx)).2.1.mono_set h.canopy.through⟩

theorem budget [Fintype I] [DecidableEq I] (hb : B.OK) (hc : shore ⊆ B.core)
    (hu : ∀ q, c.Use q → (c.wick a q).Uses B (B.slot (a.tick q)))
    {w} (hr : c.rinse → Script.Buttons a B w t) : c.Budget a B w t where
  toCellar := h.cellar
  ok := hb
  uses := fun {q} => hu q
  core := fun rinse x _ hn => hc (h.scenery.shore_room rinse x hn)
  lane_core := fun i x _ hn => hc (h.scenery.shore_lane i x hn)
  price := h.price
  rate i b hx :=
    ⟨(h.rate i b hx).1, fun x hy => ((h.rate i b hx).2 x hy).mono_set h.canopy.rooms⟩
  rate_ni i :=
    (h.scenery.menu i).ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      (fun _ hz => ⟨hz.2, h.canopy.land hz.1⟩)
  buttons := hr

end Stand

lemma Canopy.isOpen [Fintype I] (h : Canopy B P r) : IsOpen B.W := by
  simpa [Banner.S] using h.thick.open_S.preimage
    (show Continuous (fun x => (x, (0 : I → 𝓡))) from continuous_id.prodMk continuous_const)

private lemma Canopy.delta [Fintype I] (h : Canopy B P r)
    {x y} (hx : x ∈ B.W) (hy : ‖B.dx * (y - x)‖ < 1)
    {f : AsymptoticVector3 → 𝓡} (hf : RegularOn f B.W) (hj : ∀ z ∈ B.W, JetBound P f z t) :
    ‖f y - f x‖ ≤ t * ‖r‖⁻¹ := by
  have seg : ∀ s ∈ Icc (0 : 𝓡) 1, x + s • (y - x) ∈ B.W := by
    intro s hs
    apply h.thick hx
    rw [mul_smul_comm]
    trop [hy, norm_mono hs.1 hs.2]
  refine hf.step_to h.isOpen seg ?_
  intro s hs
  have hr : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.small)
  have hz := seg s hs
  rw [← div_eq_mul_inv]
  exact ((hj _ hz).dirDerivWithin_of_smul_mem hr (h.wider _ hy.le)).norm

namespace Stand

variable [Fintype I]
variable (h : Stand B c a shore P r t)
    {z z' : Banner.Z I} (hz : z ∈ B.S)
    (d : ‖B.cap (z' - z)‖ < 1)
include h hz d

lemma drift : c.Drift a z' z ‖r‖⁻¹ := by
  have ⟨hx, ha⟩ : ‖B.dx * (z'.1 - z.1)‖ < 1 ∧ ‖B.da * (z'.2 - z.2)‖ < 1 :=
    max_lt_iff.mp d
  have move {f} (hf : Modest P f) : ‖f z'.1 - f z.1‖ ≤ ‖r‖⁻¹ := by
    simpa only [one_mul] using h.canopy.delta hz.1 hx (hf.reg.mono (subset_univ _))
      (fun x _ => hf.jet x)
  have tilt q (hq : c.Use q) k (hk : B.slot k = B.slot (a.tick q)) :
      ‖z'.2 k - z.2 k‖ ≤ ‖r‖⁻¹ := by
    have he : ‖B.da k * (z'.2 k - z.2 k)‖ < 1 := (norm_le_pi_norm _ k).trans_lt ha
    trop [he, h.canopy.small, h.pace _ hq k hk]
  refine ⟨fun _ s _ => move (h.scenery.room.modest s),
    fun i s _ => move ((h.scenery.lane i).modest s),
    fun e => ⟨tilt .one e _ rfl, tilt .two e _ rfl⟩, ?_⟩
  intro i
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun k _ => ?_
  rcases (h.meter.clock i).here k with hz | ⟨hk, _, hv⟩
  · rw [hz, zero_mul, norm_zero]; positivity
  · rw [norm_mul, Pi.sub_apply]; trop [tilt .clock trivial k hk, hv]

theorem variation [DecidableEq I] {w}
    (h' : c.Budget a B w t) (hz' : z' ∈ B.S)
    (change : c.rinse → ‖w.1 z' - w.1 z‖ ≤ t * ‖r‖⁻¹ ∧ ‖w.2 z' - w.2 z‖ ≤ t * ‖r‖⁻¹)
    {q} (hq : c.Use q) :
    ‖c.gain a w q z' - c.gain a w q z‖ ≤ t * ‖r‖⁻¹ := by
  refine (h'.pair hz' hz).strength (by positivity)
    (h.drift hz d) ?_ change _ hq
  intro i b hb
  exact h.canopy.delta hz.1 ((max_lt_iff.mp d).1) (h.rate i b hb).1 (h.rate i b hb).2

end Stand

end

/-! ## Extending prices to all labels -/

namespace Script

/-- Price the data on some land, continuing by zero with a margin. -/
structure Local (c : Script n) (B : Banner I J) (i : Fin n) (f : 𝓡 → 𝓡 → AsymptoticVector3 → 𝓡)
    (land : Set AsymptoticVector3) (t : ℝ) : Prop where
  land_open : OpenRep land
  extension : ∃ V, OpenRep V ∧ land ∪ V = univ ∧
    ∀ b ∈ (c.lane i).keys, ∀ j ∈ c.mesh.keys, ∀ x ∈ V, f b j x = 0
  ni : NearlyInternalOn (fun z : AsymptoticVector3 × 𝓡 × 𝓡 => f z.2.1 z.2.2 z.1) (land ×ˢ c.grid i)
  price : ∀ b ∈ (c.lane i).keys, ∀ j ∈ c.mesh.keys,
    RegularOn (f b j) land ∧ ∀ x ∈ land, JetBound B.xdirs (f b j) x t

lemma seal_cost {f : Density n} {land : Fin n → Set AsymptoticVector3}
    (hf : ∀ i, c.Local B i (f i) (land i) t)
    (ht : 0 ≤ t) : c.GridCost B f t := by
  constructor
  · intro i
    obtain ⟨V, ho, h, hz⟩ := (hf i).extension
    refine niOn_of_cover (U := fun
      | false => land i ×ˢ univ
      | true => V ×ˢ univ) ?_ ?_ ?_
    · rintro (_ | _)
      · exact (hf i).land_open.prod OpenRep.univ
      · exact ho.prod OpenRep.univ
    · intro z _
      rcases (show z.1 ∈ land i ∪ V from h.symm ▸ trivial) with hv | hv
      · exact mem_iUnion.mpr ⟨false, hv, trivial⟩
      · exact mem_iUnion.mpr ⟨true, hv, trivial⟩
    · rintro (_ | _)
      · exact (hf i).ni.mono fun _ h' => ⟨h'.2.1, h'.1.2⟩
      · exact (NearlyInternalOn.const 0).congr fun _ h' =>
          hz _ h'.1.2.1 _ h'.1.2.2 _ h'.2.1
  intro i b hb j hj
  obtain ⟨V, ho, h, hz⟩ := (hf i).extension
  obtain ⟨hr, hc⟩ := (hf i).price b hb j hj
  constructor
  · have he : RegularOn (f i b j) V := (RegularOn.const 0).congr fun _ hx => hz _ hb _ hj _ hx
    exact (hr.union he (hf i).land_open ho).mono (by rw [h]; apply subset_univ)
  intro x _
  rcases (show x ∈ land i ∪ V from h.symm ▸ trivial) with hl | hv
  · exact hc _ hl
  · refine ((JetBound.const 0).mono (by simpa)).congr ?_
    filter_upwards [ho.isOpen.mem_nhds hv] with _ he using hz _ hb _ hj _ he

end Script

/-- The envelope's location and width. The peak can vary at price one,
the width itself is not small and its price is its norm. -/
structure Horizon (l : Lane) (B : Banner I J) (land : Set AsymptoticVector3) : Prop where
  land_open : OpenRep land
  confined : Confined land l.room
  peak_ni : NearlyInternalOn (Function.uncurry l.peak) (l.keys ×ˢ land)
  width_ni : NearlyInternalOn (Function.uncurry l.width) (l.keys ×ˢ land)
  peak : ∀ b ∈ l.keys, RegularOn (l.peak b) land ∧
    ∀ x ∈ land, JetBound B.xdirs (fun y => l.peak b y - l.peak b x) x 1
  width : ∀ b ∈ l.keys, RegularOn (l.width b) land ∧
    ∀ x ∈ land, 1 ≤ ‖l.width b x‖ ∧ JetBound B.xdirs (l.width b) x ‖l.width b x‖

namespace Horizon

variable {l : Lane} {land : Set AsymptoticVector3}

theorem static {w : 𝓡} (hw : 1 ≤ ‖w‖)
    (ep : l.peak = fun _ _ => 0)
    (ew : l.width = fun _ _ => w) :
    Horizon l B univ where
  land_open := .univ
  confined := fun _ _ => trivial
  peak_ni := by rw [ep]; exact .const _
  width_ni := by rw [ew]; exact .const _
  peak := by rw [ep]; exact fun _ _ => ⟨.const _, fun _ _ => (JetBound.const _).mono (by simp)⟩
  width := by rw [ew]; exact fun _ _ => ⟨.const _, fun _ _ => ⟨hw, .const _⟩⟩

lemma nz (h : Horizon l B land) {b x} (hb : b ∈ l.keys) (hx : x ∈ land) :
    l.width b x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le ((h.width b hb).2 x hx).1)

lemma window (h : Horizon l B land) {s} (hs : s ≤ 64) {b} (hb : b ∈ l.keys) (p : 𝓡) :
    RegularOn (l.window s b p) land ∧ ∀ x ∈ land, JetBound B.xdirs (l.window s b p) x 1 := by
  let g := fun y => (p - l.peak b y) / l.width b y
  have hg : RegularOn g land :=
    ((RegularOn.const p).sub (h.peak b hb).1).div (h.width b hb).1 fun _ => h.nz hb
  refine ⟨(regular_bell s).comp hg (mapsTo_univ ..), ?_⟩
  intro x hx
  rcases le_or_gt ‖g x‖ 1 with hsmall | hlarge
  · obtain ⟨hle, hw⟩ := (h.width b hb).2 _ hx
    have ha : JetBound B.xdirs (fun y => p - l.peak b y) x ‖l.width b x‖ := by
      have hn : ‖p - l.peak b x‖ ≤ ‖l.width b x‖ := by
        simp only [g, norm_div] at hsmall
        trop [hle, hsmall]
      rw [show (fun y => p - l.peak b y) =
          (fun y => (p - l.peak b x) - (l.peak b y - l.peak b x)) by funext; ring]
      exact ((JetBound.const _).sub ((h.peak b hb).2 x hx)).mono (max_le hn hle)
    exact (jet_bell s _).comp_ball ((ha.div hw (h.nz hb hx) le_rfl).mono (by trop [hle]))
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    have hat := hg.continuousOn.continuousAt (h.land_open.isOpen.mem_nhds hx)
    filter_upwards [hat.norm.eventually (lt_mem_nhds hlarge)] with y (hy : 1 < ‖g y‖)
    refine bell_zero hs (show 1 ≤ |g y| from le_of_not_gt fun hh => ?_)
    exact hy.not_ge
      (by simpa using norm_le_norm_of_abs_le_abs (show |g y| ≤ |1| by simpa using hh.le))

end Horizon

variable [Params] [Farm]

theorem Scenery.dew (h : Scenery P shore c t) (hB : Canopy B P r)
    {land : Fin n → Set AsymptoticVector3} (hf : ∀ i, Horizon (c.lane i) B (land i))
    (s) (hs : s ≤ 15) :
    c.GridCost B (c.dew s) 1 := by
  have hn : NearlyInternal c.mesh.slope := by
    unfold Orr.Mesh.slope
    rw [h.legal.linear]
    exact NearlyInternalOn.id.mul (.const _)
  refine Script.seal_cost (land := land) ?_ zero_le_one
  intro i
  have hp := h.lane i
  constructor
  · exact (hf i).land_open
  · refine ⟨_, hp.shade_open, eq_univ_of_forall ((hf i).confined.cover), ?_⟩
    intro b hb j hj x hx
    rw [Script.dew, hp.shade_zero (by omega : s < 64) hx, zero_mul]
  · have maps : MapsTo (fun z : AsymptoticVector3 × 𝓡 × 𝓡 => (z.2.1, z.1)) (land i ×ˢ c.grid i)
        ((c.lane i).keys ×ˢ land i) := fun _ hz => ⟨hz.2.1, hz.1⟩
    exact ((hp.modest s).reg.ni.comp NearlyInternalOn.id.fst (mapsTo_univ ..)).mul
      ((regular_bell s).ni.comp
        (((hn.comp NearlyInternalOn.id.snd.snd (mapsTo_univ ..)).sub ((hf i).peak_ni.comp
          (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst) maps)).div
          ((hf i).width_ni.comp (NearlyInternalOn.id.snd.fst.prod NearlyInternalOn.id.fst) maps)
          (fun _ hz => (hf i).nz hz.2.1 hz.1))
        (mapsTo_univ ..))
  intro b hb j hj
  have hw := (hf i).window (by omega : s ≤ 64) hb (c.mesh.slope j)
  have hm := (hp.modest s).mono hB.rooms
  exact ⟨(hm.reg.mono (subset_univ _)).mul hw.1,
    fun x hx => ((hm.jet x).mul (hw.2 x hx)).mono (by simp)⟩

/-- Sharpen a broad estimate when passing to narrower widths. -/
lemma Canopy.narrow (h : Canopy B P r)
    {g : AsymptoticVector3 → 𝓡} {x} (hg : JetBound broad g x t)
    {c : ℝ} (hle : t ≤ c * ‖r‖) (hx : ‖g x‖ ≤ c) :
    JetBound B.xdirs g x c := by
  refine JetBound.of_dirDerivWithin hg.reg hx (fun v hv => ?_)
  have hr : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h.small)
  exact ((hg.dirDerivWithin_of_smul_mem hr (h.through (h.wider _ hv))).mono_set
    (h.rooms.trans h.through)).mono ((div_le_iff₀ (norm_pos_iff.mpr hr)).mpr hle)

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
