module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Series
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

namespace Bright
open Skyline

-- Shared contexts within each stage (including some hypotheses only
-- needed for parts of that stage).

variable [Params] [FarApart] [MovingLoop]

/-!
## Echoes supported on the angular region
-/

section
variable [MovingLoop.Wind] [MovingLoop.Room]
variable {slow : Bool} {f g : Echo} {M N : ℝ}

/-- Symbol supported in the angular region. -/
structure Glow (slow : Bool) (d₀ : Dial) (f : Echo) : Prop extends ClearEcho slow d₀ f where
  off {x} : x ∈ plain.dom → x.2 ∉ d₀.ang → ∀ α, Packet.ev (x, α) f = 0

section
variable {D : Dial}

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem Glow.at_off (hf : Glow slow D f) {x} (hx : x ∈ plain.dom) (ha : x.2 ∉ D.ang) :
    D.At f x 0 :=
  Dial.at_of_ev_zero hx (hf.off hx ha)

theorem Glow.neg (hf : Glow slow D f) : Glow slow D (-f) :=
  ⟨hf.toClearEcho.neg, fun hx ha α => by rw [map_neg, hf.off hx ha α, neg_zero]⟩

theorem Glow.add (hf : Glow slow D f) (hg : Glow slow D g) : Glow slow D (f + g) :=
  ⟨hf.toClearEcho.add hg.toClearEcho, fun hx ha α => by
    rw [map_add, hf.off hx ha, hg.off hx ha, add_zero]⟩

end

theorem Glow.mul (hf : Glow slow D f) (hg : ClearEcho slow D g) : Glow slow D (f * g) :=
  ⟨hf.toClearEcho.mul hg, fun hx ha α => by rw [map_mul, hf.off hx ha, zero_mul]⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Glow.smul (hf : Glow slow D f) (c : 𝓡) : Glow slow D (c • f) := by
  refine ⟨hf.toClearEcho.smul _, fun hx ha => ?_⟩
  have h := (hf.at_off hx ha).smul c
  rw [mul_zero] at h
  exact h.ev_zero

theorem Glow.stride (hf : Glow slow D f) : Glow slow D (strideE f) :=
  ⟨hf.toClearEcho.strideE, fun hx ha =>
    (hf.strideE_at hx (fun z _ => hf.at_off (Screen.setZ_mem hx z) (by
      rwa [Frame.setZ_prod]))).ev_zero⟩

theorem Glow.rot (hf : Glow slow D f) : Glow slow D (D.rot f) := by
  refine ⟨hf.toClearEcho.rot, fun hx ha => ?_⟩
  have h := hf.rot_at (hf.at_off hx ha)
  rw [zero_mul] at h
  exact h.ev_zero

end

/-- Ball of corrections for a Picard solution. -/
structure Spark (slow : Bool) (D : Dial) (f : Echo) (M : ℝ) : Prop extends Glow slow D f where
  cost {x} : x ∈ plain.dom → D.At f x M

namespace Spark
variable {D : Dial}

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem mono (hf : Spark slow D f M) (hle : M ≤ N) : Spark slow D f N :=
  ⟨hf.toGlow, fun hx => (hf.cost hx).mono hle⟩

theorem add (hf : Spark slow D f M) (hg : Spark slow D g N) :
    Spark slow D (f + g) (max M N) :=
  ⟨hf.toGlow.add hg.toGlow, fun hx => (hf.cost hx).add_max (hg.cost hx)⟩

theorem neg (hf : Spark slow D f M) : Spark slow D (-f) M :=
  ⟨hf.toGlow.neg, fun hx => (hf.cost hx).neg⟩

theorem smul (hf : Spark slow D f M) (c : 𝓡) :
    Spark slow D (c • f) (‖c‖ * M) :=
  ⟨hf.toGlow.smul _, fun hx => (hf.cost hx).smul _⟩

end

theorem mul (hf : Spark slow D f M) (hg : ClearEcho slow D g)
    (h : ∀ x ∈ plain.dom, D.At g x N) : Spark slow D (f * g) (M * N) :=
  ⟨hf.toGlow.mul hg, fun hx => (hf.cost hx).mul (h _ hx)⟩

theorem zero (h : 0 ≤ M) : Spark slow D 0 M :=
  ⟨⟨ClearEcho.zero, fun _ _ _ => map_zero _⟩, fun hx => (Dial.At.zero hx).mono h⟩

theorem box (slow D) (h : 0 ≤ M) : IsBox {f | Spark slow D f M} where
  zero := zero h
  add := fun _ _ hf hg => (add hf hg).mono (max_self _).le
  smul := fun _ _ ha hf => (smul hf _).mono (mul_le_of_le_one_left h ha)
  isClosed := by
    rw [isClosed_iff_frequently]
    simp only [mem_ofPred]
    intro f hf
    exact ⟨⟨isClosed_iff_frequently.mp isClosed_clearEcho _ (hf.mono
      (fun _ g => g.toClearEcho)), fun {x} hx ha α =>
        isClosed_iff_frequently.mp (isClosed_eq (Packet.continuous_ev (x, α))
          continuous_const) _ (hf.mono (fun _ g => g.off hx ha α))⟩,
      fun hx => isClosed_iff_frequently.mp (Dial.isClosed_at D _ M) _
        (hf.mono (fun _ g => g.cost hx))⟩
  isBounded := (Metric.isBounded_closedBall (x := 0) (r := M)).subset
    (fun f hf => mem_closedBall_zero_iff.mpr (D.norm_le (fun _ => cost hf)))

end Spark

end

open ChargingGeometry

variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [ChargingGeometry.Ray]
variable {b : Block} {s : Strip}

namespace Shell

abbrev Z := (𝓡 × 𝓡) × 𝓡

def split : EchoPt ≃L[𝓡] SkinPt × Z :=
  ((ContinuousLinearEquiv.prodAssoc 𝓡 SkinPt 𝓡 𝓡).prodCongr
    (ContinuousLinearEquiv.refl 𝓡 𝓡)).trans (ContinuousLinearEquiv.prodAssoc _ _ _ _)

abbrev here (p : SkinPt) (z : Z) : EchoPt := split.symm (p, z)

def tags : Set Z := (yBand.dom ×ˢ qBand.dom) ×ˢ univ

def ok (b : Block) (s : Strip) : Set Z := tags ∩ {z | gate b s z.1.2 ≠ 0}

omit [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
theorem here_mem {p z} (hp : p ∈ skin.dom) (hz : z ∈ tags) : here p z ∈ drum.dom :=
  ⟨⟨⟨hp, hz.1.1⟩, hz.1.2⟩, trivial⟩

omit [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
theorem tags_mem {x} (hx : x ∈ drum.dom) : (split x).2 ∈ tags :=
  ⟨⟨hx.1.1.2, hx.1.2⟩, trivial⟩

omit [FarApart] [MovingLoop] [Ray] in
theorem ok_open (b s) : IsOpen (ok b s) :=
  ((yBand.isOpen_dom.prod qBand.isOpen_dom).prod isOpen_univ).inter (isOpen_ne_fun
    ((differentiableOn_univ.mp (SkylineLaw.gate_mask b s).reg.diff).continuous.comp
      continuous_fst.snd) continuous_const)

abbrev v (b s) (z : Z) := lab b s z.1.2

omit [FarApart] [MovingLoop] [Ray] in
theorem v_reg (b s) : RegularOn (v b s) (ok b s) :=
  (SkylineLaw.lab_regular b s).after RegularOn.id.fst.snd

omit [MovingLoop] [Ray] in
theorem safe (b s z) (hz : z ∈ ok b s) : SafeOn hours.dom (v b s z) :=
  .inl (SkylineLaw.gate_safe hz.2)

theorem green {z} (hz : z ∈ ok b s) :
    Green hours.dom (Ray.P (v b s z)) (Ray.solve (v b s z)) :=
  Ray.solver.green hours_band (safe b s _ hz)

abbrev feed (f : TrigonometricField drum) (w : SkinPt × Z) := f (split.symm w)

omit [MovingLoop] [Layout] [Selected] [SkylineLaw] [Ray] in
theorem feed_reg (b s f) : RegularOn (feed f) (skin.dom ×ˢ ok b s) :=
  f.reg.comp
    (RegularOn.id.clm split.symm.toContinuousLinearMap)
    (fun _ h => here_mem h.1 h.2.1)

abbrev lift (b s f) := fibers Ray.solve (v b s) (feed f)

omit [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
theorem slice_reg (f : TrigonometricField drum) {z} (hz : z ∈ tags) :
    RegularOn (fun p => f (here p z)) skin.dom :=
  f.reg.comp (((RegularOn.id.prod (.const z.1.1)).prod (.const z.1.2)).prod (.const z.2))
    (fun _ hp => here_mem hp hz)

open scoped Classical in
/-- Slice-by-slice solution on the gate. -/
def raw (b s) (f : TrigonometricField drum) (x : EchoPt) :=
  if gate b s x.1.2 ≠ 0 then lift b s f (split x) else 0

omit [SkylineLaw] in
theorem raw_eq {x} (hg : gate b s x.1.2 ≠ 0) (f) :
    raw b s f x = lift b s f (split x) := ite_eq_left hg

omit [SkylineLaw] in
theorem raw_here {z} (hz : z ∈ ok b s) (f p) :
    raw b s f (here p z) = Ray.solve (v b s z) (fun q => f (here q z)) p :=
  raw_eq (x := here p z) (b := b) (s := s) hz.2 f

/-- Supremum norm bound on each passive fiber. -/
theorem raw_bound (b s f) {x} (hx : x ∈ drum.dom) {A}
    (ha : ∀ p ∈ skin.dom, ‖f (here p (split x).2)‖ ≤ A) :
    ‖raw b s f x‖ ≤ A := by
  unfold raw
  split
  next hg =>
    exact (green (b := b) (s := s) ⟨tags_mem hx, hg⟩).bound (slice_reg f (tags_mem hx))
      ha _ hx.1.1.1
  rw [norm_zero]
  exact (norm_nonneg _).trans (ha _ hx.1.1.1)

theorem raw_clm (b s) {x} (hx : x ∈ drum.dom) :
    ∃ L : TrigonometricField drum →L[𝓒] 𝓒, ∀ f, raw b s f x = L f := by
  by_cases h : gate b s x.1.2 = 0
  · exact ⟨0, fun f => by simp [raw, h]⟩
  have g := green (b := b) (s := s) ⟨tags_mem hx, h⟩
  let L : TrigonometricField drum →ₗ[𝓒] 𝓒 :=
    { toFun := fun f => raw b s f x
      map_add' := fun f j => by
        rw [raw_eq h, raw_eq h, raw_eq h]
        exact g.add (slice_reg f (tags_mem hx)) (slice_reg j (tags_mem hx)) hx.1.1.1
      map_smul' := fun c f => by
        rw [raw_eq h, raw_eq h]
        exact g.smul c (slice_reg f (tags_mem hx)) hx.1.1.1 }
  exact ⟨L.mkContinuous 1 (fun f => (raw_bound _ _ f hx (fun _ _ => f.norm_apply_le _)).trans_eq
    (one_mul _).symm), fun _ => rfl⟩

theorem raw_star (b s) {x} (hx : x ∈ drum.dom) (f) :
    raw b s (star f) x = star (raw b s f x) := by
  unfold raw
  split
  next h =>
    exact (green (b := b) (s := s) ⟨tags_mem hx, h⟩).conj (slice_reg f (tags_mem hx)) hx.1.1.1
  rw [star_zero]

theorem raw_zero (b s f) {x} (hx : x ∈ drum.dom)
    (ha : ∀ p ∈ skin.dom, f (here p (split x).2) = 0) :
    raw b s f x = 0 :=
  norm_le_zero_iff.mp (raw_bound b s f hx (fun p hp => by rw [ha p hp, norm_zero]))

omit [Params] [FarApart] [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
private theorem cycle_z (p z) : here p z + Frame.ez = here (p + (0, 1)) z :=
  Prod.ext (Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)) (add_zero _)

theorem raw_period (b s) {f : TrigonometricField drum} (hp : Function.Periodic f Frame.ez)
    {x} (hx : x ∈ drum.dom) : raw b s f (x + Frame.ez) = raw b s f x := by
  let p := (split x).1
  let z := (split x).2
  change raw _ _ _ (here p z + _) = raw b s f (here p z)
  rw [cycle_z]
  unfold raw
  change (if gate b s x.1.2 ≠ 0 then _ else _) = (if gate b s x.1.2 ≠ 0 then _ else _)
  split
  next h =>
    exact (green (b := b) (s := s) ⟨tags_mem hx, h⟩).period (slice_reg f (tags_mem hx))
      (fun q _ => (congrArg f (cycle_z q z)).symm.trans (hp _)) p hx.1.1.1
  · rfl

omit [SkylineLaw] in
theorem raw_cycle (b s) {f : TrigonometricField drum} {L} (hp : Function.Periodic f (0, L))
    {x} : raw b s f (x + (0, L)) = raw b s f x := by
  rw [show x + (0, L) = (x.1, x.2 + L) from Prod.ext (add_zero _) rfl]
  unfold raw
  change (if gate b s x.1.2 ≠ 0 then _ else _) = _
  split
  · suffices e : (fun p => f (here p (split (x.1, x.2 + L)).2)) =
        (fun p => f (here p (split x).2)) by
      exact congrArg (fun g => Ray.solve (lab b s x.1.2) g (split x).1) e
    funext p
    rw [← hp (here p (split x).2)]
    exact congrArg f (Prod.ext (add_zero _).symm rfl)
  · rfl

theorem raw_spin (b s i f) {x} (hx : x ∈ drum.dom) :
    raw b s (unspin i * f) x = unspin i x * raw b s f x := by
  obtain ⟨L, H⟩ := raw_clm b s hx
  have e : raw b s (unspin i * f - unspin i x • f) x = 0 :=
    raw_zero _ _ _ hx fun p hp => by
      rw [TrigonometricField.sub_apply, TrigonometricField.mul_apply,
        TrigonometricField.smul_apply, smul_eq_mul,
        unspin_apply i hx, unspin_apply i (here_mem hp (tags_mem hx))]
      exact sub_self _
  rw [H, map_sub, map_smul, sub_eq_zero] at e
  rw [H, H]
  exact e

def layer (b : Block) (s : Strip) (f : TrigonometricField drum) :=
  TrigonometricField.build drum (raw b s f)

theorem layer_norm (b s f) : ‖layer b s f‖ ≤ ‖f‖ := by
  by_cases h : drum.Fits (raw b s f)
  · apply TrigonometricField.norm_le
    intro x hx
    rw [layer, TrigonometricField.build_apply h hx]
    exact raw_bound _ _ _ hx (fun _ _ => f.norm_apply_le _)
  · simp [layer, TrigonometricField.build, h]

end Shell

/-- Geodesic solution operator lifted to echoes; to use with `Glow` inputs. -/
def solver (b : Block) (s : Strip) (f : Echo) : Echo :=
  sealImpl ⟨fun i => Shell.layer b s (f i), squeeze_zero_norm
    (fun _ => Shell.layer_norm ..) (by simpa using f.tendsto.norm)⟩

theorem solver_component (b s f i) : solver b s f i = Shell.layer b s (f i) := by
  rw [solver, sealImpl_eq]
  rfl

theorem solver_zero (b s) : solver b s 0 = 0 :=
  Pack.ext fun i => by
    rw [solver_component, Pack.zero_apply]
    exact norm_le_zero_iff.mp ((Shell.layer_norm ..).trans_eq norm_zero)

/-! ## Symbol estimates, support and equation for the lift -/

variable [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law]
local notation "d" => dial b s

namespace Shell

def Localized (b : Block) (s : Strip) (f : EchoPt → 𝓒) : Prop :=
  ∀ x ∈ drum.dom, x.1.2 ∉ (dial b s).ang → f x = 0

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
theorem raw_loc {f : TrigonometricField drum} (hf : Localized b s f) : Localized b s (raw b s f) :=
  fun _ hx ha => raw_zero _ _ _ hx (fun _ hp => hf _ (here_mem hp (tags_mem hx)) ha)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem raw_reg {f : TrigonometricField drum}
    (hf : Localized b s f) : RegularOn (raw b s f) drum.dom := by
  have lift_reg : RegularOn (lift b s f) (skin.dom ×ˢ ok b s) :=
    Ray.solver.reg hours_band (ok_open b s) (safe b s) (v_reg b s) (feed_reg b s f)
  have gate_reg : Regular (fun x : EchoPt => gate b s x.1.2) :=
    (SkylineLaw.gate_mask b s).reg.after RegularOn.id.fst.snd
  refine regularOn_split_mask drum.isOpen.uniqueDiffOn gate_reg.ni.onSet
    (differentiableOn_univ.mp gate_reg.diff).continuous.continuousOn
    ((lift_reg.comp (RegularOn.id.clm split.toContinuousLinearMap)
      (fun _ h => ⟨h.1.1.1.1, tags_mem h.1, h.2⟩)).congr
      (fun _ h => raw_eq h.2 f)) ?_
  exact (RegularOn.const 0).congr fun x h => raw_loc hf x h.1 (fun ha => h.2 (dial_gate ha))

variable {slow : Bool} {D : Dial}

private abbrev passive (D : Dial) (z : Z) :=
  (yBand.tile.cap ×ˢ {q : 𝓡 | ‖q‖ ≤ D.qRate⁻¹}) ×ˢ {w : 𝓡 | ‖w‖ ≤ (D.rate z.1.2 z.2)⁻¹}

omit [FarApart] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray]
  [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem cap_eq (p z i j) :
    (here i j) ∈ D.cap slow (here p z) ↔
      (i, j) ∈ test slow p ×ˢ passive D z := by
  rw [test_eq_horizCap]
  exact ⟨fun h => ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.2⟩, fun h =>
    ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩⟩

omit [Choir] [Choir.Law] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
private theorem stride_feed (G) (w : SkinPt × Z)
    (hp : w.1 ∈ skin.dom) (hz : w.2 ∈ tags) :
    stride G (split.symm w) = (MovingLoop.g w.1)⁻¹ • dirDerivWithin univ ((0, 1), 0) (feed G) w := by
  have hx : split.symm w ∈ drum.dom := here_mem hp hz
  rw [stride_apply, TrigonometricField.mul_apply, invG_apply hx, Algebra.smul_def]
  unfold feed
  rw [G.pd_along split.symm.hasFDerivAt hx]
  rfl

/-- Extra allowance in the flux term. Stable on angular patches. -/
def boost (b : Block) (s : Strip) (x : PlainPt) :=
  max 1 (‖lab b s x.2‖ / ‖MovingLoop.len (Frame.t x)‖)

omit [Choir] [Choir.Law] in
private theorem transfer {F G : TrigonometricField drum} {z : Z} (hz : z ∈ ok b s) {A : ℝ}
    (hF : ∀ p ∈ skin.dom, JetBound (D.cap slow (here p z)) F (here p z) A)
    (hG : ∀ p ∈ skin.dom,
      JetBound (D.cap slow (here p z)) G (here p z) (A * boost b s (here p z).1))
    {p} (hp : p ∈ skin.dom) :
    JetBound (test slow p ×ˢ passive D z) (lift b s (F + stride G)) (p, z) A := by
  have zero : 0 ∈ passive D z :=
    ⟨⟨yBand.tile.zero_mem_cap,
        norm_zero.trans_le (inv_nonneg.mpr (zero_le_one.trans D.one_le_qRate))⟩,
      norm_zero.trans_le (inv_nonneg.mpr (zero_le_one.trans (D.one_le_rate _ _)))⟩
  let L : Z →L[𝓡] 𝓡 := (ContinuousLinearMap.snd ..).comp (.fst ..)
  have labj : JetBound (passive D z) (v b s) z (max 1 ‖v b s z‖) :=
    (JetBound.comp_linear L (x := z) (SkylineLaw.lab_cjet b s hz.1.1.2)
      (fun _ h => le_trans h.1.2 (inv_le_one_of_one_le₀ D.one_le_qRate))).mono
        (le_max_right ..)
  rw [← mul_one A]
  refine Ray.solver.jet hours_band (ok_open b s) (safe b s) (v_reg b s)
    (feed_reg b s F) (feed_reg b s G) (f := feed (F + stride G)) ?_ hz zero labj
    (.inl rfl) ?_ ?_ _ hp
  · intro w hw
    rw [feed, TrigonometricField.add_apply, stride_feed G w hw.1 hw.2.1]
  · intro q hq
    rw [Pi.one_apply, mul_one]
    exact JetBound.comp_linear split.symm.toContinuousLinearMap (x := (q, z)) (hF q hq)
      (fun _ h => (cap_eq ..).mpr h)
  · intro q hq
    have s0 : grid.Safe (v b s z) := SkylineLaw.gate_safe hz.2
    rw [Pi.one_apply, mul_one, (Ray.beam (p := q) s0 (hours_band.subset hq.1)).size_P]
    exact JetBound.comp_linear split.symm.toContinuousLinearMap (x := (q, z)) (hG q hq)
      (fun _ h => (cap_eq ..).mpr h)

omit [Layout] [Selected] [Skyline] [SkylineLaw] [Ray]
  [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem spin_sum (i) (F G : TrigonometricField drum) :
    unspin i * (F + stride G) = unspin i * F + stride (unspin i * G) := by
  rw [mul_add, stride_apply, stride_apply, TrigonometricField.dz, pd_unspin_mul,
    show (Frame.ez : EchoPt).2 = 0 from rfl, map_zero, mul_zero, zero_smul, sub_zero]
  rw [mul_left_comm]

/-- Key flux gain, including after demodulation. If the source is
`F + stride G`, we can budget for `F` itself with its full jet or
for a (possibly bigger) flux `G` with the boost factor, varying in
space and time along the slice. -/
theorem raw_jet {i} {F G : TrigonometricField drum} {A : ℝ}
    {x} (hx : x ∈ drum.dom) (ha : x.1.2 ∈ (d).ang)
    (hF : ∀ p ∈ skin.dom, let q := here p (split x).2;
      JetBound (D.cap slow q) (unspin i * F : TrigonometricField drum) q A)
    (hG : ∀ p ∈ skin.dom, let q := here p (split x).2;
      JetBound (D.cap slow q) (unspin i * G : TrigonometricField drum) q (A * boost b s q.1)) :
    JetBound (D.cap slow x) (fun y => unspin i y * raw b s (F + stride G) y) x A := by
  have H := transfer (b := b) (s := s) ⟨tags_mem hx, ang_gate ha⟩ hF hG hx.1.1.1
  refine (JetBound.comp_linear split.toContinuousLinearMap H
    (fun _ h => (cap_eq ..).mp h)).congr ?_
  filter_upwards [drum.isOpen.mem_nhds hx, split.continuous.snd.continuousAt.eventually
    ((ok_open b s).mem_nhds ⟨tags_mem hx, ang_gate ha⟩)] with y hy hgate
  rw [← raw_spin _ _ _ _ hy, spin_sum, raw_eq (x := y) hgate.2]
  rfl

theorem good {i} {f : TrigonometricField drum} (hf : Tone slow D i f)
    (hs : Localized b s f) :
    drum.Fits (raw b s f) ∧ Tone slow D i (layer b s f) := by
  refine build_drum (A := ‖f‖) (raw_reg hs)
    (fun _ => raw_period b s hf.period)
    (fun _ _ => raw_cycle b s hf.cyclic) ?_ ?_
  · intro x hx he
    by_contra h
    exact he (raw_zero b s f hx (fun p hp =>
      hf.vanishes (here_mem hp (tags_mem hx)) h))
  · intro x hx
    by_cases ha : x.1.2 ∈ (d).ang
    · have jet := raw_jet hx ha (F := f) (G := 0)
        (fun p hp => hf.norm_jet (here_mem hp (tags_mem hx))) ?_
      · simpa using jet
      · intro p hp
        simp only [mul_zero]
        exact JetBound.zero (mul_nonneg (norm_nonneg _) (zero_le_one.trans (le_max_left ..)))
    · refine (JetBound.zero (norm_nonneg _)).congr ?_
      filter_upwards [drum.isOpen.mem_nhds hx, continuous_fst.snd.continuousAt.eventually
        ((d).ang_closed.isOpen_compl.mem_nhds ha)] with y hy hout
      rw [raw_loc hs y hy hout, mul_zero]

end Shell

open Shell

variable {slow : Bool} {f g : Echo} {M : ℝ}

omit [Layout] [Selected] [Skyline] [SkylineLaw] [Ray]
  [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
theorem Glow.loc (hf : Glow slow (dial b s) f) (i) : Localized b s (f i) :=
  fun x hx ha => DFunLike.congr_fun (hf.off hx.1 ha x.2) i

theorem Glow.solver_val (hf : Glow slow d f) (i) {x} (hx : x ∈ drum.dom) :
    solver b s f i x = raw b s (f i) x := by
  rw [solver_component]
  exact TrigonometricField.build_apply (good (hf.tone i) (hf.loc i)).1 hx

theorem Glow.solved (hf : Glow slow d f) : Glow slow d (solver b s f) := by
  have h i : Localized b s (solver b s f i) := by
    intro x hx ha
    rw [hf.solver_val i hx]
    exact raw_loc (hf.loc i) _ hx ha
  refine
    { tone := ?_
      real := ?_
      flat := fun hx ha i α β => (h i _ (echo_mem hx α) ha).trans (h i _ (echo_mem hx β) ha).symm
      off := fun hx ha α => Pack.ext fun i => h i _ (echo_mem hx α) ha }
  · intro i
    rw [solver_component]
    exact (good (hf.tone i) (hf.loc i)).2
  · apply Pack.ext
    intro i
    apply TrigonometricField.ext
    intro x hx
    rw [Pack.star_apply, TrigonometricField.star_apply, hf.solver_val _ hx, hf.solver_val _ hx,
      ← raw_star _ _ hx, ← Pack.star_apply, hf.real]

theorem solver_disc {f} (hf : Disc f) (h : ∀ z, ‖z‖ < 1 → Glow slow d (f z)) :
    Disc (fun z => solver b s (f z)) := by
  refine Pack.disc_iff.mpr fun i => TrigonometricField.disc_iff.mpr fun x hx => ?_
  obtain ⟨L, H⟩ := raw_clm b s hx
  exact ((Pack.disc_iff.mp hf i).map (L.restrictScalars 𝓡)).congr fun z hz =>
    ((h z hz).solver_val i hx).trans (H _) |>.symm

omit [Ray] [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
private theorem boost_near {x y}
    (hx : x ∈ plain.dom) (hy : y ∈ plain.dom) (hn : plainNear slow (d).qRate x y) :
    boost b s y = boost b s x := by
  have hd : ‖Frame.t y - Frame.t x‖ < 1 :=
    hn.1.1.1.trans_le (inv_le_one_of_one_le₀ (tempo_one_le hx.1.1.1))
  rw [boost, boost, MovingLoop.norm_len_eq hd, SkylineLaw.lab_norm_eq _ _ hy.2 hx.2
    (hn.2.trans_le (inv_le_one_of_one_le₀ (d).one_le_qRate))]

/-- Lifted solver bound including stride-flux gain. -/
theorem solver_at (hf : Glow slow d f) (hg : Glow slow d g)
    (h : ∀ x ∈ plain.dom, (d).At f x M)
    (k : ∀ x ∈ plain.dom, (d).At g x (M * boost b s x))
    {x} (hx : x ∈ plain.dom) :
    (d).At (solver b s (f + strideE g)) x M := by
  have src := hf.add hg.stride
  by_cases ha : x.2 ∈ (d).ang
  · refine ⟨hx, fun i α => ?_⟩
    have p := echo_mem hx α
    have a q (hq : q ∈ skin.dom) := here_mem hq (tags_mem p)
    have jet := raw_jet (i := i) (F := f i) (G := g i)
      (A := M * ((d).weight α).w i) p ha
      (fun q hq => hf.jet i (a q hq) (fun y hy _ => h y hy)) ?_
    · rw [← norm_unspin_mul i, TrigonometricField.mul_apply,
        src.solver_val _ p, Pack.add_apply, strideE_apply]
      exact jet.norm
    · intro q hq w
      rw [mul_right_comm]
      exact hg.jet i (a q hq) fun y hy hn =>
        (k y hy).mono (by rw [boost_near (a q hq).1 hy hn])
  · exact (src.solved.at_off hx ha).mono (h x hx).nonneg

omit [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw]
  [Ray] [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law] in
private theorem mul_at (p : Plain) (f : Echo) (i) {x} (hx : x ∈ drum.dom) :
    (call p * f) i x = p x.1 * f i x := by
  rw [call_def, Pack.single_mul_apply, sub_zero,
    TrigonometricField.mul_apply, TrigonometricField.fst_apply _ hx]

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir] [Choir.Law]
  [MovingLoop] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
/-- Derivative on an echo component computed with passive variables fixed. -/
theorem pd (f : TrigonometricField drum) {z} (hz : z ∈ tags) {p} (hp : p ∈ skin.dom) (w) :
    TrigonometricField.pd (here w 0) f (here p z) =
      dirDerivWithin univ w (fun q => f (here q z)) p := by
  exact (f.pd_along
    (split.symm.hasFDerivAt.comp p (hasFDerivAt_prodMk_left ..)) (here_mem hp hz) w).symm

def transport (u : Plain) (f : Echo) : Echo :=
  Packet.dt f + call strain * f + strideE (call u * f)

omit [Choir] [Choir.Law] [Layout] [Selected] [Skyline] [SkylineLaw] [Ray] in
private theorem along (u : Plain) (f : Echo) {z} (hz : z ∈ tags)
    (i) {p} (hp : p ∈ skin.dom)
    (Y : Sheet) (V : SkinPt → 𝓡)
    (h : ∀ q ∈ skin.dom, f i (here q z) = Y q)
    (k : ∀ q ∈ skin.dom, u (here q z).1 * Y q = V q • Y q) :
    transport u f i (here p z) = ChargingGeometry.L V Y p := by
  have hx := here_mem hp hz
  have a : (fun q => f i (here q z)) =ᶠ[𝓝 p] Y :=
    Eventually.mono (skin.isOpen.mem_nhds hp) h
  have g : (fun q => (call u * f) i (here q z)) =ᶠ[𝓝 p] fun q => V q • Y q := by
    filter_upwards [skin.isOpen.mem_nhds hp] with q hq
    rw [mul_at _ _ _ (here_mem hq hz), h _ hq, k _ hq]
  rw [transport, Pack.add_apply, Pack.add_apply, TrigonometricField.add_apply,
    TrigonometricField.add_apply, mul_at _ _ _ hx,
    h p hp, strain_apply hx.1, strideE_apply, stride_apply,
      TrigonometricField.mul_apply, invG_apply hx,
    Packet.dt, Packet.pd_apply, TrigonometricField.dz,
    show Frame.et = here (1, 0) 0 from rfl, show Frame.ez = here (0, 1) 0 from rfl,
    pd _ hz hp, pd _ hz hp,
    dirDerivWithin_congr_near a, dirDerivWithin_congr_near g,
      ChargingGeometry.L, Algebra.smul_def, Algebra.smul_def]
  rfl

variable [Mallet]

theorem solver_eq [MalletLaw] (hf : Glow slow d f) :
    transport (Mallet.pp b s) (solver b s f) = f := by
  apply Pack.ext
  intro i
  apply TrigonometricField.ext
  intro x hx
  let z := (split x).2
  have hz : z ∈ tags := tags_mem hx
  let p := (split x).1
  have hp : p ∈ skin.dom := hx.1.1.1
  change transport _ _ i (here p z) = _
  by_cases ha : x.1.2 ∈ (d).ang
  · have hg := ang_gate ha
    have ok : z ∈ ok b s := ⟨hz, hg⟩
    let V := v b s z
    rw [along _ _ hz i hp (Ray.solve V (fun q => f i (here q z))) (Ray.P V)]
    · exact (green ok).eqn (slice_reg (f i) hz) hp
    · exact fun q hq => (hf.solver_val i (here_mem hq hz)).trans (raw_here ok _ _)
    · intro q hq
      have hd : day b s (here q z).1.2 ≠ 0 :=
        (SkylineLaw.gate_day hg).symm ▸ one_ne_zero
      rw [MalletLaw.pp_eq (here_mem hq hz).1 hd, Algebra.smul_def]
      rfl
  · rw [along _ _ hz i hp (fun _ => 0) (fun _ => 0), hf.loc i x hx ha]
    · simp [ChargingGeometry.L, dirDerivWithin]
    · exact fun q hq => hf.solved.loc i _ (here_mem hq hz) ha
    · simp

/-!
## Correction iteration on angular-supported packets

During acceleration even a small speed error in the base transport can
be substantial as a differential operator; here we still exploit a
flux-form gain. Only the much smaller angular costs pay the potentially
large rotation derivative.
-/

/-- One correction step: current solution `e`, flux `f`. -/
def impulse (b s) (k vb : Plain) (e f : Echo) :=
  solver b s (-((dial b s).rot f * call k) +
    strideE (e * call (Mallet.pp b s - vb) + -f))

/-- Solution, by iteration from zero. -/
def kick (b : Block) (s : Strip) (k vb : Plain) (flux : Echo → Echo) : Echo :=
  sealImpl (limUnder atTop (fun n => (fun e => impulse b s k vb e (flux e))^[n] 0))

structure Base (slow : Bool) (b : Block) (s : Strip) (k vb : Plain) : Prop where
  ck : Clear slow (dial b s).qRate k
  one : ‖k‖ ≤ 1
  err : Clear slow (dial b s).qRate (Mallet.pp b s - vb)
  cost {x} : x ∈ plain.dom → x.2 ∈ (dial b s).ang →
    ‖(Mallet.pp b s - vb : Plain) x‖ ≤ scalePowerNorm (-0.84) * boost b s x

variable {k vb : Plain} {e : Echo}

namespace Base
variable (h : Base slow b s k vb)
include h

omit [Selected] [Skyline] [SkylineLaw] [Ray] [Choir.Law] in
private theorem src (hf : Glow slow d f) :
    Glow slow d (-((d).rot f * call k)) :=
  (hf.rot.mul h.ck.call).neg

omit [Selected] [Skyline] [SkylineLaw] [Ray] [Choir.Law] in
private theorem dst (he : Glow slow d e) (hf : Glow slow d f) :
    Glow slow d (e * call (Mallet.pp b s - vb) + -f) :=
  (he.mul h.err.call).add hf.neg

private theorem spark (hm : 0 ≤ M)
    (he : Spark slow d e M) (hf : Spark slow d f (scalePowerNorm (-5) * M)) :
    Spark slow d (impulse b s k vb e f) (scalePowerNorm (-0.84) * M) := by
  have s₁ := h.src hf.toGlow
  have s₂ := h.dst he.toGlow hf.toGlow
  refine ⟨(s₁.add s₂.stride).solved, fun hx => solver_at s₁ s₂ ?_ ?_ hx⟩
  · intro x hx
    exact ((hf.rot_at (hf.cost hx)).mul
      (Dial.At.call hx ((k.norm_apply_le x).trans h.one))).neg.mono (by trop [hm])
  · intro x hx
    have c : 1 ≤ boost b s x := le_max_left ..
    by_cases ha : x.2 ∈ (d).ang
    · exact (((he.cost hx).mul (Dial.At.call hx (h.cost hx ha))).add_max
        (hf.cost hx).neg).mono (by trop [hm, c])
    exact (s₂.at_off hx ha).mono (by trop [hm, c])

end Base

private theorem impulse_disc {k vb : 𝓡 → Plain} {e f : 𝓡 → Echo}
    (h : ∀ z, ‖z‖ < 1 → Base slow b s (k z) (vb z))
    (he : ∀ z, ‖z‖ < 1 → Glow slow d (e z))
    (hf : ∀ z, ‖z‖ < 1 → Glow slow d (f z))
    (dk : Disc k) (dv : Disc vb) (de : Disc e) (df : Disc f) :
    Disc (fun z => impulse b s (k z) (vb z) (e z) (f z)) := by
  apply solver_disc (slow := slow)
  · exact (((df.map ((d).rot.restrictScalars 𝓡)).mul
      (dk.map (call.restrictScalars 𝓡))).neg.add
        (((de.mul (((Disc.const _).sub dv).map (call.restrictScalars 𝓡))).add df.neg).map
          (strideE.restrictScalars 𝓡)))
  · intro z hz
    exact ((h z hz).src (hf z hz)).add ((h z hz).dst (he z hz) (hf z hz)).stride

/-- Condition on the correction problem.

We work on a ball of amplitude `M`. Requirements: slope `k` at
most unit scale; base velocity `vb` near the geodesic one in
boost relativization; and a flux map sending to a much smaller
scale (`M * scalePowerNorm (-5)`) and preserving discs. -/
structure Tension (slow : Bool) (b : Block) (s : Strip) (k vb : Plain)
    (flux : Echo → Echo) (M : ℝ) : Prop extends Base slow b s k vb where
  nn : 0 ≤ M
  rig : RigOn flux {f | Spark slow (dial b s) f M}
  send {f : Echo} : Spark slow (dial b s) f M → Spark slow (dial b s)
    (flux f) (scalePowerNorm (-5) * M)

namespace Tension
variable {flux : Echo → Echo} (h : Tension slow b s k vb flux M)
include h

private theorem tiny (he : Spark slow d e M) :
    Spark slow d (impulse b s k vb e (flux e)) (scalePowerNorm (-0.84) * M) :=
  h.toBase.spark h.nn he (h.send he)

private theorem ok (he : Spark slow d e M) :
    Spark slow d (impulse b s k vb e (flux e)) M :=
  (h.tiny he).mono (mul_le_of_le_one_left h.nn (by trop []))

private theorem win :
    Spark slow d (kick b s k vb flux) M ∧
    impulse b s k vb (kick b s k vb flux) (flux (kick b s k vb flux)) = kick b s k vb flux ∧
    Tendsto (fun n => (fun e => impulse b s k vb e (flux e))^[n] 0) atTop
      (𝓝 (kick b s k vb flux)) := by
  let F := fun e => impulse b s k vb e (flux e)
  let θ := ns (-0.84)
  have box := Spark.box slow d h.nn
  refine (box.fixed (F := F) ?_
      (θ := θ) (by unfold θ; trop []) (fun _ he => h.ok he) ?_).elim ?_
  · intro p dp hp
    exact impulse_disc (fun _ _ => h.toBase) (fun z hz => (show Spark .. from hp z hz).toGlow)
      (fun z hz => (h.send (hp z hz)).toGlow) (.const _) (.const _) dp (h.rig dp hp)
  · intro y hy
    rw [sub_eq_add_neg]
    exact ⟨_, (((h.tiny hy).add (h.tiny box.zero).neg).smul θ⁻¹).mono
      (by unfold θ; trop [h.nn]),
      smul_inv_smul₀ (norm_ne_zero_iff.mp (by unfold θ; trop [])) _⟩
  · rintro x ⟨hx, hf, hl⟩
    rw [kick, sealImpl_eq, (hl 0 box.zero).limUnder_eq]
    exact ⟨hx, hf, hl 0 box.zero⟩

theorem spark : Spark slow d (kick b s k vb flux) M := h.win.1

theorem eq [MalletLaw] :
    let e := kick b s k vb flux
    transport vb e + (strideE (flux e) + call k * (d).rot (flux e)) = 0 := by
  intro e
  have hf := (h.send h.spark).toGlow
  have eq := solver_eq ((h.toBase.src hf).add (h.toBase.dst h.spark.toGlow hf).stride)
  rw [← impulse, h.win.2.1, transport, map_add, map_neg, map_sub,
      mul_sub, map_sub] at eq
  rw [mul_comm (kick b s k vb flux) (call (Mallet.pp b s)),
    mul_comm (kick b s k vb flux) (call vb), mul_comm _ (call k),
    ← eq_sub_iff_add_eq] at eq
  unfold e
  rw [transport, eq]
  abel

end Tension

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
theorem kick_zero {flux : Echo → Echo} (h : flux 0 = 0) : kick b s k vb flux = 0 := by
  rw [kick, sealImpl_eq]
  let F := fun e => impulse b s k vb e (flux e)
  change limUnder _ (fun n => F^[n] 0) = _
  have g : F 0 = 0 := by simp [F, h, impulse, solver_zero]
  simp_rw [Function.iterate_fixed g]
  exact tendsto_const_nhds.limUnder_eq

theorem kick_disc {k vb : 𝓡 → Plain} {flux : 𝓡 → Echo → Echo}
    (ht : ∀ z, ‖z‖ < 1 → Tension slow b s (k z) (vb z) (flux z) M)
    (dk : Disc k) (dv : Disc vb) (df : ∀ f, Disc f → Disc (fun z => flux z (f z))) :
    Disc (fun z => kick b s (k z) (vb z) (flux z)) := by
  let u z n := (fun e => impulse b s (k z) (vb z) e (flux z e))^[n] 0
  have hu n : Disc (fun z => u z n) ∧ ∀ z, ‖z‖ < 1 → Spark slow d (u z n) M := by
    induction n with
    | zero => exact ⟨.const _, fun z hz => Spark.zero (ht z hz).nn⟩
    | succ n ih =>
      unfold u
      simp only [Function.iterate_succ_apply']
      exact ⟨impulse_disc (fun z hz => (ht z hz).toBase) (fun z hz => (ih.2 z hz).toGlow)
        (fun z hz => ((ht z hz).send (ih.2 z hz)).toGlow) dk dv ih.1 (df _ ih.1),
        fun z hz => (ht z hz).ok (ih.2 z hz)⟩
  exact Disc.of_tendsto (fun n => (hu n).1) (fun z hz => (ht z hz).win.2.2)

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
