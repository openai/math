module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlane
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Wash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh

/-!
# Inner correction via plane waves

Prepare the **inner** correction from the transported tip profile. We
build a plane wave with the desired radiation profile and with suitable
integral estimates (cf. L6).

Multiply the tip amplitude and tip profile (incoming); mollify this
product in time, keeping the past condition. Modulate by the first
harmonic and take scaled time derivatives. Lift via the flat equation,
keeping the primitive (for diffraction error estimates of a lift).
Result packaged as estimates for a plane wave's full jets and its
datum, see `Packet`.

Use the flat wave of `Packet` in the inner region: bound it, match it
to the desired profile in the join annulus, and show its interaction
with the fast perturbation is in the secondary acceptance class
(`Echo`). This last estimate is delicate: in the weak pairing we need
a sharper diffraction error estimate than the strong one used for
matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

noncomputable section

open scoped Est Price

open ER
open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Robust (Z Weak principal flat)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real

/-! ## Inner API -/

@[expose] public section

/-- Uncut inner wave, before pasting with the outer one:
smooth, limited temporal extent on each shell, and respecting the
past margin near the joining region. -/
structure Ribbon (τ : ScalF) (b : ℝ) (w : TenF) : Prop where
  smooth : Smooth w
  short : ∃ T : ℝ, ∀ x, T + rad x < |x 0| → w x = 0
  past (x) : τ x < 0 → rad x ≤ 3 * b → w x = 0

/-- Inner cutoff; the peal (= interaction that we'll treat as an echo)
is restricted to this region as well. -/
def hood (b : ℝ) (x : Pt) := 1 - iris b x

/-- Model for the jet from geometric optics, summed over signs. -/
def model (k : ℝ) (B : Plate) (Y : Bool → ScalF) (x : Pt) : Jet Val :=
  ∑ s, (a k * Y s x) • B.ideal k s x

/-- Interaction of the inner correction (before blending) with the
fast coefficients. -/
def peal (k : ℝ) (B : Plate) (b : ℝ) (w : TenF) (x : Pt) :=
  hood b x • applyJet k B.H w x

end

/-- Jet datum in direction z, without mollification or amplitude derivatives. -/
def tipJet (k : ℝ) (B : Plate) (T : ScalF) (z : Pt) : Jet Val :=
  oscJet (k * z 0) (PlaneWave.dir z)
    (Complex.I • (T z • B.tip true z))

variable (K : Scale)
local notation "k" => (K.val)
local notation "ε" => (a K.val)

/-- Unblended inner wave estimates. -/
public structure Inner (B : ℋ Plate) (d b : ℋ ℝ) (Y : ℋ (Bool → ScalF))
    (w : ℋ TenF) : Prop where
  ribbon : Ev (Ribbon B.tau b w)
  size : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (jet k w z.x) (ε * d^4 / rho k z.x * z.b)
  angle (m : Rot) : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (turn m (grad4 w) z.x) (ε * k * d^2 / rho k z.x * z.b)
  parity : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (both k (jet k w) z.x) (ε * k⁻¹ / rho k z.x * z.b)
  wave : ∀ᶠ z in cell K, Ev (rad z.x ≤ 2*b) →
    K.g.Dom (B.Q₀ w z.x) (d / ε / rho k z.x ^ 2 * z.b)
  join : ∀ᶠ z in cell K, Ev (b ≤ rad z.x ∧ rad z.x ≤ 2 * b) →
    K.g.Dom (jet k w z.x - model k B Y z.x) (d * ε^3 / rho k z.x * z.b)
  peal : Echo K B d (peal k B b w)

variable {K} {M : ℝ} {B : ℋ Plate} {d L b : ℋ ℝ}

public section

lemma hood_smooth (b : ℝ) : Smooth (hood b) := by
  unfold hood; intro; est [iris_smooth b]

lemma turn_hood (m b x) : turn m (hood b) x = 0 := by
  unfold turn rotT
  rw [← deriv_axisTurn_zero _ _ ((hood_smooth b x).diff le_top)]
  simp [axisTurn_succ, hood, iris, Corner.rad, len_axisTurn]

lemma turn_hood_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Pt → E} (hu : Smooth u) (m b x) :
    turn m (fun y => hood b y • u y) x = hood b x • turn m u x := by
  rw [turn_smul, turn_hood, zero_smul, zero_add] <;> est [hood_smooth b]

lemma hood_zero {b : ℝ} (hb : 0 < b) {x} (hx : 2*b ≤ rad x) : hood b =ᶠ[𝓝 x] 0 :=
  (iris_open hb (by price : 101/100 * b < rad x)).mono fun _ h => by
    rw [hood, h]; exact sub_self _

lemma hood_one {b : ℝ} (hb : 0 < b) {x} (hx : rad x < b) :
    hood b =ᶠ[𝓝 x] fun _ => 1 :=
  (iris_shut hb hx).mono fun _ h => by rw [hood, h]; exact sub_zero _

lemma hood_dom (K : Scale) (b : ℋ ℝ) (x : ℋ Pt) : K.g.Dom (hood b x) 1 :=
  .of_le <| Ev.all (by
    intro; unfold hood; price only [iris_nn b x, iris_bound b x])

lemma Bands.inside (h : Bands K d L b) {x : ℋ Pt} (hx : Ev (rad x ≤ 2*b)) :
    Ev (rad x ≤ 1) := by
  evt [hx, h.tiny 2] with hx ht; exact le_trans hx ht.le

lemma Bands.bp (h : Bands K d L b) : Ev (0 < b) :=
  h.scales.mono fun h => h.2

lemma Bands.span (h : Bands K d L b) : Ev (k⁻¹ ≤ b ∧ b ≤ 1) := by
  evt [h.room] with hd; price only [hd, inv_pos.mpr K.pos]

lemma Bands.close (h : Bands K d L b) {x : ℋ Pt} (hx : Ev (rad x ≤ 2*b)) :
    Ev (k⁻¹ ≤ rho k x ∧ rho k x ≤ 3*b) := by
  evt [h.span, hx] with hs hx
  exact ⟨rho_min _, by unfold rho; price only [hs, hx]⟩

lemma oscJet_smul (θ) (q) (r : ℝ) (v) :
    oscJet θ q (r • v) = r • oscJet θ q v := by
  unfold oscJet
  rw [osc_smul]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  · change q i • osc θ _ = r • _
    rw [smul_comm Complex.I r, osc_smul, smul_comm _ r]
  · exact smul_comm ..

lemma oscJet_sub (θ) (q) (u v) :
    oscJet θ q u - oscJet θ q v = oscJet θ q (u-v) := by
  unfold oscJet
  simp only [osc_sub, smul_sub]
  rfl

lemma Table.ideal_bound (t : Table K M B) (s) (x : ℋ Pt) :
    K.g.Dom (B.ideal k s x) (rho k x)⁻¹ := by
  refine dom_oscJet ?_ (dom_ray s x) _
  weigh [(t.amp s x).val]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Smooth.jets {w : Pt → E} (hw : Smooth w) (r) : Smooth (jet r w) := by
  unfold jet grad4 hes4; intro; est

section

variable {w : TenF} {τ : ScalF} {b : ℝ}

lemma Ribbon.test (h : Ribbon τ b w) (hb : 0 < b) (hc : Continuous τ)
    {u : Pt → E} (hu : Smooth u) (hoff : ∀ x, w =ᶠ[𝓝 x] 0 → u x = 0) :
    Test τ (fun x => hood b x • u x) := by
  apply Test.make _ hc
  · intro x hx
    rcases le_total (2*b) (rad x) with hr | hr
    · exact smul_eq_zero_of_left (hood_zero hb hr).self_of_nhds _
    refine smul_eq_zero_of_right _ (hoff _ ?_)
    filter_upwards [near_rad_lt (by price only [hr, hb] : rad x < 3*b),
      hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy hy'
    exact h.past y hy' hy.le
  obtain ⟨T, hT⟩ := h.short
  refine cpt_short (by intro; est [hood_smooth b])
    (r := 2*b) (fun _ hx => smul_eq_zero_of_left (hood_zero hb hx.le).self_of_nhds _) T
    (fun x hx => smul_eq_zero_of_right _ (hoff _ ?_))
  filter_upwards [(isOpen_lt (continuous_const.add rad_cont)
    (continuous_apply (0 : Fin 4)).abs).mem_nhds hx] with y hy
  exact hT y hy

lemma Ribbon.hood_test (h : Ribbon τ b w) (hb : 0 < b) (hc : Continuous τ) :
    Test τ (fun x => hood b x • w x) := by
  exact h.test hb hc h.smooth (fun _ hx => hx.self_of_nhds)

end

lemma Bands.hood_sym (s : Bands K d L b) (x : ℋ Pt) :
    K.g.Sym ⊤ (hood b) x (con k x) 1 :=
  .sub (.const .refl) (sym_iris s.span x)

lemma Table.model_cancel (t : Table K M B) {x : ℋ Pt} {Y : ℋ (Bool → ScalF)}
    {r : ℋ ℝ} (h : ∀ i : Bool, K.g.Dom (Y i x) r) :
    K.g.Dom ((B.H x).run (model k B Y x)) (ε^2 * k / rho k x ^ 2 * err k x * r) := by
  apply reshape (y := ∑ i, (ε * Y i x) • (B.H x).run (B.ideal k i x))
  · evt []
    unfold model
    simp only [← Op.clm_apply, map_sum, map_smul]
  est [fun i => t.cancel i x]
  weigh

end

/-! ## Preparing plane wave packets -/

section MakePacket
open scoped PD
open Set

variable (K)

/-- The untruncated inner wave and jet data. `J n` is the datum of
order n, with order 1 giving the wave. -/
structure Packet (B : ℋ Plate) (d L b : ℋ ℝ) (T : ℋ ScalF)
    (w : ℋ TenF) (J : ℕ → ℋ (Pt → Jet Val)) : Prop where
  ribbon : Ev (Ribbon B.tau b w)
  flat : Ev (∀ x, principal (fun _ => flat) w x = 0)
  jets : Ev (jet k w = ε • planeLift (J 1))
  data (n : ℕ) : Ev (Cpt (J n))
  time (n : ℕ) : Ev (pd 0 (J n) = k • J (n+1))
  angle (n : ℕ) : TipNorm K d L (J n)
  parity (n : ℕ) : K.g.LTwo (areaT 3) (both k (J n)) k⁻¹
  error : K.g.LTwo (areaT 3) (J 1 - tipJet k B T) k⁻¹

variable {K}
  {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### Two-angular-derivative bookkeeping -/

/-- Two levels of angular derivatives. We'll use scales either all 1 or
(the spool for probe z) `z.b` times `d^4`, `d^2`, `L`, respectively. -/
structure Spiral (K : Scale) (z : ℋ Pt) (f : ℋ (Pt → E)) (p q r : ℋ ℝ) : Prop where
  reg : Ev (CAt ⊤ f z)
  val : K.g.Dom (f z) p
  first (m : Rot) : K.g.Dom (turn m f z) q
  second (m n : Rot) : K.g.Dom (turn m (turn n f) z) r

namespace Spiral

variable {p q r : ℋ ℝ} {z : ℋ Pt} {f : ℋ (Pt → E)} {g : ℋ (Pt → F)}

lemma reg1 {z} {f : Pt → E} (h : CAt ⊤ f z) : ∀ᶠ y in 𝓝 z, CAt 1 f y :=
  CAt.ev_nat (n := 1) (by est)

lemma clm (h : Spiral K z f p q r) (A : E →L[ℝ] F) :
    Spiral K z (fun x => A (f x)) p q r where
  reg := h.reg.mono fun hf => hf.clm A
  val := by est [h.val]; weigh
  first m := by
    apply reshape
    · evt [h.reg]; exact turn_clm m A (by est)
    est [h.first]; weigh
  second m n := by
    apply reshape
    · evt [h.reg] with hf
      rewrite [turn_congr m ((reg1 hf).mono fun _ hy => turn_clm n A hy)]
      exact turn_clm m A (by est)
    est [h.second]; weigh

lemma prod (hf : Spiral K z f p q r) (hg : Spiral K z g p q r) :
    Spiral K z (fun x => (f x, g x)) p q r where
  reg := by evt [hf.reg, hg.reg]; est
  val := by est [hf.val, hg.val]; weigh
  first m := by
    apply reshape
    · evt [hf.reg, hg.reg]; exact turn_prod m (by est) (by est)
    est [hf.first, hg.first]; weigh
  second m n := by
    apply reshape
    · evt [hf.reg, hg.reg] with hf hg
      rewrite [turn_congr m (Eventually.mono ((reg1 hf).and (reg1 hg)) fun _ hy =>
        turn_prod n hy.1 hy.2)]
      exact turn_prod m (by est) (by est)
    est [hf.second, hg.second]; weigh

lemma add {g : ℋ (Pt → E)} (hf : Spiral K z f p q r) (hg : Spiral K z g p q r) :
    Spiral K z (fun x => f x + g x) p q r :=
  (hf.prod hg).clm (.coprod (.id ..) (.id ..))

lemma pi {ι : Type} [Fintype ι] {f : ℋ (ι → Pt → E)}
    (hf : ∀ i, Spiral K z (f i) p q r) :
    Spiral K z (fun x i => f i x) p q r := by
  have reg : Ev (∀ i, CAt ⊤ (f i) z) := eventually_all.mpr fun i => (hf i).reg
  refine ⟨by evt [reg]; est, ?_, ?_, ?_⟩
  · est [fun i => (hf i).val]
  · intro m
    apply reshape
    · evt [reg]; exact turn_pi m (by intro; est)
    est [fun i => (hf i).first]
  · intro m n
    apply reshape
    · evt [reg]
      rewrite [turn_congr m ((eventually_all.mpr fun i => reg1 (reg i)).mono fun _ hy =>
        turn_pi n hy)]
      exact turn_pi m (by intro; est)
    est [fun i => (hf i).second]

lemma bil (hf : Spiral K z f p q r) (hg : Spiral K z g 1 1 1)
    (A : E →L[ℝ] F →L[ℝ] H) (hp : K.g.Dom p q) (hq : K.g.Dom q r) :
    Spiral K z (fun x => A (f x) (g x)) p q r where
  reg := by evt [hf.reg, hg.reg]; est
  val := by est [hf.val, hg.val]; weigh
  first m := by
    apply reshape
    · evt [hf.reg, hg.reg]; exact turn_bilin m A (by est) (by est)
    est [hf.val, hg.val, hf.first, hg.first]
    weigh [hp]
  second m n := by
    apply reshape
    · evt [hf.reg, hg.reg] with hf hg
      rewrite [turn_congr m (Eventually.mono ((reg1 hf).and (reg1 hg)) fun _ hy =>
        turn_bilin n A hy.1 hy.2)]
      simp (disch := est) only [turn_add, turn_bilin]
      rfl
    est [hf.val, hg.val, hf.first, hg.first, hf.second, hg.second]
    weigh [hp, hq]

end Spiral

def Spool (K : Scale) (d L : ℋ ℝ) (z : LProbe Pt) (f : ℋ (Pt → E)) : Prop :=
  Spiral K z.x f (d ^ 4 * z.b) (d ^ 2 * z.b) (L * z.b)

lemma Spool.bilin {f : ℋ (Pt → E)} {g : ℋ (Pt → F)} {z}
    (hf : Spool K d L z f) (hg : Spiral K z.x g 1 1 1)
    (A : E →L[ℝ] F →L[ℝ] H) (s : Bands K d L b) :
    Spool K d L z (fun x => A (f x) (g x)) :=
  Spiral.bil hf hg A (by weigh [s]) (by weigh [s])

section

variable {f : ℋ (Pt → E)}

lemma TipNorm.spool (h : TipNorm K d L f) (hf : Ev (PlaneData f)) :
    ∀ᶠ z in lProbe (areaT 3), Spool K d L z f := by
  filter_upwards [area_mem, h.val, eventually_all.mpr h.first,
    eventually_all.mpr (fun m => eventually_all.mpr (h.second m))] with z hz h0 h1 h2
  exact ⟨by evt [hz, hf]; exact hf.smooth _ hz, h0, h1, h2⟩

lemma spool_tip (h : ∀ᶠ z in lProbe (areaT 3), Spool K d L z f) : TipNorm K d L f where
  val := h.mono fun _ h => h.val
  first m := h.mono fun _ h => h.first m
  second m n := h.mono fun _ h => h.second m n

end

section

variable {z : ℋ Pt}

lemma area_rad (hz : Ev (z ∈ shellT 3)) : Ev (rad z ≤ 2) := by
  evt [hz]
  exact le_trans (show rad z = 1 from hz).le (by norm_num)

lemma sym_spiral {f : ℋ (Pt → E)} (hz : Ev (z ∈ shellT 3))
    (hr : Ev (CAt ⊤ f z)) (h : K.g.Sym ⊤ f z (con k z) 1) :
    Spiral K z f 1 1 1 :=
  ⟨hr, h.val, fun m => (sym_turn h (area_rad hz) m).val,
   fun m n => (sym_turn (sym_turn h (area_rad hz) n) (area_rad hz) m).val⟩

lemma Table.tip_sym (t : Table K M B) (hz : Ev (z ∈ shellT 3)) :
    K.g.Sym ⊤ (B.tip true) z (con k z) 1 := by
  exact (t.tip true z hz).cost (con_lower K z)

lemma Table.tip_spiral (t : Table K M B) (hz : Ev (z ∈ shellT 3)) :
    Spiral K z (B.tip true) 1 1 1 :=
  sym_spiral hz (by evt [t.ok, hz] with h hz; exact (h.tip true).smooth _ hz) (t.tip_sym hz)

variable (K)

lemma dir_spiral (hz : Ev (z ∈ shellT 3)) : Spiral K z PlaneWave.dir 1 1 1 := by
  unfold PlaneWave.dir
  apply sym_spiral hz (by evt []; est)
  est [sym_tail K (G := K.g) (area_rad hz)]
  weigh [radial K z]

lemma cis_spiral : Spiral K z (fun x => cis (k * x 0)) 1 1 1 := by
  have e : Ev (∀ m, turn m (fun x => cis (k * x 0)) = fun _ => 0) := by
    evt []
    intro m
    funext x
    exact turn_time_only (φ := fun t => cis (k * t)) (by
      exact CAt.diff (by est) le_rfl) m
  refine ⟨by evt []; est, by est, fun m => reshape ?_ .zero, fun m n => reshape ?_ .zero⟩
  · evt [e]; rw [e]
  · evt [e]; rw [e, turn_const]

end

/-! ### L² convolution on the shell -/

section

variable {f g : ℋ (Pt → E)} {w : ℋ ℝ}

omit [NormedSpace ℝ E] in
lemma area_rewrite (he : Ev (f = g)) (h : K.g.LTwo (areaT 3) g w) :
    K.g.LTwo (areaT 3) f w :=
  Eventually.mono h fun _ h => reshape (by evt [he]; rw [he]) h

omit [NormedSpace ℝ E] in
lemma area_congr (h : K.g.LTwo (areaT 3) f w) (he : Ev (EqOn g f (shellT 3))) :
    K.g.LTwo (areaT 3) g w := by
  filter_upwards [h, area_mem] with z hf hz
  exact reshape (by evt [he, hz]; exact he hz) hf

lemma area_mean {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℋ (α → Pt → E)}
    (hc : Ev (Continuous (Function.uncurry f)))
    {P : ℋ (α → Prop)} (hp : Ev (∀ᵐ y ∂μ, P y))
    (h : ∀ y : ℋ α, Ev (P y) → K.g.LTwo (areaT 3) (f y) w) :
    K.g.LTwo (areaT 3) (fun x => ∫ y, f y x ∂μ) w :=
  LProbe.mean (w := fun _ => w) (hc.mono fun hc => hc.aestronglyMeasurable)
    (Ev.all aestronglyMeasurable_const)
    ((LProbe.ae hp).mono fun _ hy => h _ hy)

lemma time_seat_eq (t : ℝ) (x : Pt) : x - X.cons t 0 = seat (-t) 1 x := by
  funext i
  cases i using Fin.cases <;> simp [seat, sub_eq_add_neg]
  rfl

omit [NormedSpace ℝ E] in
lemma area_shift (hf : K.g.LTwo (areaT 3) f w) (t : ℋ ℝ) :
    K.g.LTwo (areaT 3) (fun x => f (x - X.cons t 0)) w := by
  apply area_rewrite
  · evt []; funext x; exact congrArg f (time_seat_eq t x)
  exact (LProbe.tendsto_mp (Ev.all (seat_mp (-t) abs_one))).eventually hf

lemma area_spray (hf : Ev (Smooth f)) (h : K.g.LTwo (areaT 3) f w)
    (u : Seed) (r : ℋ ℝ) :
    K.g.LTwo (areaT 3) (spray .time r u f) w := by
  unfold spray
  apply area_mean (hp := Ev.all bag_ae)
  · evt [hf]
    refine (Smooth.contDiff ?_).continuous
    intro; unfold Function.uncurry; est
  · intro y _
    simp only [send, ← X.cons_smul, smul_zero]
    filter_upwards [area_shift h (r * y 0)] with z hz
    weigh! [hz, dom_seed (G := K.g) u y]

variable [CompleteSpace E]

lemma area_diff (hf : Ev (Smooth f)) (h : K.g.LTwo (areaT 3) (pd 0 f) 1)
    {t : ℋ ℝ} (ht : K.g.Dom t w) :
    K.g.LTwo (areaT 3) (fun x => f x - f (x - X.cons t 0)) w := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  apply area_rewrite (g := fun x => ∫ s, t • pd 0 f (x - X.cons (s*t) 0) ∂μ)
  · evt [hf]
    funext x
    rw [sub_distance hf]
    simp [μ, ← X.cons_smul, Fin.sum_univ_succ]
  apply area_mean (hp := Ev.all (ae_restrict_mem measurableSet_Ioc))
  · evt [hf]
    refine (Smooth.contDiff ?_).continuous
    intro; unfold Function.uncurry; est [hf.pd']
  · intro s _
    filter_upwards [area_shift h (s*t)] with z hz
    weigh! [hz, ht]

lemma area_error (hf : Ev (Smooth f)) (h : K.g.LTwo (areaT 3) (pd 0 f) 1)
    (r : ℋ ℝ) : K.g.LTwo (areaT 3) (f - spray .time r kernel f) r := by
  apply area_rewrite
  · evt [hf]
    funext x
    exact wash_difference .time r hf x
  apply area_mean (hp := Ev.all bag_ae)
  · evt [hf]
    refine (Smooth.contDiff ?_).continuous
    intro; unfold Function.uncurry; est
  · intro y hy
    simp only [send, ← X.cons_smul, smul_zero]
    have ht : K.g.Dom (r * y 0) r := (dom_send hy .time r).coord 0
    filter_upwards [area_diff hf h ht] with z hz
    weigh! [hz, dom_seed (G := K.g) kernel y]

end

/-! ### Input tip data -/

/-- Global regularity and support (so we can convolve), and the required
angular and time derivative bounds on the shell. -/
structure TipInput (K : Scale) (d L : ℋ ℝ) (f : ℋ CTenF) : Prop where
  cpt : Ev (Cpt f)
  angle : TipNorm K d L f
  time : K.g.LTwo (areaT 3) (pd 0 f) 1

def tipProduct (B : Plate) (T : ScalF) (z : Pt) := T z • B.tip true z

lemma TipNorm.agree {f g : ℋ (Pt → E)} (hf : Ev (PlaneData f))
    (hg : Ev (PlaneData g)) (he : Ev (EqOn g f (shellT 3))) (h : TipNorm K d L f) :
    TipNorm K d L g where
  val := area_congr h.val he
  first m := area_congr (h.first m) (by evt [hf, hg, he]; exact turn_agree hg hf he m)
  second m n := area_congr (h.second m n) (by
    evt [hf, hg, he]
    exact turn_agree (hg.rotT _ _) (hf.rotT _ _) (turn_agree hg hf he n) m)

lemma Profile.input {F Y : ℋ (Bool → ScalF)} {T : ℋ ScalF} (t : Table K M B)
    (s : Bands K d L b) (p : Profile K B d L b F Y T) :
    ∃ f : ℋ CTenF, TipInput K d L f ∧ Ev (EqOn f (tipProduct B T) (shellT 3)) := by
  have hp : Ev (PlaneData (tipProduct B T)) := by
    evt [t.ok, p.tip] with h hT
    exact (h.tip true).smul hT.smooth
  obtain ⟨f, hf⟩ := Ev.exists_iff.mp (hp.mono fun hp => extend_data hp)
  have he := hf.mono fun h => h.2
  refine ⟨f, ⟨hf.mono fun h => h.1, ?_, ?_⟩, he⟩
  · apply TipNorm.agree hp (hf.mono fun h => cpt_data h.1) he
    apply spool_tip
    filter_upwards [p.angle.spool p.tip, area_mem] with z hz hx
    exact hz.bilin (t.tip_spiral hx) (.lsmul ..) s
  · apply area_congr (f := pd 0 (tipProduct B T)) _ (by
      evt [hp, hf]
      exact time_agree (cpt_data hf.1) hp hf.2)
    filter_upwards [area_mem, p.angle.val, p.time] with z hz hz' ht
    apply reshape
    · evt [hz, t.ok, p.tip] with hz h hT
      exact pd_smul 0 (hT.diff hz) ((h.tip true).diff hz)
    have hg := t.tip_sym hz
    weigh! [hz', ht, hg.val, hg.con_time.val, s]

lemma pd_step {f g : CTenF} (hf : Smooth f) (hg : Smooth g) (i) (x : Pt) :
    pd i (quarter f + g) x = Complex.I • pd i f x + pd i g x := by
  change pd i (fun y => quarter f y + g y) x = quarter (pd i f) x + _
  rw [pd_add, pd_quarter]
  · est
  all_goals exact CAt.diff (by est) le_rfl

namespace TipInput

variable {f g : ℋ CTenF}

lemma reg (hf : TipInput K d L f) : Ev (Smooth f) :=
  hf.cpt.mono smooth_cpt

lemma spool (hf : TipInput K d L f) :
    ∀ᶠ z in lProbe (areaT 3), Spool K d L z f :=
  hf.angle.spool (hf.cpt.mono cpt_data)

lemma step (hf : TipInput K d L f) (hg : TipInput K d L g) :
    TipInput K d L (quarter f + g) where
  cpt := by
    evt [hf.cpt, hg.cpt] with hf hg
    have hf' := smooth_cpt hf
    have h : Test 0 (quarter f) :=
      (Test.of_cpt hf).point_of (by intro; est) (by intro x hx; simp [quarter, hx])
    exact (h.add (Test.of_cpt hg)).toCpt
  angle := by
    apply spool_tip
    filter_upwards [hf.spool, hg.spool] with z hz hz'
    exact (hz.clm ((ContinuousLinearMap.lsmul ℝ ℂ) Complex.I)).add hz'
  time := by
    filter_upwards [hf.time, hg.time] with z hz hz'
    apply reshape
    · evt [hf.reg, hg.reg] with hf hg
      exact pd_step hf hg ..
    weigh! [hz, hz']

lemma mist (hf : TipInput K d L f) (u : Seed) (r : ℋ ℝ) :
    TipInput K d L (spray .time r u f) where
  cpt := hf.cpt.mono fun hf => spray_cpt _ _ u hf
  angle := by
    refine ⟨area_spray hf.reg hf.angle.val u r, ?_, ?_⟩
    · intro m
      refine area_rewrite (hf.reg.mono fun h => turn_spray r u h m) ?_
      exact area_spray (by evt [hf.reg]; intro; est) (hf.angle.first m) u r
    · intro m n
      apply area_rewrite
      · evt [hf.reg] with h
        rewrite [turn_spray r u h]
        exact turn_spray r u (by intro; est) m
      exact area_spray (by evt [hf.reg]; intro; est) (hf.angle.second m n) u r
  time := area_rewrite (hf.reg.mono fun h => pd_spray _ _ u h 0)
    (area_spray (by evt [hf.reg]; intro; est) hf.time u r)

end TipInput

/-! ### Scaled time derivatives

`roll n u` is the modulated derivative, i.e.
`(i + ∂₀/k)^n spray(u,f)`, implemented using the convolution trick
`k⁻¹ ∂₀ spray(u,f) = spray(∂₀u,f)`. -/

section

variable (s : ℝ) (f : CTenF)

def roll : ℕ → Seed → CTenF
  | 0 => fun u => spray .time s⁻¹ u f
  | n+1 => fun u => quarter (roll n u) + roll n (u.diff 0)

variable {f}

lemma roll_reg (hf : Smooth f) (n : ℕ) (u : Seed) : Smooth (roll s f n u) := by
  induction n generalizing u with
  | zero => exact spray_smooth _ _ u hf
  | succ n ih =>
    rw [roll]
    intro
    est [ih u, ih (u.diff 0)]

variable {s}

lemma roll_pd (hs : s ≠ 0) (hf : Smooth f) (n : ℕ) (u : Seed) (x : Pt) :
    pd 0 (roll s f n u) x = s • roll s f n (u.diff 0) x := by
  induction n generalizing u with
  | zero =>
    rw [roll, pd_spray _ _ u hf,
      spray_pd _ u (inv_ne_zero hs) hf _ (.inr rfl), inv_inv]
  | succ n ih =>
    let h := u.diff 0
    rw [roll,
      pd_step (roll_reg s hf n u) (roll_reg s hf n h), ih u, ih h,
      smul_comm Complex.I s, ← smul_add]
    rfl

end

lemma TipInput.roll_input {f : ℋ CTenF} (hf : TipInput K d L f) (n : ℕ)
    (u : Seed) :
    TipInput K d L (roll k f n u) := by
  induction n generalizing u with
  | zero => exact hf.mist u _
  | succ n ih => exact (ih u).step (ih (u.diff 0))

def tipRoll (s : ℝ) (f : CTenF) (n : ℕ) := roll s f n kernel

lemma tipStep {s : ℝ} {f} (hs : s ≠ 0) (hf : Smooth f) (n : ℕ) (x : Pt) :
    pd 0 (tipRoll s f n) x = s •
      (tipRoll s f (n+1) x - Complex.I • tipRoll s f n x) := by
  unfold tipRoll
  rw [roll_pd hs hf n kernel]
  simp only [roll, Pi.add_apply, quarter, add_sub_cancel_left]

lemma TipInput.rotor {f : ℋ CTenF} (hf : TipInput K d L f) (n : ℕ) :
    TipInput K d L (tipRoll k f n) :=
  hf.roll_input n kernel

lemma roll_error_id {s : ℝ} {f} (hs : s ≠ 0) (hf : Smooth f) (n : ℕ) (x : Pt) :
    tipRoll s f (n+1) x - Complex.I ^ (n+1) • f x =
      s⁻¹ • pd 0 (tipRoll s f n) x +
      Complex.I • (tipRoll s f n x - Complex.I ^ n • f x) := by
  rw [pow_succ', mul_smul, tipStep hs hf, inv_smul_smul₀ hs, smul_sub,
    sub_add_sub_cancel]

lemma TipInput.roll_error {f : ℋ CTenF} (hf : TipInput K d L f) (n : ℕ) :
    K.g.LTwo (areaT 3) (fun x => tipRoll k f n x - Complex.I ^ n • f x) k⁻¹ := by
  induction n with
  | zero =>
    filter_upwards [area_error hf.reg hf.time k⁻¹] with z hz
    apply reshape
    · evt []
      rewrite [pow_zero, one_smul]
      exact (neg_sub (f z.x) (spray .time k⁻¹ kernel f z.x)).symm
    dsimp only [Pi.sub_apply] at hz
    weigh [hz]
  | succ n ih =>
    filter_upwards [ih, (hf.rotor n).time] with z h h'
    apply reshape
    · evt [hf.reg] with hr; exact roll_error_id K.pos.ne' hr n _
    weigh! [h, h']

/-- Lift datum, with `∂₀/k` incrementing n. -/
def voice (s : ℝ) (f : CTenF) (n : ℕ) :=
  carrier s (fun x => x 0) (tipRoll s f n)

lemma TipInput.voice_cpt {f : ℋ CTenF} (hf : TipInput K d L f) (n : ℕ) :
    Ev (Cpt (voice k f n)) := by
  evt [(hf.rotor n).cpt] with h
  suffices h' : Test 0 (voice k f n) from h'.toCpt
  apply (Test.of_cpt h).point_of
  · intro; unfold voice; est [smooth_cpt h]
  · intro x hx; simp [voice, carrier, hx, osc_zero]

lemma pd_voice {s : ℝ} {f : CTenF} (hs : s ≠ 0) (hf : Smooth f) (n : ℕ) (x : Pt) :
    pd 0 (voice s f n) x = s • voice s f (n+1) x := by
  have h : Smooth (tipRoll s f n) := roll_reg s hf n kernel
  have e : pd 0 (fun y : Pt => y 0) x = 1 := by pdiff; rw [axis_apply, ite_eq_left rfl]
  unfold voice
  rw [pd_carrier, e, one_smul]
  · unfold carrier quarter
    rw [tipStep hs hf, osc_smul, osc_sub, ← smul_add, add_sub_cancel]
  all_goals est

lemma TipInput.voice_angle {f : ℋ CTenF} (hf : TipInput K d L f) (s : Bands K d L b)
    (n : ℕ) : TipNorm K d L (voice k f n) := by
  apply spool_tip
  filter_upwards [(hf.rotor n).spool] with z hz
  exact (hz.bilin (cis_spiral K) ((ContinuousLinearMap.lsmul ℝ ℂ).flip) s).clm
    ((2 : ℝ) • realMap)

lemma voice_both {s : ℝ} (hs : s ≠ 0) (f : CTenF) (n : ℕ) (x : Pt) :
    both s (voice s f n) x =
      osc (s * x 0) (tipRoll s f n x - tipRoll s f n (back s x)) := by
  have e : s * back s x 0 = s * x 0 - π := by
    simp [back, mul_sub, mul_div_cancel₀ _ hs]
  rw [both_apply]
  dsimp only [voice, carrier]
  rw [e, osc_sub_pi, osc_sub, sub_eq_add_neg (osc _ _)]

lemma TipInput.voice_both {f : ℋ CTenF} (hf : TipInput K d L f) (n : ℕ) :
    K.g.LTwo (areaT 3) (both k (voice k f n)) k⁻¹ := by
  have h : K.g.Dom (π / k) k⁻¹ := by weigh
  filter_upwards [area_diff (hf.rotor n).reg (hf.rotor n).time h] with z hz
  apply reshape
  · evt []; exact Radar.voice_both K.pos.ne' f n _
  exact dom_osc hz _

/-! ### Stacking jet slots -/

def block (q : Pt) (u : E) : Four E := fun i => q i • u

def rod (f : Pt → E) (x : Pt) := block (PlaneWave.dir x) (f x)

section

variable {f g : Pt → E}

lemma dir_reg (i) : Smooth (fun x => PlaneWave.dir x i) := by
  unfold PlaneWave.dir; intro; est

lemma rod_cpt (hf : Cpt f) : Cpt (rod f) :=
  (Test.array fun i => (Test.of_cpt hf).smul (dir_reg i)).toCpt

/-- Two compact data with the first a scaled time primitive of the second. -/
structure Duplex (s : ℝ) (f g : Pt → E) : Prop where
  left : Cpt f
  right : Cpt g
  pd (x) : pd 0 f x = s • g x

namespace Duplex

variable {s : ℝ}

lemma prod {a b : Pt → F} (h : Duplex s f g) (i : Duplex s a b) :
    Duplex s (fun x => (f x, a x)) (fun x => (g x, b x)) where
  left := ((Test.of_cpt h.left).prod (Test.of_cpt i.left)).toCpt
  right := ((Test.of_cpt h.right).prod (Test.of_cpt i.right)).toCpt
  pd x := by
    rw [pd_prod _ ((smooth_cpt h.left x).diff le_top) ((smooth_cpt i.left x).diff le_top),
      h.pd, i.pd]
    rfl

lemma rods (h : Duplex s f g) : Duplex s (rod f) (rod g) where
  left := rod_cpt h.left
  right := rod_cpt h.right
  pd x := by
    have hf := smooth_cpt h.left
    unfold rod block
    rw [pd_pi]
    · funext i
      rw [pd_smul _ ((dir_reg i x).diff le_top) ((hf x).diff le_top),
        PlaneWave.pd_dir, h.pd, zero_smul, zero_add, Pi.smul_apply]
      exact smul_comm ..
    · intro i
      exact ((dir_reg i x).diff le_top).smul ((hf x).diff le_top)

variable [CompleteSpace E]

lemma lift_pd (h : Duplex s f g) (x : Pt) :
    grad4 (planeLift f) x = s • planeLift (rod g) x := by
  funext i
  let A : Four E →L[ℝ] E := .proj i
  have e : PlaneWave.next i f = s • (fun y => A (rod g y)) := by
    funext y
    unfold PlaneWave.next
    rw [h.pd]
    exact smul_comm ..
  have hR := cpt_data h.rods.right
  change StableAttractors.pd i (planeLift f) x = s • A (planeLift (rod g) x)
  rw [pd_planeLift i ((cpt_data h.left).smooth.lower le_top), e,
    planeLift_smul ((hR.clm A).smooth.lower le_top), Pi.smul_apply,
    planeLift_clm A (hR.smooth.lower le_top)]

lemma lift_hes {u} (h : Duplex s f g) (i : Duplex s g u) (x : Pt) :
    hes4 (planeLift f) x = s^2 • planeLift (rod (rod u)) x := by
  have hg := smooth_of (cpt_data h.rods.right).lift_smooth
  funext j l
  change StableAttractors.pd j (fun y => grad4 (planeLift f) y l) x = _
  rw [funext h.lift_pd]
  pdiff
  change s • grad4 (planeLift (rod g)) x j l = _
  rw [i.rods.lift_pd, pow_two, mul_smul]
  rfl

end Duplex
end

lemma lift_prod [CompleteSpace E] [CompleteSpace F] {f : Pt → E} {g : Pt → F}
    (hf : Cpt f) (hg : Cpt g) (x) :
    planeLift (fun y => (f y, g y)) x = (planeLift f x, planeLift g x) := by
  have h := cpt_data ((Test.of_cpt hf).prod (Test.of_cpt hg)).toCpt
  exact Prod.ext (planeLift_clm (.fst ..) (h.smooth.lower le_top) x).symm
    (planeLift_clm (.snd ..) (h.smooth.lower le_top) x).symm

def badge (q : Pt) (u v w : Val) : Jet Val :=
  (u, block q v, block q (block q w))

lemma block_add (q : Pt) (u v : E) :
    block q (u + v) = block q u + block q v :=
  funext fun _ => smul_add ..

lemma badge_add (q) (u v w a b c) :
    badge q u v w + badge q a b c = badge q (u+a) (v+b) (w+c) := by
  simp [badge, block_add]

lemma block_sub (q : Pt) (u v : E) :
    block q (u - v) = block q u - block q v :=
  funext fun _ => smul_sub ..

lemma badge_sub (q) (u v w a b c) :
    badge q u v w - badge q a b c = badge q (u-a) (v-b) (w-c) := by
  simp [badge, block_sub]

lemma badge_jet (q) (θ) (u : Ten ℂ) :
    oscJet θ q (Complex.I • u) = badge q (osc θ (Complex.I ^ 1 • u))
      (osc θ (Complex.I ^ 2 • u)) (osc θ (Complex.I ^ 3 • u)) := by
  rw [pow_one, show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq, neg_one_mul], neg_smul, osc_neg, pow_two, mul_smul]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i j
  simp [oscJet, badge, block, mul_smul]

lemma badge_dom {q : ℋ Pt} {u v w : ℋ Val} {r : ℋ ℝ} (hq : K.g.Dom q 1)
    (hu : K.g.Dom u r) (hv : K.g.Dom v r) (hw : K.g.Dom w r) :
    K.g.Dom (badge q u v w) r := by
  unfold badge block; est; weigh

/-- Slotwise lift datum representing jet. The direction weights ensure that
`planeLift (stack ... n)` agrees with the jet of `planeLift (voice ... n)`. -/
def stack (s : ℝ) (f : CTenF) (n : ℕ) (x : Pt) : Jet Val :=
  badge (PlaneWave.dir x) (voice s f n x) (voice s f (n+1) x) (voice s f (n+2) x)

lemma both_stack (s) (f) (n) (x) : both s (stack s f n) x = badge (PlaneWave.dir x)
    (both s (voice s f n) x) (both s (voice s f (n+1)) x) (both s (voice s f (n+2)) x) := by
  simp only [both_apply, stack, PlaneWave.dir, tail_back]
  exact badge_add ..

lemma Duplex.stack_lift {s : ℝ} (hs : s ≠ 0) {f n}
    (h : Duplex s (voice s f n) (voice s f (n+1)))
    (i : Duplex s (voice s f (n+1)) (voice s f (n+2))) (x) :
    jet s (planeLift (voice s f n)) x = planeLift (stack s f n) x := by
  rw [jet, h.lift_pd, h.lift_hes i, inv_smul_smul₀ hs, inv_pow,
    inv_smul_smul₀ (pow_ne_zero _ hs)]
  rw [← lift_prod h.rods.right i.rods.rods.right x]
  exact (lift_prod h.left (h.rods.prod i.rods.rods).right x).symm

lemma Spool.rod_spool (s : Bands K d L b) {z : LProbe Pt} (hz : Ev (z.x ∈ shellT 3))
    {f : ℋ (Pt → E)} (h : Spool K d L z f) : Spool K d L z (rod f) :=
  Spiral.pi fun i =>
    h.bilin ((dir_spiral K hz).clm (.proj i)) ((ContinuousLinearMap.lsmul ℝ ℝ).flip) s

namespace TipInput

variable {f : ℋ CTenF} (hf : TipInput K d L f)

include hf

lemma duet (n : ℕ) : Ev (Duplex k (voice k f n) (voice k f (n+1))) := by
  evt [hf.reg, hf.voice_cpt n, hf.voice_cpt (n+1)] with h h0 h1
  exact ⟨h0, h1, pd_voice K.pos.ne' h n⟩

lemma pile (n : ℕ) : Ev (Duplex k (stack k f n) (stack k f (n+1))) := by
  evt [hf.duet n, hf.duet (n+1), hf.duet (n+2)] with a b c
  exact a.prod (b.rods.prod c.rods.rods)

lemma pile_angle (s : Bands K d L b) (n) : TipNorm K d L (stack k f n) := by
  have h (m : ℕ) := (hf.voice_angle s m).spool ((hf.voice_cpt m).mono cpt_data)
  apply spool_tip
  filter_upwards [area_mem, h n, h (n+1), h (n+2)] with z hz a b c
  exact a.prod ((b.rod_spool s hz).prod ((c.rod_spool s hz).rod_spool s hz))

lemma pile_parity (n) : K.g.LTwo (areaT 3) (both k (stack k f n)) k⁻¹ := by
  filter_upwards [area_mem, hf.voice_both n, hf.voice_both (n+1), hf.voice_both (n+2)]
    with z hz a b c
  apply reshape
  · evt []; exact both_stack ..
  exact badge_dom (dir_spiral K hz).val a b c

lemma pile_error {T : ℋ ScalF} (he : Ev (EqOn f (tipProduct B T) (shellT 3))) :
    K.g.LTwo (areaT 3) (stack k f 1 - tipJet k B T) k⁻¹ := by
  filter_upwards [area_mem, hf.roll_error 1, hf.roll_error 2, hf.roll_error 3] with z hz a b c
  let g (n : ℕ) : ℋ Val := osc (k * z.x 0) (tipRoll k f n z.x - Complex.I ^ n • f z.x)
  refine reshape (y := badge (PlaneWave.dir z.x) (g 1) (g 2) (g 3)) ?_
    (badge_dom (dir_spiral K hz).val (dom_osc a _) (dom_osc b _) (dom_osc c _))
  evt [he, hz]
  rw [Pi.sub_apply, stack, tipJet, badge_jet, badge_sub]
  simp only [g, osc_sub, he hz]
  rfl

end TipInput

/-! ### Support, equation and assembly -/

section

lemma principal_lift [CompleteSpace E] {f : Pt → E} (hf : PlaneData f) (x) :
    principal (fun _ => flat) (planeLift f) x = 0 := by
  simp only [principal, flat, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp [pds, wave_planeLift hf, Finset.sum_apply]

variable {s : ℝ} {f : CTenF} {z : Pt}

lemma roll_zero (hz : ∀ y ∈ bag, f (z - s⁻¹ • send .time y) = 0)
    (n : ℕ) (u : Seed) : roll s f n u z = 0 := by
  induction n generalizing u with
  | zero => exact spray_zero _ _ _ z hz
  | succ n ih => simp [roll, quarter, ih]

lemma voice_zero (hz : ∀ y ∈ bag, f (z - s⁻¹ • send .time y) = 0)
    (n : ℕ) : voice s f n z = 0 := by
  simp [voice, carrier, tipRoll, roll_zero hz, osc_zero]

variable {B : Plate} {T : ScalF} {b : ℝ}

lemma lift_zero (hs : 0 < s) (hf : EqOn f (tipProduct B T) (shellT 3))
    (hd : Delay B.tau b T) (hc : ClockOK M B.tau) (n : ℕ)
    (h : Duplex s (voice s f n) (voice s f (n+1)))
    (x : Pt) (hx : B.tau x < 0) (hr : rad x ≤ 3*b) :
    planeLift (voice s f n) x = 0 := by
  apply planeLift_vanish
  intro w hw
  rw [h.pd]
  apply smul_eq_zero_of_right
  apply voice_zero
  intro y hy
  let z := PlaneWave.atDir x w - s⁻¹ • send .time y
  change f z = 0
  have hz : z ∈ shellT 3 := by
    unfold z
    rw [send, ← X.cons_smul, smul_zero, time_seat_eq]
    exact seat_mem true (PlaneWave.atDir_mem.mpr hw) _
  rw [hf hz, tipProduct, hd z hz, zero_smul]
  have h0 : z 0 - x 0 ≤ rad x := by
    have hw' := abs_dot_le (X.tail x) w
    rw [len_of_mem_shell hw, mul_one] at hw'
    unfold z
    rw [Pi.sub_apply, PlaneWave.atDir, X.cons_zero, Pi.smul_apply, smul_eq_mul]
    unfold Corner.rad
    price! only [hw', hs, (send_bounds hy .time).2]
  have h1 := hc.lipschitz x (X.cons (z 0) 0)
  rw [X.cons_zero] at h1
  price! only [rad_nn x, axis_distance (z 0) x, hr, hx, h0, h1]

end

theorem Profile.packet {F Y : ℋ (Bool → ScalF)} {T : ℋ ScalF}
    (t : Table K M B) (s : Bands K d L b) (p : Profile K B d L b F Y T) :
    ∃ w J, Packet K B d L b T w J := by
  obtain ⟨f, hf, he⟩ := p.input t s
  refine ⟨ε • planeLift (voice k f 1), fun n => stack k f n,
    ?_, ?_, ?_, ?_, ?_, hf.pile_angle s, hf.pile_parity, hf.pile_error he⟩
  · evt [t.ok, hf.duet 1, he, p.delay] with ok h he hd
    have h0 := cpt_data h.left
    refine ⟨?_, ?_, ?_⟩
    · have hc := smooth_of h0.lift_smooth
      change Smooth (fun x => ε • planeLift (voice k f 1) x)
      intro; est
    · obtain ⟨S, hS⟩ := h0.support_lift
      exact ⟨S, fun x hx => smul_eq_zero_of_right ε (hS x hx)⟩
    · intro x hx hr
      exact smul_eq_zero_of_right ε (lift_zero K.pos he hd ok.clock 1 h x hx hr)
  · evt [hf.voice_cpt 1] with h
    rw [← planeLift_smul ((cpt_data h).smooth.lower le_top)]
    exact principal_lift ((cpt_data h).const_smul _)
  · evt [hf.duet 1, hf.duet 2] with h i
    have reg := smooth_of (cpt_data h.left).lift_smooth
    funext x
    exact (jet_smul k ((reg x).lower le_top) ε).trans
      (congrArg (ε • ·) (Duplex.stack_lift K.pos.ne' h i x))
  · intro n; exact (hf.pile n).mono fun h => h.left
  · intro n; exact (hf.pile n).mono fun h => funext h.pd

end MakePacket

/-! ## Packet estimates -/

lemma PlateOK.smooth_hit {B : Plate} (h : PlateOK M B) {w : TenF} (hw : Smooth w) (r) :
    Smooth (applyJet r B.H w) := by
  unfold applyJet; intro; est [hw.jets r, h.smooth_H]

/-! ### Direct L² estimates via the flat wave -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma turn_const_smul {u : Pt → E} (hu : Smooth u) (m) (c : ℝ) :
    turn m (c • u) = c • turn m u :=
  funext fun x => turn_clm m (ContinuousLinearMap.lsmul ℝ ℝ c) ((hu x).lower le_top)

lemma plane_cell [FiniteDimensional ℝ E] {f g : ℋ (Pt → E)} {r : ℋ ℝ}
    (hf : Ev (PlaneData f))
    (hp : Ev (pd 0 f = k • g)) (ha : K.g.LTwo (areaT 3) f r) (hb : K.g.LTwo (areaT 3) g r)
    {u : ℋ (Pt → E)} (he : Ev (u = ε • planeLift f)) :
    ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
      K.g.Dom (u z.x) (ε * r / rho k z.x * z.b) := by
  have h : K.g.LTwo (areaT 3) (pd 0 f) (k * r) := by
    filter_upwards [hb] with z hz
    refine reshape (y := k • g z.x) (by evt [hp]; rw [hp]; rfl) ?_
    weigh [hz]
  apply eventually_map.mpr
  refine Eventually.mono (K.planeLift_probe hf ha h) fun z hz hx => ?_
  dsimp only
  have e : Ev (len (X.tail z.x) + k⁻¹ = rho k z.x) := by
    change Ev (rad z.x ≤ 1) at hx
    evt [hx]; rw [rho, min_eq_right hx]; rfl
  refine reshape (y := ε • planeLift f z.x) (by evt [he]; rw [he]; rfl) ?_
  weigh! [hz hx, e, rhoP K z.x]

lemma slide_form (s : ℝ) (x : Pt) :
    X.cons (x 0 + -(π / s)) (X.tail x) = back s x := by
  funext i
  cases i using Fin.cases <;> simp [back, sub_eq_add_neg]
  rfl

lemma slide_data {u : Pt → E} (hu : PlaneData u) (s) : PlaneData (slide s u) := by
  simpa only [slide_form] using! hu.translate (-(π/s))

lemma plane_both {u : Pt → E} (hu : PlaneData u) (s) (c : ℝ) :
    both s (c • planeLift u) = c • planeLift (both s u) := by
  have e : planeLift (slide s u) = slide s (planeLift u) := by
    funext x
    simpa only [slide_form] using! planeLift_time (-(π/s)) (hu.smooth.lower le_top) x
  rw [both, both, planeLift_add (hu.smooth.lower le_top) ((slide_data hu s).smooth.lower le_top),
    e, smul_add]
  rfl

lemma grad_turn_eq {u : Pt → E} (hu : Smooth u) {s : ℝ} (hs : s ≠ 0) (m) (x) :
    turn m (grad4 u) x = s • (turn m (jet s u) x).2.1 := by
  let A : Jet E →L[ℝ] Four E := (.comp (.fst ..) (.snd ..))
  have e : grad4 u = fun x => (s • A) (jet s u x) :=
    funext fun x => (smul_inv_smul₀ hs (grad4 u x)).symm
  conv_lhs => rw [e]
  exact turn_clm m (s • A) ((hu.jets s x).lower le_top)

end

variable {T : ℋ ScalF} {w : ℋ TenF} {J : ℕ → ℋ (Pt → Jet Val)}
  (p : Packet K B d L b T w J)
  (t : Table K M B) (s : Bands K d L b) (n : TipNorm K d L T)

namespace Packet

include p

lemma smooth : Ev (Smooth w) := p.ribbon.mono fun h => h.smooth

lemma plane (n) : Ev (PlaneData (J n)) := (p.data n).mono cpt_data

lemma size : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (jet k w z.x) (ε * d^4 / rho k z.x * z.b) := by
  exact plane_cell (p.plane 1) (p.time 1) (p.angle 1).val (p.angle 2).val p.jets

lemma both_jet : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (both k (jet k w) z.x) (ε * k⁻¹ / rho k z.x * z.b) := by
  have hf : Ev (PlaneData (both k (J 1))) :=
    (p.plane 1).mono fun h => h.add (slide_data h k)
  have hp : Ev (pd 0 (both k (J 1)) = k • both k (J 2)) := by
    evt [p.data 1, p.time 1] with h e
    funext x
    rw [pd_both _ (smooth_cpt h), e, Pi.smul_apply, Pi.smul_apply, ← smul_add]
    rfl
  refine plane_cell hf hp (p.parity 1) (p.parity 2) ?_
  evt [p.plane 1, p.jets] with h e; rw [e, plane_both h]

lemma turn_jet (m) : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (turn m (jet k w) z.x) (ε * d^2 / rho k z.x * z.b) := by
  have hf : Ev (PlaneData (turn m (J 1))) := (p.plane 1).mono fun h => h.rotT _ _
  have hp : Ev (pd 0 (turn m (J 1)) = k • turn m (J 2)) := by
    evt [p.data 1, p.data 2, p.time 1] with h h' e
    rw [← turn_const_smul (smooth_cpt h'), ← e]
    exact funext fun x => pd_rotT _ _ ((smooth_cpt h x).lower le_top)
  refine plane_cell hf hp ((p.angle 1).first m) ((p.angle 2).first m) ?_
  evt [p.plane 1, p.jets] with h e
  rw [e, turn_const_smul (smooth_of h.lift_smooth)]
  rw [turn, rotT_planeLift _ _ (h.smooth.lower le_top)]

lemma turn_grad (m) : ∀ᶠ z in cell K, Ev (rad z.x ≤ 1) →
    K.g.Dom (turn m (grad4 w) z.x) (ε * k * d^2 / rho k z.x * z.b) := by
  filter_upwards [p.turn_jet m] with z hz hx
  apply reshape
  · evt [p.smooth] with h; exact grad_turn_eq h K.pos.ne' m _
  est [hz hx]
  weigh

include t s

lemma residual : ∀ᶠ z in cell K, Ev (rad z.x ≤ 2*b) →
    K.g.Dom (B.Q₀ w z.x) (d / ε / rho k z.x ^ 2 * z.b) := by
  filter_upwards [p.size, eventually_all.mpr p.turn_grad] with z hz h hx
  have hr := s.inside hx
  have hg := jet_dom1 (hz hr)
  apply reshape
  · evt [t.ok, p.smooth, p.flat] with ok hw e
    rewrite [ok.Q₀_eq hw, wave]
    rw [Radar.principal_eq ((hw z.x).lower le_top), e, zero_add]
  unfold touch
  est [fun m => h m hr, (t.twist_sharp z.x).val, (t.lower_sharp z.x).val]
  weigh [s, s.close hx]

end Packet

/-! ### Matching and interaction estimates

For a positive radius `r`, decompose the lifted jet into diffraction
error plus endpoint terms. We only need the strong L² error (which
involves two angular derivatives of profile) in the joining annulus.
More generally, to estimate the interaction weakly we will pair the
diffraction error with sufficiently regular angular test fields.

For positive radii, `chord` evaluates the endpoint terms. They can be
compared to the geometric-optics model, `model`, with tip profile
argument.
-/

def chord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Pt → E) (x : Pt) : E :=
  ∑ s, poleSign s • u (sonde s x)

def plume (s : ℝ) (j : Pt → Jet Val) (x : Pt) :=
  (a s / rad x) • chord j x

def sent (T : ScalF) (s : Bool) := T ∘ sonde s

lemma error_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Pt → E) {z} (hz : z ∈ shellT 3) {r} (hr : 0 < r) :
    planeErr r u z = r • planeLift u (scaleTail r z) - chord u (scaleTail r z) := by
  simp only [chord, sonde_scale _ hr hz]
  simp [planeErr, scaleTail, seat, poleSign, sub_eq_add_neg]
  abel

lemma wave_err_eq {j : Pt → Jet Val} {s : ℝ} {u : TenF}
    (hw : jet s u = a s • planeLift j) {z} (hz : z ∈ shellT 3)
    {r} (hr : 0 < r) :
    jet s u (scaleTail r z) =
      plume s j (scaleTail r z) + (a s / r) • planeErr r j z := by
  rw [hw, Pi.smul_apply, error_eq _ hz hr, plume, rad_scale hz hr, smul_sub,
    add_sub_cancel, smul_smul, div_mul_cancel₀ _ hr.ne']

lemma tip_ray (s) (x) : PlaneWave.dir (sonde s x) = ray s x := by
  funext i
  cases i using Fin.cases <;>
    simp [PlaneWave.dir, sonde, ray, e₀, axis_apply, normal]

def edge (s : ℝ) (B : Plate) (p : Bool) (x : Pt) :=
  oscJet (s * signedTime p x) (ray p x)
    (Complex.I • B.tip p (X.cons (signedTime p x) (dir x)))

lemma tip_end {B : Plate} (h : PlateOK M B) (s : ℝ) (T : ScalF) (p : Bool)
    {x} (hx : 0 < rad x) :
    poleSign p • tipJet s B T (sonde p x) = T (sonde p x) • edge s B p x := by
  have e : B.tip p (X.cons (signedTime p x) (dir x)) =
      poleSign p • B.tip true (sonde p x) := by
    cases p
    · rw [h.antipodal _ (cons_mem_shellT.mpr (dir_shell hx))]
      simp [poleSign, sonde]
    · simp [sonde, poleSign]
  rw [tipJet, tip_ray, edge, e, smul_comm Complex.I, oscJet_smul]
  rw [smul_comm Complex.I (poleSign p), oscJet_smul,
    show sonde p x 0 = signedTime p x by simp [sonde]]
  exact smul_comm ..

/-- Endpoint comparison. Primary term uses tipJet and recovers the model
if we replace `edge` (tip amplitude) by radius times local ideal. -/
lemma plume_model {B : Plate} (h : PlateOK M B) (s : ℝ) (T : ScalF)
    (j : Pt → Jet Val) {x} (hx : 0 < rad x) :
    plume s j x - model s B (sent T) x =
      (a s / rad x) • ∑ p,
        (poleSign p • ((j - tipJet s B T) (sonde p x)) +
          T (sonde p x) • (edge s B p x - rad x • B.ideal s p x)) := by
  rw [plume, model, chord, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.sub_apply, smul_sub (poleSign p), tip_end h _ _ _ hx, smul_sub (T _),
    sub_add_sub_cancel, smul_sub, smul_comm (T _) (rad x), smul_smul (_ / _) (rad x),
    div_mul_cancel₀ _ hx.ne', mul_smul]
  rfl

lemma Table.edge_error (t : Table K M B) (p) {x : ℋ Pt}
    (hx : Ev (0 < rad x ∧ rad x ≤ 1)) :
    K.g.Dom (edge k B p x - rad x • B.ideal k p x) (rho k x + err k x) := by
  apply reshape
  · evt []
    rewrite [edge, Plate.ideal, ← oscJet_smul, smul_comm (rad x) Complex.I]
    rw [oscJet_sub, ← smul_sub, ← neg_sub (rad x • _)]
  exact dom_oscJet (by weigh [t.limit_tip p x hx]) (dom_ray p x) _

namespace Packet

variable {r : ℋ ℝ}

include p t n in
lemma plume_error (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) :
    ∀ᶠ z in hoop r, K.g.Dom (plume k (J 1) z.x - model k B (sent T) z.x)
      (ε / rho k z.x * (k⁻¹ + (rho k z.x + err k z.x) * d^4) * z.b) := by
  have hp := bulkP hr
  filter_upwards [hoop_rad hp, eventually_all.mpr (fun i => hoop_sonde p.error i hp),
    eventually_all.mpr (fun i => hoop_sonde n.val i hp)] with z hz he hf
  have hx : Ev (0 < rad z.x ∧ rad z.x ≤ 1) := by
    evt [hp, hr, hz]; rw [hz]; exact ⟨hp, hr.2⟩
  apply reshape
  · evt [t.ok, hx] with h hx; exact plume_model h k T (J 1) hx.1
  est [fun i => t.edge_error i hx]
  weigh [bulk (bulk_of hr hz)]

include p

lemma lap (j) : K.g.LTwo (areaT 3) (angLapT (J j)) L := by
  have h (m : Rot) := (p.angle j).second m m
  refine Eventually.mono (eventually_all.mpr h) fun z hz => ?_
  unfold angLapT
  change ∀ m : Rot, K.g.Dom (rotT m.1 m.2 (rotT m.1 m.2 (J j)) z.x) (L * z.b) at hz
  est [fun i l => hz (i, l)]
  weigh

lemma primitive : Ev (∀ x ∈ shellT 3, pd 0 (J 0) x = k • J 1 x) :=
  (p.time 0).mono fun h x _ => congrFun h x

lemma strong (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) :
    ∀ᶠ z in hoop r,
      K.g.Dom (jet k w z.x - plume k (J 1) z.x) (ε / r * (L / (k*r)) * z.b) := by
  have h := K.planeErr_strong hr (p.plane 1) (p.plane 0) p.primitive (p.lap 1) (p.lap 0)
  apply eventually_map.mpr
  dsimp only
  filter_upwards [area_mem, h] with z hz h
  apply reshape
  · evt [p.jets, hz, bulkP hr] with e hz hp; rw [wave_err_eq e hz hp, add_sub_cancel_left]
  weigh [h]

include t n in
lemma outpost (s : Bands K d L b) (hr : Ev (b ≤ r ∧ r ≤ 2*b)) :
    ∀ᶠ z in hoop r, K.g.Dom (jet k w z.x - model k B (sent T) z.x)
      (d * ε^3 / rho k z.x * z.b) := by
  have hx : Ev (k⁻¹ ≤ r ∧ r ≤ 1) := by
    evt [hr, s.span, s.tiny 2] with hr hs ht; exact ⟨hs.1.trans hr.1, hr.2.trans ht.le⟩
  filter_upwards [hoop_rad (bulkP hx), p.plume_error t n hx, p.strong hx] with z hz hm hd
  apply reshape
  · evt []; exact (sub_add_sub_cancel _ (plume k (J 1) z.x) _).symm
  est
  weigh [s, hr, hz, bulk (bulk_of hx hz)]

end Packet

lemma model_sub (s : ℝ) (B : Plate) (Y R : Bool → ScalF) (x) :
    model s B Y x - model s B R x = model s B (Y-R) x := by
  simp only [model, Pi.sub_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]

namespace Packet

include p t s

lemma join {F Y : ℋ (Bool → ScalF)} (q : Profile K B d L b F Y T) :
    ∀ᶠ z in cell K, Ev (b ≤ rad z.x ∧ rad z.x ≤ 2*b) →
      K.g.Dom (jet k w z.x - model k B Y z.x) (d * ε^3 / rho k z.x * z.b) := by
  refine cell_annulus (K := K) (l := b) (h := 2*b)
    (w := fun x => d * ε^3 / rho k x) ((s.tiny 2).mono fun ht => ht.le)
    (f := fun x => jet k w x - model k B Y x) ?_ (x_cont K (d * ε^3)) ?_
  · evt [p.smooth, t.ok, ev_bool q.test] with hw hb hY
    intro x hx
    unfold model Plate.ideal oscJet
    est [hw.jets K.val, fun i => smooth_cpt (hb.amp i), fun i => (hY i).reg,
      fun i => regular_signedTime i hx.ne']
  intro r hr
  refine (eventually_all.mpr (fun i => q.join i hr)).mp
    ((p.outpost t q.angle s hr).mono fun z hz hj => ?_)
  apply reshape
  · evt []
    rewrite [← sub_sub_sub_cancel_right _ _ (model k B (sent T) z.x)]
    rw [model_sub]
  apply Gauge.Dom.sub hz
  simp only [model, sent, Pi.sub_apply, Function.comp_apply]
  est [fun i => t.ideal_bound i z.x]
  weigh

end Packet

/-! ### Interaction: class B (`Echo`) -/

section

variable (s : ℝ) (B : Plate) (w : TenF) {b : ℝ}

lemma peal_zero (hb : 0 < b) {x} (hx : 2*b ≤ rad x) :
    peal s B b w =ᶠ[𝓝 x] 0 :=
  (hood_zero hb hx).mono fun _ h => smul_eq_zero_of_left h _

lemma gap_peal (b x) :
    gap s (peal s B b w) x =
      hood b x • (Op.run (both s B.H x) (jet s w x) -
        (B.H (back s x)).run (both s (jet s w) x)) := by
  have e : hood b (back s x) = hood b x := by
    simp only [hood, iris, Corner.rad, tail_back]
  rw [gap_apply, peal, peal, e, both_apply, both_apply,
    Op.add_run, Op.run_add, shift, smul_sub]
  rfl
where
  shift (x y z : Val) : x+y-(y+z) = x-z := by abel

lemma turn_applyJet (h : Smooth B.H) (hw : Smooth w) (m x) :
    turn m (applyJet s B.H w) x =
      Op.run (turn m B.H x) (jet s w x) + (B.H x).run (turn m (jet s w) x) :=
  turn_bilin m Op.clm ((h x).lower le_top) ((hw.jets s x).lower le_top)

end

lemma Bands.hood_smul {x : ℋ Pt} {v : ℋ Val} {c : ℋ ℝ} (s : Bands K d L b)
    (h : Ev (rad x ≤ 1) → K.g.Dom v c) : K.g.Dom (hood b x • v) c := by
  by_cases hx : Ev (rad x ≤ 2*b)
  · weigh [hood_dom K b x, h (s.inside hx)]
  · refine reshape ?_ .zero
    evt [s.bp, Ev.not_iff.mpr hx] with hb hx
    exact smul_eq_zero_of_left (hood_zero hb (le_of_not_ge hx)).self_of_nhds _

namespace Packet

include p t s

lemma test : Ev (Test B.tau (peal k B b w)) := by
  evt [p.ribbon, t.ok, s.bp] with hw h hb
  apply hw.test hb h.clock.continuous (h.smooth_hit hw.smooth k)
  intro x hx
  rw [applyJet, jet_zero _ hx, Op.run_zero]

lemma strong_bound : DB K (peal k B b w) (d / ε ^ 2) := by
  filter_upwards [p.size] with z hz
  refine s.hood_smul fun hr => ?_
  unfold applyJet
  est [(t.fast z.x).val, hz hr]
  weigh [s]

lemma gap_bound : DB K (gap k (peal k B b w)) (d / ε) := by
  filter_upwards [p.size, p.both_jet] with z hz hp
  apply reshape
  · evt []; exact gap_peal ..
  refine s.hood_smul fun hr => ?_
  have hf := (t.fast (back k z.x)).val
  simp only [rho_back] at hf
  est [(t.parity z.x).val, hz hr, hp hr]
  weigh [s, radial K z.x]

lemma turn_bound (m) : DB K (turn m (peal k B b w)) (1 / ε ^ 2) := by
  filter_upwards [p.size, p.turn_jet m] with z hz hj
  apply reshape
  · evt [p.smooth, t.ok] with hw h
    unfold peal
    rewrite [turn_hood_smul (h.smooth_hit hw k)]
    rw [turn_applyJet k B w h.smooth_H hw]
  refine s.hood_smul fun hr => ?_
  est [(t.fast z.x).val, t.turn_fast m z.x, hz hr, hj hr]
  weigh [s]

end Packet

/-! ### Interaction: the weak pairing

On positive shells we split off the plume (`peal_rim`). This radial
decomposition is useful for the region k⁻¹ ≤ r ≤ 2b. We estimate
the plume part strongly: close to model, with a cancellation for
how the fast coefficients hit the model. For the remainder, involving
diffraction error, estimate weakly using a rotation bound on the mic.
Closer to the tip (r < k⁻¹) crude strong bounds suffice.
-/

abbrev Dual := Jet Val →L[ℝ] ℝ

/-- Testing the peal by some u means testing the jet by a dual element.
The symbol estimate `t.fast` and a turn estimate `t.turn_fast` will
bound the turn of this dual element. -/
def receiver : Op →L[ℝ] Val →L[ℝ] Dual :=
  (((ContinuousLinearMap.compL ℝ (Jet Val) Val ℝ).comp (dotCLM IdS).flip).flip).comp Op.clm

def mic (B : Plate) (b : ℝ) (u : TenF) (x : Pt) : Dual :=
  hood b x • receiver (B.H x) (u x)

section

variable {B : Plate} {u : TenF}

lemma mic_eq (b) (x) (j : Jet Val) :
    mic B b u x j = (hood b x • (B.H x).run j) ⬝ᵥ u x := by
  rw [smul_dotProduct]; rfl

lemma mic_cpt (h : PlateOK M B) (b) (hu : Cpt u) : Cpt (mic B b u) :=
  ((Test.of_cpt hu).point_of
    (by intro; unfold mic; est [hood_smooth b, h.smooth_H, smooth_cpt hu])
    (by intro x hx; simp [mic, hx])).toCpt

lemma turn_mic (h : PlateOK M B) (b) (hu : Smooth u) (m) (x) :
    turn m (mic B b u) x =
      hood b x • (receiver (turn m B.H x) (u x) + receiver (B.H x) (turn m u x)) := by
  unfold mic
  rw [turn_hood_smul (by intro; est [h.smooth_H]), turn_bilin] <;> est [h.smooth_H]

end

def errPair (m : Pt → Dual) (r : ℝ) (j : Pt → Jet Val) :=
  ∫ z, m (scaleTail r z) (planeErr r j z) ∂areaT 3

lemma errPair_int {m : Pt → Dual} (hm : Cpt m) {r} (hr : 0 < r) {j : Pt → Jet Val}
    (hj : PlaneData j) :
    Integrable (fun z => m (scaleTail r z) (planeErr r j z)) (areaT 3) := by
  have hc := (Halo.of_cpt hm).scale_data hr
  apply PlaneData.int
  constructor
  · intro z hz
    have h : CAt ⊤ (fun z => m (scaleTail r z)) z := hc.smooth _ hz
    est [(hj.err r).smooth _ hz]
  · obtain ⟨t, ht⟩ := (hj.err r).supp
    exact ⟨t, fun z hz hz' => by rw [ht z hz hz', map_zero]⟩

lemma peal_rim {s r b : ℝ} {B : Plate} {w u : TenF} {j : Pt → Jet Val}
    (hw : jet s w = a s • planeLift j)
    (hj : PlaneData j) (hu : Cpt u) (hm : Cpt (mic B b u))
    (hf : Cpt (peal s B b w)) (hr : 0 < r) :
    rim (fun x => peal s B b w x ⬝ᵥ u x) r =
      rim (fun x => mic B b u x (plume s j x)) r +
      (a s / r) * errPair (mic B b u) r j := by
  rw [← sub_eq_iff_eq_add]
  unfold errPair rim
  rw [← integral_const_mul, ← integral_sub
    ((Halo.of_cpt (dot_cpt hf hu)).rim_int hr) ((errPair_int hm hr hj).const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_areaT 3] with z hz
  unfold peal applyJet
  rw [← mic_eq, wave_err_eq hw hz hr, map_add, map_smul, smul_eq_mul,
    add_sub_cancel_right]

lemma pair_polar {u v : TenF} (hu : Cpt u) (hv : Cpt v) :
    Robust.pair u v = ∫ r, rim (fun x => u x ⬝ᵥ v x) r ∂radVol 3 := by
  rw [integral_radVol]
  exact integral_polarT (by decide) (pair_int hu hv)

namespace Packet

variable {r c : ℋ ℝ} {u : ℋ TenF}

include p in
lemma weak_error {m : ℋ (Pt → Dual)} (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1))
    (hm : Ev (Cpt m)) (h : ∀ i, ∀ᶠ z in hoop r, K.g.Dom (turn i m z.x) (c * z.b)) :
    K.g.Dom (errPair m r (J 1)) (d^2 * c / (k*r)) := by
  have hc : Ev (PlaneData (m ∘ scaleTail r)) := by
    evt [hm, bulkP hr] with hm hp; exact (Halo.of_cpt hm).scale_data hp
  apply K.planeErr_weak (ContinuousLinearMap.apply ℝ ℝ) hr (p.plane 1) (p.plane 0) hc p.primitive
    (fun i j => (p.angle 1).first ⟨i, j⟩) (fun i j => (p.angle 0).first ⟨i, j⟩)
  intro i j
  refine Eventually.mono (eventually_map.mp (h (i, j))) fun z hz => reshape ?_ hz
  evt [hm]
  change turn (i, j) _ z.x = turn (i, j) m (scaleTail r z.x)
  rw [← seat_scale]
  exact turn_seat ((smooth_cpt hm _).lower le_top) _

include p t s n

lemma plume_hit (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) (hb : Ev (r ≤ 2*b)) :
    ∀ᶠ z in hoop r,
      K.g.Dom ((B.H z.x).run (plume k (J 1) z.x)) (d * ε^2 / r^3 * z.b) := by
  have hp := bulkP hr
  filter_upwards [hoop_rad hp, p.plume_error t n hr,
    eventually_all.mpr (fun i => hoop_sonde n.val i hp)] with z hz he ht
  have hx := bulk (bulk_of hr hz)
  refine fill_diff ?_ ((t.model_cancel (Y := sent T) ht).trans (by weigh [s, hx, hz, hb]))
  simp only [← Op.run_sub]
  exact (dom_run (t.fast _).val he).trans (by weigh [s, hx, hz, hb])

lemma weak_bulk (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) (hb : Ev (r ≤ 2*b)) (hu : Ev (Cpt u))
    (h : ∀ᶠ z in hoop r, K.g.Dom (u z.x) (c * z.b) ∧
      K.g.Dom (grad4 u z.x) (c / rho k z.x * z.b)) :
    K.g.Dom (rim (fun x => peal k B b w x ⬝ᵥ u x) r) (d * ε^2 / r^3 * c) := by
  have hm : Ev (Cpt (mic B b u)) := by
    evt [t.ok, hu] with ok hu; exact mic_cpt ok b hu
  have hp := bulkP hr
  apply reshape
  · evt [p.jets, p.plane 1, hu, hm, p.test t s, hp] with hj hd hu hm hf hp
    exact peal_rim hj hd hu hm hf.toCpt hp
  apply Gauge.Dom.add
  · apply hoop_integral
    filter_upwards [h, p.plume_hit t s n hr hb] with z hu' hp
    simp only [mic_eq]
    est [hu'.1, hood_dom K b z.x]
    weigh
  · have e : K.g.Dom (errPair (mic B b u) r (J 1)) (d^2 * (ε*k/r*c) / (k*r)) := by
      apply p.weak_error hr hm
      intro i
      filter_upwards [hoop_rad hp, h] with z hz hu'
      have hx := bulk_of hr hz
      have ht : K.g.Dom (turn i u z.x) (c * z.b) := by
        simp only [turn_grad_eq]
        est [hu'.2, (sym_omega K (G := K.g) (bulk_cap hx) i).val]
        weigh
      apply reshape
      · evt [t.ok, hu] with ok hu; exact turn_mic ok b (smooth_cpt hu) i _
      est [hu'.1, hood_dom K b z.x, (t.fast z.x).val, t.turn_fast i z.x]
      weigh [bulk hx, hz]
    weigh [s, e]

lemma weak : Weak K (peal k B b w) (d * ε^2) := by
  intro u hu
  apply reshape
  · evt [p.test t s, hu] with h hu; exact pair_polar h.toCpt hu
  have hu' := ZB.budget (K := K) hu
  apply spoke_integral
  refine Eventually.mp (Size.rings (p.strong_bound t s))
    (Eventually.mp (Size.rings hu'.grad) (Eventually.mp hu'.val.rings
      (Eventually.mp (spoke_one K)
        (Eventually.mono (spoke_pos K) fun v hp hone hv hg hf => ?_))))
  have he := hoop_rad hp
  by_cases hb : Ev (v.x ≤ 2*b)
  · have hr : Ev (v.x ≤ 1) := by
      evt [hb, s.tiny 2] with hb ht; exact hb.trans ht.le
    have hw : Ev (wheel k v.x = v.x + k⁻¹) := by
      evt [hr]; rw [wheel, min_eq_right hr]
    by_cases h : Ev (k⁻¹ ≤ v.x)
    · refine (p.weak_bulk t s n (h.and hr) hb hu (c := Z k u * v.b) ?_).trans ?_
      · refine hg.mp (hv.mono fun z hv hg => ?_)
        exact ⟨by weigh! [hv], by weigh! [hg]⟩
      weigh! [hone hr, hw, h]
    · have hc : Ev (v.x < k⁻¹) := (Ev.not_iff.mpr h).mono fun h => lt_of_not_ge h
      apply hoop_integral
      refine hf.mp (hv.mono fun z hv hf => ?_)
      est
      weigh [hw, hc, hp, radial K z.x]
  · apply hoop_integral
    refine he.mono fun z hz => ?_
    refine reshape ?_ .zero
    evt [hz, Ev.not_iff.mpr hb, s.bp] with hz hb hp
    have hx : 2*b ≤ rad z.x := by rw [hz]; exact le_of_not_ge hb
    rw [(peal_zero k B w hp hx).self_of_nhds, Pi.zero_apply, zero_dotProduct]

lemma echo : Echo K B d (peal k B b w) :=
  ⟨p.test t s, p.strong_bound t s, p.weak t s n, p.turn_bound t s, p.gap_bound t s⟩

end Packet

public theorem Profile.inner {F Y : ℋ (Bool → ScalF)} {T : ℋ ScalF}
    (t : Table K M B) (s : Bands K d L b) (q : Profile K B d L b F Y T) :
    ∃ w, Inner K B d b Y w := by
  obtain ⟨w, J, p⟩ := q.packet t s
  exact ⟨w, p.ribbon, p.size, p.turn_grad, p.both_jet, p.residual t s,
    p.join t s q, p.echo t s q.angle⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
