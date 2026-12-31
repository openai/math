module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Shop
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Exposure
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Private
public import OAI.Analysis.Calculus.JetBounds.Interpolation

/-!
# Minting; sharp exits

* The mint stage (non-sign), at given proxies, and its coarse quote.
* Sharp static receipts (`painting`, `sign_spec`):
  also give calibration data on representatives. At this level
  we need one fixed high order, not all orders.
* Sharp pencils for both kinds of output (`expose` at invisibility,
  `mint` even with visibility), to publish through all orders
  also on tangents, and price the probes. Here use the same sources
  of sharp calibration again (only need packet support/jet bounds
  from them) through whole disks.

Both sharp arguments draw on specially chosen representatives:
`Velvet.satin`. Contrast the coarse argument, as usual in Hall
working through arbitrary representatives.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol
open Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector Arrow.RawVS RawVS
open Studio (current)
open Grimoire (desk)

open Booth Armor Cost
open Hangar (order)

section
open Slate

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i

abbrev exitPilot (i) := pilot (current i) (desk i)

lemma Floor.rested (f : Floor i) {e q} (h : Suit T .late e) (h' : ProxyOK i .late q) :
    Cape.Rested T (exitScore i) (exitClip i e) q (exitPilot i e q) :=
  f.license.cape.rested (f.arrange h) h'.proxy

lemma Floor.scalePilot (f : Floor i) {e q} (h : Suit T .late e) (h' : ProxyOK i .late q)
    (j) {δ : ℝ} {z : ℂ} (b : ‖z‖ ≤ 2 * δ) :
    LocalizedVorticity.Jets order (scalePower exitCost i * δ) (z • exitPilot i e q j) := by
  have r := (f.rested h h').silky f.full f.beat (exit_pace h) (fun t _ => h'.pace t trivial) j
  apply ((r.jetOn.weaken f.fee).const_smul z).weaken
  exact (mul_le_mul_of_nonneg_right b (half_pos (scalePower_pos _ _)).le).trans_eq (by ring)

lemma WeatherTest.pilot (f : Floor i) {m e q} (h : WeatherTest i .late m e)
    (t : TestTape m univ q) (k : ∀ z ∈ disk, ProxyOK i .late (q z)) (j) :
    TestVF m (fun z => exitPilot i (e z) (q z) j) :=
  f.license.cape.test_pilot (h.clip .exit) (h.tip f) (t.mono (subset_univ _))
    (fun z hz => f.arrange (h.suit z hz)) (fun z hz => (k z hz).proxy) _

abbrev pilotHere (i : ℕ) (w : Fog.raw i) (g : Fax.raw i) :=
  exitPilot i (env i .late w) (tape i g)

/-- Lookup of a copy coefficient, at the given proxy. -/
abbrev copy (i : ℕ) (a k s) (w x) (j : Idx k i) :=
  (shop i .late (ask i k s) w x).copy (corn i a k j)

structure MintPoint (i) (w : Fog.raw i) (x g : Fax.raw i) : Prop where
  deskPoint : DeskPoint i .late w x
  clear : ProxyOK i .late (tape i g)

namespace MintPoint
variable {w x g} (h : MintPoint i w x g) (f : Floor i)
include h f

lemma rested :
    Cape.Rested T (exitScore i) (window i .late .exit w) (tape i g) (pilotHere i w g) :=
  f.rested h.deskPoint.weatherPoint.suit h.clear

lemma test (j) : TestVF .real (fun _ => pilotHere i w g j) :=
  h.deskPoint.weatherPoint.real.pilot f (test_tape g) (fun _ _ => h.clear) j

lemma encode {a : ℂ} (ha : a.im = 0) (j) :
    vf (capsuleOf i (a • pilotHere i w g j)) = a • pilotHere i w g j :=
  f.capsule (((h.rested f).has j).smul _)
    (TestVF.real_iff.mp ((h.test f j).smul (fun _ _ => ha)) _ origin_disk)

lemma literal (a k s j) :
    vf (mint i a k s (w, x, g) j) = copy i a k s w x j • pilotHere i w g (corn i a k j) :=
  h.encode f ((h.deskPoint.real f _).copy _) _

lemma signed (a k s j) :
    ‖copy i a k s w x j - ResponseSwitch.sign (rawBit i k s j)‖ ≤ (T).x.Em ^ (-0.012 : ℝ) := by
  rw [← corn_copy a s]
  exact (h.deskPoint.assured f _).copy _

lemma copy_le (a k s j) : ‖copy i a k s w x j‖ ≤ 2 :=
  f.copy_le (h.deskPoint.assured f _) _

lemma close (a k s) (y : (Batch .send k).raw i) (z : Idx k i → ℂ)
    (lit : ∀ j, vf (y j) = z j • pilotHere i w g (corn i a k j))
    (near : ∀ j, ‖z j - copy i a k s w x j‖ ≤ dust i) :
    ‖y - mint i a k s (w, x, g)‖ ≤ ‖scalePower exitCost i * dust i‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  apply norm_vf
  rw [Pi.sub_apply, vf_sub, lit, h.literal f, ← sub_smul]
  exact (f.scalePilot h.deskPoint.weatherPoint.suit h.clear _
    ((near j).trans (le_mul_of_one_le_left (dust_nn _) one_le_two))).weaken (le_abs_self _)

lemma adjacent (a k s) {v} (h' : MintPoint i w v g) (q : EqOn v x (shade .late)) :
    ‖mint i a k s (w, v, g) - mint i a k s (w, x, g)‖ ≤ ‖scalePower exitCost i * dust i‖ :=
  h.close f a k s _ (copy i a k s w v) (h'.literal f a k s)
    fun _ => (f.erase h'.deskPoint h.deskPoint rfl q _).copy _

lemma sheet (a b s t) (j : Idx (.bank b) i) (e : s j.1.sheet = t j.1.sheet) :
    mint i a (.bank b) s (w, x, g) j = mint i a (.bank b) t (w, x, g) j := by
  have d : copy i a (.bank b) s w x j = copy i a (.bank b) t w x j := by
    apply (h.deskPoint.localize f _ _).copy
    rw [cornBadge]
    apply Forge.Preset.share
    change request (ask i (.bank b) s) (.bank b) j.1.sheet =
      request (ask i (.bank b) t) (.bank b) j.1.sheet
    rw [asked, asked, e]
  apply vf_inj
  rw [h.literal f, h.literal f, d]

end MintPoint

/-! ## Mint pencils

The last proxy is given by an arbitrary curve (for composing
with exposure when obtaining the glossy prices). -/

structure MintPath (i) where
  w : Fog.raw i
  v : Fog.raw i
  x : Fax.raw i
  y : Fax.raw i
  q : ℂ → Tape
  g : ℝ → Fax.raw i

namespace MintPath

variable (d : MintPath i)

structure Admits : Prop where
  deskDisk : DeskDisk i .late d.w d.v d.x d.y
  proxyPath : ProxyPath i d.q d.g

abbrev route (a k s) (t : ℝ) :=
  mint i a k s (d.w + t • d.v, d.x + t • d.y, d.g t)

abbrev field := fieldLine i .late d.w d.v

abbrev seed (j) (z) := exitPilot i (d.field z) (d.q z) j

abbrev amount (a k s j) (z) :=
  (goodsLine i .late (ask i k s) d.w d.v d.x d.y z).copy (corn i a k j)

abbrev art (a k s j) (z) := d.amount a k s j z • d.seed (corn i a k j) z

namespace Admits

variable {d} (h : d.Admits) (f : Floor i)
include h

omit [Grimoire] in
lemma real {t : ℝ} (ht : (t : ℂ) ∈ disk) :
    MintPoint i (d.w + t • d.v) (d.x + t • d.y) (d.g t) :=
  ⟨h.deskDisk.real ht, h.proxyPath.real t ht ▸ h.proxyPath.clear _ ht⟩

include f

lemma literal (a k s j) (t : ℝ) (ht : (t : ℂ) ∈ disk) :
    d.art a k s j t = vf (d.route a k s t j) := by
  rw [art, amount, goodsLine_real, seed, field, fieldLine_real, h.proxyPath.real t ht]
  exact ((h.real ht).literal f a k s j).symm

lemma test (a k s j) : TestVF .hol (d.art a k s j) :=
  (h.deskDisk.weatherDisk.hol.pilot f h.proxyPath.test h.proxyPath.clear _).smul
    ((h.deskDisk.test f _).copy _)

lemma amount_le (a k s j) {z} (hz : z ∈ disk) : ‖d.amount a k s j z‖ ≤ 2 :=
  f.copy_le (h.deskDisk.assured f _ hz) _

lemma coarse (a k s j) (z) (hz : z ∈ disk) :
    LocalizedVorticity.Jets order (scalePower exitCost i) (d.art a k s j z) := by
  rw [← mul_one (scalePower exitCost i)]
  exact f.scalePilot (h.deskDisk.weatherDisk.suit _ hz) (h.proxyPath.clear _ hz) _
    ((h.amount_le f a k s j hz).trans_eq (mul_one _).symm)

lemma lens (a k s) : Lens (scalePower exitCost i) (d.route a k s) :=
  Lens.pi (scalePower_pos _ _).le fun j => Lens.pkt (h.test f a k s j) (h.coarse f a k s j)
    (fun t ht => congrFun (h.literal f _ _ _ _ t (in_disk ht)))

end Admits

end MintPath

namespace Opera
variable [Funding]

lemma mintPoint_ev {x X} (h : mintOk x) (hx : Represents X x) :
    Ev i, MintPoint i (X i).1 (X i).2.1 (X i).2.2 := by
  filter_upwards [weatherPoint_ev (a := .late) h.1 hx.fst, proxyOK_ev .late h.2.1 hx.snd.fst,
      proxyOK_ev .late h.2.2 hx.snd.snd] with i a b c
  exact ⟨⟨a, b⟩, c⟩

lemma mint_quote (a k) (s : Signs k) :
    Quote Wax (Batch .send k) mintOk (fun i => Booth.mint i a k (reprSeq s i))
      (FogFee ×ₜ ProxyFee ×ₜ ProxyFee) counter exitCost where
  safe := fog_safe.prod (proxy_safe.prod proxy_safe)
  tariff := fog_tariff.prod (proxy_tariff.prod proxy_tariff)
  lens {x X v V} h hx g hv := by
    refine ⟨_, Growth.refl _, ?_⟩
    filter_upwards [weatherDisk_ev (a := .late) h.1 hx.fst g.1 hv.fst,
      proxyDisk_ev .late h.2.1 hx.snd.fst g.2.1 hv.snd.fst,
      proxyDisk_ev .late h.2.2 hx.snd.snd g.2.2 hv.snd.snd, Funding.floor] with i k' m n f
    have l : MintPath.Admits ⟨_, _, _, _, _, _⟩ := ⟨⟨k', m⟩, n.proxyPath⟩
    exact l.lens f a k _

lemma mint_stable (a k s) : Stable (mint a k s) :=
  (mint_quote a k s).regular

lemma mint_represents (a k s) {x X} (h : mintOk x) (hx : Represents X x) :
    Represents (fun i => Booth.mint i a k (reprSeq s i) (X i)) ((mint a k s).out x) :=
  (mint_quote a k s).rep h hx

lemma flake_rapid : Rapid (scalePower exitCost * dust) :=
    (polyGrowth_scalePower _).mul_rapid dust_rapid

lemma mint_adjacent (a k s) {w x y g}
    (u : mintOk (w, x, g)) (v : mintOk (w, y, g)) (e : Suffix .late x y) :
    (mint a k s).out (w, x, g) = (mint a k s).out (w, y, g) := by
  obtain ⟨W, hW⟩ := exists_represents w
  obtain ⟨X, hX⟩ := exists_represents x
  obtain ⟨Y, hY, d⟩ := suffix_patch hX e
  obtain ⟨G, hG⟩ := exists_represents g
  have l := hW.prod (hX.prod hG)
  have r := hW.prod (hY.prod hG)
  refine ((mint_represents a k s u l).eq_iff (mint_represents a k s v r)).mpr (flake_rapid.mono ?_)
  filter_upwards [mintPoint_ev u l, mintPoint_ev v r, Funding.floor] with i m n f
  exact n.adjacent f a k _ m (d i)

lemma mint_return {a k s w x y g m n}
    (u : (mint a k s).At ⦗w, x, g⦘ m) (v : (mint a k s).At ⦗w, y, g⦘ n)
    (e : SuffixDot .late x y) : m = n :=
  (mint_stable ..).eq u v fun t h h' =>
    mint_adjacent (w := beam w t) (x := beam x t) (y := beam y t) (g := beam g t)
      a k s h h' (suffix_beam e t)

lemma mint_sheet (a b) (j : Ultra (Idx (.bank b))) {s t : Setting b}
    (e : ResponseSwitch.app s (sheet j) = ResponseSwitch.app t (sheet j)) {x} (u : mintOk x) :
    cget ((mint a (.bank b) s).out x) j = cget ((mint a (.bank b) t).out x) j := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨J, hj⟩ := exists_represents j
  apply ((mint_represents a (.bank b) t u hx).cget hj).eq _ |>.symm
  apply ((mint_represents a (.bank b) s u hx).cget hj).congr
  have h := ResponseSwitch.app_represents (represents_reprSeq s) (represents_sheet hj)
  rw [e] at h
  filter_upwards [mintPoint_ev u hx, Ultra.ev_eq h
    (ResponseSwitch.app_represents (represents_reprSeq t) (represents_sheet hj)),
    Funding.floor] with i m d f
  exact m.sheet f a b _ _ _ d

lemma mint_lane {a b} (j : Ultra (Idx (.bank b))) {s t : Setting b} {x y z}
    (u : (mint a (.bank b) s).At x y) (v : (mint a (.bank b) t).At x z)
    (e : ResponseSwitch.app s (sheet j) = ResponseSwitch.app t (sheet j)) :
    cget y.val j = cget z.val j ∧ cget y.vel j = cget z.vel j := by
  apply Prod.mk.inj
  apply (((mint_stable ..).shoots u).clm (cgetL j)).eq
    (((mint_stable ..).shoots v).clm (cgetL j))
  filter_upwards [(mint_stable ..).near u.ok] with _ h
  exact mint_sheet a b j e h

lemma mint_ni (a k) : NearlyInternalOn (fun x : Signs k × Dot Wax.X => (mint a k x.1).run x.2)
    { x | (mint a k x.1).Ok x.2.val } := by
  refine ⟨fun i (s, x, v) => let g := Booth.mint i a k s
          (g x, (microstep i)⁻¹ • (g (x + microstep i • v) - g x)), ?_⟩
  intro y x ok hy
  have l := mint_quote a k x.1
  apply ((l.rep ok hy.snd.fst).prod (l.represents_push ok hy.snd.fst hy.snd.snd)).congr
  filter_upwards [Ultra.ev_eq (represents_reprSeq x.1) hy.fst] with i d
  rw [d]

end Opera

/-- Lookup at actual copy multipliers. A joint album for the
public badge, settings, and minting. -/
lemma Album.mint [Funding] {s : Tags .late} {x X goods} (h : Album .late s x X goods)
    (a k) {g G} (hg : Represents G g) (u : Opera.mintOk (x.1, x.2, g))
    {Y : ∀ i, (Batch .send k).raw i}
    (lit : Ev i, ∀ j, vf (Y i j) = (goods i).copy (corn i a k j) •
      pilotHere i (X i).1 (G i) (corn i a k j)) :
    Represents Y ((Opera.mint a k (signage s k)).out (x.1, x.2, g)) := by
  have r := h.rep.fst.prod (h.rep.snd.prod hg)
  refine (Opera.mint_represents a k (signage s k) u r).congr_rapid (Opera.flake_rapid.mono ?_)
  filter_upwards [lit, h.replay, Opera.mintPoint_ev u r, Funding.floor] with i d e m f
  refine m.close f a k (reprSeq (signage s k) i) (Y i)
    (fun j => (goods i).copy (corn i a k j)) d (fun j => ?_)
  rw [copy, ← request_minus, ← e.deskPoint.corn f]
  exact e.stain.copy _

/-! ## High-order credentials at a velvet exit -/

abbrev dear (i) := Cape.Dear (current i) (exitScore i)
abbrev fair (i k) (e) := dear i (exitClip i e).w k
abbrev longEnough (i k) := 2 ≤ k ∧ k + 2 ≤ (Rental.load i).depth

abbrev pitch (i : ℕ) := (Root.system i).Em ^ (-70 : ℝ)
abbrev budget (i : ℕ) := (Root.system i).Em ^ (-0.1 : ℝ) / (Root.system i).V

lemma Floor.budget_nn (f : Floor i) : 0 ≤ budget i := by bursar f

abbrev Satin (i) (x : Bell.raw i) (k) :=
  ∀ t, JetBoundOn (k + 2) 2 (pitch i) (x.air t) univ (budget i / 2)

lemma Floor.fair_of (f : Floor i) {k} (long : longEnough i k) {e : LocalizedVorticity.Env}
    (h : ∀ t, JetBoundOn (k + 2) 2 (pitch i) (e.w t) univ (budget i)) :
    fair i k e := by
  refine ⟨long.1, long.2, fun t _ => ?_⟩
  simp only [exitClip, Slate.clip, LocalizedVorticity.Caps.clip, indicator]
  split
  · exact h t
  · exact fun _ _ => JetBoundAt.zero.weaken f.budget_nn

lemma Satin.fairHere {x : Fog.raw i} {k} (h : Satin i x.1 k) (f : Floor i) (long : longEnough i k) :
    fair i k (env i .late x) :=
  f.fair_of long (fun t => (h t).weaken (half_le_self f.budget_nn))

lemma Satin.fairDisk {x u : Fog.raw i} {k} (h : Satin i x.1 k) (g : Satin i u.1 k)
    (f : Floor i) (long : longEnough i k) {z} (hz : z ∈ disk) :
    fair i k (fieldLine i .late x u z) :=
  f.fair_of long (fun t => ((h t).add ((g t).const_smul z)).weaken
    ((add_le_add_right (mul_le_of_le_one_left (by have := f.budget_nn; positivity)
      (norm_disk hz)) _).trans (add_halves _).le))

private abbrev wealth := -Expo.visc - 3.95 * Expo.memOrd

private lemma weaveSatin {x : Bell.raw i} {k} (f : Floor i)
    (h : ∀ j : Fin (k + 3), ‖x.order j‖ ≤ scalePower (wealth + (j.val : ℝ) * p.B 510) i) :
    Satin i x k := by
  intro t
  have a (j : ℕ) (hj : j ≤ k + 2) :
      JetBoundOn j 1 1 (x.air t) univ (scalePower (p.B 510) i ^ j * scalePower wealth i) := by
    have b : ‖x.order j‖ ≤ scalePower (wealth + j * p.B 510) i := h ⟨j, Nat.lt_succ_iff.mpr hj⟩
    rw [add_comm, mul_comm (j : ℝ), scalePower_add, scalePower_mul_natCast] at b
    exact ((x.order j).air_jet t).weaken (((x.order j).norm_apply_le t).trans b)
  intro z _
  have b := JetBoundAt.of_geometric (scalePower_pos _ _) (fun j hj => a j hj z trivial)
  exact (b.mono le_rfl (by norm_num) (by bursar f)).weaken (by bursar f)

lemma Velvet.satin [Funding] {x} (h : Velvet x) :
    ∃ X, Represents X x ∧ ∀ k, Ev i, Satin i (X i) k := by
  obtain ⟨X, hx, v⟩ := h
  refine ⟨X, hx, fun k => ?_⟩
  filter_upwards [Funding.floor, Filter.eventually_all.mpr (fun j : Fin (k + 3) => v j)]
    with i f u using weaveSatin f u

lemma Exposure.dear (f : Floor i) {e β η} (h : Exposure i e β η)
    {k} (long : longEnough i k) :
    dear i (exitTape i e β η) k :=
  ⟨long.1, long.2, fun t _ => (((((f.volume .late).signal f (h.radiant f)).bill t).gev _).shrink
    (by bursar f)).weaken (by bursar f)⟩

lemma long_ev [Funding] {k} (hk : 2 ≤ k) : Ev i, longEnough i k :=
  (Funding.depth _).mono fun _ d => ⟨hk, d⟩

/-! ## Sharp calibration receipts -/

lemma Floor.primary_sharp (f : Floor i) {e k} (h : Suit T .late e)
    (w : fair i k e) (j) :
    Cape.Sharp T k (unitVec j.1) 0 (primary i e j) :=
  f.license.cape.sharp (f.arrange h) w j

/-- Calibration receipt at representative level; high-quality output packets.
Later we will cash in this receipt through arrivals (Entrance). -/
def Painted (i : ℕ) (a k) (s : rawSigns k i) (Y : (Batch .send k).raw i) :=
  ∀ j, ∃ z : ℂ, ‖z‖ ≤ 2 ∧
    ‖z - ResponseSwitch.sign (rawBit i k s j)‖ ≤ (Root.system i).Em ^ (-0.012 : ℝ) ∧
    ∃ g, LocalizedVorticity.IsPacket (current i).x.exitRad g ∧
      Cape.Sharp (current i) order (unitVec 0) (tilt (current i) (corn i a k j)) g ∧
      vf (Y j) = z • g

lemma MintPoint.paints {w x g} (h : MintPoint i w x g) (f : Floor i)
    (m : fair i order (env i .late w)) (u : dear i (tape i g) order)
    (a k s) : Painted i a k s (mint i a k s (w, x, g)) :=
  fun j => ⟨_, h.copy_le f a k s j, h.signed f a k s j, _, (h.rested f).has _,
    (h.rested f).sharp m u _, h.literal f a k s j⟩

/-- Exponent for Q. -/
abbrev signQ := Expo.visc * p.S 981

lemma frugal (f : Floor i) {n d z g} (h : Cape.Sharp T n d z g)
    {a : ℂ} (b : ‖a‖ ≤ 2) : LocalizedVorticity.Jets n (scalePower costP i) (a • g) :=
  (h.jets.const_smul a).weaken (by bursar f [b])

lemma frugal_sign (f : Floor i) {n d z g} (h : Cape.Sharp T n d z g)
    {a : ℂ} {s} (b : ‖a‖ ≤ 2 * scalePower (s + 1) i) :
    LocalizedVorticity.Jets n (scalePower (costP + s) i) (a • g) := by
  apply (h.jets.const_smul a).weaken
  apply (mul_le_mul_of_nonneg_right b (by bursar f)).trans
  rw [scalePower_add, scalePower_add, Pi.mul_apply, Pi.mul_apply]
  calc
    _ = (2 * scalePower 1 i * ((T).caps .late).N ^ (0.014 : ℝ)) * scalePower s i := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (by bursar f) (scalePower_pos _ _).le

lemma Painted.bound {a k s Y} (h : Painted i a k s Y) (f : Floor i) :
    ‖Y‖ ≤ scalePower costP i := by
  refine (pi_norm_le_iff_of_nonneg (scalePower_pos _ _).le).mpr fun j => ?_
  obtain ⟨_, b, _, _, _, m, g⟩ := h j
  apply norm_vf
  rw [g]
  exact frugal f m b

namespace Opera
attribute [local instance] gates
variable [Funding]

lemma painting {x} (h : mintOk x) (g : Gloss x) (a k s) :
    ∃ Y, Represents Y ((mint a k s).out x) ∧ Ev i, Painted i a k (reprSeq s i) (Y i) := by
  obtain ⟨η, r, e⟩ := g.actual
  obtain ⟨W, hw, t⟩ := g.velvet.satin
  have w := hw.prod (represents_reprSeq x.1.2)
  have l := w.prod (represents_reprSeq η)
  have u := (expose_represents r l).fst
  change (expose.out (x.1, η)).1 = _ at e
  rw [e] at u
  have p' := w.prod ((represents_reprSeq x.2.1).prod u)
  refine ⟨_, mint_represents a k s h p', ?_⟩
  filter_upwards [mintPoint_ev h p', exposePoint_ev r.1 w r.2 (represents_reprSeq η), t order,
    long_ev (k := order) (by decide), Funding.floor] with i m n v d f
  exact m.paints f (Satin.fairHere v f d) (n.sends f ▸ n.dear f d) a k _

lemma seat {x} (h : mintOk x) (g : Gloss x) (a k s) :
    Seat a k s ((mint a k s).out x) := by
  obtain ⟨Y, hy, m⟩ := painting h g a k s
  have b : ‖(mint a k s).out x‖ ≤ P := hy.norm_le_exp_iff.mpr (Growth.of_le_scalePower (by
    filter_upwards [m, Funding.floor] with i h f
    exact h.bound f))
  refine ⟨b.trans (by trop), b, x, h, g, ?_⟩
  change ‖_ - Pkt.viewAll 2 ((mint a k s).out x)‖ ≤ _
  rw [sub_self, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma sign_spec {x} (h : exposeOk x) (hv : x.1.2 = 0) (g : Velvet x.1.1)
    {X} (hx : Represents X x.2) :
    ∃ Y, Represents Y (expose.out x).2 ∧ Ev i, ∀ j, ∃ d,
      Cape.Sharp (current i) order (unitVec j.1) 0 d ∧
      vf (Y i j) = (X i j : ℂ) • d := by
  obtain ⟨W, hw, t⟩ := g.satin
  have w := hw.prod (show Represents (fun _ => (0 : ℝ)) x.1.2 by rw [hv]; exact Represents.zero)
  refine ⟨_, (expose_represents h (w.prod hx)).snd, ?_⟩
  filter_upwards [exposePoint_ev h.1 w h.2 hx, t order,
    long_ev (k := order) (by decide), Funding.floor] with i m v d f j
  exact ⟨_, f.primary_sharp m.suit
    (Satin.fairHere v f d) j, m.invis f rfl j⟩

lemma sign_cap {x} (h : exposeOk x) (hv : x.1.2 = 0) (g : Velvet x.1.1) :
    ‖(expose.out x).2‖ ≤ CascadeTransport.cap := by
  obtain ⟨X, hx⟩ := exists_represents x.2
  obtain ⟨Y, hy, m⟩ := sign_spec h hv g hx
  have e := hx.eventually_lt (r := signQ + 1) (h.2.trans_lt (Real.exp_lt_exp.mpr
    (lt_add_of_pos_right _ zero_lt_one)))
  rw [CascadeTransport.cap]
  refine le_trans (b := Real.exp (costP + signQ))
    (hy.norm_le_exp_iff.mpr (Growth.of_le_scalePower ?_)) ?_
  · filter_upwards [m, e, Funding.floor] with i s a f
    refine (pi_norm_le_iff_of_nonneg (scalePower_pos _ _).le).mpr fun j => ?_
    obtain ⟨_, b, u⟩ := s j
    apply norm_vf
    rw [u]
    apply frugal_sign f b
    rw [Complex.norm_real]
    exact ((norm_le_pi_norm _ _).trans a.le).trans (by bursar f)
  · trop

end Opera
end

/-! ## Through-all-orders exit lenses and publication -/

section
variable [Scale]

lemma shutter_mul {t} (ht : 0 < t) : ‖shutter t‖ * t ≤
    1 := by rw [shutter_norm ht, inv_mul_cancel₀ ht.ne']
lemma shutter_ne {t} (ht : 0 < t) : shutter t ≠ 0 :=
    norm_pos_iff.mp (by rw [shutter_norm ht]; positivity)

abbrev tip {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (i : ℕ) (X : ℝ → E) := (microstep i)⁻¹ • (X (microstep i) - X 0)

variable (A B : VS)
  [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
  [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]

/-- A curve displaying a given dot. Its value and tiny secant
represent base point and scaled direction. -/
structure Reel (t : ℝ) (X : ∀ i, ℝ → A.raw i) (x : Dot A.X) : Prop where
  base : Represents (fun i => X i 0) x.val
  tip : Represents (fun i => tip i (X i)) (shutter t • x.vel)

variable {A B t}

lemma Reel.pair {x y X Y} (h : Reel A t X x) (g : Reel B t Y y) :
    Reel (A ×ₚ B) t (fun i s => (X i s, Y i s)) ⦗x, y⦘ :=
  ⟨h.base.prod g.base, h.tip.prod g.tip⟩

lemma Reel.l {x X} (h : Reel (A ×ₚ B) t X x) :
    Reel A t (fun i s => (X i s).1) x.l := ⟨h.base.fst, h.tip.fst⟩

lemma Reel.r {x X} (h : Reel (A ×ₚ B) t X x) :
    Reel B t (fun i s => (X i s).2) x.r := ⟨h.base.snd, h.tip.snd⟩

lemma Quote.reel [ModelNorm A.X A.raw] [ModelNorm B.X B.raw]
    {Ok f fee b charge x X y}
    (q : Quote A B Ok f fee b charge)
    (a : (Arrow.rising A B Ok f).At x y) (h : Reel A t X x) :
    Reel B t (fun i s => f i (X i s)) y where
  base := a.val ▸ q.rep a.ok h.base
  tip := by
    rw [← a.vel, ← q.regular.smul a.ok]
    refine (q.represents_push a.ok h.base h.tip).congr (holds_of_all fun i => ?_)
    rw [tip, smul_inv_smul₀ (microstep_ne _), add_sub_cancel]

lemma Reel.line {x : Dot A.X} {X V} (h : Represents X x.val)
    (g : Represents V (shutter t • x.vel)) :
    Reel A t (fun i s => X i + s • V i) x :=
  ⟨by simpa, by simpa [CapsuleExposure.tip, microstep_ne]⟩

end

/-! ## A criterion for journalization -/

section
variable [Scale] [p : Params]

abbrev StrongBox (i) (s : ℝ) (k) (x : capsule .send i) :=
  ‖x.atOrder k‖ ≤ 2 * scalePower s i ∧
  ∀ z : R3, (Root.system i).exitRad < ‖z‖ → x z = 0

/-- A curve with higher-order lens and tight support through the interval. -/
structure Crystal (i) (s) (k) (X : ℝ → capsule .send i) : Prop where
  lens : Lens (scalePower s i) (fun t => (X t).atOrder k)
  packet t : |t| < 1 → LocalizedVorticity.IsPacket (Root.system i).exitRad (vf (X t))

namespace Crystal

variable {i s k X} (h : Crystal i s k X)
include h

lemma zero {t} (ht : |t| < 1) {z} (hz : (Root.system i).exitRad < ‖z‖) : X t z = 0 := by
  simpa [vf] using congrArg (reVec ℂ) ((h.packet t ht).supp hz)

lemma base : StrongBox i s k (X 0) :=
  ⟨(h.lens.value
    (by simp)).trans (le_mul_of_one_le_left h.lens.nonneg one_le_two), fun _ => h.zero (by simp)⟩

lemma tip : StrongBox i s k (tip i X) := by
  refine ⟨h.lens.sec (abs_microstep_lt i), fun z hz => ?_⟩
  simp only [Sm.smul_apply, Sm.sub_apply, h.zero
    (abs_microstep_lt i) hz, h.zero (by simp : |(0 : ℝ)| < 1) hz,
    sub_self, smul_zero]

end Crystal

lemma out_tight {u} {U} (h : VRep U u) (d : u ∉ ChronologicalExpansion.tight) :
    Ev i, (Root.system i).exitRad < ‖U i‖ := by
  by_contra e
  apply d
  apply h.norm_le_exp_iff.mpr
  apply Growth.of_le_scalePower
  filter_upwards [holds_not.mpr e] with i hi
  apply (not_lt.mp hi).trans
  rw [mul_comm, scalePower, Real.rpow_mul (Scale.pos _).le]
  exact Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_rpow (Scale.one_lt i).le (p.S_pos _).le) (by norm_num)

lemma publish {x : CascadeTransport.Parcel .send} {X s} (hx : Represents X x)
    (h : ∀ k, 2 ≤ k → Ev i, StrongBox i s k (X i)) :
    ‖x‖ ≤ Real.exp s ∧ ChronologicalExpansion.Gazette x := by
  have g (k) : (fun i => (X i).atOrder k) ≼ scalePower s := by
    have m := Growth.refl (scalePower s)
    apply (m.add m).mono
    filter_upwards [h (max k 2) (le_max_right ..)] with i hi
    simpa [← two_mul] using! ((X i).norm_atOrder_mono (le_max_left k 2)).trans
      (hi.1.trans (le_abs_self _))
  refine ⟨hx.norm_le_exp_iff.mpr (g order), ⟨_, hx, s, g⟩, fun u hu => ?_⟩
  obtain ⟨U, l⟩ := VRep.exists_rep u
  refine (ChronologicalExpansion.printField_represents hx l).eq (VRep.zero.congr ?_)
  filter_upwards [out_tight l hu, h 2 le_rfl] with i d b
  exact (b.2 _ d).symm

end

variable [Scale] [p : Params] [Width]

/-- Publication, plus sharp prices. -/
structure Notice (t K : ℝ) {k} (y : Dot (Batch .send k).X) : Prop where
  val : ‖y.val‖ ≤ K
  vel : ‖y.vel‖ ≤ t * K
  journal (j) : ChronologicalExpansion.Journal (cget y.val j, cget y.vel j)

lemma Reel.notice {k y Y t s} (r : Reel (Batch .send k) t Y y)
    (ht : 0 < t) (h : ∀ n, 2 ≤ n → Ev i, ∀ j, Crystal i s n (fun u => Y i u j)) :
    Notice t (Real.exp s) y := by
  have base j := publish (s := s) (r.base.cget (represents_reprSeq j)) (fun n hn =>
    (h n hn).mono fun _ d => (d _).base)
  have vel j := publish (s := s) (r.tip.cget (represents_reprSeq j)) (fun n hn =>
    (h n hn).mono fun _ d => (d _).tip)
  refine ⟨ColArray.norm_le_iff.mpr (fun j => (base j).1), ?_, fun j => ⟨(base j).2, ?_⟩⟩
  · have m := ColArray.norm_le_iff.mpr fun j => (vel j).1
    rwa [norm_smul, shutter_norm ht, inv_mul_le_iff₀ ht] at m
  · have g := (vel j).2.smul (shutter t)⁻¹
    rwa [cget_smul, inv_smul_smul₀ (shutter_ne ht)] at g

/-! ## Scaling arbitrary jets; sharp pencils -/

open Filter

omit [Width] in
lemma proxy_late (x) : ∀ᶠ t in atTop, ProxyFee t x :=
  (eventually_ge_atTop (‖x‖ / u 6)).mono fun _ h => (div_le_iff₀ (Real.exp_pos _)).mp h

variable [Rental] [Roster] [Fleet] [Grimoire] [Funding]
variable {t : ℝ}

structure Crisp (i) (W V : Fog.raw i) (n) : Prop where
  weatherDisk : WeatherDisk i .late W V
  fee z : z ∈ disk → fair i n (fieldLine i .late W V z)

/-- A velvet line. -/
structure Gleam (t : ℝ) (w : Dot Fog.X) (W V : ∀ i, Fog.raw i) : Prop where
  pos : 0 < t
  reel : Reel Fog t (fun i u => W i + u • V i) w
  ev n : 2 ≤ n → Ev i, Crisp i (W i) (V i) n

-- Dye representatives arbitrary (so we can make it literally zero).
lemma Glint.gleamWith {w} (g : Glint t w) (m : MutedFog w.val)
    {X Y} (rX : Represents X w.r.val) (rY : Represents Y (shutter t • w.r.vel)) :
    ∃ A B : ∀ i, Bell.raw i, Gleam t w (fun i => (A i, X i)) (fun i => (B i, Y i)) := by
  obtain ⟨A, hx, s⟩ := g.base.satin
  obtain ⟨B, hy, u⟩ := g.tilt.satin
  have r := hx.prod rX
  have v := hy.prod rY
  refine ⟨A, B, g.pos, .line r v, fun n hn => ?_⟩
  filter_upwards [weatherDisk_ev (a := .late) m r (fog_tariff.rescale g.fog (shutter_mul g.pos)) v,
    Funding.floor, long_ev hn, s n, u n] with i a f b l z
  exact ⟨a, fun _ => Satin.fairDisk (x := (A i, X i)) (u := (B i, Y i)) l z f b⟩

lemma Glint.gleam {w} (g : Glint t w) (m : MutedFog w.val) : ∃ W V, Gleam t w W V :=
  let ⟨_, _, r⟩ := g.gleamWith m (represents_reprSeq _) (represents_reprSeq _); ⟨_, _, r⟩

variable {w : Dot Fog.X} {W V : ∀ i, Fog.raw i}

lemma show_sign (g : Gleam t w W V) {x : Dot (Qty .sign).X} {s}
    (u : ‖x.val‖ ≤ Q) (m : ‖x.val‖ ≤ Real.exp s) (hs : 0 ≤ s) (v : ‖x.vel‖ ≤ t) :
    ∃ X Y : ∀ i, (Qty .sign).raw i, Reel (Qty .sign) t (fun i u => X i + u • Y i) x ∧
      Ev i, ExposeDisk i (W i) (V i) (X i)
        (Y i) ∧ SignFee (2 * scalePower (s + 1) i) i (X i) (Y i) := by
  obtain ⟨X, hx⟩ := exists_represents x.val
  obtain ⟨Y, hy⟩ := exists_represents (shutter t • x.vel)
  have n : ‖shutter t • x.vel‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left v (norm_nonneg _)).trans (shutter_mul g.pos)
  refine ⟨X, Y, .line hx hy, ?_⟩
  filter_upwards [sign_fee hx hy m (n.trans (Real.one_le_exp hs)),
    sign_window hx hy u (n.trans (by trop)), g.ev 2 le_rfl] with i a b c using ⟨⟨c.weatherDisk, b⟩, a⟩

/-- A proxy that can run on a sharp pencil at the given scale. -/
def Drives (t) (g : Dot Fax.X) :=
  ∃ G, Reel Fax t G g ∧ ∀ n, 2 ≤ n → Ev i,
    ∃ q, ProxyPath i q (G i) ∧ ∀ z ∈ disk, dear i (q z) n

lemma Drives.zero : Drives t 0 := by
  refine ⟨fun i u => 0 + u • 0, .line Represents.zero
    (by simp; exact Represents.zero), fun n hn => ?_⟩
  have a : Faint 0 := by rw [Faint, norm_zero]; exact (Real.exp_pos _).le
  filter_upwards [proxyDisk_ev .late a Represents.zero proxy_tariff.zero Represents.zero,
    long_ev hn, Funding.floor]
    with i d k f
  refine ⟨_, d.proxyPath, fun z _ => ⟨k.1, k.2, fun u _ => ?_⟩⟩
  rw [show tapeLine i 0 0 z u = 0 by ext; simp [tapeLine, tape]]
  exact fun _ _ => JetBoundAt.zero.weaken f.budget_nn

lemma Drives.exit {x y} (a : Opera.expose.At ⦗w, x⦘ y)
    (g : Glint t w) (m : ‖x.vel‖ ≤ t) : Drives t y.l := by
  obtain ⟨R, S, r⟩ := g.gleam a.ok.1
  obtain ⟨X, Y, s, b⟩ := show_sign (s := signQ) r a.ok.2 a.ok.2 (by separate) m
  refine ⟨_, (Opera.expose_quote.reel a (r.reel.pair s)).l, fun n hn => ?_⟩
  filter_upwards [b, Funding.floor, long_ev hn] with i d f l
  exact ⟨_, d.1.proxyPath f, fun _ hz => (d.1.exposure hz).dear f l⟩

/-! ## Exit crystals -/

section
omit [Funding]
variable {i : ℕ}

lemma ExposeDisk.crystal (f : Floor i) {x u y v} (h : ExposeDisk i x u y v)
    (dark : x.2 = 0 ∧ u.2 = 0)
    {n} (r : Crisp i x u n) {s} (b : SignFee (2 * scalePower (s + 1) i) i y v) (j) :
    Crystal i (costP + s) n (fun t => (exposePath i x u y v t).2 j) where
  lens := by
    refine Lens.pkt ((h.test f).2 j) (fun z hz => ?_)
      (fun t ht => congrFun (h.sign f j t (in_disk ht)))
    have a := h.exposure hz
    have d : dyeLine i .late x u z = 0 := by simp [dyeLine, dye, dark]
    rw [uncapDisk, a.lane f d]
    exact frugal_sign f (f.primary_sharp a.suit (r.fee z hz) j) (b z hz j)
  packet t ht := by
    rw [← h.sign f j t (in_disk ht)]
    exact (h.exposure (in_disk ht)).packet f j

lemma MintPath.Admits.crystal (f : Floor i) {d : MintPath i} (h : d.Admits)
    {n} (r : Crisp i d.w d.v n) (b : ∀ z ∈ disk, dear i (d.q z) n)
    (a k s j) :
    Crystal i costP n (fun t => d.route a k s t j) := by
  have rested {z} (hz : z ∈ disk) := f.rested (r.weatherDisk.suit z hz) (h.proxyPath.clear z hz)
  constructor
  · refine Lens.pkt (h.test f a k s j) (fun z hz => ?_)
      (fun t ht => congrFun (h.literal f a k s j t (in_disk ht)))
    exact frugal f ((rested hz).sharp (r.fee z hz) (b z hz) (corn i a k j))
      (h.amount_le f a k s j hz)
  · intro t ht
    rw [← h.literal f a k s j t (in_disk ht)]
    exact ((rested (in_disk ht)).has _).smul _

end

namespace Opera

lemma sign_notice {x y} (a : expose.At ⦗w, x⦘ y) (hv : w.r = 0)
    (g : Glint t w) {s} (hs : 0 ≤ s) (u : ‖x.val‖ ≤ Real.exp s) (v : ‖x.vel‖ ≤ t) :
    Notice t (Real.exp (costP + s)) y.r := by
  obtain ⟨_, _, r⟩ := g.gleamWith a.ok.1 (X := 0) (Y := 0)
    (by rw [hv]; exact Represents.zero) (by simp [hv]; exact Represents.zero)
  obtain ⟨X, Y, e, b⟩ := show_sign r a.ok.2 u hs v
  refine (expose_quote.reel a (r.reel.pair e)).r.notice g.pos (fun n hn => ?_)
  filter_upwards [Funding.floor, r.ev n hn, b] with i f l c
  exact c.1.crystal f ⟨rfl, rfl⟩ l c.2

lemma mint_notice {a k s w x g y} (h : (mint a k s).At ⦗w, x, g⦘ y)
    (m : Glint t w) (p' : ProxyFee t x.vel) (d : Drives t g) :
    Notice t P y := by
  obtain ⟨W, V, r⟩ := m.gleam h.ok.1
  obtain ⟨G, hg, l⟩ := d
  obtain ⟨X, hx⟩ := exists_represents x.val
  obtain ⟨Y, hy⟩ := exists_represents (shutter t • x.vel)
  have e := Reel.line (A := Fax) (x := x) hx hy
  refine ((mint_quote a k s).reel h (r.reel.pair (e.pair hg))).notice m.pos (fun n hn => ?_)
  filter_upwards [Funding.floor, r.ev n hn, l n hn,
    proxyDisk_ev .late h.ok.2.1 hx (proxy_tariff.rescale p' (shutter_mul m.pos)) hy]
    with i f c u v
  obtain ⟨_, proxyPath, b⟩ := u
  have p : MintPath.Admits ⟨_, _, _, _, _, _⟩ := ⟨⟨c.weatherDisk, v⟩, proxyPath⟩
  exact p.crystal f c b a k _

lemma sign_price {x y} (h : expose.At x y) (hv : x.l.r = 0)
    (g : Glint t x.l) (u : ‖x.r.val‖ ≤ 1) (v : ‖x.r.vel‖ ≤ t) :
    ‖y.r.val‖ ≤ P ∧ ‖y.r.vel‖ ≤ t * P := by
  have b := sign_notice (w := x.l) (x := x.r) h hv g (le_refl 0) (by simpa) v
  rw [add_zero] at b
  exact ⟨b.val, b.vel⟩

lemma mint_price {a k s x y} (h : (mint a k s).At x y)
    (m : Glint t x.l) (u : ProxyFee t x.r.l.vel) (v : x.r.r = 0) :
    ‖y.vel‖ ≤ t * P :=
  (mint_notice (w := x.l) (x := x.r.l) (g := x.r.r) h m u (v ▸ Drives.zero)).vel

attribute [local instance] gates

lemma publish : Publisher where
  mint {a k s w f x y} h d m := by
    obtain ⟨p', e⟩ := d
    obtain ⟨t, ⟨g, u⟩, v⟩ := ((m.and (proxy_late f.vel)).and
      (eventually_ge_atTop ‖p'.vel‖)).exists
    exact (mint_notice h g u (Drives.exit e g v)).journal
  sign {w p' x} h hv m := by
    obtain ⟨t, g, v⟩ := (m.and (eventually_ge_atTop ‖p'.vel‖)).exists
    exact (sign_notice h hv g (s := signQ) (by separate) h.ok.2 v).journal

end Opera
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
