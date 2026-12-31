module

public import OAI.Analysis.AsymptoticField.TimeDuringRest
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.Window
public import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.SpacetimeFrame
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Straightening the delays

For one window, straightening `tau` gives an oscillatory kernel on
spacetime pairs. Here:

* Solve the implicit equation for speed. We want an inverse local
  to the active set, with regular continuation. Use smooth clamps;
  they fall away wherever needed. This lets us define the kernel.
* At active points, high-order estimates of the pullback map,
  in suitable moving frames. Consequently kernel jet estimates.
-/

open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.OscillatoryIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol RayFold.Fast

variable [Scale]

open RayFold

/-! ## Solving for the speed -/

/-! ### Domains

`Geometry.send` goes from ray coordinates p = (s, q, φ, d)
to kernel coordinates x = (t, z, t', z', y, φ), inserting the input
time and position (t', z'). We construct an inverse `pull` on a region
`track` for x (need an exact inverse only with support conditions).
Clamp the displacement and target slope; adjust z too, so that the input
position (in wake on track) doesn't change. Finally solve τ = target slope.
-/

abbrev delay (x : Point) := x.1.2 - x.2.1.2
abbrev slope (x : Point) := (x.1.1 - x.2.1.1) / delay x

def track : Set Point := {x |
  x.1.1 ∈ timeTile.dom ∧ Bs / 2 < x.2.1.2 ∧ x.2.2.1 ∈ yBand.dom}

theorem isOpen_track : IsOpen track :=
  (timeTile.isOpen.preimage continuous_fst.fst).inter <|
    (isOpen_lt continuous_const continuous_snd.fst.snd).inter
      (yBand.isOpen_dom.preimage continuous_snd.snd.fst)

namespace Geometry
variable {p : Pt}

def send (k : Geometry) (p : Pt) : Point :=
  ((p.t, p.z), (p.t - p.d * k.tau p, p.z - p.d), p.y, p.φ)

theorem send_mem (k : Geometry) (hp : p ∈ domain) : k.send p ∈ track :=
  ⟨hp.1, hp.2.2.2.2.1, hp.2.1⟩

theorem delay_send (k : Geometry) (p : Pt) : delay (k.send p) = p.d :=
  sub_sub_cancel ..

theorem slope_send (k : Geometry) (hd : p.d ≠ 0) : slope (k.send p) = k.tau p := by
  rw [slope, delay_send]
  exact (congrArg (· / p.d) (sub_sub_cancel p.t _)).trans (mul_div_cancel_left₀ _ hd)

end Geometry

/-! ### Inverting τ

At fixed output s, lag d and phase φ.
-/

def shoot (s : Surf) (d φ q : 𝓡) : Pt := (((s, q), φ), d)

theorem cd_shoot (s d φ q) : HasRegularDerivAlongAt q 1 (shoot s d φ) eqDir :=
  (((HasRegularDerivAlongAt.const s).prod HasRegularDerivAlongAt.id).prod (.const _)).prod (.const _)

def run : Set 𝓡 := Ioo (3 / 8) (5 / 4)

/-- A speed fiber in the good region. -/
structure Shoot (s : Surf) (d : 𝓡) : Prop where
  slab : s ∈ ySlab.dom
  nonneg : 0 ≤ d
  lag : d ∈ lag
  region : Bs / 2 < s.1.2 - d

namespace Shoot
variable {s : Surf} {d : 𝓡}

theorem dom (h : Shoot s d) (φ) {q : 𝓡} (hq : q ∈ qBand.dom) :
    shoot s d φ q ∈ domain :=
  ⟨h.slab.1.1, h.slab.2, hq, h.region.trans_le (sub_le_self _ h.nonneg), h.region, h.lag⟩

theorem mem (h : Shoot s d) (φ) {q : 𝓡} (hq : q ∈ speedI.set) :
    shoot s d φ q ∈ domain :=
  h.dom φ (qBand.Icc_dom hq)

end Shoot

namespace Geometry
variable {k : Geometry} {s : Surf} {d : 𝓡}

abbrev scan (k : Geometry) (s d φ q) := k.tau (shoot s d φ q)

theorem Regular.reg_scan (hk : k.Regular) (h : Shoot s d) (φ) :
    RegularOn (k.scan s d φ) speedI.set :=
  hk.regTau.comp ((((RegularOn.const s).prod RegularOn.id).prod (.const _)).prod (.const _))
    fun _ => h.mem φ

theorem Regular.cd_scan (hk : k.Regular) (h : Shoot s d) (φ) {q} (hq : q ∈ speedI.set) :
    HasRegularDerivAlongAt q 1 (k.scan s d φ) (-k.jac (shoot s d φ q)) := by
  rw [Geometry.jac, neg_neg]
  exact (cd_shoot s d φ q).after _ (hk.regTau.regAt (isOpen_domain.mem_nhds (h.mem φ hq)))

theorem Regular.strict (hk : k.Regular) (h : Shoot s d) (φ) :
    StrictAntiOn (k.scan s d φ) speedI.set := by
  intro a ha b hb hab
  have hs : Icc a b ⊆ speedI.set := Icc_subset_Icc ha.1 hb.2
  apply neg_lt_neg_iff.mp
  refine (((hk.reg_scan h φ).ni.mono hs).neg).lt_of_deriv_pos hab (fun _ hx => ?_)
  have hx' := hs (Ioo_subset_Icc_self hx)
  exact ⟨_, (hk.cd_scan h φ hx').hasDerivAt.neg, by rw [neg_neg]; exact (hk.jac (h.mem φ hx')).1⟩

private theorem Regular.near (hk : k.Regular) {p} (hp : p ∈ domain) :
    k.tau p ∈ Ioo (p.q⁻¹ - 1 / 100) (p.q⁻¹ + 1 / 100) :=
  near_Icc ⟨le_rfl, le_rfl⟩ (((hk.jetErr p hp).norm).trans_lt (by tfast))

theorem Regular.solve (hk : k.Regular) (h : Shoot s d) (φ) :
    Icc (1 / 3) (3 / 2) ⊆ (k.scan s d φ) '' speedI.set := by
  have hi := (hk.near (h.mem φ (right_mem_Icc.mpr speedI.le))).2
  have lo := (hk.near (h.mem φ (left_mem_Icc.mpr speedI.le))).1
  rw [← speedI.uIcc_eq]
  intro v hv
  refine ((speedI.uIcc_eq ▸ (hk.reg_scan h φ).ni).ivt ?_)
  refine mem_uIcc.mpr (.inr ⟨hi.le.trans (le_trans ?_ hv.1),
    hv.2.trans (le_trans ?_ lo.le)⟩)
  · show (4 : 𝓡)⁻¹ + _ ≤ _; norm_num
  · show _ ≤ (1 / 2 : 𝓡)⁻¹ - _; norm_num

end Geometry

/-! ### Smooth clamps -/

private theorem clip_prop {L a b U} (hl : L < a) (h : a ≤ b) (hu : b < U) (x) :
    cclip L a b U x ∈ Icc L U ∧
    (x ∈ Ioo a b ∨ cclip L a b U x ∈ Ioo a b → cclip L a b U x = x) := by
  refine ⟨cclip.mem hl hu ((hl.le.trans h).trans hu.le) x, fun hx => ?_⟩
  exact hx.elim (fun h => cclip.fix hl hu (Ioo_subset_Icc_self h))
    (fun h => cclip.pull hl hu (Ioo_subset_Icc_self h))

namespace Window
variable (w : Window)

def back (x : Point) := cclip (w.gap / 2) w.gap dMax (dMax + 1 / 2) (delay x)
def seat (x : Point) : Surf := ((x.1.1, x.2.1.2 + w.back x), x.2.2.1)

abbrev targetRaw (x : Point) := (x.1.1 - x.2.1.1) / w.back x
def target (x : Point) := cclip (1 / 3) (3 / 8) (5 / 4) (3 / 2) (w.targetRaw x)
def test (x : Point) := shoot (w.seat x) (w.back x) x.2.2.2

theorem back_prop (x : Point) : (0 < w.back x ∧ w.back x ∈ lag) ∧
    (delay x ∈ Ioo w.gap dMax ∨ w.back x ∈ Ioo w.gap dMax → w.back x = delay x) := by
  obtain ⟨⟨hl, hu⟩, h⟩ := clip_prop (half_lt_self w.gpos) w.short.le
    (lt_add_of_pos_right _ (show (0 : 𝓡) < 1 / 2 by tfast)) (delay x)
  have hp : 0 < w.back x := (half_pos w.gpos).trans_le hl
  exact ⟨⟨hp, (by norm_num : (-1 : 𝓡) < 0).trans hp,
    hu.trans_lt (add_lt_add_right (by norm_num) _)⟩, h⟩

theorem regular_back : Regular w.back :=
  (cclip.reg _ _ _ _).after (RegularOn.id.fst.snd.sub RegularOn.id.snd.fst.snd)

theorem target_prop (x : Point) : w.target x ∈ Icc (1 / 3) (3 / 2) ∧
    (w.targetRaw x ∈ run ∨ w.target x ∈ run → w.target x = w.targetRaw x) :=
  clip_prop (by norm_num) (by norm_num) (by norm_num) _

theorem regular_target : Regular w.target :=
  (cclip.reg _ _ _ _).after ((RegularOn.id.fst.fst.sub RegularOn.id.snd.fst.fst).div w.regular_back
    (fun _ _ => (w.back_prop _).1.1.ne'))

theorem regular_seat : Regular w.seat :=
  (RegularOn.id.fst.fst.prod
    (RegularOn.id.snd.fst.snd.add w.regular_back)).prod RegularOn.id.snd.snd.fst

theorem regular_test : Regular (Function.uncurry w.test) :=
  (((w.regular_seat.after RegularOn.id.fst).prod RegularOn.id.snd).prod
    RegularOn.id.fst.snd.snd.snd).prod
    (w.regular_back.after RegularOn.id.fst)

variable {x : Point}

theorem shoot_back (hx : x ∈ track) : Shoot (w.seat x) (w.back x) := by
  obtain ⟨hp, hl⟩ := (w.back_prop x).1
  refine ⟨⟨⟨hx.1, trivial⟩, hx.2.2⟩, hp.le, hl, ?_⟩
  show Bs / 2 < _ + _ - _
  rw [add_sub_cancel_right]
  exact hx.2.1

end Window

/-! ### Pullback -/

private theorem reg_rev {S : Set Point} {U : Set 𝓡} {F : Point × 𝓡 → 𝓡}
    {i t : Point → 𝓡} {I : CIvl} (hs : IsOpen S) (hu : IsOpen U)
    (hI : I.set ⊆ U) (hf : RegularOn F (S ×ˢ U)) (ht : RegularOn t S)
    (hm : MapsTo i S I.set)
    (hz : ∀ x ∈ S, ∀ q ∈ I.set, F (x, q) = t x ↔ q = i x)
    (hd : ∀ x ∈ S, ∀ q ∈ I.set, dirDerivWithin univ 1 (fun v => F (x, v)) q ≠ 0) :
    RegularOn i S := by
  have hn : NearlyInternalOn (fun p : Point × 𝓡 => F p - t p.1) (S ×ˢ I.set) :=
    (hf.ni.mono (prod_mono Subset.rfl hI)).sub
      (ht.ni.comp NearlyInternalOn.id.fst fun _ h => h.1)
  have hi := hn.root_kSet kSet_Icc hm (fun x hx q hq => sub_eq_zero.trans (hz x hx q hq))
  refine hf.implicit RegularOn.id hi hs.uniqueDiffOn (hs.prod hu).uniqueDiffOn
    (ht.congr (fun x hx => (hz x hx _ (hm hx)).mpr rfl)) (fun x hx => ⟨?_, ?_⟩)
  · exact mem_of_superset (hu.mem_nhds (hI (hm hx))) (fun _ h => ⟨hx, h⟩)
  · apply bijective_fderiv_of_deriv_ne
    rw [deriv_as_dirDerivWithin]
    exact hd x hx _ (hm hx)

namespace Geometry
variable (k : Geometry)

/-- The inverse speed (unrestricted tracks off-domain are irrelevant). -/
def speed (w : Window) (x : Point) : 𝓡 :=
  Classical.epsilon fun q => q ∈ speedI.set ∧ k.tau (w.test x q) = w.target x

def pull (w : Window) (x : Point) := w.test x (k.speed w x)

variable {k} {x : Point} {q : 𝓡}

theorem Regular.speed (hk : k.Regular) (w : Window) (hx : x ∈ track) :
    k.speed w x ∈ speedI.set ∧ k.tau (k.pull w x) = w.target x :=
  Classical.epsilon_spec (hk.solve (w.shoot_back hx) _ (w.target_prop x).1)

theorem Regular.uniq (hk : k.Regular) (w : Window) (hx : x ∈ track) (hq : q ∈ speedI.set) :
    k.tau (w.test x q) = w.target x ↔ q = k.speed w x := by
  obtain ⟨h, he⟩ := hk.speed w hx
  exact ⟨fun e => (hk.strict (w.shoot_back hx) _).injOn hq h (e.trans he.symm),
    fun e => e.symm ▸ he⟩

theorem Regular.reg_speed (hk : k.Regular) (w : Window) : RegularOn (k.speed w) track := by
  refine reg_rev (F := fun p => k.tau (w.test p.1 p.2)) isOpen_track
    qBand.isOpen_dom (I := speedI) qBand.Icc_dom ?_
    (w.regular_target.mono (subset_univ _)) (fun _ hx => (hk.speed w hx).1)
    (fun _ hx _ => hk.uniq w hx) ?_
  · exact hk.regTau.comp (w.regular_test.mono (subset_univ _))
      fun _ h => (w.shoot_back h.1).dom _ h.2
  · intro x hx q hq
    exact (hk.cd_scan (w.shoot_back hx) x.2.2.2 hq).eqn.trans_ne
      (neg_ne_zero.mpr (hk.jac ((w.shoot_back hx).mem _ hq)).1.ne')

theorem Regular.pull_mem (hk : k.Regular) (w : Window) (hx : x ∈ track) :
    k.pull w x ∈ domain :=
  (w.shoot_back hx).mem _ (hk.speed w hx).1

theorem Regular.reg_pull (hk : k.Regular) (w : Window) : RegularOn (k.pull w) track :=
  w.regular_test.after (RegularOn.id.prod (hk.reg_speed w))

/-! ### Undoing the clamps

If the pulled-back point is active, we have
  * lag strictly in the window;
  * τ close to u, hence in `run`.

Thus both clamps are in their identity zone and `send` recovers the
original kernel coordinates. Similarly `pull` undoes `send`, whether
the original point or the recovered one is active.
-/

variable {p : Pt} {R : ℝ}

theorem Regular.center_norm (hk : k.Regular) : ‖k.u‖ = 1 := by
  rcases hk.center with h | h <;> rw [h] <;> tfast

theorem Regular.band (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R) :
    ‖k.tau p - k.u‖ ≤ slack / ‖B‖ := by
  rw [← sub_add_sub_cancel (k.tau p) p.q⁻¹ k.u]
  have he : ‖k.tau p - p.q⁻¹‖ ≤ Real.exp (-0.25) := (hk.jetErr p hp).norm
  trop [he, hl.band]

theorem Regular.run (hk : k.Regular) (hp : p ∈ domain) (hl : k.Local p R) :
    k.tau p ∈ run := by
  have h : k.u ∈ Icc (1 / 2) 1 := by
    rcases hk.center with e | e <;> rw [e] <;> constructor <;> norm_num
  exact Ioo_subset_Ioo (by norm_num) (by norm_num)
    (near_Icc h ((hk.band hp hl).trans_lt (by tfast)))

variable {w : Window}

theorem Regular.send_pull (hk : k.Regular) (hx : x ∈ track)
    (h : w.Active k (k.pull w x) R) : k.send (k.pull w x) = x := by
  have hd := (w.back_prop x).2 (.inr h.lag)
  have hr := hk.run (hk.pull_mem w hx) h.toLocal
  have ht := (hk.speed w hx).2
  rw [ht] at hr
  rw [(w.target_prop x).2 (.inr hr)] at ht
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · show _ + w.back x = _
    rw [hd, delay, add_sub_cancel]
  · show x.1.1 - w.back x * _ = _
    rw [ht, Window.targetRaw, mul_div_cancel₀ _ (w.back_prop x).1.1.ne', sub_sub_cancel]
  · exact add_sub_cancel_right ..

theorem Regular.pull_send (hk : k.Regular) (hp : p ∈ domain) (hq : p.q ∈ speedI.set)
    (h : w.Active k p R ∨ w.Active k (k.pull w (k.send p)) R) :
    k.pull w (k.send p) = p := by
  have hx := k.send_mem hp
  have hd : w.back (k.send p) = delay (k.send p) :=
    (w.back_prop _).2 (h.imp (fun ha => by rw [delay_send]; exact ha.lag) (fun ha => ha.lag))
  have hd' := hd.trans (k.delay_send p)
  have he : w.targetRaw (k.send p) = k.tau p := by
    rw [Window.targetRaw, hd]
    exact k.slope_send ((w.back_prop _).1.1.trans_eq hd').ne'
  have ht : w.target (k.send p) = k.tau p := by
    refine ((w.target_prop _).2 ?_).trans he
    rw [he, ← (hk.speed w hx).2]
    exact h.imp (fun ha => hk.run hp ha.toLocal)
      (fun ha => hk.run (hk.pull_mem w hx) ha.toLocal)
  have he : w.test (k.send p) p.q = p := by
    rw [Window.test, Window.seat, hd']
    change shoot ((p.t, p.z - p.d + p.d), _) _ _ _ = _
    rw [sub_add_cancel]
    rfl
  have eq := (hk.uniq w hx hq).mp (by rw [he, ht])
  rwa [pull, ← eq]

end Geometry


abbrev Geometry.jacobian (k : Geometry) (p : Pt) := p.d * k.jac p

abbrev seed (x : Point) : Surf := (x.2.1, x.2.2.1)

namespace Window
variable (w : Window)

def carrier : 𝓡 := cpowN (Real.log w.freq)

theorem carrier_ne : w.carrier ≠ 0 := (cpowN_pos _).ne'

theorem norm_carrier : ‖w.carrier‖ = w.freq :=
  (norm_cpowN _).trans (Real.exp_log (zero_lt_one.trans_le w.freq_one))

def frame (k : Geometry) : RayFold.Frame := ⟨w.gap / B, w.gap, k.u⟩

def phase (k : Geometry) (x : Point) :=
  (k.pull w x).d * k.ang (k.pull w x) / w.carrier

def coeff (k : Data) (x : Point) :=
  (k.jacobian (k.pull w x))⁻¹ • k.amp (k.pull w x)

def kernel (k : Data) := oscill w.carrier (w.coeff k) (w.phase k.toGeometry)

/-- With data. -/
def drive (k : Data) (f : Surf → 𝓒) (x : Point) :=
  w.kernel k x * f (seed x)

variable {w} {k : Data} {j : ℕ} {x : Point} {p : Pt} {f : Surf → 𝓒}

theorem amp_ne (h : w.coeff k x ≠ 0) : k.amp (k.pull w x) ≠ 0 :=
  fun e => h (by rw [coeff, e, smul_zero])

theorem coeff_ne (h : w.kernel k x ≠ 0) : w.coeff k x ≠ 0 :=
  left_ne_zero_of_mul h

theorem kernel_ne (h : w.drive k f x ≠ 0) : w.kernel k x ≠ 0 :=
  left_ne_zero_of_mul h

theorem seed_ne (h : w.drive k f x ≠ 0) : f (seed x) ≠ 0 :=
  right_ne_zero_of_mul h

namespace Piece

theorem live (hk : w.Piece k j) (hx : x ∈ track) (hn : w.coeff k x ≠ 0) :
    ∃ R, w.Active k.toGeometry (k.pull w x) R :=
  (hk.bound _ (hk.geom.pull_mem w hx) (amp_ne hn)).1

theorem jacobian (hk : w.Piece k j) (hx : x ∈ track) :
    k.jacobian (k.pull w x) ≠ 0 :=
  mul_ne_zero (w.back_prop x).1.1.ne' (hk.geom.jac (hk.geom.pull_mem w hx)).1.ne'

theorem reg_coeff (hk : w.Piece k j) : RegularOn (w.coeff k) track :=
  ((((RegularOn.id.snd.mul hk.geom.reg_jac).comp (hk.geom.reg_pull w)
    (fun _ => hk.geom.pull_mem w)).inv (fun _ => hk.jacobian)).smul
    (hk.reg.comp (hk.geom.reg_pull w) (fun _ => hk.geom.pull_mem w)))

theorem reg_phase (hk : w.Piece k j) : RegularOn (w.phase k.toGeometry) track :=
  ((RegularOn.id.snd.mul hk.geom.regAng).comp (hk.geom.reg_pull w)
    (fun _ => hk.geom.pull_mem w)).div (.const _) (fun _ _ => w.carrier_ne)

theorem reg_kernel (hk : w.Piece k j) : RegularOn (w.kernel k) track :=
  hk.reg_coeff.mul ((RegularOn.const _).mul hk.reg_phase).wave

theorem reg_drive (hk : w.Piece k j) {U : Set Surf} (hf : RegularOn f U) :
    RegularOn (w.drive k f) {x ∈ track | seed x ∈ U} :=
  (hk.reg_kernel.mono (fun _ h => h.1)).mul
    (hf.comp (RegularOn.id.snd.fst.prod RegularOn.id.snd.snd.fst) (fun _ h => h.2))

theorem drive_support (hk : w.Piece k j) (hx : x ∈ track) (hn : w.drive k f x ≠ 0) :
    delay x ∈ lagI.set ∧ ∃ p : Pt, p.q ∈ speedI.set ∧ k.send p = x := by
  obtain ⟨_, h⟩ := hk.live hx (coeff_ne (kernel_ne hn))
  have he := hk.geom.send_pull hx h
  refine ⟨?_, _, (hk.geom.speed w hx).1, he⟩
  rw [← he, Geometry.delay_send]
  exact ⟨(w.gpos.trans h.lag.1).le, h.lag.2.le⟩

theorem drive_send (hk : w.Piece k j) (f) (hp : p ∈ domain) (hq : p.q ∈ speedI.set) :
    k.jacobian p • w.drive k f (k.send p) = k.integrand f p := by
  have hx := k.send_mem hp
  by_cases he : k.pull w (k.send p) = p
  · have hn := hk.jacobian hx
    rw [he] at hn
    rw [drive, kernel, oscill, coeff, phase, he, mul_div_cancel₀ _ w.carrier_ne,
      smul_mul_assoc, smul_mul_assoc, smul_inv_smul₀ hn]
    rfl
  · have ha : k.amp p = 0 := by
      by_contra hn
      obtain ⟨_, h⟩ := (hk.bound p hp hn).1
      exact he (hk.geom.pull_send hp hq (.inl h))
    have hd : w.drive k f (k.send p) = 0 := by
      by_contra hn
      obtain ⟨_, h⟩ := hk.live hx (coeff_ne (kernel_ne hn))
      exact he (hk.geom.pull_send hp hq (.inr h))
    rw [hd, smul_zero, Data.integrand, ha, zero_mul, zero_mul]

end Piece
end Window

/-!
## Kernel estimates

Straightening puts all derivatives on the kernel, and we need its jets on
boxes following the ray. We first implicitly estimate the speed, the only
non-obvious component of the pullback from kernel coordinates to ray
coordinates. Only the active set needs such estimates.
-/

open ContinuousLinearMap

/-- A narrow cap capturing the detuning. -/
def slant (u d : 𝓡) : Set Pt :=
  crop d ∩ {v | ‖v.t - u * v.z‖ ≤ width d / (‖B‖ * slack)}

theorem slant_skew (u d) : slant u d ⊆ skew u d :=
  inter_subset_inter crop_sub Subset.rfl

theorem zero_slant (u d) : 0 ∈ slant u d := by
  refine ⟨zero_crop d, ?_⟩
  show ‖0 - u * 0‖ ≤ _
  trop [width_pos d]

private abbrev step := (‖B‖ * slack ^ 32)⁻¹

/-- Forget the speed. -/
private def erase : Pt →L[𝓡] Pt :=
  let m : (Surf × 𝓡) →L[𝓡] (Surf × 𝓡) := (fst ..).prod 0
  (m.prodMap (.id ..)).prodMap (.id ..)

private theorem erase_add (v : Pt) : erase v + v.q • eqDir = v := by
  rcases v with ⟨⟨⟨s, q⟩, φ⟩, d⟩
  show (((s, 0), φ), d) + q • eqDir = _
  simp [eqDir]

namespace Geometry

variable {k : Geometry} {p : Pt}

private theorem osc_crop (hg : k.Regular) (hp : p ∈ domain) :
    CJetOffset (crop p.d) k.tau p step :=
  reciprocal_offset hp (axes_crop p.d p).q
    (((hg.jetErr p hp).mono_set crop_sub).mono (by tfast)) (by tfast)

-- Linearized recovery: known all coordinates except speed.
private theorem recover (hg : k.Regular) (hp : p ∈ domain)
    (v : Pt) (hv : erase v ∈ slant k.u p.d) (ht : ‖dirDerivWithin univ v k.tau p‖ ≤ step) :
    v ∈ slant k.u p.d := by
  have he : ‖dirDerivWithin univ (erase v) k.tau p‖ ≤ step :=
    (osc_crop hg hp).toMap.maps [erase v] (by simpa using hv.1) (by simp)
  have hj := (hg.jac hp).2
  rw [jac, norm_neg] at hj
  rw [← erase_add v, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, smul_eq_mul] at ht
  obtain ⟨⟨t, z, y, -, f, d⟩, s⟩ := hv
  refine ⟨⟨t, z, y, ?_, f, d⟩, s⟩
  trop [ht, he, hj]

-- Thus also recovery at the level of jets.
private theorem recover_map (hg : k.Regular) {i : Point → Pt} {x : Point}
    (hp : i x ∈ domain) (hi : RegularAt i x) {P}
    (he : PositiveOrderJetBound P (fun x => erase (i x)) x (slant k.u (i x).d))
    (ho : CJetOffset P (k.tau ∘ i) x step) :
    PositiveOrderJetBound P i x (slant k.u (i x).d) := by
  have ht := (osc_crop hg hp).toMap
  refine PositiveOrderJetBound.of_comp_aux hi ht.reg ho.toMap
    (show ‖(0 : 𝓡)‖ ≤ step by tfast) ?_ ?_ ?_
  · intro a (ha : ‖a‖ ≤ step) b (hb : ‖b‖ ≤ step)
    show ‖a - b‖ ≤ step
    trop [ha, hb]
  · exact fun ws hw ln => ht.maps ws (fun w h => (hw w h).1)
      (List.length_pos_iff.mp (lt_of_lt_of_le (by decide) ln))
  · intro vs hv hn
    apply recover hg hp
    rw [← hi.cdr.cds_clm]
    exact he.maps vs hv hn

end Geometry

/-! ### Linear forms -/

def lengthMap : Point →L[𝓡] 𝓡 :=
  (snd ..).comp (fst ..) - (snd ..).comp ((fst ..).comp (snd ..))

-- Linear part of pullback (everything but speed) at a site.
private def unsend : Point →L[𝓡] Pt :=
  let endMap : Point →L[𝓡] (𝓡 × 𝓡) := (snd ..).comp (snd ..)
  let surfMap : Point →L[𝓡] Surf := (fst ..).prod ((fst ..).comp endMap)
  ((surfMap.prod 0).prod ((snd ..).comp endMap)).prod lengthMap

private theorem unsend_send (k : Geometry) (p : Pt) :
    unsend (k.send p) = erase p :=
  Prod.ext rfl (k.delay_send p)

def crossMap (u : 𝓡) : Plane →L[𝓡] 𝓡 :=
  fst .. - u • snd 𝓡 𝓡 𝓡

-- Transverse `t-u*z` displacement; small in moving frames.
def net (u : 𝓡) : Point →L[𝓡] 𝓡 :=
  (crossMap u).comp (fst ..) - (crossMap u).comp ((fst ..).comp (snd ..))

theorem net_cross (u : 𝓡) (x : Point) :
    net u x = crossMap u (x.1 - x.2.1) :=
  (map_sub (crossMap u) x.1 x.2.1).symm

theorem net_def (u : 𝓡) (x : Point) :
    net u x = (x.1.1 - x.2.1.1) - u * delay x :=
  net_cross u x

theorem net_shift (u v : 𝓡) (x : Point) :
    net v x = net u x - (v - u) * delay x := by
  rw [net_def, net_def, sub_mul]
  abel

variable {x : Point}

theorem net_slope (u : 𝓡) (hd : delay x ≠ 0) :
    net u x = (slope x - u) * delay x := by
  rw [net_def, sub_mul, slope, div_mul_cancel₀ _ hd]

theorem net_zero (hd : delay x ≠ 0) : net (slope x) x = 0 := by
  rw [net_slope _ hd, sub_self, zero_mul]

/-! ### Shield: direction cap in moving frames -/

namespace Window
variable {w : Window} {k : Geometry} {r : ℝ} {p : Plane}

theorem coords_iff :
    ‖(w.frame k).coords p‖ ≤ r ↔
    ‖crossMap k.u p‖ ≤ w.d / ‖B‖ * r ∧ ‖p.2‖ ≤ w.d * r := by
  change max ‖crossMap k.u p / (w.gap / B)‖ ‖p.2 / w.gap‖ ≤ _ ↔ _
  have hb : 0 < w.d / ‖B‖ := div_pos w.d_pos (by tfast)
  rw [max_le_iff, norm_div, norm_div, norm_div, div_le_iff₀' hb, div_le_iff₀' w.d_pos]

theorem pack_iff :
    ‖(w.frame k).pack x‖ ≤ r ↔
      ‖(w.frame k).coords x.1‖ ≤ r ∧ ‖(w.frame k).coords x.2.1‖ ≤ r ∧
      ‖x.2.2.1‖ ≤ r ∧ ‖x.2.2.2‖ ≤ r :=
  max_le_iff.trans (and_congr_right' (max_le_iff.trans (and_congr_right' max_le_iff)))

abbrev shield (w : Window) (k : Geometry) := (w.frame k).cap cond

theorem delay_shield (hx : x ∈ w.shield k) : ‖delay x‖ ≤ w.d * cond⁻¹ := by
  obtain ⟨ha, hb, -⟩ := pack_iff.mp hx
  unfold delay
  trop [(coords_iff.mp ha).2, (coords_iff.mp hb).2]

private theorem net_shield (hx : x ∈ w.shield k) {v : 𝓡} (hv : ‖v - k.u‖ ≤ slack / ‖B‖) :
    ‖net v x‖ ≤ w.d * step := by
  rw [net_shift k.u v]
  obtain ⟨ha, hb, -⟩ := pack_iff.mp hx
  change ‖crossMap k.u x.1 - crossMap k.u x.2.1 - _‖ ≤ _
  trop [(coords_iff.mp ha).1, (coords_iff.mp hb).1, hv, delay_shield hx]

private theorem unsend_shield (hk : k.Regular) {d} (hd : w.d ≤ ‖d‖)
    (hx : x ∈ w.shield k) : unsend x ∈ slant k.u d := by
  obtain ⟨ha, -, y, f⟩ := pack_iff.mp hx
  obtain ⟨hat, z⟩ := coords_iff.mp ha
  have hw := hd.trans (norm_le_width _)
  have he : cond⁻¹ ≤ (slack ^ 32)⁻¹ := by tfast
  refine ⟨⟨?_, ?_, y.trans he, (show ‖(0 : 𝓡)‖ ≤ step by tfast), f.trans he, ?_⟩, ?_⟩
  · show ‖x.1.1‖ ≤ _
    change ‖x.1.1 - k.u * x.1.2‖ ≤ _ at hat
    trop [hat, z, hw, hk.center_norm]
  · show ‖x.1.2‖ ≤ _
    trop [z, hw]
  · show ‖delay x‖ ≤ _
    trop [delay_shield hx, hd]
  · show ‖crossMap k.u x.1‖ ≤ _
    trop [hat, hw]

/-! ### Pullback at active points -/

/-- An active point in straightened coordinates. -/
structure Site (w : Window) (k : Geometry) (x : Point) (R : ℝ) : Prop where
  regular : k.Regular
  mem : x ∈ track
  act : w.Active k (k.pull w x) R
  exact_germ : ∀ᶠ y in 𝓝 x, k.send (k.pull w y) = y

variable {R : ℝ}

theorem pull_d_ne (w : Window) (k : Geometry) (x : Point) : (k.pull w x).d ≠ 0 :=
  (w.back_prop x).1.1.ne'

namespace Site
variable (h : w.Site k x R)
include h

theorem dom : k.pull w x ∈ domain := h.regular.pull_mem w h.mem

theorem delay_germ : delay =ᶠ[𝓝 x] fun y => (k.pull w y).d := by
  filter_upwards [h.exact_germ] with y hy
  exact (congrArg delay hy).symm.trans (k.delay_send _)

theorem lag : delay x = (k.pull w x).d := h.delay_germ.self_of_nhds

theorem ne : delay x ≠ 0 := h.lag ▸ pull_d_ne w k x

theorem lo : w.d ≤ ‖delay x‖ := h.lag ▸ h.act.d_le

theorem hi : ‖delay x‖ ≤ slack * w.d := h.lag ▸ h.act.delay

theorem slope_germ : slope =ᶠ[𝓝 x] k.tau ∘ k.pull w := by
  filter_upwards [h.exact_germ] with y hy
  exact (congrArg slope hy).symm.trans (k.slope_send (pull_d_ne w k y))

theorem band : ‖slope x - k.u‖ ≤ slack / ‖B‖ :=
  h.slope_germ.self_of_nhds ▸ h.regular.band h.dom h.act.toLocal

theorem support : ‖(w.frame k).coords (x.1 - x.2.1)‖ ≤ cond := by
  rw [coords_iff, ← net_cross, net_slope _ h.ne]
  constructor
  · trop [h.hi, h.band]
  · show ‖delay x‖ ≤ _
    trop [h.hi]

theorem delay_jet : JetBound (w.shield k) delay x ‖delay x‖ := by
  refine (PositiveOrderJetBound.of_clm lengthMap (norm_zero.trans_le (norm_nonneg _))
    (fun _ hv => ?_)).cjet le_rfl
  exact (delay_shield hv).trans (by trop [h.lo])

-- Variations of slope, hence τ, are at the detuning scale or smaller.
private theorem osc_slope : CJetOffset (w.shield k) slope x step := by
  have ho : JetBound (w.shield k) (net (slope x)) x (w.d * step) :=
    (PositiveOrderJetBound.of_clm (net (slope x)) (by show ‖(0 : 𝓡)‖ ≤ _; trop)
      (fun _ hv => net_shield hv h.band)).cjet
      (by rw [net_zero h.ne]; trop)
  refine ((ho.div h.delay_jet h.ne le_rfl).mono (by trop [h.lo])).congr ?_
  filter_upwards [h.delay_jet.reg.diff.continuousAt.eventually_ne h.ne] with y hy
  rw [net_slope _ hy, mul_div_cancel_right₀ _ hy]

theorem pull_map :
    PositiveOrderJetBound (w.shield k) (k.pull w) x (slant k.u (k.pull w x).d) := by
  refine Geometry.recover_map h.regular h.dom
    ((h.regular.reg_pull w).regAt (isOpen_track.mem_nhds h.mem)) ?_
    (h.osc_slope.congr h.slope_germ.symm)
  refine (PositiveOrderJetBound.of_clm unsend (zero_slant ..)
    (fun _ => unsend_shield h.regular h.act.d_le)).congr ?_
  filter_upwards [h.exact_germ] with y hy
  rw [← unsend_send k, hy]

theorem pull_d :
    JetBound (w.shield k) (fun y => (k.pull w y).d) x ‖(k.pull w x).d‖ := by
  rw [← h.lag]
  exact h.delay_jet.congr h.delay_germ.symm

theorem pull_crop : PositiveOrderJetBound (w.shield k) (k.pull w) x (crop (k.pull w x).d) :=
  h.pull_map.mono inter_subset_left

theorem phase_jet : JetBound (w.shield k) (w.phase k) x cond :=
  ((h.pull_d.mul (h.act.ang.comp (h.pull_crop.mono crop_sub))).div
    (.const _) w.carrier_ne le_rfl).mono
    (by trop [h.act.scaled, h.act.pos, w.norm_carrier])

theorem inv_jacobian :
    JetBound (w.shield k) (fun y => (k.jacobian (k.pull w y))⁻¹) x w.d⁻¹ := by
  have hj : ‖k.jacobian (k.pull w x)‖ = ‖(k.pull w x).d‖ := by
    rw [Geometry.jacobian, norm_mul, (h.regular.jac h.dom).2, mul_one]
  have ht := (h.regular.jet_jac h.dom).comp (h.pull_crop.mono crop_sub)
  exact ((h.pull_d.mul ht).mono (by rw [mul_one, hj])).inv_bounded w.d_pos
    (hj ▸ h.act.d_le)

end Site

namespace Piece
variable {k : Data} {j : ℕ}

theorem site (hk : w.Piece k j) (hx : x ∈ track) (hne : w.coeff k x ≠ 0) :
    ∃ R, w.Site k.toGeometry x R := by
  obtain ⟨_, h⟩ := hk.live hx hne
  refine ⟨_, hk.geom, hx, h, ?_⟩
  have ht := isOpen_track.mem_nhds hx
  filter_upwards [ht, (hk.reg_coeff.regAt ht).diff.continuousAt.eventually_ne hne] with _ hy hn
  obtain ⟨_, h'⟩ := hk.live hy hn
  exact hk.geom.send_pull hy h'

theorem coeff_jet (hk : w.Piece k j) (hx : x ∈ track) :
    JetBound (w.shield k.toGeometry) (w.coeff k) x (w.budget j / w.d) := by
  have hn := isOpen_track.mem_nhds hx
  refine (hk.reg_coeff.regAt hn).cjet_of_nonzero
    (div_nonneg (w.budget_pos j).le w.d_pos.le) ?_
  filter_upwards [hn] with x hx
  intro he
  obtain ⟨_, h⟩ := hk.site hx he
  rw [div_eq_inv_mul]
  exact h.inv_jacobian.smul ((hk.bound _ h.dom (amp_ne he)).2.comp h.pull_crop)

end Piece
end Window

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
