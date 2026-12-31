module

import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Mold
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PaletteAlgebra


open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book.Reset
open Set SDK
open scoped Finance Fees

variable {c : Caps} {E : ℝ} {ι : Type} {x : ι → R3}

section

/-! ## Propagating a canonical profile

Suppose a wire approximates the rank-one read projection
`X ↦ read(X) • profile`. Then the image of the present profile
can be normalized to make a new profile. Under this update, the
*defect* of lying on-profile contracts by $E^{-1}$, even when the
signal has a large read component. This is the scalarization
mechanism.
-/

/-- Linearity of a wire. -/
structure Filament (r s : ℝ) (F : VF → VF) : Prop where
  packet : ∀ {f}, IsPacket r f → IsPacket s (F f)
  add : ∀ {f g}, IsPacket r f → IsPacket r g → F (f + g) = F f + F g
  smul : ∀ {f}, IsPacket r f → ∀ z : ℂ, F (z • f) = z • F f

variable {r s : ℝ} {F : VF → VF} {f j : VF}

namespace Filament
variable (h : Filament r s F)
include h

theorem sub (hf : IsPacket r f) (hj : IsPacket r j) : F (f - j) = F f - F j := by
  rw [eq_sub_iff_add_eq, ← h.add (hf.sub hj) hj, sub_add_cancel]

theorem seq {u G} (k : Filament s u G) : Filament r u (fun f => G (F f)) where
  packet hf := k.packet (h.packet hf)
  add hf hj := by rw [h.add hf hj, k.add (h.packet hf) (h.packet hj)]
  smul hf _ := by rw [h.smul hf, k.smul (h.packet hf)]

end Filament

def defect (c : Caps) (p f : VF) : VF := f - c.reg.read f • p

def polish (c : Caps) (p : VF) : VF := (c.reg.read p)⁻¹ • p

theorem defect_read {p} (hp : c.reg.read p = 1) (f : VF) :
    c.reg.read (defect c p f) = 0 := by
  rw [defect, map_sub, map_smul, hp, smul_eq_mul, mul_one, sub_self]

theorem defect_polish {p} (hp : c.reg.read p ≠ 0) (x : ℂ) (f) :
    defect c (polish c p) (f - x • p) = defect c (polish c p) f := by
  rw [defect, defect, map_sub, map_smul, smul_eq_mul, sub_smul, mul_smul,
    polish, smul_inv_smul₀ hp]
  abel

abbrev panel (c : Caps) (E : ℝ) := (c.cell E).regRad

structure Cleans (c : Caps) (E : ℝ) (F : VF → VF) : Prop
    extends Filament (panel c E) (panel c E) F where
  allows : c.Allows E
  near {f : VF} : IsPacket (panel c E) f → SupLe f 11 → Near c.reg (F f) (c.reg.read f) (dust E)

variable [money : License c]

theorem dust_defect (he : c.Allows E) {x} (h : Near c.reg f x (dust E)) :
    SupLe (defect c c.reg.profile f) (E ^ (-2 : ℝ)) :=
  h.change money.reg (by
    rw [norm_sub_rev]
    pay [he, c.read_fee, h.read money.reg])

namespace Cleans
variable (h : Cleans c E F) {p : VF} (hp : c.Canon E p)
include h hp

theorem near_one : Near c.reg (F p) 1 (dust E) :=
  hp.read ▸ h.near hp.packet (hp.sup h.allows money.reg)

theorem large : 1 / 2 ≤ ‖c.reg.read (F p)‖ := by
  have hs : ‖1 - c.reg.read (F p)‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    exact ((h.near_one hp).read money.reg).trans (by pay [h.allows, c.read_fee])
  have := norm_sub_norm_le (1 : ℂ) (c.reg.read (F p))
  rw [norm_one] at this
  linarith

theorem pivot : c.reg.read (F p) ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (h.large hp))

theorem canon : c.Canon E (polish c (F p)) := by
  unfold polish
  refine ⟨(h.packet hp.packet).smul _, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (h.pivot hp)]
  · have hs := (dust_defect h.allows (h.near_one hp)).smul (c.reg.read (F p))⁻¹
    rw [defect, smul_sub, inv_smul_smul₀ (h.pivot hp)] at hs
    exact hs.mono (by rw [norm_inv]; pay [h.allows, h.large hp])

omit hp money in
theorem damp {A} (hf : IsPacket (panel c E) f) (hb : SupLe f A) (hz : c.reg.read f = 0) :
    SupLe (F f) (A * dust E) := by
  obtain ⟨x, hx, hxb, rfl⟩ := via_unit hf hb
  rw [map_smul, smul_eq_mul] at hz
  have hh := (h.near hx (hxb.mono (by norm_num))).smul (A : ℂ)
  rw [hz, Complex.norm_of_nonneg hb.nonneg, Near, zero_smul, sub_zero] at hh
  rwa [h.smul hx]

theorem contract {A} (hf : IsPacket (panel c E) f) (hb : SupLe (defect c p f) A) :
    SupLe (defect c (polish c (F p)) (F f)) (A * E⁻¹) := by
  have hd := h.damp (hf.sub (hp.packet.smul (c.reg.read f))) hb (defect_read hp.read f)
  rw [← defect_polish (h.pivot hp) (c.reg.read f), ← h.smul hp.packet,
    ← h.sub hf (hp.packet.smul _)]
  refine (hd.sub (((h.canon hp).sup h.allows money.reg).smul _)).mono ?_
  pay [h.allows, hb.nonneg, c.read_fee, money.reg.read_bd hd]

end Cleans
end

/-!
## Reset palettes, one step

Each step here comes from the level dial. At zero mark we have a
family of **lanes**: the exact through map for any single slot.
There is enough flexibility in the prices that

* playing the physical tile fairly brightly (though still with
  packet-size data), we can use passenger arithmetic on every
  lane;
* the palette works even up to that same level of marking;
* thus outlets are even darkly chargeable for the heater, by a
  disk estimate.

We keep exact lane programs for now, along with palette
certificates; this interface composes well for resetting. The
length of that composition is substantial, so we won't use shadow
prices until we have the whole palette at once.
-/

section

abbrev gain (c : Caps) := c.u 35000

abbrev mist (_ : ι) := true

/-- A single dark lane, acting in packet units. -/
abbrev lane (P : Palette ι ι) (e : Env) (i : ι) (f : VF) :=
  P.out e (fun _ => f) 0 i

/-- The common contract: palette acts wire-by-wire in the dark.

The boards have fixed locations x but fees u to v; on entry
we allow variable packet radius r. B is the size of payload
covered by palette warranties (all marks through `tint`); G
is the stamp price, independent of mark. -/
structure Tone (c : Caps) (E : ℝ) (x : ι → R3) (u v r B G : ℝ)
    (S : MotionSchedule) (P : Palette ι ι) : Prop where
  allows : c.Allows E
  works : P.Works c S ((c.cell E).board x u r) ((c.cell E).board x v (panel c E))
    mist mist (Domain c E S r B) G
  post {e f} : c.Spring ∅ E S.I e → ∀ t ∈ S.J, P.record e f 0 t = 0
  wire {e} : c.Spring ∅ E S.I e → ∀ i, Filament r (panel c E) (lane P e i)
  alone {e f} : ∀ i, P.out e f 0 i = lane P e i (f i)

variable {u v w r B B' G G' : ℝ} {S T : MotionSchedule} {P R : Palette ι ι}

theorem Domain.restrict {e} {f : ι → VF} {z} (h : Domain c E S r B e f z) (hst : T.I ⊆ S.I) :
    Domain c E T r B e f z :=
  { h with weather := h.weather.mono hst }

theorem Domain.enlarge {e} {f : ι → VF} {z} (h : Domain c E S r B e f z) (le : B ≤ B') :
    Domain c E S r B' e f z :=
  { h with sup := fun i => (h.sup i).mono le }

namespace Tone

variable (h : Tone c E x u v r B G S P)
variable (k : Tone c E x v w (panel c E) B' G' T R)

include h in
theorem narrow (le : B' ≤ B) : Tone c E x u v r B' G S P :=
  { h with works := h.works.restrict (fun _ _ _ hz => hz.enlarge le) }

include k
theorem lane_seq (P : Palette ι ι) t e i :
    lane (P.seq t R) e i = fun f => lane R e i (lane P e i f) :=
  funext fun _ => k.alone i

include h
theorem seq [c.Funds] (hm : Consecutive S T)
    (next : ∀ ⦃e f z⦄, Domain c E (S.seq T) r B e f z →
      Domain c E T (panel c E) B' e (P.out e f z) z) :
    Tone c E x u w r B (G * G') (S.seq T) (P.seq S.b R) := by
  have L := hm.left_subset
  have J := hm.right_subset
  refine ⟨h.allows, (h.works.restrict (fun _ _ _ hd => hd.restrict L)).seq k.works hm.eq next,
    ?_, ?_, ?_⟩
  · intro e f he t ht
    change splice S.b _ _ t = (0 : VF)
    rcases lt_or_ge t S.b with ha | ha
    · rw [splice, ite_eq_left ha]
      exact h.post (he.mono L) t ⟨ht.1, ha⟩
    · rw [splice, ite_eq_right ha.not_gt]
      exact k.post (he.mono J) t ⟨hm.eq.ge.trans ha, ht.2⟩
  · intro e he i
    rw [k.lane_seq]
    exact (h.wire (he.mono L) i).seq (k.wire (he.mono J) i)
  · intro e f i
    rw [k.lane_seq]
    change R.out e (P.out e f 0) 0 i = _
    rw [k.alone i, h.alone i]

end Tone

variable {g : ℝ} {e : Env}

/-- One dial with nominal gain g. -/
structure Glaze (c : Caps) (E : ℝ) (x : ι → R3) (u v r g : ℝ)
    (S : MotionSchedule) (P : Palette ι ι) : Prop
    extends Tone c E x u v r (bezel c) (gain c) S P where
  near {e f z} : Domain c E S r (bezel c) e f z →
    ∀ i, Near c.reg (P.out e f z i) (g * c.reg.read (f i)) (dust E)
  silky {e f z k A} : Domain c E S r (bezel c) e f z → ‖z‖ = tint c / 2 →
    k ≤ c.depth → 1 ≤ A → Pace S.I k A e.w →
    ∀ i, Silky k 0.75 (c.tax k * A) (P.out e f z i)

variable [money : License c]

theorem dark_domain (he : c.Spring ∅ E S.I e)
    {f} (hf : IsPacket r f) (hb : SupLe f B) :
    Domain c E S r B e (fun _ : ι => f) 0 :=
  ⟨he, fun _ => hf, fun _ => hb, by rw [norm_zero]; pay⟩

namespace Glaze
section
variable (h : Glaze c E x u v r g S P) (he : c.Spring ∅ E S.I e)
include h he

theorem lane_silky {f k A} (hf : IsPacket r f) (hb : SupLe f (bezel c))
    (hk : k ≤ c.depth) (ha : 1 ≤ A) (hp : Pace S.I k A e.w) (i) :
    Silky k 0.75 (c.tax k * A) (lane P e i f) := by
  let z (s : ℂ) := (tint c : ℂ) * s
  let F := fun _ : ι => f
  have n (s) : ‖z s‖ = tint c * ‖s‖ := by
    unfold z
    rw [norm_mul, Complex.norm_of_nonneg (by pay)]
  have d (s) (hs : s ∈ disk) : Domain c E S r (bezel c) e F (z s) := by
    refine ⟨he, fun _ => hf, fun _ => hb, ?_⟩
    rw [disk, Metric.mem_ball, dist_zero_right] at hs
    rw [n]; pay [hs]

  have hol : TestVF .hol (fun s => P.out e F (z s) i) :=
    (h.works.test (e := fun _ => e) (x := fun _ => F) d TestEnv.hol_const
      (fun _ => TestVF.hol_iff.mpr (fun _ => differentiableOn_const _))
      (differentiableOn_id.const_mul _)).2 i
  unfold lane
  rw [← show z 0 = 0 from mul_zero _]
  refine hol.silky fun s hs => h.silky (d s ?_) ?_ hk ha hp i
  · rw [disk, Metric.mem_ball, dist_zero_right, hs]; norm_num
  · rw [n, hs, mul_one_div]
end

variable (h : Glaze c E x u v (panel c E) 1 S P)
include h

theorem cleans (he : c.Spring ∅ E S.I e) (i) : Cleans c E (lane P e i) := by
  refine ⟨h.wire he i, h.allows, ?_⟩
  intro f hf hb
  have hn := h.near (dark_domain he hf (hb.mono (by pay))) i
  rw [Complex.ofReal_one, one_mul] at hn
  exact hn

/-- Propagate and polish a profile, getting the heater budget
even without charging the inlet. -/
theorem bright {U : Tip ι} (j : Mirror c E U) (jm : Consecutive U.score S) :
    Polished c E ⟨U.score.seq S, fun e i => polish c (lane P e i (U.profile e i))⟩ := by
  have L := jm.left_subset
  have J := jm.right_subset
  have nice {e} (he : c.Mild E (U.score.seq S).I e) (i) :=
    j.profiles (he.mono L) i
  have bound {e} (he : c.Mild E (U.score.seq S).I e) (i) :
      SupLe (U.profile e i) (bezel c) :=
    ((nice he i).sup h.allows money.reg).mono (by pay)
  have right {e} (he : c.Mild E (U.score.seq S).I e) : c.Spring ∅ E S.I e :=
    (he.mono J).spring h.allows
  refine ⟨⟨fun he i => (h.cleans (right he) i).canon (nice he i), ?_⟩, ?_⟩
  swap
  · intro e k A he hk ha hp i
    have silk := h.lane_silky (right he) (nice he i).packet (bound he i) hk ha.1 (hp.mono J) i
    unfold polish
    have a := silk.const_smul (c.reg.read (lane P e i (U.profile e i)))⁻¹
    refine (a.softer (β := 0.7) (by norm_num) (by norm_num)).weaken ?_
    rw [norm_inv]
    pay [ha.1, (h.cleans (right he) i).large (nice he i)]

  intro m e ht he i
  have q := j.test_profile (ht.mono L) (fun _ hz => (he _ hz).mono L) i
  let f z := lane P (e z) i (U.profile (e z) i)
  have hf : TestVF m f :=
    (h.works.test (x := fun z _ => U.profile (e z) i)
      (fun _ hz => dark_domain (right (he _ hz))
        (nice (he _ hz) i).packet (bound (he _ hz) i)) (ht.mono J) (fun _ => q) Test.zero).2 i
  have hh z hz := h.cleans (right (he z hz)) i
  have hp z hz := nice (he z hz) i
  have ht' : Test m (fun z => c.reg.read (f z)) :=
    money.reg.test_read (fun z hz => ((hh z hz).packet (hp z hz).packet).cont)
      (fun z hz => ((hh z hz).near_one (hp z hz)).sup money.reg) hf
  exact hf.smul (ht'.inv (fun z hz => (hh z hz).pivot (hp z hz)))

end Glaze

/-! ## Iteration

The first dial may have any permitted gain, even zero. We seed an
independent profile after that dial; all later dials have nominal
gain one. Actual dark lane propagation is linear, approximates the
nominal lane reading on all passengers, and has rank defect
contracting geometrically measured against the independently seeded
and propagated profile.
-/

abbrev loss (E : ℝ) (n : ℕ) := (n + 1 : ℝ) * E ^ (-2 : ℝ)
abbrev toll (c : Caps) (n : ℕ) := gain c ^ (n + 1)

/-- A dial with nominal gain g followed by n repetitions with
nominal gain one. Mirror (profiles and their analyticity);
polish after at least one repetition. Output stability even
with marks (crucial for not paying across steps); defect
estimate at zero mark. -/
structure Stack (c : Caps) (E : ℝ) (x : ι → R3) (u v r g : ℝ)
    (n : ℕ) (U : Tip ι) (P : Palette ι ι) : Prop
    extends Tone c E x u v r 1 (toll c n) U.score P,
      Mirror c E U where
  polished : 0 < n → Polished c E U
  stable {e f z} : Domain c E U.score r 1 e f z → ∀ i,
    SupLe (P.out e f z i) (bezel c) ∧
    ‖c.reg.read (P.out e f z i) - g * c.reg.read (f i)‖ ≤ loss E n
  pure {e f} : c.Mild E U.score.I e → IsPacket r f → SupLe f 1 →
    ∀ i, SupLe (defect c (U.profile e i) (lane P e i f)) ((E⁻¹) ^ n)

namespace Stack

private theorem advance {j : VF} {s t : ℂ} {d}
    (ha : c.Allows E) (h : Near c.reg j t (dust E))
    (hs : ‖s‖ ≤ c.N ^ 2) (hb : ‖t - s‖ ≤ d) (hd : d ≤ 1) :
    SupLe j (bezel c) ∧ ‖c.reg.read j - s‖ ≤ d + E ^ (-2 : ℝ) := by
  constructor
  · exact (h.sup money.reg).mono (by pay [norm_le_norm_sub_add t s, hs, hb, hd, ha])
  · rw [add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ t s).trans
      (add_le_add ((h.read money.reg).trans (by pay [c.read_fee, ha])) hb)

private theorem target (hg : |g| ≤ c.N) {f} (hb : SupLe f 1) :
    ‖g * c.reg.read f‖ ≤ c.N ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  pay [money.reg.read_bd hb, hg, c.read_fee]

theorem seed (h : Glaze c E x u v r g S P) (hg : |g| ≤ c.N) :
    Stack c E x u v r g 0 ⟨S, fun _ _ => c.reg.profile⟩ P := by
  have le : 1 ≤ bezel c := by pay
  refine ⟨?_, ⟨fun _ _ => c.canon_profile h.allows money.reg, fun _ _ _ => money.reg.test_profile⟩,
    by simp, ?_, ?_⟩
  · rw [toll, zero_add, pow_one]; exact h.toTone.narrow le
  · intro e f z hd i
    simpa only [zero_add, loss, Nat.cast_zero, one_mul] using
      advance h.allows (h.near (hd.enlarge le) i)
        (target hg (hd.sup i)) (d := 0) (by simp) zero_le_one
  · intro e f he hf hb i
    have hn := h.near (dark_domain (he.spring h.allows) hf (hb.mono le)) i
    rw [pow_zero]
    exact (dust_defect h.allows hn).mono (by pay [h.allows])

variable {U : Tip ι} {n : ℕ} (h : Stack c E x u v r g n U P)
include h

theorem step (hg : |g| ≤ c.N) (hn : loss E n ≤ 1)
    (k : Glaze c E x v w (panel c E) 1 T R) (hm : Consecutive U.score T) :
    Stack c E x u w r g (n + 1)
      ⟨U.score.seq T, fun e i => polish c (lane R e i (U.profile e i))⟩
      (P.seq U.score.b R) := by
  have L := hm.left_subset
  have J := hm.right_subset
  have next {e f z} (hd : Domain c E (U.score.seq T) r 1 e f z) :
      Domain c E T (panel c E) (bezel c) e (P.out e f z) z :=
    ⟨hd.weather.mono J, h.works.has (hd.restrict L),
      fun i => (h.stable (hd.restrict L) i).1, hd.mark⟩
  have ht := k.bright h.toMirror hm
  refine ⟨?_, ht.toMirror, fun _ => ht, ?_, ?_⟩
  · rw [toll, pow_succ]
    exact h.toTone.seq k.toTone hm @next
  · intro e f z hd i
    have hr := k.near (next hd) i
    rw [Complex.ofReal_one, one_mul] at hr
    rw [show loss E (n + 1) = loss E n + E ^ (-2 : ℝ) by unfold loss; push_cast; ring]
    exact advance h.allows hr (target hg (hd.sup i)) (h.stable (hd.restrict L) i).2 hn
  · intro e f he hf hb i
    have heL := he.mono L
    have heR := (he.mono J).spring (B := ∅) h.allows
    rw [k.toTone.lane_seq, pow_succ]
    exact (k.cleans heR i).contract (h.profiles heL i)
      ((h.wire (heL.spring h.allows) i).packet hf) (h.pure heL hf hb i)

end Stack
end

/-! ## Full-length reset

On exact dark lanes we can read in a disk test, accurately on
all passenger data by scaling. The calibrated packet at such a
cut, encoding the *actual* lane read (not its nominal target),
will be the anchor in a shadow of the entire stack. The payment
uses stack stability at nonzero marks, but stack purity just for
lowered dark inputs. -/

section
variable {u v r g : ℝ}

def calibrate (c : Caps) (U : Tip ι) (P : Palette ι ι) : Reset ι where
  toTip := U
  read e i f := c.reg.read (lane P e i f)

variable [money : License c]

def cycles (c : Caps) := ⌈c.M⌉₊

theorem count : (cycles c : ℝ) ∈ Icc c.M (2 * c.M) := by
  have hp : 0 ≤ c.M := by pay
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hp).le.trans
    (by linarith [show 1 ≤ c.M by pay])⟩

theorem many : 0 < cycles c := Nat.ceil_pos.mpr (by pay)

theorem toll_paid : toll c (cycles c) ≤ c.u 49000 := by
  unfold toll
  rw [← Real.rpow_natCast]
  exact c.pow_u_bump 35000 14000 (by push_cast; pay [(@count c money).2])

theorem loss_paid (ha : c.Allows E) (n) (hn : n ≤ cycles c) : loss E n ≤ E⁻¹ := by
  have h := (Nat.cast_le.mpr hn).trans (@count c money).2
  pay [ha, h]

theorem defect_paid (ha : c.Allows E) : (E⁻¹) ^ cycles c ≤ c.Q⁻¹ := by
  rw [inv_pow]
  apply inv_anti₀ (by finance)
  unfold Caps.Q Caps.u
  norm_num
  refine (Real.exp_le_exp.mpr (@count c money).1).trans ?_
  rw [← mul_one (cycles c : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_one_lt_three.le.trans (by pay [ha])) _

namespace Stack

variable {U : Tip ι} {P : Palette ι ι} {e : Env}
variable (h : Stack c E x u v r g (cycles c) U P)
include h

theorem accuracy (he : c.Spring ∅ E U.score.I e) {f A} (hf : IsPacket r f) (hb : SupLe f A) (i) :
    ‖c.reg.read (lane P e i f) - g * c.reg.read f‖ ≤ E⁻¹ * A := by
  obtain ⟨p, hp, hb', rfl⟩ := via_unit hf hb
  have hn := (h.stable (dark_domain he hp hb') i).2.trans (loss_paid h.allows _ le_rfl)
  rw [(h.wire he i).smul hp, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm (g : ℂ),
    ← mul_sub, norm_mul, Complex.norm_of_nonneg hb.nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right hn hb.nonneg

theorem test_read {m e f A} (te : TestEnv m U.score.I e) (tf : TestVF m f)
    (he : ∀ z ∈ disk, c.Spring ∅ E U.score.I (e z))
    (hf : ∀ z ∈ disk, IsPacket r (f z)) (hb : ∀ z ∈ disk, SupLe (f z) A)
    (i) :
    Test m (fun z => c.reg.read (lane P (e z) i (f z))) := by
  let B := max 1 A
  have hB := lt_of_lt_of_le zero_lt_one (le_max_left 1 A)
  let p z := (B : ℂ)⁻¹ • f z
  have hd z hz : Domain c E U.score r 1 (e z) (fun _ : ι => p z) 0 :=
    dark_domain (he z hz) ((hf z hz).smul _) (((hb z hz).smul _).mono (by
      rw [norm_inv, Complex.norm_of_nonneg hB.le]
      exact (inv_mul_le_iff₀ hB).mpr (by rw [mul_one]; exact le_max_right _ _)))
  have t : Test m (fun z => c.reg.read (lane P (e z) i (p z))) :=
    money.reg.test_read (fun z hz => (h.works.has (hd z hz) i).cont)
      (fun z hz => (h.stable (hd z hz) i).1)
      ((h.works.test hd te
        (fun _ => tf.smul ((Test.real B).inv (fun _ _ => Complex.ofReal_ne_zero.mpr hB.ne')))
        Test.zero).2 i)
  refine ((Test.real B).mul t).congr (fun z hz => ?_)
  unfold p
  rw [(h.wire (he z hz) i).smul (hf z hz), map_smul, smul_eq_mul,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hB.ne')]

open Palette

/-- The calibrated outlet packet on each slot: read, encoded on
the final profile. -/
abbrev echo (c : Caps) (U : Tip ι) (P : Palette ι ι) (e : Env) (f : ι → VF) :=
  encode (U.profile e) (fun i => c.reg.read (lane P e i (f i)))

theorem source (he : c.Mild E U.score.I e) {f}
    (hf : ∀ i, IsPacket r (f i)) (hb : ∀ i, SupLe (f i) (c.u 500)) :
    P.Source c U.score ((c.cell E).board x u r) ((c.cell E).board x v (panel c E))
      mist mist e f (echo c U P e f) 0 (toll c (cycles c)) := by
  have hw := he.spring (B := ∅) h.allows
  have hd ⦃e' f' z⦄ (ht : Tube c U.score ((c.cell E).board x u r) mist e f e' f' z) :
      Domain c E U.score r 1 e' f' z :=
    ⟨he.spring_nudge h.allows ht.bias le_rfl, ht.has,
      fun i => (ht.dark_bound rfl (hb i)).mono (by finance), ht.cap.trans (by finance)⟩
  refine ⟨hf, h.works.restrict hd,
    fun ht i => (h.stable (hd ht) i).1.mono (by pay), ?_, ?_⟩
  swap
  · intro t ht
    rw [h.post hw t ht, Pi.zero_apply, sub_self]
    exact SupLe.zero.mono (by pay)

  -- calibrate at the center of the tube: input lowered, zero mark
  intro i
  have d := hd (.center he.toRegular hf)
  have hp := h.pure he (d.packet i) (d.sup i) i
  rw [lower_eq] at hp
  rw [h.alone i, lower_eq, lower_eq]
  refine SupLe.mono ?_ (defect_paid h.allows)
  unfold echo encode
  rw [smul_smul, ← smul_eq_mul, ← map_smul, ← (h.wire hw i).smul (hf i)]
  exact hp

theorem durable :
    Resets c E x u v r g (calibrate c U P) where
  toPolished := h.polished many
  read he := h.accuracy (he.spring h.allows)
  add he hf hg i := by
    simp only [calibrate]
    rw [(h.wire (he.spring h.allows) i).add hf hg, map_add]
  smul he hf i z := by
    simp only [calibrate]
    rw [(h.wire (he.spring h.allows) i).smul hf, map_smul, smul_eq_mul]
  test_read te tf he := h.test_read te tf (fun _ hz => (he _ hz).spring h.allows)
  shadow he hf hb := (h.source he hf hb).shadow.mono le_rfl toll_paid

end Stack
end

/-! ## Scheduling -/

abbrev slots (c : Caps) := Icc (c.N ^ (-500 : ℝ)) 1

variable [money : License c] [KernelTheory] [Chamber.ViscousTheory]
variable [Fintype ι] {l : Reel} {D : Bay} {a b u v r g : ℝ}
variable (H : Cranes c l) (hd : D.valid c l E)
  (hx : D.bank c E x) (hu : u ∈ c.Duties) (hv : v ∈ c.Duties)
  (hr : r ∈ Icc 1 (c.N ^ (0.5 : ℝ))) (hg : |g| ≤ c.N)
include H hd hx hu hv hr hg

/-- Issue one glazed dial. -/
theorem glaze (time : b - a ∈ Dial.times c) :
    ∃ S P, Glaze c E (D.abs x) u v r g S P ∧ Paid c (D.Area l) a b S := by
  have ha := hd.allows
  obtain ⟨S, paid, h⟩ := Dial.supply H hd hx hu hv hr hg time
  let T := Dial.tile c E (D.abs x) u v r S
  refine ⟨S, T.palette c mist, ?_, paid⟩
  have mark0 : Palette.mark (mist (ι := ι)) 0 = 0 := rfl
  have safe e f z (ok : Domain c E S r (bezel c) e f z) :
      T.Safe c e f (Palette.mark mist z) :=
    ((Dial.played ha hu hv hr.2 h ok).1.light ha).safe ha ok.weather ok.packet
      (fun i => (ok.sup i).mono (by finance))
      (fun _ => by finance [ok.mark])
  have silent {e} (he : c.Spring ∅ E S.I e) : T.Safe c e 0 0 :=
    safe _ 0 0 ⟨he, fun _ => IsPacket.zero _, fun _ => SupLe.zero.mono (by pay),
      by rw [norm_zero]; pay⟩
  refine ⟨⟨ha, money.kit.palette h.ready safe, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e f he t ht
    exact (silent he).fired.emit_dark h.ready (he.calm ha) f ⟨ht.1, ht.2.le⟩
  · intro e he i
    have w := (silent he).fired.dark h.ready (he.calm ha)
    unfold lane
    simp only [Tile.palette, mark0, Tile.out_dark]
    constructor
    · intro f hf
      exact w.has (x := fun _ => f) (fun _ => hf) i
    · intro f j hf hj
      exact congrFun (w.add (x := fun _ => f) (y := fun _ => j) (fun _ => hf) (fun _ => hj)) i
    · intro f hf z
      exact congrFun (w.smul (x := fun _ => f) (fun _ => hf) z) i
  · intro e f i
    simp only [lane, Tile.palette, mark0, Tile.out_dark]
    exact T.pull_bus c e 0 (fun j (he : j = i) => congrArg f he)
  · intro e f z ok
    simp only [Tile.palette]
    exact (Dial.played ha hu hv hr.2 h ok).2
  · intro e f z n A ok hz hn hA hp i
    simp only [Tile.palette]
    refine (money.kit.receipt h.ready (safe _ _ _ ok)).silky hn hA
      (hp.mono Ico_subset_Icc_self) i ?_
    change _ ≤ ‖z‖ * v
    rw [hz]
    pay [hv.1]

theorem stack (n : ℕ) (hn : n ≤ cycles c)
    (ht : Steps ((c.N * c.N) ^ (-900 : ℝ)) (n + 1) a b) :
    ∃ U P, Stack c E (D.abs x) u v r g n U P ∧ Paid c (D.Area l) a b U.score := by
  induction n generalizing b with
  | zero =>
    obtain ⟨S, P, h, hp⟩ := glaze H hd hx hu hv hr hg ht.one
    exact ⟨_, _, Stack.seed h hg, hp⟩
  | succ n ih =>
    have hn' := (Nat.le_succ n).trans hn
    obtain ⟨t, ht', hl⟩ := ht.split (by pay)
    obtain ⟨U, P, h, hp⟩ := ih hn' ht'
    have ha := hd.allows
    obtain ⟨T, Q, k, hq⟩ := glaze H hd hx hv hv (r := panel c E) (g := 1)
      ⟨by pay, by pay⟩ (by rw [abs_one]; pay) hl.one
    exact ⟨_, _, h.step hg ((loss_paid ha n hn').trans (by pay [ha])) k
      (hp.consecutive hq), hp.seq hq⟩

theorem issue (ht : b - a ∈ slots c) :
    ∃ J, Resets c E (D.abs x) u v r g J ∧ Paid c (D.Area l) a b J.score := by
  obtain ⟨U, P, h, hp⟩ := stack H hd hx hu hv hr hg (cycles c) le_rfl
    ⟨le_trans (by push_cast; pay [(@count c _).2]) ht.1, ht.2⟩
  exact ⟨_, h.durable, hp⟩

end VorticityPreparation.LocalizedVorticity.Book.Reset

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

variable {c : Caps} {E : ℝ} {κ : Type}

/-! ## Budget for a low instruction

A single step acts from and to scalar cuts; typically it is a
single tile followed by a reset program on its buffer. The reset
gives it exact scalar semantics.
-/
namespace Low

abbrev tick (c : Caps) := c.N ^ (-400 : ℝ)
abbrev price (c : Caps) := c.u 1000
abbrev cost (c : Caps) := c.u 50000
abbrev cap (c : Caps) := c.u 400
abbrev err (E : ℝ) := E ^ (-0.022 : ℝ)

variable {y : κ → R3}

abbrev Restores (c : Caps) (E : ℝ) (y : κ → R3) :=
  Resets c E y (c.fee E) (c.fee E) (bufferRad c E) 1

/-- Given time for a step, appoint a reset in the later part. -/
theorem appoint [License c] [KernelTheory] [Chamber.ViscousTheory]
    {l : Reel} (s : Cranes c l) {D : Bay} (hd : D.valid c l E)
    [Fintype κ] (hy : D.Here c E y) {a b} (ht : Steps (tick c) 1 a b) :
    ∃ t R, t - a ∈ Dial.times c ∧ c.Length (b - t) ∧
      Restores c E y R ∧ Paid c (D.Area l) t b R.score := by
  obtain ⟨u, hu, rfl⟩ := hy
  have hh : Steps (c.N ^ (-500 : ℝ)) (1 + 1) a b :=
    ⟨le_trans (by push_cast; pay) ht.one.1, ht.2⟩
  obtain ⟨t, ht₁, ht₂⟩ := hh.split (by pay)
  have fee := duty_fee hd.allows
  obtain ⟨R, hr, hp⟩ := Reset.issue s hd hu fee fee
    (r := bufferRad c E) (g := 1)
    ⟨by pay, by pay⟩ (by rw [abs_one]; pay) ht₂.one
  exact ⟨t, R, ⟨le_trans (by pay) ht₁.one.1, ht₁.2⟩,
    ⟨le_trans (by pay) ht₂.one.1, ht₂.2⟩, hr, hp⟩

/-- Buffer accuracy goal. -/
structure Target (c : Caps) (E : ℝ) (f : VF) (x : ℂ) : Prop where
  packet : IsPacket (bufferRad c E) f
  sup : SupLe f (E ^ (0.1 : ℝ))
  near : Near c.reg f x (E ^ (-0.024 : ℝ))

section
variable [money : License c] (ha : c.Allows E) {f : VF} {x : ℂ}
include ha

theorem target (hf : IsPacket (bufferRad c E) f)
    (hn : Near c.reg f x (E ^ (-0.024 : ℝ)))
    (hx : ‖x‖ ≤ E ^ (0.01 : ℝ)) :
    Target c E f x :=
  ⟨hf, (hn.sup money.reg).mono (by pay [ha, hx]), hn⟩

theorem Target.budget (hf : Target c E f x) : SupLe f c.high :=
  hf.sup.mono (by finance [ha])

variable {R : Reset κ} {e : Env}

theorem Target.accuracy (hf : Target c E f x)
    (h : Restores c E y R) (he : c.Mild E R.score.I e) (j) :
    ‖R.read e j f - x‖ ≤ E ^ (-0.023 : ℝ) := by
  have h1 := h.read he hf.packet hf.sup j
  rw [Complex.ofReal_one, one_mul] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (c.reg.read f) _).trans
    ((add_le_add h1 (hf.near.read money.reg)).trans (by pay [ha, c.read_fee]))

end
end Low

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
