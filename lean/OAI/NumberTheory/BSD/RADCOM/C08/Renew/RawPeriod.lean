module
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawTwo
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Period test on raw renewal

At actual width w+b, w the period-test width, consider the incoming
radix of exponent w+δ, for small positive δ. On short reductions,
this incoming image is killed by joint evaluation. We use this not to
get an upper bound on the length of the evaluation kernel but to
*localize* where that kernel sits (essentially at the radix image as
δ tends to 0). The length itself is known by local surjectivity.

For the upper-endpoint test we then have strong control on the
overlap of this kernel with the upper section cut on the tape:
the overlap with the incoming radix image is known precisely by
`cutDefect` through neutrality.
Thus we obtain the desired evaluation corank estimate on short
reductions (for upper cuts and therefore also on quotients).
This extends to the duration in the test by subdivision.
-/


set_option linter.unusedSectionVars false

noncomputable section
open OAI.NumberTheory.BSD.RADCOM Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM

variable {W : Coh}

open Filter Topology

namespace Renew.RawProof

section
variable [W.Strict] (v : W.Place)

def corank (d : ℝ) (f : W.C.Arr) :=
  W.d (v.redArr d f).tgt - W.charge (v.redArr d f).im

theorem coker (d : ℝ) (f : W.C.Arr) :
    corank v d f = W.d (v.red d (f.tgt.quot f.im)) := by
  have ex : Exact f (f.tgt.proj f.im) :=
    ⟨by wt, (Ob.ker_proj f.im_le_full).symm⟩
  have i := W.charge.exact (v.exact_redArr d ex (by wt))
  rw [W.charge_obj,W.charge.arr_epi (v.epi_redArr d (f.tgt.epi_proj _)),v.tgt_redArr d (f.tgt.proj _),
    Ob.tgt_proj,W.charge_obj] at i
  unfold corank
  rw [i]
  exact add_sub_cancel_left _ _

theorem slice (X : W.C.Ob) {d : ℝ} (hd : 0 < d) :
    W.d (v.red d X) ≤ W.d (v.red (d/2) X) * 2 := by
  have h := W.charge.exact (v.exact_up_down (show 0 ≤ d/2 by positivity)
    (show d/2 ≤ d by linarith) X)
  rw [show d - d/2 = d/2 by ring, v.tgt_up, W.charge_obj,
      W.charge.arr_epi (v.epi_down ..),
      v.tgt_down (by positivity) (by linarith), W.charge_obj] at h
  have tor := v.tor_red (show 0 ≤ d/2 by positivity) X
  have k := (tor.shift v (d/2-d)).strict.mono_le
    ((v.up_on (d/2) d X).src ▸ (v.up (d/2) d X).ker_le_full) bot_le
  rw [W.charge.zero] at k
  have z := W.charge.arr_add_ker (v.up (d/2) d X)
  rw [v.src_up,W.charge_obj,tor.d_shift] at z
  linarith

theorem extend {f : W.C.Arr} {C : ℝ}
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), corank v d f ≤ d*C) :
    corank v 1 f ≤ C := by
  let r : ℕ → ℝ := fun n => (1/2)^n
  have lim : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => show 0 < r n by unfold r; positivity⟩
  obtain ⟨n,hn⟩ := (lim.eventually h).exists
  rw [coker] at hn ⊢
  induction n with
  | zero => simpa [r] using hn
  | succ n ih =>
    apply ih
    apply (slice v _ (show 0 < r n by unfold r; positivity)).trans
    rw [show r (n+1) = r n / 2 by unfold r; rw [pow_succ]; ring] at hn
    linarith

end

/-- Lower bound in the kernel-vs-upper gap, via the killed radix. -/
theorem killed_gap [W.Here] {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    {X Y : W.C.Ob} (hx : W.Neutral X) {U : W.G.Cut} (hu : W.Clear Y U)
    {f : W.C.Arr} (hf : f :ₒ X ⟶ Y) :
    d * (W.r X - len ((W.η.arr f).comap U)) ≤
      W.charge.gap ((W.place p).redArr d f).im ((W.place p).spec d Y U) := by
  have cmp := (W.place p).cutDefect_le_loss hd hf hx.bundle.reg_full hu.toReg
  have co := hu.toReg.comap hx.bundle hf
  have im := hx.bundle.reg_full.map hu.bundle hf
  rw [Place.cutDefect_eq _ _ hf, W.place_weight, one_mul,
    Arr.gap_map _ (by rw [(W.η.arr_on hf).src]),
    gap_of_ge co.le, Ob.len_full, W.rk_eta,
    Place.spec_full _ hd hx.bundle, Arr.map_full ((W.place p).redArr_on d hf).src,
    W.cutLoss_eq hf, inf_eq_right.mpr co.le, hu.eq, W.deg_full, hx.eq] at cmp
  linarith only [cmp,hx.le co,hu.neutral.le (im.sup hu.toReg)]

/-- Cost of passing to slices on both source and target:
remaining deficit is at most target upper minus source upper
plus the overlap of the source upper with the kernel. -/
theorem over_est {s t : W.C.Slice} {f g : W.C.Arr} (h : s.Over t f g) (hf : f.Epi)
    (hs : W.Tor s.host) (ht : W.Tor t.host)
    {Z : W.C.Cut} (le : Z ≤ f.ker) :
    W.d g.tgt - W.charge g.im ≤ W.charge t.hi - W.charge s.hi +
      (W.d s.host - W.d t.host) - W.charge.gap Z s.hi := by
  have m := ht.strict.mono_le (h.tgt.pull_le _) h.map_hi_le_pull
  rw [h.tgt.charge_pull _ (h.obj.tgt ▸ g.im_le_full), Charge.map_eq_gap _ (h.arr.src ▸ h.src.hi_le)] at m
  have q := W.charge.arr_add_ker f
  rw [W.charge.arr_epi hf,h.arr.src,h.arr.tgt,W.charge_obj,W.charge_obj] at q
  have e := h.tgt.charge_obj W.charge
  rw [W.charge_obj, ← h.obj.tgt] at e
  have low : W.charge.gap Z s.hi ≤ W.charge.gap f.ker s.hi := by
    rw [Charge.gap_eq_sup,Charge.gap_eq_sup]
    exact sub_le_sub (hs.strict.mono_le
      (sup_le (h.arr.src ▸ f.ker_le_full) h.src.hi_le) (sup_le_sup_right le _)) le_rfl
  rw [Charge.gap] at m
  unfold Charge.gap at low ⊢
  rw [inf_comm f.ker] at low
  linarith

end Renew.RawProof

namespace Renew.RawProof
variable [W.Here] {S : GoodSet} {X Y : W.C.RF} {p : Nat.Primes}
    {ι : Type} [Fintype ι] {A : ι → Box} {u v w d : ℝ}

local notation "P" => (W.place p)

private theorem red_joint (h : X.Valid) (A : ι → Box) (w) :
    (P).redArr d (X.joint A w) =
      ((X.slots A w).map ((P).tape d).tensorLeft).lift
        ((P).red d (X.T w)) (fun i => (P).redArr d (X.eval (A i) w)) :=
  ((P).tape d).tensorLeft.arr_liftT _ (fun i => h.eval (A i) w)

/-- Package the estimate from upper cuts. `s` is the reduced slice on
the tape, `t i` on each slot. -/
theorem packed (hx : X.Valid) (hy : Y.Valid) (hd : 0 ≤ d)
    {s : W.C.Slice} (hs : s.Valid) {t : ι → W.C.Slice}
    (sh : (P).red d (X.T u) = s.host) (so : (P).red d (Y.T w) = s.obj)
    (th : ∀ i, (P).red d (X.S (A i) u) = (t i).host)
    (ts : ∀ i, (P).red d (Y.S (A i) w) = (t i).obj)
    (over : ∀ i, s.Over (t i) ((P).redArr d (X.eval (A i) u)) ((P).redArr d (Y.eval (A i) w)))
    (epi : ((P).redArr d (X.joint A u)).Epi)
    {Z : W.C.Cut} (le : Z ≤ ((P).redArr d (X.joint A u)).ker) :
    corank P d (Y.joint A w) ≤ (∑ i, W.charge (t i).hi) - W.charge s.hi
      + (W.d ((P).red d (X.T u)) - ∑ i, W.d ((P).red d (X.S (A i) u)))
      - W.charge.gap Z s.hi := by
  let a := (X.slots A u).map ((P).tape d).tensorLeft
  let b := (Y.slots A w).map ((P).tape d).tensorLeft
  have g := Slice.bundle_spec (a := a) (b := b) (fun i => (over i).tgt) th ts
  have h : s.Over (Slice.bundle t a b) ((P).redArr d (X.joint A u)) ((P).redArr d (Y.joint A w)) := by
    rw [red_joint hx, red_joint hy, sh, so]
    exact g.over_lift hs over
  have est := over_est h epi (sh ▸ (P).tor_red hd _)
    ((P).tor_red hd (X.slots A u).total) le
  have sum : W.d (Slice.bundle t a b).host = ∑ i, W.d ((P).red d (X.S (A i) u)) :=
    a.charge_total W.charge
  rw [g.hi,a.charge_box _ (fun i => (g.host_part i) ▸ (g.valid i).hi_le),← sh,sum] at est
  exact est

theorem killed (h : X.WeakRF S) (hp : p ∈ S) {t}
    (part : Box.Period p t A) (hu : u ≤ v) (hdiff : t * logPrime p < v-u) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      ((P).redArr d (X.tape.rad p u v)).im ≤ ((P).redArr d (X.joint A v)).ker := by
  have e : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ (A i).lowDepth p (v-u) := by
    refine eventually_all.mpr (fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ?_))
    unfold Box.lowDepth
    rw [part.thick i]
    exact mul_pos (lt_of_lt_of_le (sub_pos.mpr hdiff) (le_max_left ..)) (A i).nuLo_pos
  filter_upwards [e, self_mem_nhdsWithin] with d le hd
  change 0 < d at hd
  obtain z := h.valid
  have r := (P).redArr_on d (z.tape.rad p u v)
  refine (z.ker_arr_joint_iff ((P).tape d).tensorLeft ..).mpr ⟨?_,fun i => ?_⟩
  · change _ ≤ ((P).red d (X.tape.obj v)).full
    rw [← r.tgt]
    exact Arr.im_le_full _
  · have o w := (P).redArr_on d (z.eval (A i) w)
    apply (Arr.comp_eq_zero_iff (r.tgt.trans (o v).src.symm)).mp
    rwₒ [← (P).redArr_comp, (h.eval_hom _).rad, (P).redArr_comp,
      (h.sharp (A i) hp hu).redArr_zero hd.le (le i), Arr.zero_comp,
      (o u).src, (o v).tgt, r.src]

end Renew.RawProof
open Renew.RawProof
namespace PhaseRF.Ready
variable [EvalTheory] [W.Here] [W.Scaled] [W.TorComplete]
    [InputThm] [KernelTheory] [PrSlotTheory] [C08.SectionTheory] [HatTheory]
    {S : GoodSet} {G : QGroup} {F F' : PhaseRF W S G}
    {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
    (h : F.Ready R) {s : W.C.Slice} (c : Coded R.rotor.action s)
    {p q : Nat.Primes} {b d u v w : ℝ}
variable {ι : Type} [Fintype ι] {A : ι → Box} (hp : p ∈ S)
include h c

local notation "X" => (F.fam.right s.host)
local notation "P" => (W.place p)
local notation "H" => W.cap s.host (Slice.hi (W.η.slice s))

private theorem red_box_charge (hd : 0 ≤ d) (B w) :
    W.charge ((P).redSlice d (F.boxSlice R s B w)).hi =
      d * (F.fam.ρ * B.mass * len (W.η.slice s).hi) := by
  have x := h.box_hatted c B w
  rw [← x.sat.spec_hi hd, (x.sat.reg_hi.dom _).charge_spec hd,
    x.hi,(h.indu_box B w).length c.hi,h.rf.rank_S,W.place_weight,one_mul]

private theorem red_gamma_charge (hd : 0 ≤ d) (hw : 0 ≤ w) :
    W.charge ((P).redSlice d (F.gammaSlice R s w)).hi =
      d * (F.fam.ρ * H w) := by
  have x := h.gammaPlain c w
  rw [← x.sat.spec_hi hd, (x.sat.reg_hi.dom _).charge_spec hd,
    h.gammaHi c,max_eq_left hw,W.place_weight,one_mul]

include hp
variable {t : ℝ}

private theorem period_one_pre (part : Box.Period p t A)
    (hw : t * logPrime p = w) (hu : 0 ≤ u) (hl : u < b) :
    corank P 1 ((F.raw R s b).joint A w) ≤
      (X).ρ * (b-u) + F.fam.ρ * (w * len (W.η.slice s).hi - H (w+b) + H u) := by
  have nw : 0 ≤ w := hw ▸ mul_nonneg part.nonneg (logPrime_pos p).le
  have le : u ≤ w+b := by linarith
  have nv := hu.trans le
  have x := h.rawWeak c
  have y := h.rawLaws c b
  apply extend
  filter_upwards [killed x hp part le (by linarith), self_mem_nhdsWithin] with d kill hd
  replace hd := (show 0 < d from hd).le
  have g := h.gammaPlain c (w+b)
  have est := packed x.valid y.valid hd (u := w+b) (w := w) (A := A) (p := p)
    (t := fun i => (P).redSlice d (F.boxSlice R s (A i) (w+b)))
    (g.sat.red P d) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun i => h.redRawOver c p d (.eval (A i) (w+b)))
    (x.localEpi_joint hp part (by linarith) d hd)
    kill
  have slots B : W.d ((P).red d ((X).S B (w+b))) = d * ((X).ρ * B.mass) := by
    rw [(P).d_red hd (x.bundle_S ..),x.rank_S,W.place_weight,one_mul]
  rw [h.red_gamma_charge c hd nv, (P).d_red hd (x.bundle_T _), x.rank_T, W.place_weight,
    max_eq_left nv, ← g.sat.spec_hi hd] at est
  simp only [h.red_box_charge c hd,slots, ← Finset.mul_sum, ← Finset.sum_mul,
    part.sum_mass, hw] at est
  have gap := killed_gap (p := p) hd (x.tape.neutral u) g.hi
    (x.valid.tape.rad p u (w+b))
  rw [h.gammaPreHi c hp le,h.gammaHi c,x.rank_T,max_eq_left hu] at gap
  linear_combination est + gap

public theorem raw_period (part : Box.Period p t A) (hb : 0 < b) :
    let f := (W.place p).redArr 1 ((F.raw R s b).joint A (t * logPrime p))
    0 ≤ W.d f.tgt - W.charge f.im ∧ W.d f.tgt - W.charge f.im ≤
      F.fam.ρ * (hiLaw s).put (-b) := by
  let w := t * logPrime p
  let r := corank P 1 ((F.raw R s b).joint A w)
  change 0 ≤ r ∧ r ≤ _
  constructor
  · dsimp only [r]
    rw [coker]
    exact ((P).tor_red zero_le_one _).d_nonneg
  have endpt :
      r ≤ (X).ρ * (b-b) + F.fam.ρ * (w * len (W.η.slice s).hi - H (w+b) + H b) := by
    have i : Tendsto (fun u => u) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
    refine ge_of_tendsto (((i.const_sub b).const_mul _).add
      ((tendsto_const_nhds.add (((c.sat.host.continuous_cap _).tendsto b).comp i)).const_mul _)) ?_
    filter_upwards [i.eventually (le_mem_nhds hb),self_mem_nhdsWithin] with u hu hl
    exact h.period_one_pre c hp part rfl hu hl
  rw [sub_self,mul_zero,zero_add,c.sat.cap_hi,c.sat.cap_hi] at endpt
  refine endpt.trans (mul_le_mul_of_nonneg_left ?_ h.ρ_pos.le)
  linarith only [(hiLaw s).put_nonneg (-(w+b))]

end PhaseRF.Ready
end OAI.NumberTheory.BSD.RADCOM
