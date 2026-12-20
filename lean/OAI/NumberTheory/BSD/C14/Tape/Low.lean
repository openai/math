module

public import OAI.NumberTheory.BSD.C14.Tape.Receive
public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Low-frequency argument

Photo-negative of the schedule argument: crossings from every fixed narrow
slot into an extremely low cost approximation consume more than the available
budget per escaping rank. This forces an approximation of the least
solution, bounding its rank.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}
open AC

/-! ## Total crossing estimate (for both arguments) -/

/-- Crossing, allowing landing in any specified larger low box. -/
def Link (q : Nat.Primes) (t : ℝ) (B C : Box) : Prop :=
  ∃ D ≤ C, CrossAt q 1 t D B

/-- Many crossings avoiding `p,r`. Here `z` is the lower bound on total
duration, *not* divided by the high frequency. -/
def Offer (p r : pr) (B C : Box) (z : ℝ) : Prop :=
  ∃ s : Finset pr, ∃ t : pr → ℝ,
    (∀ q ∈ s, q ∉ ({p,r} : Set pr) ∧ 0 < t q ∧ Link q (t q) B C) ∧
    z ≤ ∑ q ∈ s, t q

namespace Offer

variable {z : ℝ}


private theorem link (lt : B.h < C.h) (q : Nat.Primes)
    (h₁ : B.band.hi - C.band.hi ≤ logp q)
    (h₂ : logp q ≤ B.band.lo - C.band.lo) :
    Link q (B.band.lower * (primeMass q * (C.h - B.h))) B C := by
  let I := B.band.shift (-logp q)
  have lo : I.lower ≤ B.band.lower := by
    rw [show I = _ from rfl, Band.shift_lower]
    exact mul_le_of_le_one_right B.band.lower_pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (logp_pos q).le))
  refine ⟨⟨I, C.h, C.pos⟩, ⟨?_, le_rfl⟩, ?_, lt, ?_⟩
  · change C.band.lo ≤ B.band.lo + -logp q ∧ B.band.hi + -logp q ≤ C.band.hi
    constructor <;> cash only [h₁,h₂]
  · simp [I]
  · dsimp only
    rw [min_eq_left lo, primeMass]
    unfold I
    rw [Band.shift_lower, Real.exp_neg, exp_logp]
    exact (by ring : _ = _).le

variable [WindowPNT] (V p r)
include V

/-- Fix the two slot shapes. As the frequency separation grows to infinity,
we have total crossing duration, divided by the high slot lower frequency, at
least the product of differences (band lengths and heights) minus any error. -/
theorem shifted (lt : B.h < C.h)
    (hz : z < (C.band.ell - B.band.ell) * (C.h - B.h)) :
    ∀ᶠ x in atTop, ∀ a b, a-b = x →
      Offer p r (B.shift a) (C.shift b) ((B.shift a).band.lower * z) := by
  classical
  have he : (prᶜ ∪ {p.val,r.val}).Finite :=
    Set.Finite.union V.cofinite (Set.toFinite _)
  obtain ⟨d,hd⟩ := (he.image logp).bddAbove
  let u := B.band.hi - C.band.hi
  let v := B.band.lo - C.band.lo
  have g := (WindowPNT.mass u v).mul_const (C.h - B.h)
  have bound : z < max (v-u) 0 * (C.h - B.h) := by
    rw [show v-u = C.band.ell - B.band.ell from by unfold v u Band.ell; ring]
    exact hz.trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr lt.le))
  filter_upwards [eventually_ge_atTop (d-u), g.eventually (lt_mem_nhds bound)]
    with x hx hx' a b hab
  let s := primesOC (x+u) (x+v)
  have mass : z ≤ ∑ q ∈ s, primeMass q * (C.h - B.h) := by
    rw [← Finset.sum_mul]
    exact le_of_lt hx'
  have avoid q (hq : q ∈ s) : q ∈ pr ∧ q ≠ p.val ∧ q ≠ r.val := by
    have hl := (sub_le_iff_le_add.mp hx).trans_lt (mem_primesOC.mp hq).1
    have : q ∉ prᶜ ∪ {p.val,r.val} := fun h => hl.not_ge (hd ⟨q,h,rfl⟩)
    simpa only [Set.mem_union, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, not_not] using this
  have hl := (B.shift a).band.lower_pos
  refine ⟨s.subtype (· ∈ pr), fun q => (B.shift a).band.lower * (primeMass q * (C.h - B.h)), ?_, ?_⟩
  · intro q hq
    have h := Finset.mem_subtype.mp hq
    refine ⟨?_, mul_pos hl (mul_pos (primeMass_pos q.val) (sub_pos.mpr lt)),
      link (B := B.shift a) (C := C.shift b) lt q ?_ ?_⟩
    · rintro (rfl|h')
      · exact (avoid _ h).2.1 rfl
      · exact (avoid _ h).2.2 (congrArg Subtype.val h')
    · rw [Box.shift_band, Band.shift_hi, Box.shift_band, Band.shift_hi]
      cash only [hab, (mem_primesOC.mp h).1]
    · rw [Box.shift_band, Band.shift_lo, Box.shift_band, Band.shift_lo]
      cash only [hab, (mem_primesOC.mp h).2]
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (mass.trans_eq ?_) hl.le
    refine Finset.sum_bij (fun q h => ⟨q,(avoid q h).1⟩)
      (fun q h => Finset.mem_subtype.mpr h)
      (fun _ _ _ _ => congrArg Subtype.val) ?_ (fun _ _ => rfl)
    exact fun q h => ⟨q.val, Finset.mem_subtype.mp h, rfl⟩

end Offer

section
variable {u : X.Cuts} {σ z w : ℝ} (ok : X.OK)
include ok

theorem OK.out_incl (e : D ≤ C) (U : X.Core D) (w : ℝ) :
    X.out (X.incl e U) w = X.out U w := by
  rw [out, ok.read_incl, ← Hom.comp_dmap, ← Bundle.Hom.comp_fiber, ok.res_eval, out]

theorem Good.out_mono (hu : X.Good u σ) (e : D ≤ C) (w : ℝ) :
    X.out (u D) w ≤ X.out (u C) w := by
  rw [← ok.out_incl e]
  exact Hom.dmap_mono _ (X.read_mono C w (hu.incl_le e))

/-- Claim at crossings. The test maps (after specialization) into the tape
image of a good-system high slot; the target contains the tape image of the
low slot. -/
theorem Offer.claim (offer : Offer p r B C z)
    {M : A.Bundle} (f : X.tape w ⟶ᵦ M) (U : M.DCut) (H : (X.tape w).DCut)
    (hu : X.Good u σ)
    (high : ∀ (q : pr) t,
      (((V.place q).redL t).map f.obj).dmap ((V.place q).dspec t M U)
        ≤ X.barOut q t B w (u B))
    (low : X.out (u C) w ≤ H) :
    Rebate.Claim V f U H ({p,r}ᶜ) (z * (len U - len (U ⊓ f.fiber.dcomap H))) := by
  obtain ⟨s,t,h,hz⟩ := offer
  refine ⟨s, fun q hq => (h q hq).1, t, ?_⟩
  refine (mul_le_mul_of_nonneg_right hz (gap_nonneg U _)).trans_eq ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨_,hp,D,e,hc⟩ := h q hq
  rw [Rebate.full, max_eq_left hp.le, gap]
  exact (high q _).trans ((hu.barOut_crossing q hp hc w).trans
    ((X.barOut_le q _ w _).trans ((V.place q).dspec_mono _ _ ((hu.out_mono ok e w).trans low))))

theorem Stable.out {U : X.Core B} (h : X.Stable U) (w : ℝ) :
    (X.tape w).DGood (X.out U w) :=
  (h.read ok w).dmap _

variable [Rebate.Law V]

theorem OK.pref_fee {a b : ℝ} (h : a ≤ b) {H} (hh : (X.tape b).DGood H) :
    (X.tape a).fee ((X.trad r h).fiber.dmap H) ≤ (X.tape b).fee H :=
  (Rebate.image V (X.trad r h) (ok.tape_neutral a) hh).trans (sub_le_self _
    ((ok.tape_neutral b).fee_nonneg (hh.inf ((X.tape a).dgood_bot.dcomap _))))

def outFee (X : Loom V p r) (U : X.Core B) (w : ℝ) :=
  (X.tape w).fee (X.out U w)

variable [SlotAPI]

theorem Stable.outFee_le {U : X.Core B} (hu : X.Stable U) (hw : w ≤ B.m) :
    X.outFee U w ≤ X.fee B B.m U := by
  rw [outFee, ← ok.out_pref _ hw]
  refine (ok.pref_fee hw (hu.out ok _)).trans
    ((Rebate.image V _ (ok.tape_neutral _) (hu.read ok _)).trans ?_)
  exact sub_le_self _ (ok.slot_fee_nonneg le_rfl
    ((hu.read ok _).inf ((X.tape _).dgood_bot.dcomap _)))

variable [SharpAPI] [A.TorsionComplete]


/-- Compare crossing budget to available fee on the escaping quotient. -/
theorem Offer.escape (offer : Offer p r B C z) (hu : X.Good u σ) (hw : B.m ≤ w) :
    (z - B.depthHi r.val (w - B.m)) * gap (X.out (u B) w) (X.out (u C) w)
      ≤ X.fee B B.m (u B) + X.outFee (u C) w := by
  let U := X.read B w (u B)
  let H := X.out (u C) w
  let f := X.eval B w
  have gu := (hu.stable B).read ok w
  have gh := (hu.stable C).out ok w
  have h := (offer.claim ok f U H hu (fun _ _ => le_rfl) le_rfl).bound
    (ok.tape_neutral w) gu gh
  obtain ⟨K,e⟩ : ∃ K, X.read B w K = U ⊓ f.fiber.dcomap H :=
    (ok.readIso B w).surjective _
  have gk := (ok.dgood_read_iff K w).mp (e.symm ▸ gu.inf (gh.dcomap f))
  have le : K ≤ u B := (ok.read_le_read_iff w).mp (e.symm ▸ inf_le_left)
  rw [← e] at h
  have g := (ok.fee_sub_bounds gk (hu.stable B).dgood le hw).2
  rw [← ok.len_read w, ← ok.len_read w K] at g
  rw [out, Hom.gap_dmap, gap, ← e, sub_mul]
  change X.fee B w K + z * _ ≤ X.fee B w (u B) + X.outFee (u C) w at h
  cash only [g, h, ok.fee_nonneg le_rfl gk]

end

namespace Low

/-- Low slot shape (band length 1/2 and mass `k*w` for w large). -/
def shape (k w : ℝ) : Box :=
  ⟨⟨0,1/2,by norm_num,by norm_num⟩, max (2*(k*w)) 1, one_pos.trans_le (le_max_right ..)⟩

/-- Large width then arbitrarily low frequency. -/
def Flt : Filter (ℝ × ℝ) := atTop.curry atTop

def low (k : ℝ) (i : ℝ × ℝ) : Box :=
  (shape k i.1).shift (-i.2)

instance : Flt.NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  intro h
  obtain ⟨w,hw⟩ := (mem_curry_iff.mp h).exists
  exact hw.exists.choose_spec

theorem large : Tendsto Prod.fst Flt atTop :=
  tendsto_fst.mono_left curry_le_prod

theorem ell (k w : ℝ) : (shape k w).band.ell = 1/2 := sub_zero _

variable {k : ℝ} (hk : 1 < k)
include hk

private theorem height {w : ℝ} (h : 1 ≤ w) :
    (shape k w).h = 2*(k*w) :=
  max_eq_left (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hk.le h))

theorem mass {i : ℝ × ℝ} (h : 1 ≤ i.1) : (low k i).m = k*i.1 := by
  rw [low, Box.shift_m, Box.m, ell, height hk h]
  ring

def target (k : ℝ) (B : Box) (w : ℝ) :=
  B.band.lower * ((1/2 - B.band.ell) * (2*(k*w) - B.h) - 1)


def Narrow (k : ℝ) (B : Box) :=
  B.band.upper < B.band.lower * ((1/2 - B.band.ell) * (2*k))

theorem narrow : ∃ δ > 0, ∀ B : Box, B.band.ell < δ → Narrow k B := by
  have h : Real.exp 0 < (1/2 - 0)*(2*k) := by
    rw [Real.exp_zero, sub_zero, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num), one_mul]
    exact hk
  obtain ⟨δ, hd, hg⟩ := Metric.eventually_nhds_iff.mp
    (Real.continuous_exp.continuousAt.eventually_lt
      ((continuousAt_const.sub (continuousAt_id' 0)).mul continuousAt_const) h)
  refine ⟨δ, hd, fun B he => ?_⟩
  have lt := hg (y := B.band.ell) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos B.band.ell_pos]
    exact he)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left lt B.band.lower_pos)
  rw [Band.upper, Band.lower, ← Real.exp_add, Band.ell, add_sub_cancel]

omit hk in
theorem advantage (q : Nat.Primes) (hn : Narrow k B) :
    Tendsto (fun i => target k B i.1 - B.depthHi q (i.1 - B.m)) Flt atTop := by
  apply (tendsto_atTop_add_const_right Flt (target k B 0 - B.depthHi q (0 - B.m))
    (large.const_mul_atTop (sub_pos.mpr hn))).congr
  intro i
  unfold target Box.depthHi
  ring


include V in
theorem offer [WindowPNT] (p r : pr) (B : Box) :
    ∀ᶠ i in Flt, Offer p r B (low k i) (target k B i.1) := by
  apply mem_curry_iff.mpr
  have h := (tendsto_id.const_mul_atTop (one_pos.trans hk)).const_mul_atTop zero_lt_two
  filter_upwards [eventually_ge_atTop 1, h.eventually (eventually_gt_atTop B.h)] with w hw hw'
  have lt : B.h < (shape k w).h := (height hk hw).symm ▸ hw'
  filter_upwards [Offer.shifted V p r lt (sub_lt_self _ one_pos)] with x hx
  have claim := hx 0 (-x) (by ring)
  rw [Box.shift_zero, ell, height hk hw] at claim
  exact claim

variable {u : X.Cuts} {σ : ℝ} (ok : X.OK) (hu : X.Good u σ)
  [SlotAPI] [Rebate.Law V]
include ok hu

theorem free : Tendsto (fun i => X.outFee (u (low k i)) i.1) Flt (𝓝 0) := by
  have h : Tendsto (fun i => X.fee (low k i) (low k i).m (u (low k i))) Flt (𝓝 0) :=
    fun _ hg => mem_curry_iff.mpr (.of_forall fun w =>
      ((hu.cheap (shape k w)).comp tendsto_neg_atTop_atBot) hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => (ok.tape_neutral i.1).fee_nonneg ((hu.stable _).out ok _)) ?_
  filter_upwards [large.eventually (eventually_ge_atTop 1)] with i hi
  apply (hu.stable _).outFee_le ok
  rw [mass hk hi]
  exact le_mul_of_one_le_left (zero_le_one.trans hi) hk.le


section
variable [WindowPNT] [SharpAPI] [A.TorsionComplete]

theorem escape_narrow (hn : Narrow k B) :
    Tendsto (fun i => gap (X.out (u B) i.1) (X.out (u (low k i)) i.1)) Flt (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((free hk ok hu).const_add (X.fee B B.m (u B))).div_atTop (advantage r.val hn))
    (.of_forall fun _ => gap_nonneg ..) ?_
  filter_upwards [large.eventually (eventually_ge_atTop B.m),
    (advantage r.val hn).eventually (eventually_gt_atTop 0), offer (V := V) hk p r B]
    with i hw hi offer
  exact (le_div_iff₀' hi).mpr (offer.escape ok hu hw)

/-- Loss to probe tends to zero for this fixed high slot. -/
def escapes (u : X.Cuts) (k : ℝ) (B : Box) : Prop :=
  Tendsto (fun i => gap (X.out (u B) i.1) (X.out (u (low k i)) i.1)) Flt (𝓝 0)

theorem escape (B : Box) :
    escapes u k B := by
  obtain ⟨δ,hd,hn⟩ := narrow hk
  refine Divide.thin_induction (B := B) (fun B _ => escapes u k B)
    ?_ hd (fun {E} _ h => escape_narrow hk ok hu (hn E h))
  intro B C D _ d l r
  unfold escapes at l r ⊢
  have h := l.add r
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => gap_nonneg ..) fun i => ?_
  rw [← hu.divide ok d, out, read_sup, Hom.dmap_sup, ← out, ← out, ok.out_incl, ok.out_incl]
  simpa only [sup_idem] using gap_sup_le (X.out (u C) i.1) (X.out (u D) i.1)
    (X.out (u (low k i)) i.1) (X.out (u (low k i)) i.1)
end


variable [A.TorsionComplete] {s : ℝ} (hs : 0 ≤ s)

omit hu hk [A.TorsionComplete] in
theorem pref_deficit {a b : ℝ} (h : a ≤ b) (f : X.Flags) {H : (X.tape b).DCut}
    (hh : (X.tape b).DGood H) (B : Box) (z t : ℝ) :
    X.deficit a f B z t ((X.trad r h).fiber.dmap H) ≤ X.deficit b f B z t H := by
  rw [deficit, deficit, ← ok.pref_shout t h]
  exact add_le_add (ok.pref_fee h hh)
    ((gap_anti_right _ ((V.place p).dmap_dspec_le t (X.trad r h) le_rfl)).trans
      ((X.ltrad p t r h).gap_dmap_le _ _))

omit hu hk [SlotAPI] in
theorem meet_deficit {w : ℝ} (f : X.Flags) {H : (X.tape w).DCut}
    (hh : (X.tape w).DGood H) (B : Box) (z t : ℝ) :
    X.deficit w f B z t (H ⊓ X.early f w) ≤ X.deficit w f B z t H := by
  have h := ok.receives f w
  refine (Rebate.meet V (ok.tape_neutral w) hh h.clear.dgood p t _).trans_eq ?_
  rw [gap_of_le (h.shout ok B z t), h.clear.fee_eq_zero, add_zero, add_zero]
  rfl


/-- Probe cut: meet at width w, then prefix to s. For convenience we
intersect with early (itself a solution) rather than the full initial segment. -/
def probe (u : X.Cuts) (k s : ℝ) (i : ℝ × ℝ) : (X.tape s).DCut :=
  if h : s ≤ i.1 then
    (X.trad r h).fiber.dmap (X.out (u (low k i)) i.1 ⊓ X.early (X.single u s) i.1)
  else ⊥

omit hk [SlotAPI] in
theorem probe_dgood (i : ℝ × ℝ) : (X.tape s).DGood (probe u k s i) := by
  unfold probe
  split
  · exact (((hu.stable _).out ok _).inf (ok.receives _ _).clear.dgood).dmap _
  · exact (X.tape s).dgood_bot

include hs

omit hu hk [A.TorsionComplete] [SlotAPI] [Rebate.Law V] in
theorem out_deficit (w : ℝ) (B C : Box) (z t : ℝ) :
    X.deficit w (X.single u s) B z t (X.out (u C) w) ≤
      X.outFee (u C) w + max t 0 * gap (X.out (u B) w) (X.out (u C) w) := by
  refine add_le_add le_rfl ((gap_mono_left ?_ _).trans ((V.place p).gap_dspec_le t _ _ _))
  rw [level_single _ _ hs]
  split
  · next h => rw [ok.shout_nonpos t _ _ h]; exact bot_le
  · split
    · exact (X.shout_le_barOut ..).trans (X.barOut_le ..)
    · rw [Pi.bot_apply, shout_bot]; exact bot_le


omit [SlotAPI] [A.TorsionComplete] in
theorem probe_len : ∀ᶠ i in Flt, len (probe u k s i) ≤ k * (X.rho * (s * σ)) := by
  filter_upwards [large.eventually (eventually_ge_atTop 1), large.eventually (eventually_ge_atTop s)]
    with i hi h
  rw [probe, dite_eq_left h]
  refine (Hom.len_dmap_le _ _).trans ((len_mono (inf_le_inf_left _
    (ok.supported hs (X.single_below u hs) _))).trans ?_)
  apply le_of_mul_le_mul_left _ (one_pos.trans_le hi)
  refine (ok.len_out_initial (hu.stable _).toInvariant hs h).trans_eq ?_
  rw [hu.len_eq, mass hk hi]
  ring

variable [SharpAPI] [WindowPNT]

theorem probe_approx : Tendsto (probe u k s) Flt (X.approx s (X.single u s)) := by
  refine tendsto_approx.mpr ⟨.of_forall (probe_dgood ok hu), fun B z t => ?_⟩
  have lim := escape hk ok hu B
  unfold escapes at lim
  have h := (free hk ok hu).add (lim.const_mul (max t 0))
  rw [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => ok.deficit_nonneg B z t (probe_dgood ok hu i)) ?_
  filter_upwards [large.eventually (eventually_ge_atTop s)] with i hi
  rw [probe, dite_eq_left hi]
  have g := (hu.stable (low k i)).out ok i.1
  exact (pref_deficit ok hi _ (g.inf (ok.receives _ _).clear.dgood) _ _ _).trans
    ((meet_deficit ok _ g _ _ _).trans (out_deficit ok hs ..))


theorem k_bound :
    len (X.early (X.single u s) s) ≤ k * (X.rho * (s * σ)) := by
  apply (ok.meetCluster s _).len_le
  intro h
  exact (probe_len hk ok hu hs).frequently ((probe_approx hk ok hu hs).eventually h)

end Low

theorem OK.low [SlotAPI] [SharpAPI] [A.TorsionComplete] [Rebate.Law V] [WindowPNT]
    (ok : X.OK) : X.LowBound := by
  intro u σ hu s hs
  rw [← one_mul (X.rho * _)]
  exact ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1:ℝ)) tendsto_id).mul_const _)
    (eventually_mem_nhdsWithin.mono fun _ hk => Low.k_bound hk ok hu hs)

end OAI.NumberTheory.BSD.C14.Loom
