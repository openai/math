module

public import OAI.NumberTheory.BSD.C14.Tape.Low
public import OAI.NumberTheory.BSD.C14.Dual.Segment
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Cost at one schedule test

Delete a suffix and then a prefix from a high slot. At p we may prepend
a duration (allowed by the prefix deletion amount) to the charge.
On reduction the advanced charge still goes into the target of the test.
Thus the loss rebate includes

* this prepended duration times rank drop;
* the drop in charge-length.

There are also rebates at r for the suffix, and (on plus tests) for
crossings. We never need to identify local kernel lengths on the eliminated
grade: we directly estimate losses on the surviving slot and subtract off
the specialized new survivor, which lies in the special kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom


open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

namespace Rebate

variable {M N : A.Bundle}

/-- Portion in an awarded region. -/
def award (v : A.Place) (t : ℝ) (Z : (v.RL t M).DCut) (U : M.DCut) :=
  len (v.dspec t M U ⊓ Z)

theorem award_advance (v : A.Place) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (Z : (v.RL t M).DCut) (U : M.DCut) :
    award v (s+t) (v.advance hs ht rfl M Z) U = s * len U + award v t Z U := by
  have h := v.gap_advance hs ht rfl M (v.dspec t M U) Z
  rw [Place.advance_dspec, gap_eq_sup, sup_assoc,
    sup_eq_right.mpr (v.first_le_advance ..), ← gap_eq_sup,
    gap_eq, gap_eq, Place.len_dspec, max_eq_left (add_nonneg hs ht),
    Place.len_dspec, max_eq_left ht, add_mul] at h
  unfold award
  cash only [h]

variable (V) (f : N ⟶ᵦ M) (U : M.DCut) (H : N.DCut) (q : pr)

private theorem ward {L : Type*} [ValLat L] {x y z k : L}
    (hz : z ≤ y) (hk : k ≤ x ⊓ y) :
    len (x ⊓ z) - len (k ⊓ z) ≤ len (x ⊓ y) - len k := by
  have h := gap_mono_left (inf_le_inf_left x hz) k
  rwa [gap_of_ge hk, gap_eq, inf_comm _ k, ← inf_assoc,
    inf_eq_left.mpr (hk.trans inf_le_left)] at h


theorem award_claim (t : ℝ) (Z : ((V.place q).RL t M).DCut)
    (h : (((V.place q).redL t).map f.obj).dmap Z ≤ (V.place q).dspec t N H) :
    Claim V f U H {q}
      (award (V.place q) t Z U - award (V.place q) t Z (U ⊓ f.fiber.dcomap H)) := by
  apply (one V f U H q t).down
  rw [loss, ← Place.len_dspec (V.place q)]
  exact ward (Hom.dmap_le_iff_le_dcomap.mp h)
    (le_inf ((V.place q).dspec_mono t M inf_le_left) ((V.place q).le_dcomap_dspec t f inf_le_right))

theorem advance_claim {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (Z : ((V.place q).RL t M).DCut)
    (h : (((V.place q).redL (s+t)).map f.obj).dmap ((V.place q).advance hs ht rfl M Z)
        ≤ (V.place q).dspec (s+t) N H) :
    Claim V f U H {q}
      (s * (len U - len (U ⊓ f.fiber.dcomap H))
        + (award (V.place q) t Z U - award (V.place q) t Z (U ⊓ f.fiber.dcomap H))) := by
  rw [mul_sub, sub_add_sub_comm, ← award_advance _ hs ht, ← award_advance _ hs ht]
  exact award_claim V f U H q _ _ h

end Rebate


section
variable {a b s t u : ℝ}

def depth (B : Box) (p : Nat.Primes) (x : ℝ) := max (B.depthLo p x) 0

theorem depth_nonneg (B : Box) (p : Nat.Primes) (x : ℝ) : 0 ≤ depth B p x :=
  le_max_right ..

variable [A.TorsionComplete]

private theorem continuous_adv (v : A.Place) (hu : 0 ≤ u) (ht : 0 ≤ t) (M : A.Bundle) :
    Continuous (v.advance hu ht rfl M) := by
  apply Isometry.continuous
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [dist_eq_d1, d1, BarePlace.gap_advance]

variable [SlotAPI] [SharpAPI]

omit [SlotAPI] [SharpAPI] in
theorem dzero {S : Stage} {X Y : S.Obj} (U : Y.DCut) : (0 : X ⟶ₒ Y).dmap U = ⊥ := by
  rw [← le_bot_iff, Hom.dmap_le]
  simp

namespace OK
variable (ok : X.OK)
include ok

theorem kill_first (h : a ≤ b) (hd : u ≤ depth B p.val (b-a)) (ht : u ≤ t) :
    (X.lrad p t B p h).dmap ((V.place p).first t u (X.slot B b)) = ⊥ := by
  rcases le_max_iff.mp hd with hl|hl
  · rw [← BarePlace.drange_shorterL _ ht, ← Hom.dmap_top, lrad,
      ← Hom.comp_dmap, BarePlace.shorterL_natural, ← lrad, ok.lrad_zero p h hl]
    rw [Hom.zero_comp, dzero]
  · rw [BarePlace.first_nonpos _ _ hl, Hom.dmap_bot]


variable (h : a ≤ b) (hu : 0 ≤ u) (ht : 0 ≤ t) (hd : u ≤ depth B p.val (b-a))
include hd

theorem delete_advance_bot :
    (X.lrad p (u+t) B p h).dmap ((V.place p).advance hu ht rfl (X.slot B b) ⊥) = ⊥ := by
  rw [BarePlace.advance_bot, ok.kill_first h hd (le_add_of_nonneg_right ht)]

/-- Lifting a deletion kernel. The two width deletions commute.
After deleting width s, the advanced kernel maps into the first duration u:
this is killed by the other deletion on account of u being sufficiently short. -/
theorem delete_advance_stop (hs : 0 ≤ s) :
    (X.lrad p (u+t) B p h).dmap
      ((V.place p).advance hu ht rfl (X.slot B b) (X.stop t B b s)) ≤
      X.stop (u+t) B a s := by
  have h' := sub_le_sub_right h s
  have d : b - s - (a - s) = b - a := by ring
  rw [stop_eq _ _ _ _ hs, stop_eq _ _ _ _ hs, ← Hom.dmap_eq_bot, ← Hom.comp_dmap,
    ok.lrad_comm _ _ _ _ _ _ h h' (sub_le_self b hs) (by ring),
    Hom.comp_dmap, Hom.dker]
  unfold lrad
  rw [← BarePlace.dcomap_redL_advance (B := X.slot B (b-s)) (D := X.slot B b)]
  apply bot_unique
  rw [Hom.dmap_dcomap]
  refine (Hom.dmap_mono _ inf_le_right).trans ?_
  exact (ok.delete_advance_bot (B := B) h' hu ht (d.symm ▸ hd)).le


theorem delete_advance_burst {U : X.Core B} (inv : X.Invariant U) (s : ℝ) :
    (X.lrad p (u+t) B p h).dmap
      ((V.place p).advance hu ht rfl (X.slot B b) (X.burst t B b U s)) ≤
      X.burst (u+t) B a U s := by
  rcases le_total s 0 with hs|hs
  · rw [ok.burst_nonpos _ _ _ hs, ok.delete_advance_bot h hu ht hd]
    exact bot_le
  rw [burst, BarePlace.advance_inf]
  refine le_inf ((Hom.dmap_mono _ inf_le_left).trans ?_)
    ((Hom.dmap_mono _ inf_le_right).trans (ok.delete_advance_stop h hu ht hd hs))
  rw [bar, Place.advance_dspec, Hom.dmap_sup,
    ok.kill_first h hd (le_add_of_nonneg_right ht), sup_bot_eq]
  exact inv.lrad_le (u+t) h

theorem delete_advance_charge {f : X.Flags} (hf : X.GoodFlag f) :
    (X.lrad p (u+t) B p h).dmap
      ((V.place p).advance hu ht rfl (X.slot B b) (X.charge t B b (f B))) ≤
      X.charge (u+t) B a (f B) := by
  rw [charge, map_iSup_of_continuous
    ((X.lrad p (u+t) B p h).continuous_dmap.comp' (continuous_adv (V.place p) hu ht _))
    (ok.delete_advance_bot h hu ht hd) (fun _ _ => by rw [BarePlace.advance_sup, Hom.dmap_sup])]
  refine iSup_le fun s => ?_
  exact (ok.delete_advance_burst h hu ht hd
    ((hf.level_good ok s).stable B).toInvariant s).trans (X.burst_le_charge ..)


omit hd [SharpAPI] in
theorem pref_advance_charge (f : X.Flags) :
    (X.lrad p (u+t) B r h).dmap
      ((V.place p).advance hu ht rfl (X.slot B b) (X.charge t B b (f B))) ≤
      (V.place p).advance hu ht rfl (X.slot B a) (X.charge t B a (f B)) := by
  rw [← ok.pref_charge h]
  unfold lrad
  rw [← BarePlace.dmap_redL_advance]
  exact le_sup_left

end OK

end

namespace High

abbrev Test (C : Box) (N w : ℝ) := Wire.Test C.m N w

variable {N w : ℝ}

def goal (f : X.Flags) (i : Test C N w) : (X.tape i.width).DCut :=
  i.target (X.early f) (X.antenna C)

def bill (f : X.Flags) (i : Test C N w) : ℝ :=
  (X.tape i.width).fee (goal f i)

def arrow (X : Loom V p r) (B : Box) (i : Test C N w) : X.tape i.width ⟶ᵦ X.slot B w :=
  X.eval B w ∘ᵦ (X.trad r i.e_le ∘ᵦ X.trad p i.width_le)

def cond (f : X.Flags) (B : Box) (i : Test C N w) : (X.slot B w).DCut :=
  (arrow X B i).fiber.dcomap (goal f i)

theorem cond_eq (f : X.Flags) (B : Box) (i : Test C N w) :
    cond f B i = (X.eval B w).fiber.dcomap (i.cond (X.early f) (X.antenna C)) := by
  rw [cond, arrow, Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, Hom.comp_dcomap]
  rfl

theorem early_le (f : X.Flags) (i : Test C N w) :
    X.early f i.width ≤ goal f i := by
  rw [goal, Wire.Test.target]
  split
  · exact le_sup_left
  · exact le_rfl

variable (ok : X.OK)
include ok


theorem plus (f : X.Flags) (i : Test C N w) (hp : i.plus) :
    goal f i = X.early f i.width ⊔ (X.eval C i.width).fiber.drange := by
  rw [goal, Wire.Test.target, ite_eq_left hp, Wire.Antenna.plus, ok.antenna_drange]

theorem project (i : Test C N w) (q : pr) (t : ℝ) (Z) :
    (((V.place q).redL t).map (arrow X B i).obj).dmap Z =
    (X.leval q t B i.width).dmap
      ((X.lrad q t B p i.width_le).dmap ((X.lrad q t B r i.e_le).dmap Z)) := by
  rw [arrow, Bundle.Hom.comp_obj, Bundle.Hom.comp_obj, AddFun.map_comp, AddFun.map_comp,
    ← leval, ← ltrad, ← ltrad, Hom.comp_dmap, Hom.comp_dmap,
    ok.leval_transport, ok.leval_transport]

variable [A.TorsionComplete] [Rebate.Law V]

theorem goal_dgood (f : X.Flags) (i : Test C N w) :
    (X.tape i.width).DGood (goal f i) := by
  have h := (ok.receives f i.width).clear.dgood
  by_cases hp : i.plus
  · rw [plus ok f i hp, ← Hom.dmap_top]
    exact h.sup ((X.slot C _).dgood_top.dmap _)
  · rw [goal, Wire.Test.target, ite_eq_right hp]
    exact h

theorem cond_dgood (f : X.Flags) (i : Test C N w) :
    (X.slot B w).DGood (cond f B i) :=
  (goal_dgood ok f i).dcomap _

variable [SlotAPI] {z : ℝ}


omit [A.TorsionComplete] [Rebate.Law V] in
theorem cross_claim (offer : Offer p r B C z) (f : X.Flags) (i : Test C N w)
    (U : (X.slot B w).DCut) :
    Rebate.Claim V (arrow X B i) U (goal f i) ({p,r}ᶜ)
      ((if i.plus then z else 0) * (len U - len (U ⊓ cond f B i))) := by
  by_cases hp : i.plus
  · rw [ite_eq_left hp, cond]
    apply offer.claim ok _ _ _ ok.good_top
    · intro q t
      rw [project ok, barOut, Pi.top_apply, ok.bar_top]
      exact Hom.dmap_mono _ le_top
    · rw [plus ok f i hp]
      exact le_sup_of_le_right (Hom.dmap_le_drange ..)
  · rw [ite_eq_right hp, zero_mul]
    exact Rebate.zero ..

variable [SharpAPI]

omit [Rebate.Law V] in
theorem r_claim (f : X.Flags) (i : Test C N w) (U : (X.slot B w).DCut) :
    Rebate.Claim V (arrow X B i) U (goal f i) {r}
      (depth B r.val (w-i.e) * (len U - len (U ⊓ cond f B i))) := by
  let t := B.depthLo r.val (w-i.e)
  refine (Rebate.one V _ _ _ r t).down ?_
  rw [Rebate.full]
  · exact le_rfl
  · rw [project ok, ok.lrad_zero (B := B) r i.e_le le_rfl, dzero,
      Hom.dmap_bot, Hom.dmap_bot]
    exact bot_le

def credit (f : X.Flags) (t : ℝ) (U : (X.slot B w).DCut) :=
  Rebate.award (V.place p) t (X.charge t B w (f B)) U


variable {f : X.Flags} {t : ℝ}

theorem p_claim (hf : X.GoodFlag f) (ht : 0 ≤ t) (i : Test C N w) (U : (X.slot B w).DCut) :
    Rebate.Claim V (arrow X B i) U (goal f i) {p}
      (depth B p.val (i.e-i.width) * (len U - len (U ⊓ cond f B i))
        + (credit f t U - credit f t (U ⊓ cond f B i))) := by
  unfold credit cond
  have hu := depth_nonneg B p.val (i.e-i.width)
  apply Rebate.advance_claim V _ _ _ p hu ht
  rw [project ok]
  refine le_trans ?_ (((ok.receives f i.width).charge ok _ B).trans
    ((V.place p).dspec_mono _ _ (early_le f i)))
  exact Hom.dmap_mono _
    ((Hom.dmap_mono _ (ok.pref_advance_charge i.e_le hu ht f)).trans
      (ok.delete_advance_charge i.width_le hu ht le_rfl hf))

def net (f : X.Flags) (t : ℝ) (U : (X.slot B w).DCut) :=
  (X.slot B w).fee U - credit f t U

def depthSum (p r : Nat.Primes) (B : Box) (z : ℝ) (i : Test C N w) :=
  depth B p (i.e-i.width) + depth B r (w-i.e) + (if i.plus then z else 0)


theorem step (hf : X.GoodFlag f) (ht : 0 ≤ t) (offer : Offer p r B C z)
    (i : Test C N w) {U} (good : (X.slot B w).DGood U) :
    net f t (U ⊓ cond f B i) + depthSum p.val r.val B z i * (len U - len (U ⊓ cond f B i))
      ≤ net f t U + bill f i := by
  have a := (p_claim ok hf ht i U).add (r_claim ok f i U) (by simp [ok.ne])
  rw [Set.singleton_union] at a
  have b := (a.add (cross_claim ok offer f i U) disjoint_compl_right).bound
    (ok.tape_neutral i.width) good (goal_dgood ok f i)
  rw [depthSum, add_mul, add_mul, net, net, bill, cond]
  unfold cond at b
  cash only [b]


end High

namespace High
open MeasureTheory

/-! ## Survival area recursion -/

variable {N w : ℝ}

section
variable {L : Type*} [RankLat L]
  (q : Test C N w → L)

def rest (S : Finset (Test C N w)) (x : ℝ) :=
  (S.filter fun i => i.time ≤ x).inf q

theorem rest_anti (S) : Antitone (rest q S) :=
  fun _ _ h => Finset.inf_mono (fun _ hi =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans h⟩)

def area (S) (U : L) := ∫ x in (0:ℝ)..N, len (U ⊓ rest q S x)

theorem area_empty (U : L) : area q ∅ U = N * len U := by
  simp [area, rest]

theorem split (S) (U : L) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i ∈ S, a ≤ i.time) :
    area q S U = a * len U + ∫ x in a..N, len (U ⊓ rest q S x) := by
  have f : Antitone fun x => len (U ⊓ rest q S x) :=
    fun _ _ h => len_mono (inf_le_inf_left U (rest_anti q S h))
  rw [area, ← intervalIntegral.integral_add_adjacent_intervals
    (b := a) f.intervalIntegrable f.intervalIntegrable, add_left_inj]
  trans ∫ _ in (0:ℝ)..a, len U
  · apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le ha]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with x hx hx'
    have lt : x < a := lt_of_le_of_ne hx'.2 hx
    have e : rest q S x = ⊤ := top_unique (Finset.le_inf fun i hi => by
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
      exact (lt.not_ge ((h i hi).trans hi')).elim)
    rw [e, inf_top_eq]
  · simp


theorem insert_area [DecidableEq (Test C N w)] (S) (i : Test C N w)
    (h : ∀ j ∈ S, i.time ≤ j.time) (U : L) :
    area q (insert i S) U =
      i.time * (len U - len (U ⊓ q i)) + area q S (U ⊓ q i) := by
  rw [split q (insert i S) _ i.time_nn (by simpa), split q S _ i.time_nn h,
    mul_sub, ← add_assoc, sub_add_cancel, add_right_inj]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le i.time_le]
  intro x hx
  dsimp only
  rw [rest, Finset.filter_insert, ite_eq_left hx.1, Finset.inf_insert, rest, inf_assoc]

end


def slack (p r : Nat.Primes) (B : Box) (d : ℝ) :=
  B.h * logp p + B.h * logp r + d + B.m

theorem depth_lower (p r : Nat.Primes) (B : Box) {d : ℝ} (hd : 0 ≤ d)
    (i : Test C N w) :
    B.band.lower * (w - slack p r B d - i.time) ≤
    depthSum p r B (B.band.lower * (C.m - d)) i := by
  unfold depthSum depth
  refine le_trans ?_ (add_le_add (add_le_add (le_max_left ..) (le_max_left ..)) le_rfl)
  unfold Box.depthLo slack
  rw [i.width_eq]
  split
  · cash only [B.band.lower_pos, B.m_pos]
  · cash only [hd, B.band.lower_pos, B.m_pos]


variable [A.TorsionComplete] [SlotAPI]
  (ok : X.OK) {f : X.Flags} {d t : ℝ}
  (hw : B.m ≤ w) (hd : 0 ≤ d) (ht : 0 ≤ t) (hN : t ≤ B.band.lower * N)
include ok hw hd ht hN

theorem terminal (f : X.Flags) {U} (good : (X.slot B w).DGood U) :
    B.band.lower * (w - slack p.val r.val B d - N) * len U ≤ net f t U := by
  have h : B.band.lower * (w - slack p.val r.val B d - N) ≤
      B.depthLo p.val (w - B.m) - t := by
    unfold Box.depthLo slack
    cash only [B.band.lower_pos, hN, hd, mul_pos B.pos (logp_pos r.val)]
  refine (mul_le_mul_of_nonneg_right h (DCut.len_nonneg _)).trans ?_
  rw [sub_mul]
  refine sub_le_sub (ok.slot_fee_lower p hw good) ?_
  unfold credit Rebate.award
  refine (len_mono inf_le_left).trans_eq ?_
  rw [Place.len_dspec, max_eq_left ht]

variable [Rebate.Law V] [SharpAPI]
  (offer : Offer p r B C (B.band.lower * (C.m - d))) (hf : X.GoodFlag f)
include offer hf

theorem paid (S : Finset (Test C N w)) {U} (good : (X.slot B w).DGood U) :
    B.band.lower * ((w - slack p.val r.val B d) * len U - area (cond f B) S U) ≤
      net f t U + ∑ i ∈ S, bill f i := by
  classical
  induction S using Finset.induction_on_min_value Wire.Test.time generalizing U with
  | empty =>
    rw [area_empty, ← sub_mul, ← mul_assoc, Finset.sum_empty, add_zero]
    exact terminal ok hw hd ht hN f good
  | insert i S hi hmin ih =>
    rw [insert_area _ _ _ hmin, Finset.sum_insert hi]
    have room := mul_le_mul_of_nonneg_right (depth_lower p.val r.val B hd i)
      (sub_nonneg.mpr (show len (U ⊓ cond f B i) ≤ len U from len_mono inf_le_left))
    cash only [room, step ok hf ht offer i good, ih (good.inf (cond_dgood ok f i))]


omit ok hw hd ht hN offer hf [A.TorsionComplete] [SlotAPI] [SharpAPI] [Rebate.Law V] in
def pullArea (f : X.Flags) (B : Box) (S : Finset (Test C N w)) :=
  ∫ x in (0:ℝ)..N,
    len ((X.eval B w).fiber.dcomap (Wire.survivor (X.early f) (X.antenna C) S x))

theorem slot_paid (h0 : 0 ≤ f) {a : ℝ} (hb : X.Below f a) (ha : B.depthHi p.val a ≤ t)
    (S : Finset (Test C N w)) :
    B.band.lower * ((w - slack p.val r.val B d) * (X.rho * B.m) - pullArea f B S) ≤
      (X.slot B w).fee ⊤ - X.rho * B.M * X.mean f + ∑ i ∈ S, bill f i := by
  have e : pullArea f B S = area (cond f B) S ⊤ := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [top_inf_eq, rest, Wire.survivor, Finset.inf_eq_iInf, Finset.inf_eq_iInf]
    simp_rw [Hom.dcomap_iInf, cond_eq]
    rfl
  have h := paid ok hw hd ht hN offer hf S (X.slot B w).dgood_top
  rw [net, credit, Rebate.award, Place.dspec_top, top_inf_eq, hf.charge_len ok h0 hb B ha,
      DCut.len_top, ← e] at h
  rw [← ok.slot_rank B w]
  exact h

end High
end OAI.NumberTheory.BSD.C14.Loom
