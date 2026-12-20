module

public import OAI.NumberTheory.BSD.C14.Tape.Local
public import OAI.NumberTheory.BSD.C14.Tape.MeetCluster
public import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Compare.Pulse
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Reception

Using the loss rebate, characterize the early cut by approximation.
Then establish the basic substring calculus.
Finally we give the assembly argument for the tape results, conditional on
the low- and high-frequency estimates to be proved separately.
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

namespace Rebate
variable (V : PlaceEnv A pr)
variable {M N : A.Bundle}
variable (f : N ⟶ᵦ M) (U : M.DCut) (H : N.DCut)

/-- Length excess of special intersection. -/
def loss (q : pr) (t : ℝ) : ℝ :=
  len ((V.place q).dspec t M U ⊓
    (((V.place q).redL t).map f.obj).dcomap ((V.place q).dspec t N H)) -
  max t 0 * len (U ⊓ f.fiber.dcomap H)

/-- A lower bound on the total loss using only designated primes in `E`. -/
def Claim (E : Set pr) (x : ℝ) : Prop :=
  ∃ s : Finset pr, (↑s : Set pr) ⊆ E ∧
    ∃ t : pr → ℝ, x ≤ ∑ q ∈ s, loss V f U H q (t q)


variable {E E' : Set pr} {x y : ℝ}

theorem zero : Claim V f U H E 0 :=
  ⟨∅, by simp, 0, by simp⟩

theorem one (q : pr) (t : ℝ) : Claim V f U H {q} (loss V f U H q t) :=
  ⟨{q}, by simp, fun _ => t, by simp⟩

/-- If all of U specializes to a survivor, collect full duration. -/
theorem full (q : pr) (t : ℝ)
    (h : (((V.place q).redL t).map f.obj).dmap ((V.place q).dspec t M U)
      ≤ (V.place q).dspec t N H) :
    loss V f U H q t = max t 0 * (len U - len (U ⊓ f.fiber.dcomap H)) := by
  rw [loss, inf_eq_left.mpr (Hom.dmap_le_iff_le_dcomap.mp h), Place.len_dspec, mul_sub]

variable {V f U H}

theorem Claim.down (c : Claim V f U H E x) (h : y ≤ x) : Claim V f U H E y := by
  obtain ⟨s, hs, t, ht⟩ := c
  exact ⟨s, hs, t, h.trans ht⟩

theorem Claim.add (c : Claim V f U H E x) (c' : Claim V f U H E' y)
    (d : Disjoint E E') : Claim V f U H (E ∪ E') (x+y) := by
  classical
  obtain ⟨s, hs, t, ht⟩ := c
  obtain ⟨s', hs', t', ht'⟩ := c'
  have d' : Disjoint s s' := Finset.disjoint_coe.mp (d.mono hs hs')
  refine ⟨s ∪ s', by simpa using Set.union_subset_union hs hs', E.piecewise t t', ?_⟩
  rw [Finset.sum_union d']
  refine add_le_add (ht.trans_eq ?_) (ht'.trans_eq ?_)
  · exact Finset.sum_congr rfl fun q hq => by rw [Set.piecewise_eq_of_mem _ _ _ (hs hq)]
  · exact Finset.sum_congr rfl fun q hq => by
      rw [Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.mp d (hs' hq))]

/-- Loss rebate input; only target neutral. -/
class Law (V : PlaceEnv A pr) : Prop where
  inequality {M N : A.Bundle} (f : N ⟶ᵦ M) (hN : N.Neutral)
    {U : M.DCut} {H : N.DCut} (hu : M.DGood U) (hh : N.DGood H)
    (s : Finset pr) (t : pr → ℝ) :
    M.fee (U ⊓ f.fiber.dcomap H) + N.fee (f.fiber.dmap U ⊔ H)
      + ∑ q ∈ s, loss V f U H q (t q)
    ≤ M.fee U + N.fee H

variable [Law V]

theorem Claim.bound (c : Claim V f U H E x)
    (hN : N.Neutral) (hu : M.DGood U) (hh : N.DGood H) :
    M.fee (U ⊓ f.fiber.dcomap H) + x ≤ M.fee U + N.fee H := by
  obtain ⟨s, _, t, ht⟩ := c
  exact (add_le_add
    (le_add_of_nonneg_right (hN.fee_nonneg ((hu.dmap f).sup hh))) ht).trans
      (Law.inequality f hN hu hh s t)

variable (V)

include V
theorem image (f : N ⟶ᵦ M) (hN : N.Neutral) (hu : M.DGood U) :
    N.fee (f.fiber.dmap U) ≤ M.fee U - M.fee (U ⊓ f.fiber.dker) := by
  rw [le_sub_iff_add_le', Hom.dker]
  simpa using Law.inequality (V := V) f hN hu N.dgood_bot ∅ 0

theorem pullback (f : N ⟶ᵦ M) (hM : M.Neutral) (hh : N.DClear H) (q : pr) (t : ℝ) :
    (V.place q).dspec t M (f.fiber.dcomap H) =
    (((V.place q).redL t).map f.obj).dcomap ((V.place q).dspec t N H) := by
  have le := (V.place q).le_dcomap_dspec t f (Y := H) le_rfl
  refine eq_of_len_eq le (le_antisymm (len_mono le) ?_)
  have h := (one V f ⊤ H q t).bound hh.neutral M.dgood_top hh.dgood
  rw [Bundle.fee_top, hM.1, zero_mul, hh.fee_eq_zero, add_zero, loss, Place.dspec_top,
    top_inf_eq, top_inf_eq] at h
  rw [Place.len_dspec]
  cash only [h, hM.fee_nonneg (hh.dgood.dcomap f)]

theorem meet (hM : M.Neutral) {W : M.DCut} (hu : M.DGood U) (hw : M.DGood W)
    (q : pr) (t : ℝ) (Z : ((V.place q).RL t M).DCut) :
    M.fee (U ⊓ W) + gap Z ((V.place q).dspec t M (U ⊓ W)) ≤
      (M.fee U + gap Z ((V.place q).dspec t M U)) +
      (M.fee W + gap Z ((V.place q).dspec t M W)) := by
  let d := (V.place q).dspec t M
  have le : d (U ⊓ W) ≤ d U ⊓ d W :=
    le_inf ((V.place q).dspec_mono t M inf_le_left) ((V.place q).dspec_mono t M inf_le_right)
  have h := (one V M.id U W q t).bound hM hu hw
  rw [loss, Bundle.id_obj, AddFun.map_id, Hom.id_dcomap, Bundle.id_fiber, Hom.id_dcomap,
    ← Place.len_dspec (V.place q), ← gap_of_ge le] at h
  have g := gap_inf_le Z Z (d U) (d W)
  rw [inf_idem] at g
  cash only [h, g, gap_triangle Z (d U ⊓ d W) (d (U ⊓ W))]

end Rebate

/-! ## Approximation -/

variable {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {w : ℝ}

theorem receives_iff (ok : X.OK) {f : X.Flags} {H : (X.tape w).DCut} :
    X.Receives f w H ↔ (X.tape w).DClear H ∧
      ∀ B s t, X.shout t B w (X.level f s B) s ≤ (V.place p).dspec t _ H :=
  ⟨fun h => ⟨h.clear, h.shout ok⟩, fun h =>
    recv_iff.mpr ⟨h.1, fun B _ _ _ _ => h.2 B _ _⟩⟩

section

variable (X) (f : X.Flags) (w)

/-- Deficit on one reception test. -/
def deficit (B : Box) (s t : ℝ) (H : (X.tape w).DCut) : ℝ :=
  (X.tape w).fee H + gap (X.shout t B w (X.level f s B) s) ((V.place p).dspec t _ H)

/-- Filter of approximation to clear reception. -/
def approx : Filter (X.tape w).DCut :=
  𝓟 {H | (X.tape w).DGood H} ⊓ ⨅ B, ⨅ s, ⨅ t, comap (X.deficit w f B s t) (𝓝 0)


variable {X f w}

theorem tendsto_approx {α : Type*} {F : Filter α} {u : α → (X.tape w).DCut} :
    Tendsto u F (X.approx w f) ↔
      (∀ᶠ i in F, (X.tape w).DGood (u i)) ∧
      (∀ B s t, Tendsto (fun i => X.deficit w f B s t (u i)) F (𝓝 0)) := by
  simp only [approx, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal]
  rfl

theorem approx_dgood (w : ℝ) (f : X.Flags) :
    ∀ᶠ H in X.approx w f, (X.tape w).DGood H :=
  (tendsto_approx.mp tendsto_id).1

theorem approx_deficit (w : ℝ) (f : X.Flags) (B : Box) (s t : ℝ) :
    Tendsto (X.deficit w f B s t) (X.approx w f) (𝓝 0) :=
  (tendsto_approx.mp tendsto_id).2 B s t

theorem Receives.cluster (ok : X.OK) {H : (X.tape w).DCut} (h : X.Receives f w H) :
    ClusterPt H (X.approx w f) := by
  refine (ClusterPt.of_le_nhds (pure_le_nhds H)).mono (tendsto_id'.mp (tendsto_approx.mpr ?_))
  refine ⟨eventually_pure.mpr h.clear.dgood, fun B s t => ?_⟩
  have e : X.deficit w f B s t H = 0 := by
    rw [deficit, gap_of_le (h.shout ok B s t), h.clear.fee_eq_zero, add_zero]
  rw [← e]
  exact tendsto_pure_nhds _ H

namespace OK
variable (ok : X.OK)
include ok

theorem receives_top (f : X.Flags) (w : ℝ) : X.Receives f w ⊤ := by
  rw [receives_iff ok]
  refine ⟨(ok.tape_neutral w).clear_bot, fun B s t => ?_⟩
  rw [Place.dspec_top]
  exact le_top

theorem deficit_nonneg (B : Box) (s t : ℝ) {H} (h : (X.tape w).DGood H) :
    0 ≤ X.deficit w f B s t H :=
  add_nonneg ((ok.tape_neutral w).fee_nonneg h) (gap_nonneg ..)

theorem approx_fee (w : ℝ) (f : X.Flags) :
    Tendsto (X.tape w).fee (X.approx w f) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (approx_deficit w f default 0 0)
    ((approx_dgood w f).mono fun _ h => (ok.tape_neutral w).fee_nonneg h)
    (.of_forall fun _ => le_add_of_nonneg_right (gap_nonneg ..))

theorem receives_cluster [A.TorsionComplete] {H : (X.tape w).DCut} (h : ClusterPt H (X.approx w f)) :
    X.Receives f w H := by
  let F := 𝓝 H ⊓ X.approx w f
  have : F.NeBot := h
  have ha : F ≤ X.approx w f := inf_le_right
  have hc : Tendsto id F (𝓝 H) := tendsto_id'.mpr inf_le_left
  have hd := (ok.approx_fee w f).mono_left ha
  rw [receives_iff ok]
  constructor
  · have bounds (b : ℝ) (hb : 0 < b) : (X.tape w).DGood H ∧ (X.tape w).fee H ≤ b := by
      rw [← Bundle.cost_le_coe]
      apply ((X.tape w).cost_closed b).mem_of_tendsto hc
      filter_upwards [(approx_dgood w f).filter_mono ha, hd.eventually (gt_mem_nhds hb)] with Z g z
      exact Bundle.cost_le_coe.mpr ⟨g, (show (X.tape w).fee Z < b from z).le⟩
    have g := (bounds _ one_pos).1
    exact (ok.tape_neutral w).dclear g
      (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (bounds b hb).2)
        ((ok.tape_neutral w).fee_nonneg g))
  · intro B s t
    have e := hd.add ((tendsto_const_nhds (x := X.shout t B w (X.level f s B) s)).gap
      (((V.place p).continuous_dspec t (X.tape w)).continuousAt.tendsto.comp hc))
    exact gap_eq_zero.mp (by
      rw [← zero_add (gap _ _)]
      exact tendsto_nhds_unique e ((approx_deficit w f B s t).mono_left ha))

variable [Rebate.Law V]

theorem approx_meet (w : ℝ) (f : X.Flags) :
    Tendsto (fun z => z.1 ⊓ z.2) (X.approx w f ×ˢ X.approx w f) (X.approx w f) := by
  have gg := (approx_dgood w f).prod_mk (approx_dgood w f)
  rw [tendsto_approx]
  refine ⟨gg.mono (fun _ h => h.1.inf h.2), fun B s t => ?_⟩
  have h := approx_deficit w f B s t
  have lim := (h.comp tendsto_fst).add (h.comp tendsto_snd)
  rw [add_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (gg.mono fun _ g => ok.deficit_nonneg B s t (g.1.inf g.2))
    (gg.mono fun _ g => Rebate.meet V (ok.tape_neutral w) g.1 g.2 p t _)

variable [A.TorsionComplete]

/-- Early is the least cluster point of approximate reception.
It lies asymptotically below all approximations. -/
theorem meetCluster (w : ℝ) (f : X.Flags) : IsMeetCluster (X.approx w f) (X.early f w) := by
  have : (X.approx w f).NeBot :=
    ((ok.receives_top f w).cluster ok).neBot.mono inf_le_right
  obtain ⟨H,h⟩ := exists_meetCluster (ok.approx_meet w f)
  have e : X.early f w = H :=
    le_antisymm (ok.receives_cluster h.clusterPt).minimal
      (le_sInf fun _ g => h.le (Receives.cluster ok g))
  rw [e]
  exact h

theorem receives (f : X.Flags) (w : ℝ) : X.Receives f w (X.early f w) :=
  ok.receives_cluster (ok.meetCluster w f).clusterPt

end OK
end

/-! ## Substrings -/

variable [Rebate.Law V] {a b s : ℝ} {f : X.Flags}

namespace OK
variable (ok : X.OK)
include ok

/-- Pull back a neutral cut containing all projected calls. -/
theorem send (k : pr) (h : a ≤ b) {H : (X.tape a).DCut} (hh : (X.tape a).DClear H)
    (contain : ∀ B s t,
      (X.ltrad p t k h).dmap (X.shout t B b (X.level f s B) s) ≤
      (V.place p).dspec t (X.tape a) H) :
    (X.trad k h).fiber.dmap (X.early f b) ≤ H := by
  rw [Hom.dmap_le_iff_le_dcomap]
  apply Receives.minimal
  rw [receives_iff ok]
  refine ⟨hh.clear.map _ (ok.tape_neutral b), fun B s t => ?_⟩
  rw [Rebate.pullback V (X.trad k h) (ok.tape_neutral b) hh]
  exact Hom.dmap_le_iff_le_dcomap.mp (contain B s t)

theorem supported (hs : 0 ≤ s) (hb : X.Below f s) (w : ℝ) :
    X.early f w ≤ X.initial w hs := by
  rw [initial, Hom.dker, ← Hom.dmap_le_iff_le_dcomap]
  apply ok.send p _ ((ok.tape_neutral _).clear_top)
  intro B u t
  rcases le_or_gt u s with h|h
  · have hs' : u ≤ w-(w-s) := by rwa [sub_sub_cancel]
    rw [(Hom.dmap_eq_bot _ _).mpr (ok.shout_le_dker t _ _ hs')]
    exact bot_le
  · rw [level_eq, le_anchor_iff.mp (hb B) u h, shout_bot, Hom.dmap_bot]
    exact bot_le

variable [A.TorsionComplete]

theorem send_p (hf : X.GoodFlag f) (h : a ≤ b) {g : X.Flags}
    (le : ∀ t, X.level f t ≤ X.level g (t-(b-a))) :
    (X.trad p h).fiber.dmap (X.early f b) ≤ X.early g a := by
  apply ok.send p h (ok.receives g a).clear
  intro B s t
  exact (ok.delete_shout t h ((hf.level_good ok s).stable B).toInvariant s).trans
    ((ok.shout_mono t _ (le s B) le_rfl).trans ((ok.receives g a).shout ok ..))

theorem pull_raise (hf : X.GoodFlag f) (hs : 0 ≤ s) (w : ℝ) :
    X.early (X.raise f s) w ≤ (X.trad p (sub_le_self w hs)).fiber.dcomap (X.early f (w-s)) := by
  rw [← Hom.dmap_le_iff_le_dcomap]
  apply ok.send_p (hf.raise s)
  intro t
  rw [level_raise, sub_sub_cancel]

variable [SlotAPI]

theorem pref_early (f : X.Flags) (h : a ≤ b) :
    (X.trad r h).fiber.dmap (X.early f b) = X.early f a := by
  apply le_antisymm
  · apply ok.send r h (ok.receives f a).clear
    intro B s t
    rw [ok.pref_shout]
    exact (ok.receives f a).shout ok B s t
  · apply Receives.minimal
    rw [receives_iff ok]
    refine ⟨(ok.receives f b).clear.clear.comap _ (ok.tape_neutral a), fun B s t => ?_⟩
    rw [← ok.pref_shout t h]
    exact ((X.ltrad _ _ _ _).dmap_mono ((ok.receives f b).shout ok B s t)).trans
      ((V.place p).dmap_dspec_le t (X.trad r h) le_rfl)

theorem song (hf : X.GoodFlag f) : X.wire.IsSong (X.early f) :=
  ⟨ok.pref_early f, fun h =>
    ok.send_p hf h fun _ => X.level_anti f (sub_le_self _ (sub_nonneg.mpr h))⟩

theorem len_early_mono (f : X.Flags) (h : a ≤ b) :
    len (X.early f a) ≤ len (X.early f b) := by
  rw [← ok.pref_early f h]
  exact Hom.len_dmap_le ..

theorem len_early_stable (hs : 0 ≤ s) (hb : X.Below f s) (hw : s ≤ w) :
    len (X.early f s) = len (X.early f w) := by
  rw [← ok.pref_early f hw]
  exact ok.len_pref_of_initial hs hw (ok.supported hs hb w)

end OK


/-! ## Assembly: from low- and high-frequency arguments -/

omit [Rebate.Law V] in
theorem OK.antenna_valid [SlotAPI] (ok : X.OK) (B : Box) : (X.antenna B).OK :=
  ok.antenna_ok_of_bijective B
    ⟨ok.eval_fiber_injective le_rfl, ok.eval_fiber_surjective le_rfl⟩

/-- Low-frequency argument bounds the least cut for one score. -/
def LowBound (X : Loom V p r) : Prop :=
  ∀ {u : X.Cuts} {σ}, X.Good u σ → ∀ {s : ℝ}, 0 ≤ s →
    len (X.early (X.single u s) s) ≤ X.rho * (s * σ)

/-- High-frequency argument bounds schedules. -/
def HighBound (X : Loom V p r) : Prop :=
  ∀ {f}, X.GoodFlag f → 0 ≤ f →
    ∀ B t, ∃ N ≥ t, Wire.Sched (X.early f) (X.antenna B) N (X.rho * X.mean f)

namespace Assembly

def cap (f : X.Flags) (a : ℝ) : X.Flags :=
  fun B => f B ⊓ anchor a

omit [Rebate.Law V] in
theorem level_cap (f : X.Flags) (a t : ℝ) :
    X.level (cap f a) t = if t ≤ a then X.level f t else ⊥ := by
  funext B
  rw [level_eq, cap, cut_inf, cut_anchor]
  split
  · rw [inf_top_eq, level_eq]
  · rw [inf_bot_eq]; rfl

variable (ok : X.OK) [A.TorsionComplete]
include ok

/-- On raising a cap across a score-gap, the rank increment
is at most that for the corresponding single-score system. -/
theorem increment (h0 : 0 ≤ f) (ha : 0 ≤ a) (hab : a ≤ b)
    (hgap : ∀ t ∈ Set.Ioc a b, X.level f t = X.level f b)
    (w : ℝ) :
    len (X.early (cap f b) w) - len (X.early (cap f a) w) ≤
    len (X.early (X.single (X.level f b) b) w) - len (X.early (X.single (X.level f b) a) w) := by
  let W t := X.single (X.level f b) t
  have join : X.early (cap f b) w ≤ X.early (cap f a) w ⊔ X.early (W b) w := by
    apply Receives.minimal
    rw [receives_iff ok]
    refine ⟨(ok.receives _ _).clear.clear.inf (ok.receives _ _).clear.clear, ?_⟩
    intro B s t
    rw [level_cap]
    split
    · next hs =>
      rcases le_or_gt s a with h|h
      · have e := (ok.receives (cap f a) w).shout ok B s t
        rw [level_cap, ite_eq_left h] at e
        exact e.trans ((V.place p).dspec_mono t _ le_sup_left)
      · rw [hgap s ⟨h,hs⟩]
        have e := (ok.receives (X.single (X.level f b) b) w).shout ok B s t
        rw [level_single_pos _ _ (ha.trans_lt h) hs] at e
        exact e.trans ((V.place p).dspec_mono t _ le_sup_right)
    · rw [Pi.bot_apply, shout_bot]
      exact bot_le
  have ha' : W a ≤ cap f a := fun B =>
    le_inf (single_le h0 ha (X.level_anti f hab) B) (X.single_below _ ha B)
  have meet : X.early (W a) w ≤ X.early (cap f a) w ⊓ X.early (W b) w :=
    le_inf (X.early_mono ha' w) (X.early_mono (single_mono ha hab le_rfl) w)
  cash only [len_val (X.early (cap f a) w) (X.early (W b) w), len_mono join, len_mono meet]

variable [SlotAPI] (lo : X.LowBound) (hi : X.HighBound)
include hi

theorem lower (hf : X.GoodFlag f) (h0 : 0 ≤ f) (hw : 0 ≤ w) (hb : X.Below f w) :
    X.rho * X.mean f ≤ len (X.early f w) := by
  obtain ⟨N, hN, hs⟩ := hi hf h0 default w
  rw [ok.len_early_stable hw hb hN]
  exact hs.bound ok.wire_ok (ok.song hf) (ok.antenna_valid _) (hw.trans hN)

include lo

theorem one {u : X.Cuts} {σ : ℝ} (hu : X.Good u σ) (hs : 0 ≤ s) (hw : s ≤ w) :
    len (X.early (X.single u s) w) = X.rho * (s * σ) := by
  rw [← ok.len_early_stable hs (X.single_below u hs) hw]
  refine le_antisymm (lo hu hs) ?_
  rw [← hu.mean_single ok hs]
  exact lower ok hi (hu.single ok hs) (X.single_nonneg u hs) hs (X.single_below u hs)

theorem upper (hf : X.GoodFlag f) (h0 : 0 ≤ f) (w : ℝ) :
    len (X.early f w) ≤ X.rho * X.mean f := by
  obtain ⟨g, hz, hg⟩ := hf.levels_zero ok h0
  let z := max w g.hi
  have hn i : 0 ≤ g i := hz ▸ g.lo_le i
  have hw i : g i ≤ z := (g.le_hi i).trans (le_max_right ..)
  have zero : len (X.early (cap f 0) z) = 0 := by
    rw [← ok.len_early_stable (f := cap f 0) (le_refl 0) (fun _ => inf_le_right) ((hn 0).trans (hw 0))]
    exact ok.wire_ok.len_zero le_rfl _
  have last : cap f g.hi = f := funext fun B => inf_of_le_left (hg B).cap.2
  have e := sum_rises fun i => len (X.early (cap f (g i)) z)
  rw [Levels.val_zero, Levels.val_last, last, hz, zero, sub_zero] at e
  refine (ok.len_early_mono f (le_max_left w g.hi)).trans ?_
  rw [← e, hf.mean_eq ok hg, hz, zero_add, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (increment ok h0 (hn _) (g.lt_succ i).le (fun t ht =>
    funext fun B => (hg B).gap i ht.1 ht.2) z).trans_eq ?_
  rw [one ok lo hi (hf.level_good ok _) (hn _) (hw _),
    one ok lo hi (hf.level_good ok _) (hn _) (hw _), Levels.jump, sub_mul, mul_sub]

theorem sharp (hf : X.GoodFlag f) (h0 : 0 ≤ f) (B : Box) :
    Wire.Sharp (X.early f) (X.antenna B) (X.rho * X.mean f) :=
  ⟨ok.wire_ok, ok.antenna_valid B, ok.song hf, hi hf h0 B, upper ok lo hi hf h0⟩

theorem len_eq (hf : X.GoodFlag f) (h0 : 0 ≤ f) (hw : 0 ≤ w) (hb : X.Below f w) :
    len (X.early f w) = X.rho * X.mean f :=
  le_antisymm (upper ok lo hi hf h0 w) (lower ok hi hf h0 hw hb)

theorem raise (hf : X.GoodFlag f) (h0 : 0 ≤ f) (hs : 0 ≤ s) (w : ℝ) :
    X.early (X.raise f s) w = (X.trad p (sub_le_self w hs)).fiber.dcomap (X.early f (w-s)) := by
  obtain ⟨a, ha⟩ := hf.exists_below ok
  let z := max s (max (a+s) w)
  have hsz : s ≤ z := le_max_left ..
  have hw : w ≤ z := le_max_of_le_right (le_max_right ..)
  have haz : a+s ≤ z := le_max_of_le_right (le_max_left ..)
  have hr : 0 ≤ X.raise f s := by
    rw [← above_zero]
    exact (((X.above_zero _).mpr h0).raise s).mono (add_nonneg le_rfl hs)
  have e : X.early (X.raise f s) z = (X.trad p (sub_le_self z hs)).fiber.dcomap (X.early f (z-s)) := by
    apply eq_of_len_eq (ok.pull_raise hf hs z)
    rw [len_eq ok lo hi (hf.raise s) hr (hs.trans hsz) ((ha.raise s).mono haz),
      ok.mean_raise, Hom.len_dcomap, Hom.drange_eq_top.mpr (ok.suf_surjective _), top_inf_eq,
      len_eq ok lo hi hf h0 (sub_nonneg.mpr hsz) (ha.mono (le_sub_iff_add_le.mpr haz)),
      mul_add]
    exact congrArg (_ + ·) (ok.len_initial hs hsz).symm
  rw [← ok.pref_early _ hw, e, ok.pref_pull hs hsz hw, ok.pref_early]

variable [SharpAPI]

theorem small {u : X.Cuts} {σ : ℝ} (hu : X.Good u σ) (hs : 0 < s) (hw : 0 < w) :
    ∃ H, X.Small u σ s w H := by
  have hrec := ok.receives (X.single u s) w
  refine ⟨_, hrec.clear, ?_, ?_⟩
  · intro B t _ ht
    have h := hrec.shout ok B s t
    rw [level_single_pos _ _ hs le_rfl, shout, burst, ok.stop_top w hs.le ht, inf_top_eq] at h
    exact h
  · intro B hm
    have h := sharp ok lo hi (hu.single ok hs.le) (X.single_nonneg _ hs.le) B
    rw [← ok.read_antenna_dcomap, ok.len_read]
    refine le_of_mul_le_mul_left (le_trans (h.preimage_le hm) ?_) hw
    refine (mul_le_mul_of_nonneg_left (h.bound w) h.antenna.m_nn).trans_eq ?_
    change B.m * _ = _
    rw [hu.mean_single ok hs.le, ← mul_div_assoc, mul_div_cancel₀ _ hw.ne', ← mul_assoc,
      mul_comm B.m]

theorem theory : X.EarlyTheory where
  receives := ok.receives
  supported := ok.supported
  sharp := sharp ok lo hi
  len_eq hf h0 _ hw hb := len_eq ok lo hi hf h0 hw hb
  translate hf h0 _ hs w := raise ok lo hi hf h0 hs w
  small hu _ _ hs hw := small ok lo hi hu hs hw

end Assembly

end OAI.NumberTheory.BSD.C14.Loom
