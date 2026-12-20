module

public import OAI.NumberTheory.BSD.C14.Tape.Cheap
public import OAI.NumberTheory.BSD.C14.Tape.Early

/-!
# Local tape wiring and bursts

Burst = the part of a specialized slot cut killed by prefix deletion of
a given width. The early reception condition says that the call from such
a cut (image of the burst) is received on every duration at p.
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

variable {a b s w : ℝ}

open AC

section
variable (X)

/-- Evaluation at a duration in the local length stage. -/
def leval (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    (V.place q).RL t (X.tape w) ⟶ₒ (V.place q).RL t (X.slot B w) :=
  ((V.place q).redL t).map (X.eval B w).obj

/-- Local tape radix. -/
def ltrad (q : pr) (t : ℝ) (k : pr) (h : a ≤ b) :
    (V.place q).RL t (X.tape a) ⟶ₒ (V.place q).RL t (X.tape b) :=
  ((V.place q).redL t).map (X.trad k h).obj

/-- Local tape image of a core cut. -/
def barOut (q : pr) (t : ℝ) (B : Box) (w : ℝ) (U : X.Core B) :
    ((V.place q).RL t (X.tape w)).DCut :=
  (X.leval q t B w).dmap (X.bar q t B w U)

theorem barOut_mono (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    Monotone (X.barOut q t B w) :=
  (Hom.dmap_mono _).comp (X.bar_mono q t B w)

theorem barOut_le (q : pr) (t : ℝ) (w : ℝ) (U : X.Core B) :
    X.barOut q t B w U ≤ (V.place q).dspec t _ (X.out U w) :=
  (V.place q).dmap_dspec_le t (X.eval B w) le_rfl

variable (t : ℝ)

/-- Burst from a core cut with score `s`. -/
def burst (B : Box) (w : ℝ) (U : X.Core B) (s : ℝ) :
    ((V.place p).RL t (X.slot B w)).DCut :=
  X.bar p t B w U ⊓ X.stop t B w s

/-- Its image in the tape, i.e., a call in the reception problem. -/
def shout (B : Box) (w : ℝ) (U : X.Core B) (s : ℝ) :
    ((V.place p).RL t (X.tape w)).DCut :=
  (X.leval p t B w).dmap (X.burst t B w U s)

theorem burst_le_bar (w : ℝ) (U : X.Core B) (s : ℝ) :
    X.burst t B w U s ≤ X.bar p t B w U := inf_le_left

theorem burst_le_stop (w : ℝ) (U : X.Core B) (s : ℝ) :
    X.burst t B w U s ≤ X.stop t B w s := inf_le_right

theorem shout_le_barOut (w : ℝ) (U : X.Core B) (s : ℝ) :
    X.shout t B w U s ≤ X.barOut p t B w U := Hom.dmap_mono _ inf_le_left

@[simp] theorem burst_bot (B : Box) (w s : ℝ) : X.burst t B w ⊥ s = ⊥ := by
  rw [burst, bar_bot, bot_inf_eq]

@[simp] theorem shout_bot (B : Box) (w s : ℝ) : X.shout t B w ⊥ s = ⊥ := by
  rw [shout, burst_bot, Hom.dmap_bot]

end

theorem Receives.shout (ok : X.OK) {f : X.Flags} {H : (X.tape w).DCut}
    (h : X.Receives f w H) (B : Box) (s t : ℝ) :
    X.shout t B w (X.level f s B) s ≤ (V.place p).dspec t _ H :=
  h.bar ok B s t

theorem Good.barOut_crossing {u : X.Cuts} {σ : ℝ} (g : X.Good u σ)
    (q : pr) {t : ℝ} (ht : 0 < t) (h : CrossAt q 1 t B C) (w : ℝ) :
    X.barOut q t C w (u C) ≤ X.barOut q t B w (u B) :=
  g.crossing q ht h w

namespace OK

variable (ok : X.OK)
include ok

theorem leval_rad (q : pr) (t : ℝ) (B : Box) (k : pr) (h : a ≤ b) :
    X.leval q t B b ∘ₒ X.ltrad q t k h =
    X.lrad q t B k h ∘ₒ X.leval q t B a := by
  rw [leval, leval, ltrad, lrad, ← AddFun.map_comp, ← AddFun.map_comp,
    ← Bundle.Hom.comp_obj, ← Bundle.Hom.comp_obj, ok.eval_rad]

theorem leval_transport (q : pr) (t : ℝ) (B : Box) (k : pr) (h : a ≤ b) (Z) :
    (X.ltrad q t k h).dmap ((X.leval q t B b).dmap Z) =
    (X.leval q t B a).dmap ((X.lrad q t B k h).dmap Z) := by
  rw [← Hom.comp_dmap, ok.leval_rad, Hom.comp_dmap]

variable (t : ℝ) {U W : X.Core B}

theorem burst_mono (w : ℝ) (h : U ≤ W) (hs : a ≤ b) :
    X.burst t B w U a ≤ X.burst t B w W b :=
  inf_le_inf (X.bar_mono _ _ _ _ h) (ok.stop_mono t B w hs)

theorem shout_mono (w : ℝ) (h : U ≤ W) (hs : a ≤ b) :
    X.shout t B w U a ≤ X.shout t B w W b :=
  Hom.dmap_mono _ (ok.burst_mono t w h hs)

theorem burst_nonpos (w : ℝ) (U : X.Core B) (hs : s ≤ 0) :
    X.burst t B w U s = ⊥ := by rw [burst, ok.stop_nonpos t B w hs, inf_bot_eq]

theorem shout_nonpos (w : ℝ) (U : X.Core B) (hs : s ≤ 0) :
    X.shout t B w U s = ⊥ := by rw [shout, ok.burst_nonpos t w U hs, Hom.dmap_bot]

theorem delete_burst_zero (h : a ≤ b) (U : X.Core B) (hs : s ≤ b-a) :
    (X.lrad p t B p h).dmap (X.burst t B b U s) = ⊥ := by
  rw [Hom.dmap_eq_bot, dker_eq_stop]
  exact (X.burst_le_stop ..).trans (ok.stop_mono t B b hs)

theorem shout_le_dker (h : a ≤ b) (U : X.Core B) (hs : s ≤ b-a) :
    X.shout t B b U s ≤ (X.ltrad p t p h).dker := by
  rw [← Hom.dmap_eq_bot, shout, ok.leval_transport, ok.delete_burst_zero t h U hs, Hom.dmap_bot]

/-- Deleting a prefix sends a burst into the burst for the same cut,
reduced score. -/
theorem delete_burst (h : a ≤ b) (hu : X.Invariant U) (s : ℝ) :
    (X.lrad p t B p h).dmap (X.burst t B b U s) ≤ X.burst t B a U (s-(b-a)) := by
  rcases le_total s (b-a) with hs|hs
  · rw [ok.delete_burst_zero t h U hs]
    exact bot_le
  refine le_inf ?_ ?_
  · exact (Hom.dmap_mono _ (X.burst_le_bar ..)).trans (hu.lrad_le t h)
  · rw [Hom.dmap_le_iff_le_dcomap, ok.stop_dcomap t B h (sub_nonneg.mpr hs),
      add_sub_cancel]
    exact X.burst_le_stop ..

theorem delete_shout (h : a ≤ b) (hu : X.Invariant U) (s : ℝ) :
    (X.ltrad p t p h).dmap (X.shout t B b U s) ≤ X.shout t B a U (s-(b-a)) := by
  rw [shout, ok.leval_transport]
  exact Hom.dmap_mono _ (ok.delete_burst t h hu s)

variable [SlotAPI]

theorem pref_burst (h : a ≤ b) (U : X.Core B) (s : ℝ) :
    (X.lrad p t B r h).dmap (X.burst t B b U s) = X.burst t B a U s :=
  ok.lrad_bar_stop U t h s

theorem pref_shout (h : a ≤ b) (U : X.Core B) (s : ℝ) :
    (X.ltrad p t r h).dmap (X.shout t B b U s) = X.shout t B a U s := by
  rw [shout, ok.leval_transport, ok.pref_burst, shout]

end OK

/-! ## Charge from a flag -/

variable [A.TorsionComplete]

/-- Total burst from all levels of a flag on a slot. -/
def charge (X : Loom V p r) (t : ℝ) (B : Box) (w : ℝ) (f : F (X.Core B)) :
    ((V.place p).RL t (X.slot B w)).DCut :=
  ⨆ s, X.burst t B w (cut f s) s

variable {f : F (X.Core B)}

theorem burst_le_charge (X : Loom V p r) (t : ℝ) (B : Box) (w : ℝ) (f : F (X.Core B)) (s : ℝ) :
    X.burst t B w (cut f s) s ≤ X.charge t B w f :=
  le_iSup (fun s => X.burst t B w (cut f s) s) s

theorem Receives.charge (ok : X.OK) {f : X.Flags} {H : (X.tape w).DCut}
    (h : X.Receives f w H) (t : ℝ) (B : Box) :
    (X.leval p t B w).dmap (X.charge t B w (f B)) ≤ (V.place p).dspec t _ H := by
  rw [Loom.charge, Hom.dmap_iSup]
  exact iSup_le fun s => h.shout ok B s t

namespace OK

/-- If `W` agrees with `F` across the layer from `L` to `H`, the lengths
through this layer are the same. -/
private theorem layer {M : Type*} [RankLat M] {L H F W : M}
    (h : L ≤ H) (h₁ : F ⊓ H ≤ W) (h₂ : W ≤ L ⊔ F) :
    len (W ⊓ H) - len (W ⊓ L) = len (F ⊓ H) - len (F ⊓ L) := by
  have e : L ⊔ W ⊓ H = L ⊔ F ⊓ H := by
    refine le_antisymm ?_ (sup_le_sup le_rfl (le_inf h₁ inf_le_right))
    rw [← sup_inf_assoc_of_le _ h, ← sup_inf_assoc_of_le _ h]
    exact inf_le_inf (sup_le le_sup_left h₂) le_rfl
  have formula (x : M) : len (L ⊔ x ⊓ H) - len L = len (x ⊓ H) - len (x ⊓ L) := by
    have v := len_val L (x ⊓ H)
    rw [inf_left_comm, inf_eq_left.mpr h] at v
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, v, add_comm])
  rw [← formula, ← formula, e]

variable (ok : X.OK)
include ok

theorem charge_cap (h : f ≤ anchor a) (t w : ℝ) :
    X.charge t B w f ≤ X.stop t B w a := by
  refine iSup_le fun s => ?_
  rcases le_or_gt s a with hs|hs
  · exact (X.burst_le_stop ..).trans (ok.stop_mono t B w hs)
  · rw [le_anchor_iff.mp h s hs, burst_bot]
    exact bot_le

theorem charge_layer_le (hs : ∀ s ∈ Set.Ioc a b, cut f s = cut f b) (t w : ℝ) :
    X.charge t B w f ≤ X.stop t B w a ⊔ X.bar p t B w (cut f b) := by
  refine iSup_le fun s => ?_
  rcases le_or_gt s a with ha|ha
  · exact le_sup_of_le_left ((X.burst_le_stop ..).trans (ok.stop_mono t B w ha))
  · refine le_sup_of_le_right ((X.burst_le_bar ..).trans (X.bar_mono _ _ _ _ ?_))
    rcases le_total b s with hb|hb
    · exact antitone_cut _ hb
    · exact (hs s ⟨ha,hb⟩).le

theorem charge_increment (h : a ≤ b) (hs : ∀ s ∈ Set.Ioc a b, cut f s = cut f b) (t w : ℝ) :
    len (X.charge t B w f ⊓ X.stop t B w b) - len (X.charge t B w f ⊓ X.stop t B w a) =
      len (X.burst t B w (cut f b) b) - len (X.burst t B w (cut f b) a) :=
  layer (ok.stop_mono t B w h) (X.burst_le_charge ..) (ok.charge_layer_le hs t w)

theorem charge_len_sum {g : Levels} (hg : g.Supports f) (hz : g.lo = 0) (t w : ℝ) :
    len (X.charge t B w f) =
      ∑ i : Fin g.n,
        (len (X.burst t B w (cut f (g i.succ)) (g i.succ)) -
         len (X.burst t B w (cut f (g i.succ)) (g i.castSucc))) := by
  have e := sum_rises fun i => len (X.charge t B w f ⊓ X.stop t B w (g i))
  rw [Levels.val_last, inf_of_le_left (ok.charge_cap hg.cap.2 t w), Levels.val_zero, hz,
    ok.stop_zero, inf_bot_eq, DCut.len_bot, sub_zero] at e
  rw [← e]
  exact Finset.sum_congr rfl fun i _ =>
    ok.charge_increment (g.lt_succ i).le (fun _ h => hg.gap i h.1 h.2) t w

variable [SlotAPI]

theorem pref_charge (h : a ≤ b) (t : ℝ) (f : F (X.Core B)) :
    (X.lrad p t B r h).dmap (X.charge t B b f) = X.charge t B a f := by
  rw [charge, Hom.dmap_iSup, charge]
  exact iSup_congr fun _ => ok.pref_burst t h _ _

end OK

theorem upper_depth_mono (B : Box) (p : Nat.Primes) : Monotone (B.depthHi p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (add_le_add h le_rfl) B.band.upper_pos.le

variable [SlotAPI] [SharpAPI] {N t : ℝ}

theorem Stable.len_burst (ok : X.OK) {U : X.Core B} (hu : X.Stable U) (w : ℝ) (hs : 0 ≤ s)
    (ht : B.depthHi p s ≤ t) :
    len (X.burst t B w U s) = s * X.rate U :=
  hu.len_stop ok w hs ht

theorem OK.charge_len (ok : X.OK) {g : Levels} (hg : g.Supports f) (hz : g.lo = 0)
    (stable : ∀ s, X.Stable (cut f s)) (hb : f ≤ anchor N) (ht : B.depthHi p N ≤ t)
    (w : ℝ) :
    len (X.charge t B w f) = ∑ i, g.jump i * X.rate (cut f (g i.succ)) := by
  rw [ok.charge_len_sum hg hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_or_gt (g i.succ) N with h|h
  · have len_eq : ∀ j, g j ≤ N →
        len (X.burst t B w (cut f (g i.succ)) (g j)) = g j * X.rate (cut f (g i.succ)) :=
      fun j hj => (stable _).len_burst ok w (hz ▸ g.lo_le j) ((upper_depth_mono B p hj).trans ht)
    rw [len_eq _ h, len_eq _ ((g.lt_succ i).le.trans h), Levels.jump, sub_mul]
  · rw [le_anchor_iff.mp hb _ h, rate_bot, mul_zero, burst_bot, burst_bot, sub_self]

/-- Exact charge for a nonnegative good flag system. -/
theorem GoodFlag.charge_len (ok : X.OK) {f : X.Flags} (hf : X.GoodFlag f)
    (h0 : 0 ≤ f) (hb : X.Below f N) (B : Box) (ht : B.depthHi p N ≤ t)
    (w : ℝ) :
    len (X.charge t B w (f B)) = X.rho * B.M * X.mean f := by
  obtain ⟨g, hz, hg⟩ := hf.levels_zero ok h0
  rw [ok.charge_len (hg B) hz (fun s => (hf.level_good ok s).stable B) (hb B) ht,
    hf.mean_eq ok hg, hz, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← level_eq, (hf.level_good ok _).rate ok, mul_left_comm]

end OAI.NumberTheory.BSD.C14.Loom
