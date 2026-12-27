module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.StepFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pledge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import Mathlib.Algebra.GroupWithZero.Associated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Recovering tighter fees

For example, `ascend_fast` represents ascension at the fee given by
the lower weight bound. Relaxing the fee recovers ordinary ascension.
Here: general delay tools, and the actual improved fees
on cutoff operations.
-/

@[expose] public section
noncomputable section

/-!
## Delays

If y is a regular direction, then to show a paid arrow
on modulus p+y vanishes mod p (or on any subslot), it suffices
to show it vanishes after relaxing y.

And to show an arrow vanishes after relaxing y, it suffices
to show it vanishes after precomposition by an exact
duration y operator (`Delays`: a homogeneous isomorphism of fee
−y relaxed to fee zero).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat

open _root_.CategoryTheory CategoryTheory Limits

variable {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C] {F G H : T ⥤ C} {ps qs : List (Cut T)} {d : T}
variable {p q r : Cut T}

lemma relief (f : Sat (QSlot F [r]) (QSlot G [r]) d)
    (e : r = p + q) (reg : QSlot.Reg G q) (gp : QSlot.Restr G [p] ps)
    (hf : QSlot.Restr F [r] ps) (hg : QSlot.Restr G [r] ps)
    (hz : f.relax (le_add_of_nonneg_right q.prop) = 0) :
    f.descend hf hg = 0 := by
  have le : p ≤ r := by rw [e]; change p.val ≤ p.val + q.val; exact le_add_of_nonneg_right q.prop
  rw [descend_eq_zero_iff]
  intro x y h
  have eq : QSlot.shrink G le ≫ QSlot.res _ _ _ gp = QSlot.res _ _ _ hg :=
    QSlot.res_comp ..
  rw [← eq, NatTrans.comp_app, ← Category.assoc]
  suffices f.app x y h ≫ (QSlot.shrink G le).app y = 0 by rw [this, Limits.zero_comp]
  have mono := reg.mono_tailTo e.le e.ge (x := y) le_rfl le_rfl
  rw [← cancel_mono ((QSlot.tailTo G _ _ _ e.le).app y _ le_rfl),
    Limits.zero_comp, Category.assoc, QSlot.shrink_tailTo, f.post]
  have h' : x + (d + q.val) ≤ y + q.val := by
    rw [← add_assoc]
    exact add_le_add_left h _
  exact congrArg (fun z => z.app x _ h') hz

lemma descend_append_of (f : Sat (QSlot F ps) (QSlot G ps) d)
    (hf : QSlot.Restr F ps qs) (hg : QSlot.Restr G ps qs) (hh : QSlot.Restr H ps qs)
    (b : QSlot G ps ⟶ QSlot H ps) (b' : QSlot G qs ⟶ QSlot H qs)
    (sq : b ≫ QSlot.res _ _ _ hh = QSlot.res _ _ _ hg ≫ b') :
    (f.append b).descend hf hh = (f.descend hf hg).append b' := by
  rw [descend_eq_iff]
  intro x y h
  rw [append_app, append_app, res_descend_assoc, Category.assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, sq]

lemma descend_prepend_of (f : Sat (QSlot F ps) (QSlot G ps) d)
    (hf : QSlot.Restr F ps qs) (hg : QSlot.Restr G ps qs) (hh : QSlot.Restr H ps qs)
    (a : QSlot H ps ⟶ QSlot F ps) (a' : QSlot H qs ⟶ QSlot F qs)
    (sq : a ≫ QSlot.res _ _ _ hf = QSlot.res _ _ _ hh ≫ a') :
    (f.prepend a).descend hh hg = (f.descend hf hg).prepend a' := by
  rw [descend_eq_iff]
  intro x y h
  rw [prepend_app, prepend_app, ← Category.assoc, ← NatTrans.comp_app,
    ← sq, NatTrans.comp_app, Category.assoc, res_descend, Category.assoc]

end BSD.SharedCat.Sat

namespace BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits

variable {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] {F G H : T ⥤ C} {p q : Cut T}

def Delays (f : F ⟶ G) (p : Cut T) : Prop :=
  ∃ a : Sat F G (-p.val), a.IsInvertible ∧
    f = (a.relax (neg_nonpos.mpr p.prop)).nat

namespace Delays

lemma of_iso (f : F ⟶ G) [IsIso f] : Delays f 0 := by
  refine ⟨_, (Sat.IsInvertible.ofNat f).relax (by simp) (by simp), ?_⟩
  exact (Sat.nat_ofNat f).symm

lemma comp {f : F ⟶ G} {g : G ⟶ H} (hf : Delays f p) (hg : Delays g q) :
    Delays (f ≫ g) (p + q) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  have e := (neg_add (a := p.val) (b := q.val))
  refine ⟨_, (ha.comp hb).relax e.ge e.le, ?_⟩
  ext x
  rw [Sat.relax_relax]
  exact (Sat.nat_comp_app (y := x) a b
    (add_le_of_nonpos_right (neg_nonpos.mpr p.prop))
    (add_le_of_nonpos_right (neg_nonpos.mpr q.prop))).symm

lemma prepend {f : F ⟶ G} (hf : Delays f p) (g : H ⟶ F) [IsIso g] :
    Delays (g ≫ f) p :=
  zero_add p ▸ (of_iso g).comp hf

lemma append {f : F ⟶ G} (hf : Delays f p) (g : G ⟶ H) [IsIso g] :
    Delays (f ≫ g) p :=
  add_zero p ▸ hf.comp (of_iso g)

lemma pow {f : End F} (hf : Delays f p) (n : ℕ) : Delays (f ^ n) (n • p) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact of_iso (𝟙 _)
  | succ n ih =>
    rw [pow_succ', succ_nsmul]
    exact ih.comp hf

lemma relief [HasZeroMorphisms C] {f : F ⟶ G} (hf : Delays f p) {d : T}
    (g : Sat G H d) (hz : g.prepend f = 0) :
    g.relax (le_add_of_nonneg_right p.prop) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hf
  ext x y h
  rw [Sat.relax_app, Sat.zero_app]
  have iso := ha.app_eq (show x + p.val + -p.val = x from add_neg_cancel_right ..)
  have h₁ : x + p.val + d ≤ y := by rw [add_assoc, add_comm p.val]; exact h
  rw [← cancel_epi (a.app (x + p.val) x _), comp_zero,
    ← g.pre (homOfLE (le_add_of_nonneg_right p.prop)) h₁,
    ← Category.assoc, a.post]
  exact congrArg (fun z => z.app _ _ h₁) hz

end Delays

lemma Delays.by_associated {R : Type*} [CommMonoid R] (ρ : R →* End F)
    {x y : R} (e : Associated x y) (hx : Delays (ρ x) p) :
    Delays (ρ y) p := by
  obtain ⟨u, rfl⟩ := e
  rw [map_mul]
  have : IsIso (ρ u) := by
    exact (isUnit_iff_isIso _).mp ((Units.isUnit u).map _)
  exact hx.prepend (ρ u)

end BSD.SharedCat

/-!
## Going up and down

On orderly slots we evaluate cutoff arrows, as well as their
fee-reduced variants `shift_up` and `shift_down` when the weights
allow. We record

* going up at an improved (possibly negative) fee m refines
  the original ascension (`ascend_fast`);
* on a leg of thickness n, up followed by the fee-n down is
  zero (`cutoff_round`);
* in the pure-amplitude case up and down both work at opposite
  fees, so the original ascension has exact duration the fee: used
  on Tate at fee 1.
-/

/-! ### Tightening fees -/

namespace BSD.P4

open Filter _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

section

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}

namespace Station

variable {S : Station R B D} {k : Gate b I} {ps : List (Cut T)} {d : T}
variable {x y : α → Wrd I}
variable {f : ∀ i, WOp (x i) (y i)}

/-- Can tighten fee by p if the cost was low enough
and p regular on target: the fee-change arrow is split monic on high. -/
lemma Has.tighten (p : Cut T) (hf : S.Has ps (d + p.val) f)
    (reg : QSlot.Reg (S.slot y ps) p)
    (hc : ∀ i, (f i).cost ≤ D.eval i d) :
    S.Has ps d f := by
  have j : S.Pledge ps d f := ⟨hf.src, hf.tgt, hc, hf.admits⟩
  refine j.high ?_
  have pm := hf.tgt.scan.pm
  filter_upwards [(D.rays.high_shift d).eventually pm.repr_high] with a ha
  have him : a + d ≤ a + d + p.val := le_add_of_nonneg_right p.prop
  have mono := reg.sections.mono_map (homOfLE him) le_rfl
  refine j.of_post him le_rfl (pm.splitMono ha _) ?_
  exact hf.lift_app a _ (by rw [add_assoc])

lemma Works.tighten (p : Cut T) (hf : S.Works k (d + p.val) f)
    (reg : ∀ {z}, S.Valid z → QSlot.Reg (S.slot z (k.cuts D)) p)
    (hc : ∀ i, (f i).cost ≤ D.eval i d) :
    S.Works k d f where
  wf := hf.wf
  single := hf.single
  avail := hf.avail
  has := hf.has.tighten p (reg hf.tgt) hc
  has_right hw := (hf.has_right hw).tighten p (reg (hf.has_right hw).tgt.valid) (by simpa)

end Station
end

namespace WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Common

variable {C : Context} {W : WX C} (V : Primary) {a b : ℝ} (i : W.I)

lemma eval_bandCut (light : W.b.Light) (ab : a ≤ b) (j : W.α) :
    W.dial.eval j (W.bandCut light i ab).val = LegTwist.oneLeg i (Leg.band a b) :=
  LegTwist.eval_oneLeg ..

lemma Loose.reg_band (h : W.Loose (.clear _)) (light : W.b.Light) (ab : a ≤ b)
    (m : ℕ) {z} (hz : W.Valid z) :
    QSlot.Reg (W.station.X z) (m • W.bandCut light i ab) := by
  exact (h.reg_leg hz i _).nsmul m

lemma tall_works (light : W.b.Light) (ab : a ≤ b) :
    W.station.Works .glob ((Letter.plus V).height • (W.bandCut light i ab).val)
      (fun _ => WOp.rollFee (.plus V) i a b (Letter.plus V).height) :=
  W.works_height light _ i (Lin.const ..) (Lin.const ..) (.inl (fun _ => ab))

lemma ascend_works (light : W.b.Light) (ab : a ≤ b) :
    W.station.Works .glob 0 (fun _ => WOp.cutoff (.plus V) i a b) :=
  Station.Ports.cutoff _ _ _ _ (fun _ => ab)
    (tall_works V i light ab).tgt (tall_works V i light ab).src

/-- At original fee, replace by new presentation;
then tighten fee. -/
lemma via_shift {d : W.T} (p : Cut W.T)
    {x y : W.α → Wrd W.I} {f g : ∀ i : W.α, WOp (x i) (y i)}
    (hf : W.station.Works .glob (d + p.val) f)
    (reg : ∀ {z}, W.Valid z → QSlot.Reg (W.station.X z) p)
    (hc : ∀ i, (g i).cost ≤ W.dial.eval i d)
    (hs : ∀ i, (g i).Single .glob) (ha : ∀ i, (g i).Avail)
    (he : ∀ i p l, (f i).mat p l = (g i).mat p l) :
    W.station.Works .glob d g :=
  (hf.replace hs ha (fun i => (hc i).trans
    ((W.dial.eval i).monotone' (le_add_of_nonneg_right p.prop)))
    (fun i p l _ => he i p l)).tighten p (fun hz => reg hz) hc

lemma Loose.shift_up_impl (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    W.station.Works .glob (-(m • (W.bandCut light i ab).val))
      (fun _ => WOp.rollFee (.plus V) i b a m) := by
  refine via_shift (m • W.bandCut light i ab)
    ((ascend_works V i light ab).relax (by simp)) (h.reg_band i light ab m)
    ?_ (by simp) (fun _ => WOp.rollFee_avail i weight (.inr ⟨ab, rfl⟩)) (by simp)
  intro j
  rw [WOp.cost_rollFee, Letter.run_plus, map_neg, map_nsmul (W.dial.eval j), eval_bandCut,
    ← Leg.neg_band, smul_neg, map_neg, map_nsmul]

lemma Loose.shift_down_impl (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (W.bandCut light i ab).val)
      (fun _ => WOp.rollFee (.plus V) i a b n) := by
  refine via_shift ((Letter.plus V).height • W.bandCut light i ab)
    ((tall_works V i light ab).relax (le_add_of_nonneg_left
      (nsmul_nonneg (W.bandCut light i ab).prop _))) (h.reg_band i light ab _)
    ?_ (by simp) (fun _ => WOp.rollFee_avail i weight (.inl ⟨ab, rfl⟩)) (by simp)
  intro j
  rw [WOp.cost_rollFee, Letter.run_plus, map_nsmul, map_nsmul, eval_bandCut]

end WX
end BSD.P4

namespace BSD.P4.WX

open Filter _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {C : Context} {W : WX C} (g : Glass C.R)
variable {ps qs : List (Cut W.T)}

namespace Orderly

variable {x y : W.α → Wrd W.I} {f f' : ∀ i, WOp (x i) (y i)}
variable {j : ∀ i, WOp (y i) (x i)} {d e : W.T}

variable (h : W.Orderly ps)
include h

lemma applyG (hf : W.station.Works .glob d f) :
    W.evalG g ps d f = W.runG g ps d f :=
  (runG_eq g hf.has (h hf.src) (h hf.tgt)).symm

lemma relaxed (hf : W.station.Works .glob d f) (hf' : W.station.Works .glob e f')
    (le : d ≤ e)
    (he : ∀ i p a, (f i).mat p a = (f' i).mat p a) :
    (W.evalG g ps d f).relax le = W.evalG g ps e f' := by
  rw [h.applyG g hf, h.applyG g hf', runG_relax g hf.has]
  exact runG_congr g (hf.relax le) hf' he

lemma trip_back (hf : W.station.Works .glob d f) (hj : W.station.Works .glob e j)
    (le : 0 ≤ d + e)
    (he : ∀ i p a, (j i).mat p a * (f i).mat p a = 1) :
    (W.evalG g ps d f).comp (W.evalG g ps e j) = (Sat.id _).relax le := by
  have u := W.station.id Gate.wf_glob hf.src
  rw [h.applyG g hf, h.applyG g hj, runG_comp g hf.has hj.has,
    ← runG_id g hf.src, runG_relax g u.has]
  exact runG_congr g (hf.comp hj) (u.relax le) (by simpa)

lemma descend (hf : W.station.Works .glob d f)
    (hx : QSlot.Restr (W.XG g x) ps qs)
    (hy : QSlot.Restr (W.XG g y) ps qs) (k : W.Orderly qs) :
    (W.evalG g ps d f).descend hx hy = W.evalG g qs d f := by
  rw [h.applyG g hf, k.applyG g hf, runG_descend]

end Orderly

variable (V : Primary) {i : W.I} {a b : ℝ}

namespace Holster

variable (h : W.Holster ps)
local notation "q" => W.bandCut h.light i
local notation "asc" => WOp.cutoff (Letter.plus V) i a b
local notation "step" => WOp.rollFee (Letter.plus V) i

lemma up_works (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    W.station.Works .glob (-(m • (q ab).val)) (fun _ => step b a m) :=
  (W.loose_bounded (.clear _) h.bounded).shift_up_impl V i h.light ab m weight

lemma down_works (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (q ab).val) (fun _ => step a b n) :=
  (W.loose_bounded (.clear _) h.bounded).shift_down_impl V i h.light ab n weight

lemma ascend_fast (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    (W.evalG g ps (-(m • (q ab).val)) (fun _ => step b a m)).relax
      (neg_nonpos.mpr (nsmul_nonneg (q ab).prop m)) =
    W.evalG g ps 0 (fun _ => asc) :=
  h.orderly.relaxed g (h.up_works V ab m weight) (ascend_works V i h.light ab) _ (by simp)

/-- For weights pure m, the positive ascension
delays by m legs. Indeed it can shift to fee −m legs,
where it has inverse (fee m legs). -/
lemma cutoff_delay (ab : a ≤ b) (m : ℕ) (weight : V.obj.DRWeights m m) :
    Delays (W.evalG0 g ps (fun _ => asc)) (m • q ab) := by
  refine ⟨_, ?_, congrArg Sat.nat (h.ascend_fast g V ab m weight).symm⟩
  have up := h.up_works V (i := i) ab m weight
  have dn := h.down_works V (i := i) ab m (weight.mono (by simp) le_rfl)
  refine' Sat.InvertedBy.isInvertible_of_zero ⟨_, h.orderly.trip_back g up dn _ (by simp),
    h.orderly.trip_back g dn up _ (by simp)⟩ _
  all_goals simp

lemma cutoff_round (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n)
    (r : W.station.Restr [n • q ab] ps) :
    (W.evalG g ps (n • (q ab).val) (fun _ => step a b n)).prepend
      (W.evalG0 g ps (fun _ => asc)) = 0 := by
  have u := ascend_works V i h.light ab
  have nonneg : 0 ≤ 0 + n • (q ab).val := by
    rw [zero_add]; exact nsmul_nonneg (q ab).prop n
  have t := h.orderly.trip_back g u (h.down_works V ab n weight) nonneg (by simp)
  have kill := restrG g (h.orderly u.src) r _ List.mem_cons_self
  ext x y hh : 1
  have z := congrArg (fun f => f.app x y (by rw [zero_add]; exact hh)) t
  rw [Sat.comp_app (y := x) _ _ (by simp) hh] at z
  exact z.trans (kill.eq_zero _ hh)
end Holster
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
