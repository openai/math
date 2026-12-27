module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Cellular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameTransfer

@[expose] public section
noncomputable section

/-!
# Recover: Flat recovery, inertia and tiny widths
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace WidthVol

variable {I : Type} [Finite I] {b : ℝ} {u v z : I → ℝ}

lemma vol_mono (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ v) : vol b u ≤ vol b v := by
  cases nonempty_fintype I
  simp only [vol, finprod_eq_prod_of_fintype]
  exact Finset.prod_le_prod₀ (fun _ _ => div_nonneg (hu _) hb)
    (fun _ _ => div_le_div_of_nonneg_right (h _) hb)

lemma jac_mono (hb : 0 ≤ b) (hu : 0 ≤ u) {i : I} (h : ∀ k, k ≠ i → u k ≤ v k) :
    jac b u i ≤ jac b v i := by
  classical
  apply vol_mono hb
  · intro k; by_cases g : k = i
    · simp [g]
    · simpa [g] using hu k
  intro k; by_cases g : k = i
  · simp [g]
  · simpa [g] using h k g

lemma spect_mono (hb : 0 ≤ b) (hu : 0 ≤ u) {i j : I}
    (h : ∀ k, k ≠ i → k ≠ j → u k ≤ v k) :
    spect b u i j ≤ spect b v i j := by
  classical
  apply jac_mono hb
  · intro k; by_cases g : k = j
    · simp [g]
    · simpa [g] using hu k
  intro k ki; by_cases g : k = j
  · simp [g]
  · simpa [g] using h k ki g

lemma vol_sub_le (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u ≤ v)
    (k : v ≤ z) {δ : ℝ} (d : ∀ i, v i - u i ≤ δ) :
    vol b v - vol b u ≤ δ * ∑ᶠ i, jac b z i := by
  classical
  cases nonempty_fintype I
  rw [finsum_eq_sum_of_fintype]
  let w (s : Finset I) (i : I) := if i ∈ s then v i else u i
  have hw (s) : 0 ≤ w s := by
    intro i
    unfold w
    split
    · exact (hu.trans h) i
    · exact hu i
  have kz (s) : w s ≤ z := by
    intro i
    unfold w
    split
    · exact k i
    · exact (h.trans k) i
  suffices f : ∀ s, vol b (w s) - vol b u ≤ δ * ∑ i ∈ s, jac b z i by
    simpa [show w Finset.univ = v by ext; simp [w]] using f Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [show w ∅ = u by ext; simp [w]]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,mul_add,← sub_add_sub_cancel _ (vol b (w s))]
    refine add_le_add ?_ ih
    rw [one_axis _ _ i, one_axis _ (w s) i,
      jac_congr _ (w' := w s) (fun _ g => by simp [w,g]), ← sub_mul]
    exact mul_le_mul (by simpa [w,hi] using d i)
      (jac_mono hb (hw s) (fun _ _ => kz s _))
      (jac_nonneg hb (hw s) i)
      ((sub_nonneg.mpr (h i)).trans (d i))

end WidthVol
namespace Widen
open Log

-- uniform hypotheses on widening fields

open Twist WidthVol
variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}
variable {B : Type*} [Category* B] [Abelian B]
variable {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.flats B}

attribute [local instance] Abelian.hasFiniteBiproducts
open Dry Port

variable {D : w.flats} {n : ℤ}

namespace Dies

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma axis [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {B : Type*} [Category* B] [Abelian B]
    {X : ChDiagram w.flats B} {D : w.flats} {n : ℤ}
    (cr : Chinese X) (i : I) {t : w.widths} (ht : 0 ≤ t)
    (single : ∀ E : w.flats, (∀ k, k ≠ i → E.width k = D.width k) →
      E.width i = D.width i + t → Dies X E n)
    (both : ∀ E : w.flats, (∀ k, k ≠ i → E.width k = D.width k) →
      E.width i = D.width i + t + t → Dies X E (n-1)) :
    Dies X D n := by
  obtain ⟨a⟩ : Nonempty (Atlas w.poles) := PoleSite.atlas_exists
  let u : Cut w.widths := ⟨t,ht⟩
  refine recover (cr i (a.apart_cut u u))
    (single _ (fun k h => by simp [h]) (by simp [u]))
    (single _ (fun k h => by simp [h]) (by simp [u]))
    (both _ (fun k h => by simp [h]) (by simp [u]))

lemma recover_high (cr : Chinese X) (v : I → w.widths) (R : Set I)
    (off : ∀ k, k ∉ R → v k ≤ D.width k)
    (high : ∀ E : w.flats, v ≤ E.width → |E.width - v| ≤ |D.width - v| →
      ∀ m : ℤ, n - R.ncard ≤ m → m ≤ n → Dies X E m) :
    Dies X D n := by
  induction R, Set.toFinite R using Set.Finite.induction_on generalizing D n with
  | empty => exact high D (fun k => off k (by simp)) le_rfl n (by simp) le_rfl
  | @insert i R hi _ ih =>
    let z := D.width i - v i
    have step (E : w.flats) (e : ∀ k, k ≠ i → E.width k = D.width k)
        (p : 0 ≤ E.width i - v i) (q : E.width i - v i ≤ |z|)
        (m : ℤ) (lo : n - 1 ≤ m) (up : m ≤ n) :
        Dies X E m := by
      have bound : |E.width - v| ≤ |D.width - v| := by
        intro k
        by_cases g : k = i
        · simpa [g,abs_of_nonneg p] using q
        · simp [e _ g]
      apply ih
      · intro k hk
        by_cases g : k = i
        · subst k; exact sub_nonneg.mp p
        · rw [e _ g]; exact off _ (by simp [g,hk])
      · intro G hG kG l g h
        exact high _ hG (kG.trans bound) l
          (by rw [Set.ncard_insert_of_notMem hi]; omega) (h.trans up)
    have add : D.width i + z⁻ - v i = z⁺ := by
      rw [add_sub_right_comm]
      exact (sub_eq_iff_eq_add.mp (posPart_sub_negPart z)).symm
    apply axis cr i (negPart_nonneg z)
    · intro E e g
      exact step _ e (by rw [g,add]; exact posPart_nonneg _)
        (by rw [g, add, ← posPart_add_negPart]
            exact le_add_of_nonneg_right (negPart_nonneg _)) _ (by omega) le_rfl
    · intro E e g
      have b : E.width i - v i = |z| := by
        rw [g, add_sub_right_comm, add, posPart_add_negPart]
      exact step _ e (by rw [b]; exact abs_nonneg _) b.le _ le_rfl (by omega)

lemma recover_zero (cr : Chinese X) (v : I → w.widths)
    (high : ∀ E : w.flats, v ≤ E.width → |E.width - v| ≤ |D.width - v| →
      Blank X E) :
    Blank X D :=
  fun _ => recover_high cr v Set.univ (by simp) (fun _ a b _ _ _ => high _ a b _)

end Dies

namespace Flat

variable (h : Flat w F X)
include h

lemma quiet (s : w.Small (w.volume |D.width|)) :
    Blank X D := by
  apply Dies.recover_zero h.cr 0
  intro E e b
  simp only [sub_zero, abs_of_nonneg e] at b
  exact h.small e (s.le (fun x => vol_mono hr (fun i => e i x) (fun i => b i x)))

lemma mute (i : I) (g : D.width i = 0) :
    Blank X D := by
  apply h.quiet
  refine w.small_zero.le (fun x => ?_)
  rw [volume,one_axis _ _ i]; simp [sample,g]

omit h [F.Additive] in
lemma above [F.Additive]
    {X : ChDiagram w.flats B} {D : w.flats} (h : Flat w F X)
    (U : Set I) (up : ∀ k ∈ U, 0 ≤ D.width k)
    (n : ℤ) (hn : Nat.card I - (U.ncard : ℤ) < n) :
    Dies X D n := by
  apply Dies.recover_high h.cr 0 Uᶜ (by simpa using up)
  intro E e _ m lo _
  rw [Set.ncard_compl,Nat.cast_sub (Set.ncard_le_card U)] at lo
  exact h.thin e m (by omega)

lemma below (U : Set I) (neg : ∀ k ∈ U, D.width k ≤ 0)
    (n : ℤ) (hn : n < U.ncard) : Dies X D n := by
  induction U, Set.toFinite U using Set.Finite.induction_on generalizing D n with
  | empty =>
    simp only [Set.ncard_empty, Nat.cast_zero] at hn
    exact Dies.recover_high h.cr 0 Set.univ (by simp)
      (fun _ e _ m _ u => h.thin e m (by omega))
  | @insert i U hi _ ih =>
    apply Dies.axis h.cr i (neg_nonneg.mpr (neg i (by simp)))
    · intro E _ g; exact h.mute i (by simpa using g) n
    · intro E e _
      refine ih (fun k hk => ?_) _ (by rw [Set.ncard_insert_of_notMem hi] at hn; omega)
      rw [e k (by rintro rfl; contradiction)]
      exact neg _ (by simp [hk])

lemma inertia : Inertia 0 0 X where
  lower {D U} k := Dies.lower.mp
    (h.below U (fun i hi => by simpa using (Dry.null _).bigOn_iff.mp k i hi))
  upper {D U} k := Dies.upper.mp (h.above U ((Dry.null _).bigOn_iff.mp k))

omit h [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma slot_cr [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {B : Type*} [Category* B] [Abelian B] {F : w.Near ⥤ B} [F.Additive]
    {X : ChDiagram w.flats B} (h : Flat w F X) (ps : List (Cut w.flats)) : Chinese (KSlot X ps) :=
  fun i _ _ hp => slot_acyclic (h.cr i hp) _

lemma lower_cut (p : Cut w.flats) (n : ℤ) (hn : n < 0) :
    Dies (KSlot X [p]) D n :=
  Dies.recover_high (h.slot_cr _) p.val.width Set.univ (by simp)
    (fun _ e _ m _ u => h.thin_cut p (by simpa using e) m (by omega))

end Flat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter

namespace Port

variable (w)

def fine (n : ℕ) : w.widths :=
  ⟨w.eps n, Lin.exp ((Lin.refl w.u).const_mul _)⟩

lemma fine_pos (n : ℕ) (x : ι) : 0 < w.fine n x := w.eps_pos n x

lemma fine_nonneg (n : ℕ) : 0 ≤ w.fine n :=
  fun x => (w.fine_pos n x).le

abbrev pad (t : ℝ) : I → w.widths :=
  fun _ => Ctrl.const w.u t

def Tiny (n : ℕ) (v : I → w.widths) : Prop :=
  ∀ i, v i ≤ w.fine n

lemma cost_bound (z : I → w.widths) :
    ExpLin w.u (fun x => ∑ᶠ i, jac (mass r) (w.sample z x) i) := by
  classical
  cases nonempty_fintype I
  simp only [finsum_eq_sum_of_fintype]
  suffices g : ∀ s : Finset I, ExpLin w.u
    (fun x => ∑ i ∈ s, jac (mass r) (w.sample z x) i) from g Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using ExpLin.const w.u 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ExpLin.add (f := fun x => jac (mass r) (w.sample z x) i) ?_ ih
    have := w.spect_bound z i i
    exact this.congr (fun _ => by simp [spectator,spect,jac])

end Port

lemma Flat.tiny (h : Flat w F X) (v : I → w.widths) :
    ∀ᶠ n in atTop, ∀ (p : Cut w.flats), w.Tiny n p.val.width →
      ∀ D, |D.width| ≤ v → Blank (KSlot X [p]) D := by
  let z := v + w.pad 2
  filter_upwards [w.small_eps (w.cost_bound z)] with n hz p hp D d
  apply Dies.recover_zero (h.slot_cr _) p.val.width
  intro E e b
  have ep : 0 ≤ (E - p.val).width := by simpa using e
  refine h.small_cut p ep (hz.le (fun x => ?_))
  refine vol_sub_le hr (fun i => ep i x)
    (fun i => width_mono (backStep E p).le i x) (fun i => ?_) (fun i => ?_)
  · have k := b i x
    have l := d i x
    have m := width_nonneg p.property i x
    have t := (hp i x).trans (w.eps_le_one n x)
    simp only [Pi.abs_apply,Pi.sub_apply] at k l
    change |E.width i x - p.val.width i x| ≤ |D.width i x - p.val.width i x| at k
    change |D.width i x| ≤ v i x at l
    change 0 ≤ p.val.width i x at m
    change E.width i x ≤ v i x + 2
    rw [abs_le] at l
    rw [abs_le] at k
    cases le_total (D.width i x - p.val.width i x) 0 with
    | inl a => rw [abs_of_nonpos a] at k; linarith
    | inr a => rw [abs_of_nonneg a] at k; linarith
  · simpa [sample] using! hp i x

end Widen
end BSD.P2

/-!
# Adjust: Adjustment of the widths in a flat contact
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open Twist WidthVol
open scoped List

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}
variable {B : Type*} [Category* B] [Abelian B]
variable {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.flats B}

attribute [local instance] Abelian.hasFiniteBiproducts
open Dry Port

namespace Flat

def Slides (X : ChDiagram w.flats B) (ps : List (Cut w.flats)) (i : I) : Prop :=
  ∀ (D : w.flats) (y : w.widths), ∃ E : w.flats, E.width i = y ∧
    (∀ k, k ≠ i → E.width k = D.width k) ∧
    ∀ n, Dies (KSlot X ps) E n → Dies (KSlot X ps) D n

variable {ps : List (Cut w.flats)} {i j : I}

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma Slides.make [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {B : Type*} [Category* B] [Abelian B]
    {X : ChDiagram w.flats B} {ps : List (Cut w.flats)} {i : I}
    (hyp : ∀ (D : w.flats) (t : w.widths), 0 ≤ t →
    ∃ p : Cut w.poles, mass p.val = t ∧ ∀ E, (∀ k, k ≠ i → E.width k = D.width k) →
      Blank (KSlot X (unaryCut i p :: ps)) E) :
    Slides X ps i := by
  intro D y
  let z := D.width i ⊔ y
  obtain ⟨p,a,b⟩ := hyp D (z - D.width i) (sub_nonneg.mpr le_sup_left)
  obtain ⟨q,c,f⟩ := hyp D (z - y) (sub_nonneg.mpr le_sup_right)
  let M := D + (unaryCut i p).val
  have e (k) (g : k ≠ i) : M.width k = D.width k := by simp [M,g]
  exact ⟨M - (unaryCut i q).val, by simp [M,a,c],
    fun k g => by simp [g,e k g],fun _ u =>
    ((slotLES X ps _).thru rfl (b M e) _).mpr
      (((slotLES X ps _).thru (sub_add_cancel ..) (f M e) _).mp u)⟩

variable (h : Flat w F X)
include h

omit h [F.Additive] in
lemma slides_mark [F.Additive]
    {X : ChDiagram w.flats B} {ps : List (Cut w.flats)} {i : I} (h : Flat w F X)
    {q : Cut w.poles} (hq : unaryCut i q ∈ ps) :
    Slides X ps i :=
  .make (fun _ _ ht => by
    obtain ⟨p,k,g,a⟩ := PoleSite.fresh q.property ht
    refine ⟨⟨p,k⟩,a,fun E _ => Blank.iff.mpr ?_⟩
    have b : SlotAcyclic X [unaryCut i ⟨p,k⟩,unaryCut i q] := h.cr i (Apart.symm g)
    exact b.subperm ((List.subperm_cons _).mpr (List.singleton_subperm_iff.mpr hq)) E)

variable {s t : Cut w.flats}

lemma slides_slant (ij : i ≠ j) (sl : w.Slant i j (liftCut s) (liftCut t)) :
    Slides X [s,t] i := by
  apply Slides.make
  intro D y hy
  obtain ⟨n,mrg⟩ := (w.margin_eps i j y |D.width|).exists
  obtain ⟨p,a,tw⟩ := exists_twin ij (w.eps_pos n) (w.eps_inv n) hy sl
  refine ⟨p,a,fun E e l => ?_⟩
  have perm : [unaryCut i p,s,t] ~ [s,t,unaryCut i p] :=
    List.perm_append_comm (l₁ := [_])
  apply (Dies.perm perm).mpr
  let v : I → w.widths := t.val.width + s.val.width + (unaryCut (S := w.dry) i p).val.width
  have hv : 0 ≤ v :=
    add_nonneg (add_nonneg (width_nonneg t.property) (width_nonneg s.property))
      (width_nonneg (unaryCut i p).property)
  have vz (k) (ki : k ≠ i) (kj : k ≠ j) : v k = 0 := by
    obtain ⟨s',t'⟩ := sl.rises ij
    have u : s.val.width k = 0 := by
      simpa only [coe_liftCut,liftTwist_width] using s'.width k ki kj
    have w' : t.val.width k = 0 := by
      simpa only [coe_liftCut,liftTwist_width] using t'.width k ki kj
    simp [v,ki,u,w']
  refine Dies.recover_zero (h.slot_cr _) v (fun H high b => ?_) (D := E) l
  refine h.high_triple ij sl tw ?_ ?_
  · rw [a]
    apply Small.le mrg
    intro x
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (spect_mono hr (fun k => (hv.trans high) k x) ?_) (hy x)) (w.eps_pos n x).le
    intro k ki kj
    have t := b k
    rw [abs_of_nonneg (sub_nonneg.mpr high)] at t
    simp only [Pi.sub_apply,Pi.abs_apply,vz k ki kj,e k ki,sub_zero] at t
    exact t x
  · rw [width_sub,width_sub,width_sub,sub_sub,sub_sub,← add_assoc]
    exact sub_nonneg.mpr high

lemma slides_cut (ij : i ≠ j) (s : Cut w.dry) (p : Cut w.poles) :
    Slides X [seamCut i j s, unaryCut i p] j := by
  apply h.slides_slant ij.symm
  rw [← seamCut_rev j i s,liftCut_pair,liftCut_unary]
  exact .seam ((revCut s).val.prop) p

lemma slides_disjoint (ij : i ≠ j) (s t : Cut w.dry) (a : apart s.val t.val) :
    Slides X [seamCut i j s, seamCut i j t] i := by
  apply h.slides_slant ij
  rw [liftCut_pair,liftCut_pair]
  exact .disjoint s.val.prop t.val.prop a

lemma dies_pair (ij : i ≠ j) (l : Slides X [s,t] i) (r' : Slides X [s,t] j)
    (D : w.flats) (n : ℤ)
    (mid : ∀ E : w.flats,
      E.width i = s.val.width i + t.val.width i → E.width j = 0 →
      (∀ k, k ≠ i → k ≠ j → E.width k = D.width k) →
      Dies X (E - s.val) (n+1) ∧ Dies X (E - t.val) (n+1)) :
    Dies (KSlot X [s,t]) D n := by
  obtain ⟨H,a,b,k⟩ := l D (s.val.width i + t.val.width i)
  obtain ⟨E,g,f,u⟩ := r' H 0
  have e := (f i ij).trans a
  have z : (E - s.val - t.val).width i = 0 := by simp [e]
  have y := mid E e g (fun _ p q => (f _ q).trans (b _ p))
  exact k n (u n (Dies.pair y.2 y.1 (h.mute _ g _) (h.mute _ z _)))

lemma mid_bound {E : w.flats} (f : 0 ≤ E.width i) (g : E.width j ≤ 0)
    (n : ℤ) (k : n < 0 ∨ Nat.card I - 2 < n) :
    Dies X E (n+1) := by
  rcases k with k|k
  · exact h.below {j} (by simpa) _ (by simp; omega)
  · exact h.above {i} (by simpa) _ (by simp; omega)

lemma pair_bound (ij : i ≠ j) (l : Slides X [s,t] i) (r' : Slides X [s,t] j)
    (D : w.flats) (n : ℤ) (k : n < 0 ∨ Nat.card I - 2 < n) :
    Dies (KSlot X [s,t]) D n := by
  apply h.dies_pair ij l r'
  intro E f g _
  have u := width_nonneg s.property
  have v := width_nonneg t.property
  exact ⟨h.mid_bound (i:=i) (j:=j) (by simpa [f] using v i) (by simpa [g] using u j) n k,
    h.mid_bound (i:=i) (j:=j) (by simpa [f] using u i) (by simpa [g] using v j) n k⟩

lemma dies_contact (k : Contact s t)
    (n : ℤ) (r' : n < 0 ∨ Nat.card I - 2 < n) (D : w.flats) :
    Dies (KSlot X [s,t]) D n := by
  cases k with
  | unary ij p q =>
    exact h.pair_bound ij (h.slides_mark (q:=p) (by simp)) (h.slides_mark (q:=q) (by simp)) D n r'
  | seam ij s p =>
    exact h.pair_bound ij (h.slides_mark (q:=p) (by simp)) (h.slides_cut ij s p) D n r'
  | @separated i j ij s t k =>
    obtain ⟨_,_,_,_,sa,tb,d⟩ := k
    let a : Cut w.dry := ⟨_,s.property.trans sa⟩
    let b : Cut w.dry := ⟨_,t.property.trans tb⟩
    have l := h.slides_disjoint ij a b d
    have f := h.slides_disjoint ij.symm (revCut a) (revCut b) (SeamSite.apart_rev d)
    rw [seamCut_rev,seamCut_rev] at f
    apply Dies.shrink (p := seamCut i j a) _ (pair_mono i j sa)
    intro E
    apply (Dies.perm (.swap ..)).mp
    exact Dies.shrink (fun H => (Dies.perm (.swap ..)).mp (h.pair_bound ij l f H n r'))
      (pair_mono i j tb) E

lemma upper_cut (k : OneCut s) (n : ℤ) (r' : Nat.card I - 1 < n) (D : w.flats) :
    Dies (KSlot X [s]) D n := by
  have aux (i : I) (p : Cut w.poles) (dp : 0 ≤ D.width i + mass p.val)
      (ac : ∀ E, Dies (KSlot X [s, unaryCut i p]) E (n-1)) :
      Dies (KSlot X [s]) D n := by
    apply (slotLES X [s] (unaryCut i p)).start rfl _
      ((Dies.perm (.swap ..)).mp (ac _))
    exact (oneLES X s).tail (sub_add_cancel ..)
      (h.above ∅ (by simp) _ (by simp; omega))
      (h.above {i} (by simpa) _ (by simpa using r'))
  cases k with
  | unary i p =>
    obtain ⟨q,e,g,a⟩ := PoleSite.fresh p.property (negPart_nonneg (D.width i))
    apply aux i ⟨q,e⟩
    · rw [show mass _ = _ from a]
      exact neg_le_iff_add_nonneg'.mp le_sup_left
    · exact fun E => Dies.iff.mpr (h.cr i g E _)
  | @seam i j ij s =>
    obtain ⟨a⟩ : Nonempty (Atlas w.poles) := PoleSite.atlas_exists
    apply aux i (a.cut true ⟨_,negPart_nonneg (D.width i)⟩)
    · simpa using neg_le_iff_add_nonneg'.mp (show -D.width i ≤ (D.width i)⁻ from le_sup_left)
    · exact h.dies_contact (.seam ij ..) _ (.inr (by omega))

lemma frame : IsFrame 0 0 ⊥ X where
  toInertia := h.inertia
  cr := h.cr
  single k := ⟨fun _ => Dies.lower.mp (fun n => h.lower_cut _ n),
    fun D => Dies.upper.mp (fun n hn => h.upper_cut k n (by simpa using hn) D)⟩
  contact k := ⟨fun D => Dies.lower.mp (fun n hn => h.dies_contact k n (.inl hn) D),
    fun D => Dies.upper.mp (fun n hn => h.dies_contact k n (.inr (by simpa using hn)) D)⟩
  pair h := h.elim
  guard h := h.elim

lemma pair_tiny (ij : i ≠ j) (D : w.flats) (p : Cut w.poles) :
    ∀ᶠ n in Filter.atTop, ∀ s : Cut w.dry, mass (rev s.val) ≤ w.fine n →
      Blank (KSlot X [seamCut i j s, unaryCut i p]) D := by
  filter_upwards [w.margin_eps i j (mass p.val) |D.width|] with n m s g l
  apply h.dies_pair ij (h.slides_mark (q:=p) (by simp)) (h.slides_cut ij s p)
  intro E f e v
  refine ⟨h.quiet ?_ _, h.mute j (by simp [e,ij.symm]) _⟩
  apply Small.le m
  intro x
  let A := E - (seamCut i j s).val
  have ai : |A.width| i = mass p.val := by
    simp only [A,width_sub,Pi.abs_apply,Pi.sub_apply,f,add_sub_cancel_left,
      coe_unaryCut]
    simp [abs_of_nonneg (map_nonneg mass p.property)]
  have aj : |A.width| j = mass (rev s.val) := by
    simp [A,e,ij,abs_of_nonneg (map_nonneg mass (map_nonneg rev s.property))]
  have u : w.sample |A.width| x i = mass p.val x := by rw [sample,ai]
  have z : w.sample |A.width| x j ≤ w.eps n x := by rw [sample,aj]; exact g x
  change w.volume |A.width| x ≤ _
  rw [volume, one_axis _ _ i, u,two_axis _ ij, mul_left_comm,
    spect_congr _ (w' := w.sample |D.width| x)
      (fun _ a b => by simp [A,sample,a,b,v _ a b])]
  exact mul_le_mul_of_nonneg_right z (mul_nonneg (map_nonneg mass p.property x)
    (spect_nonneg hr (fun k => abs_nonneg (D.width k x)) _ _))

end Flat
end Widen
end BSD.P2

/-!
# Candidate: Bar-extension candidates
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open Twist
open scoped List

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}
variable {B : Type*} [Category* B] [Abelian B]
variable {F : w.Near ⥤ B} [F.Additive] {X : ChDiagram w.twists B}

attribute [local instance] Abelian.hasFiniteBiproducts
open Dry Port

namespace Port
variable (w)

/-- Incidence hypothesis at sufficiently high twists in every sample. -/
def high (a b g : Cut w.twists) : Prop :=
  ∀ x j, (S.view (w.k x) j).High (evalDrop a x) (evalDrop b x) (evalDrop g x)

def dryRule (a b g : Cut w.flats) : Prop :=
  Contact a b ∧ w.high (liftCut a) (liftCut b) (liftCut g)

end Port

variable (w F X) in
/-- A calculating diagram, extended by derived left Kan. -/
structure Candidate : Prop where
  flat : Flat w F (w.res X)
  cell : Cellular Twist.Null X
  guards : IsFrame 0 0 w.dryRule (w.res X)

lemma Dies.at_iso {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {X : ChDiagram T B} {Y : ChDiagram U B} {t : T} {u : U} {n : ℤ}
    (e : X.obj t ≅ Y.obj u) :
    Dies X t n ↔ Dies Y u n :=
  Dies.iff.trans ((exactAt_iff_of_quasiIsoAt e.hom n).trans Dies.iff.symm)

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma transfer [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {B : Type*} [Category* B] [Abelian B]
    {X : ChDiagram w.twists B} {D : w.twists} (hD : D.Null) (ps : List (Cut w.flats)) (n : ℤ) :
    Dies (KSlot (w.res X) ps) (ofNull hD) n ↔
      Dies (KSlot X (ps.map liftCut)) D n :=
  Dies.at_iso ((KSlot.precomp w.slope X ps).app (ofNull hD))

omit [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma width_ofNull [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {D : w.twists} (d : D.Null) : (ofNull d).width = D.width :=
  (Dry.liftTwist_width (ofNull d)).symm.trans (congrArg _ (Dry.liftTwist_ofNull _))

namespace Candidate

variable (h : Candidate w F X)
include h

omit h [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] in
lemma mid_guard [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {B : Type*} [Category* B] [Abelian B] {F : w.Near ⥤ B} [F.Additive]
    {X : ChDiagram w.twists B} (h : Candidate w F X) {ps : List (Cut w.flats)} {a b g : Cut w.flats}
    (u : w.dryRule a b g) (s : [a,b] <+~ ps)
    {D : w.twists} (nD : D.Null) (i : ℤ) :
    (cohom (KSlot X (ps.map liftCut)) i).map (stepR D (liftCut g)) = 0 := by
  obtain ⟨D,rfl⟩ := (Dry.range D).mpr nD
  exact (KSlot.zero_precomp w.slope X ps D g i).mp
    (h.guards.guard_extend u s _ _)

lemma tiny (v : I → w.widths) :
    ∀ᶠ n in Filter.atTop, ∀ a : Cut w.twists, a.val.Null → w.Tiny n a.val.width →
      ∀ D : w.twists, D.Null → |D.width| ≤ v → Blank (KSlot X [a]) D := by
  filter_upwards [h.flat.tiny v] with n k a na t D d e i
  obtain ⟨a,rfl⟩ := (range_cut a).mpr na
  rw [coe_liftCut,liftTwist_width] at t
  exact (transfer d [a] i).mp (k a t _ (by rwa [width_ofNull]) i)

lemma pair_tiny {i j : I} (ij : i ≠ j) (p : Cut w.poles) {D : w.twists} (d : D.Null) :
    ∀ᶠ n in Filter.atTop, ∀ s : Cut w.seams, s.val ∈ nulls w.seams →
      mass (rev s.val) ≤ w.fine n →
      Blank (KSlot X [seamCut i j s, unaryCut i p]) D := by
  filter_upwards [h.flat.pair_tiny ij (ofNull d) p] with n k s ns g z
  obtain ⟨s,rfl⟩ := (range_seam s).mpr ns
  have r := (transfer d _ z).mp (k s g z)
  rwa [List.map_cons,liftCut_pair] at r

lemma above {D : w.twists} (d : D.Null) (U : Set I) (up : ∀ k ∈ U, 0 ≤ D.width k)
    (n : ℤ) (hn : Nat.card I - (U.ncard : ℤ) < n) :
    Dies (KSlot X []) D n :=
  (transfer d [] n).mp (Dies.nil.mpr (h.flat.above U (by rwa [width_ofNull]) n hn))

lemma below {D : w.twists} (d : D.Null) (U : Set I) (neg : ∀ k ∈ U, D.width k ≤ 0)
    (n : ℤ) (hn : n < U.ncard) :
    Dies (KSlot X []) D n :=
  (transfer d [] n).mp (Dies.nil.mpr (h.flat.below U (by rwa [width_ofNull]) n hn))

lemma pair {a b : Cut w.flats} (k : Contact a b) {D : w.twists} (d : D.Null)
    (n : ℤ) (r' : n < 0 ∨ Nat.card I - 2 < n) :
    Dies (KSlot X [liftCut a,liftCut b]) D n :=
  (transfer d [a,b] n).mp (h.flat.dies_contact k n r' _)

lemma single {a : Cut w.flats} (k : OneCut a) {D : w.twists} (d : D.Null)
    (n : ℤ) (r' : n < 0 ∨ Nat.card I - 1 < n) :
    Dies (KSlot X [liftCut a]) D n :=
  (transfer d [a] n).mp
    (r'.elim (h.flat.lower_cut a n) (fun k' => h.flat.upper_cut k n k' _))

omit h [F.Additive] in
lemma cr_dry [F.Additive]
    {X : ChDiagram w.twists B} (h : Candidate w F X)
    (i : I) {p q : Cut w.poles} (a : apart p.val q.val)
    {D : w.twists} (d : D.Null) :
    ((KSlot X [unaryCut i p, unaryCut i q]).obj D).Acyclic :=
  Blank.iff.mp (fun n => (transfer d [unaryCut i p,unaryCut i q] n).mp
    (Blank.iff.mpr (h.flat.cr i a _) n))

end Candidate
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
