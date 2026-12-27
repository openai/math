module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Packet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Widen.Anchor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover

@[expose] public section
noncomputable section

/-!
# Bounds: Bounds at all twists
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Dry Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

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
variable {F : w.Near ⥤ AddCommGrpCat.{u}} [F.Additive]
  {X : ChDiagram w.twists AddCommGrpCat.{u}}
variable {D : w.twists} {a b : Cut w.twists} {ps : List (Cut w.twists)}
variable {i j : I}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Port
lemma pay {s : SeamTuple I w.seams} {U : Set I} {v : I → w.widths}
    (t : s.Fits U v) (n : ℕ) :
    ∃ b, s.Fits Set.univ b ∧ ∀ i ∈ U, b i ≤ v i + w.fine n := by
  let k : ℝ := Nat.card I + 1
  have k0 : 0 < k := by unfold k; positivity
  let ε : w.widths := ⟨_, (w.fine n).expLin.mul (ExpLin.const _ k⁻¹)⟩
  have pos x : 0 < ε x := mul_pos (w.fine_pos n x) (inv_pos.mpr k0)
  have inv : ExpLin w.u (fun x => (ε x)⁻¹) :=
    ((ExpLin.const _ k).mul (w.eps_inv n)).congr (fun x => by
      change _ = (_ * k⁻¹)⁻¹; rw [mul_inv_rev,inv_inv]; rfl)
  have le : Nat.card I • ε ≤ w.fine n := by
    intro x
    rw [Ctrl.nsmul_apply,nsmul_eq_mul]
    change _ * (_ * k⁻¹) ≤ _
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ k0, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (w.fine_pos n x).le
  obtain ⟨_,c,l⟩ := t.enlarge ε (fun x => (pos x).le)
    (fun _ _ _ _ => Ctrl.exists_allowance_le _ pos inv)
  exact ⟨_,c.fits,fun i hi => (l i hi).trans (add_le_add le_rfl le)⟩

end Port

namespace Candidate
variable (h : Candidate w F X)
include h

lemma infinitesimal (D : w.twists) :
    ∀ᶠ n in atTop, ∀ a : Cut w.twists, a.val.Null → w.Tiny n a.val.width →
      Blank (KSlot X [a]) D ∧ Blank (KSlot X [a]) (D + a.val) := by
  obtain ⟨v,bill⟩ := D.seam.exists_fits
  let u := D.width + fun _ => Ctrl.const w.u 1
  filter_upwards [h.tiny (-D.width ⊔ (u+v))] with n k a na t
  have g (E : w.twists) (b : E.seam.Fits Set.univ v) (lo : D.width ≤ E.width)
      (hi : E.width ≤ u) : Blank (KSlot X [a]) E := by
    intro i
    refine h.shift_lower (by simp [na]) b (i+1) ?_ i (by omega)
    intro Z z l r j _
    refine k a na t Z z (sup_le ?_ ?_) j
    · exact (r.trans (add_le_add hi le_rfl)).trans le_sup_right
    · exact (neg_le_neg (lo.trans l)).trans le_sup_left
  refine ⟨g D bill le_rfl (le_add_of_nonneg_right (fun _ _ => zero_le_one)),
    g _ (bill.add_null na) ?_ ?_⟩
  · rw [width_add]; exact le_add_of_nonneg_right (width_nonneg a.prop)
  · rw [width_add]
    exact add_le_add le_rfl (fun i x => (t i x).trans (w.eps_le_one n x))

private lemma room (D : w.twists) {U : Set I} {v : I → w.widths} (t : D.seam.Fits U v) :
    ∃ (a : Cut w.twists), ∃ b, a.val.Null ∧ D.seam.Fits Set.univ b ∧
      (∀ i ∈ U, b i ≤ v i + a.val.width i) ∧
      Blank (KSlot X [a]) D ∧ Blank (KSlot X [a]) (D + a.val) := by
  obtain ⟨n,k⟩ := (h.infinitesimal D).exists
  obtain ⟨b,f,l⟩ := pay t n
  obtain ⟨p,_,e⟩ := w.band (w.fine n) (fun x => (w.fine_pos n x).le)
  let a : Cut w.twists := ⟨rectangle (fun _ => p.val), rectangle_nonneg (fun _ => p.prop)⟩
  have y (i) : a.val.width i = w.fine n := (width_rectangle ..).trans e
  have d : a.val.Null := .rectangle _
  exact ⟨a,b,d,f,fun i hi => by rw [y]; exact l i hi,k a d (fun i => (y i).le)⟩

lemma inertia : Inertia 0 0 X where
  lower {D U} t := by
    have t := t.fits
    rw [seam_neg, SeamTuple.Fits.neg_iff, sub_zero, width_neg] at t
    obtain ⟨a,b,na,bill,l,z,_⟩ := h.room D t
    have f : (D - a.val).seam.Fits Set.univ b := by
      rw [seam_sub,sub_eq_add_neg]
      exact bill.add_null (SeamTuple.Null.neg na)
    rw [← Dies.lower]
    intro n hn
    refine ((oneLES X a).thru (sub_add_cancel ..) z n).mp (Dies.nil.mp
        (h.shift_lower w.clear_nil f _ ?_ n hn))
    intro E e _ hi
    rw [width_sub] at hi
    exact h.below e U (fun i hi' => (hi i).trans <| by
      rw [Pi.add_apply,Pi.sub_apply,← le_sub_iff_add_le', zero_sub, neg_sub,
        sub_eq_add_neg,add_comm]
      exact l i hi')
  upper {D U} t := by
    have t := t.fits
    rw [sub_zero] at t
    obtain ⟨a,b,na,bill,l,_,z⟩ := h.room D t
    have f : (D + a.val).seam.Fits Set.univ b := bill.add_null na
    rw [← Dies.upper]
    intro n hn
    refine ((oneLES X a).thru rfl z n).mpr (Dies.nil.mp
        (h.shift_upper w.clear_nil f _ ?_ n hn))
    intro E e lo _
    rw [width_add] at lo
    exact h.above e U (fun i hi => (sub_nonneg.mpr (l i hi)).trans (lo i))

omit h in
private lemma shrink
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {X : ChDiagram w.twists AddCommGrpCat.{u}} {a b : Cut w.twists}
    {ps : List (Cut w.twists)}
    (t : Expected X (a::ps)) (l : b ≤ a) : Expected X (b::ps) where
  ge _ := Dies.lower.mp (fun _ hi => Dies.shrink (fun _ => Dies.lower.mpr (t.ge _) _ hi) l _)
  le _ := Dies.upper.mp (fun _ hi => Dies.shrink (fun _ => Dies.upper.mpr (t.le _) _ hi) l _)

private lemma expected (np : w.Clear ps)
    (old : ∀ D : w.twists, D.Null → ∀ n, (n < 0 ∨ Nat.card I - (ps.length : ℤ) < n) →
      Dies (KSlot X ps) D n) :
    Expected X ps where
  ge D :=
    let ⟨_,f⟩ := D.seam.exists_fits
    Dies.lower.mp (h.shift_lower np f 0 (fun _ d _ _ _ k => old _ d _ (.inl k)))
  le D :=
    let ⟨_,f⟩ := D.seam.exists_fits
    Dies.upper.mp (h.shift_upper np f _ (fun _ d _ _ _ k => old _ d _ (.inr k)))

lemma bridge_expected (ij : i ≠ j) (k : w.Bridge i j a b) :
    Expected X [a,b] := by
  apply h.expected (k.clear ij)
  obtain ⟨_,_,c,rfl,rfl⟩ := k.dry ij
  exact fun _ => h.pair c

end Candidate

lemma dry_ge
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    (s : Cut w.seams) : ∃ t : Cut w.seams, t.val ∈ nulls w.seams ∧ s ≤ t := by
  obtain ⟨_,n,l⟩ := SeamSite.exists_null_ge s.val
  exact ⟨⟨_,s.prop.trans l⟩,n,l⟩

lemma dry_ge2
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {s t : Cut w.seams} (k : Separated s.val t.val) :
    ∃ u v : Cut w.seams, u.val ∈ nulls w.seams ∧ v.val ∈ nulls w.seams ∧
      apart u.val v.val ∧ s ≤ u ∧ t ≤ v := by
  obtain ⟨_,n,_,m,l,l',a⟩ := k
  exact ⟨⟨_,s.prop.trans l⟩, ⟨_,t.prop.trans l'⟩, n,m,a,l,l'⟩

lemma seam_mono
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {s t : Cut w.seams} (i j : I) (l : s ≤ t) :
    seamCut (P := w.poles) i j s ≤ seamCut i j t :=
  pair_mono i j (show s.val ≤ t.val from l)

namespace Candidate
variable (h : Candidate w F X)
include h

lemma contact (k : Contact a b) : Expected X [a,b] := by
  cases k with
  | unary ij => exact h.bridge_expected ij (.unary ..)
  | seam ij s p =>
    obtain ⟨_,n,l⟩ := dry_ge s
    exact shrink (h.bridge_expected ij (.side n p)) (seam_mono _ _ l)
  | separated ij sep =>
    obtain ⟨_,_,n,m,ap,l,l'⟩ := dry_ge2 sep
    have t := shrink (h.bridge_expected ij (.both n m ap)) (seam_mono _ _ l)
    exact (shrink (t.perm (.swap ..)) (seam_mono _ _ l')).perm (.swap ..)

lemma pure_cut (k : OneCut a) : Expected X [a] := by
  have g (c : Cut w.flats) (p : OneCut c) : Expected X [liftCut c] :=
    h.expected (clear_cons.mpr ⟨liftTwist_null _,w.clear_nil⟩) (fun _ => h.single p)
  cases k with
  | unary i q => exact g _ (.unary i q)
  | seam ij s =>
    obtain ⟨t,n,l⟩ := dry_ge s
    obtain ⟨_,rfl⟩ := (range_seam t).mpr n
    refine shrink ?_ (seam_mono _ _ l)
    rw [← liftCut_pair]
    exact g _ (.seam ij _)

lemma minimal : IsFrame 0 0 ⊥ X where
  toInertia := h.inertia
  cr := h.chinese
  single := h.pure_cut
  contact := h.contact
  pair := False.elim
  guard := False.elim

end Candidate
end Widen
end BSD.P2

/-!
# Generation: Generation by packet changes
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Dry Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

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
variable {F : w.Near ⥤ AddCommGrpCat.{u}} [F.Additive]
  {X : ChDiagram w.twists AddCommGrpCat.{u}}
variable {D : w.twists} {a b : Cut w.twists} {ps : List (Cut w.twists)}
variable {i j : I}
namespace Port
variable (w)

def atlas : Atlas w.poles := Classical.choice inferInstance

abbrev ray := w.atlas.rays I w.seams

end Port

namespace Candidate

variable (h : Candidate w F X)
include h

lemma sound : w.ray.Sound X := h.minimal.sound w.atlas

variable {Y : w.twists ⥤ AddCommGrpCat.{u}} (φ : H0 X ⟶ Y)

/-- At a fixed pair, it suffices to vanish on increases from one
specified packet offset. -/
lemma kill (pb : w.ray.Pullbacks Y) (ij : i ≠ j) (α : w.seams) (D : w.twists)
    (off : ∀ E : w.twists, E.seam = D.seam → ∀ s : Cut w.seams,
      s.val - α ∈ nulls w.seams →
      (H0 X).map (backStep E (seamCut i j s)) ≫ φ.app E = 0) :
    φ.app D = 0 := by
  obtain ⟨q,hq⟩ := SeamSite.switch α
  let a (e) : Cut w.twists := seamCut i j ⟨_,hq.part_nonneg e⟩
  let Z := H0 (KSlot X [a false,a true])
  let p : H0 X ⟶ Z := project X _ _
  have fac (E : w.twists) (d : E.seam = D.seam) (hi : CoversBoth X (a false) (a true) E) :
      ∃ g, p.app E ≫ g = φ.app E := by
    have f (e) : (H0 X).map (backStep E (a e)) ≫ φ.app E = 0 := by
      let s : Cut w.seams := ⟨_,hq.plus_nonneg e⟩
      let l : (seamCut i j s).val ≤ (a e).val := seam_mono i j (hq.plus_le_part e)
      rw [show backStep E (a e) =
        homOfLE (sub_le_sub_left l E) ≫ backStep E (seamCut i j s) from Subsingleton.elim _ _,
        Functor.map_comp,assoc,off E d s (hq.plus_packet e),comp_zero]
    exact hi.factor _ (f false) (f true)
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  have k : w.Bridge i j (a false) (a true) :=
    .both (hq.part_null _) (hq.part_null _) hq.apart_parts
  obtain ⟨s,hs,y,hy⟩ := h.divisible_bridge ij k α (N:=0) (p.app D x)
  let c : Cut w.twists := seamCut i j s
  change Z.map (backStep D c) y = p.app D x at hy
  have high := high_cover h.sound (a false) (a true)
  obtain ⟨u,big⟩ := (w.ray.bump_eventually
    (high.and ((high_sub w.ray c.val).eventually high)) D).exists
  refine Concrete.isLimit_ext _ (pb.isLimit_bump D u) _ 0 (fun d => ?_)
  let E := D + w.ray.bump d u.val
  have hd : E.seam = D.seam := by simp [E,ray]
  obtain ⟨g,hg⟩ := fac E hd (big d).1
  let v : D ⟶ E := w.ray.bumpLeg D u d
  let v' := homOfLE (sub_le_sub_right v.le c.val)
  have : Epi (p.app (E-c.val)) := (big d).2.epi
  have z : Z.map (backStep E c) ≫ g = 0 := by
    rw [← cancel_epi (p.app (E-c.val)),comp_zero,← p.naturality_assoc,hg]
    exact off E hd s hs
  change Y.map v (φ.app D x) = Y.map v 0
  rw [map_zero,← ConcreteCategory.comp_apply, ← φ.naturality, ← hg, p.naturality_assoc,
    ConcreteCategory.comp_apply, ← hy, ← ConcreteCategory.comp_apply,← assoc,
    ← Z.map_comp, show backStep D c ≫ v = v' ≫ backStep E c from Subsingleton.elim _ _,
    Z.map_comp,assoc,z,comp_zero]
  rfl

private def Gone (s : SeamTuple I w.seams) : Prop :=
  ∀ D : w.twists, (D.seam-s).Null → φ.app D = 0

lemma generated (pb : w.ray.Pullbacks Y)
    (n : ∀ D : w.twists, D.Null → φ.app D = 0) (D) :
    φ.app D = 0 := by
  have step (s : SeamTuple I w.seams) (i j : I) (ij : i ≠ j) (α : w.seams)
      (old : Gone φ s) : Gone φ (s + SeamTuple.pair i j α) := by
    intro D d
    apply h.kill φ pb ij α D
    intro E e t k
    rw [φ.naturality,old,zero_comp]
    rw [seam_sub,e,coe_seamCut,seam_pair,
      show D.seam - SeamTuple.pair i j t.val - s =
        (D.seam - (s + SeamTuple.pair i j α)) - SeamTuple.pair i j (t.val - α) by
          rw [SeamTuple.pair_sub]; abel]
    exact d.sub (.pair i j k)
  let acts (E : w.twists) := ∀ s, Gone φ s → Gone φ (s+E.seam)
  have e : acts D := Twist.of_components acts
    (fun s k => by simpa) (fun x y f g s k => by
      rw [seam_add,← add_assoc]
      exact g _ (f _ k))
    D (fun _ _ k => by simpa) (fun _ _ ij _ k => step _ _ _ ij _ k)
  exact e 0 (fun _ d => n _ (by rwa [sub_zero] at d)) D (by simp)

variable {g : Cut w.twists}

lemma dry_guard (ij : i ≠ j) (k : w.Bridge i j a b) (ng : g.val.Null)
    (high : w.high a b g) : IsGuard X [a,b] g := by
  have nn : SlotNonneg X [a,b] := (h.bridge_expected ij k).ge
  apply guard_of_project h.sound nn
  let Y := H0 (KSlot X [a,b])
  let inc : Y ⟶ (TMap.translate g.val).functor ⋙ Y :=
    { app := fun d => Y.map (stepR d g)
      naturality := fun _ _ _ => by
        change _ = _ ≫ Y.map _
        rw [← Y.map_comp, ← Y.map_comp]
        exact congrArg Y.map (Subsingleton.elim _ _) }
  refine Eventually.of_forall (h.generated (project X a b ≫ inc)
    ((h.sound.slot nn).pullbacks.precomp (.translate _ _)) ?_)
  intro E e
  have z : inc.app E = 0 :=
    h.idle (k.clear ij) ij k (.refl _) ng high e 0
  rw [NatTrans.comp_app,z,comp_zero]

/-- Remove a packet-padding requirement on the guard. -/
lemma offset_guard (ij : i ≠ j) (k : w.Bridge i j a b)
    (α : w.seams) (z : ∀ t : Cut w.seams, t.val - α ∈ nulls w.seams →
      IsGuard X [a,b] (seamCut i j t + g)) :
    IsGuard X [a,b] g := by
  intro D n
  let Y := cohom (KSlot X [a,b]) n
  change Y.map (stepR D g) = 0
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  change Y.map (stepR D g) x = 0
  obtain ⟨t,m,y,rfl⟩ := h.divisible_bridge ij k α x
  change Y.map _ (Y.map _ y) = _
  let c : Cut w.twists := seamCut i j t
  have e : Y.map (backStep D c ≫ stepR D g) = 0 :=
    (z t m).map_eq_zero
      (show D - c.val + (c.val + g.val) ≤ D + g.val from by rw [← add_assoc,sub_add_cancel])
      _ n
  rw [← ConcreteCategory.comp_apply, ← Y.map_comp,e]
  rfl

end Candidate
end Widen
end BSD.P2

/-!
# Compact: Compact propagation
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Dry Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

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
variable {F : w.Near ⥤ AddCommGrpCat.{u}} [F.Additive]
  {X : ChDiagram w.twists AddCommGrpCat.{u}}
variable {D : w.twists} {a b : Cut w.twists} {ps : List (Cut w.twists)}
variable {i j : I}

private lemma join
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    (i j : I) (s t : Cut w.seams) :
    seamCut i j (s+t) = seamCut (P := w.poles) i j s + seamCut i j t :=
  Subtype.ext (Twist.pair_add ..)

private lemma rest
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {s t : Cut w.seams} (l : s ≤ t) : ∃ u, t = s + u :=
  ⟨⟨_,sub_nonneg.mpr (show s.val ≤ t.val from l)⟩, Subtype.ext (add_sub_cancel ..).symm⟩

namespace Candidate

variable (h : Candidate w F X)
include h

lemma pad (ij : i ≠ j) (k : w.Bridge i j a b)
    (s : Cut w.seams) {g : Cut w.twists} (ng : g.val.Null)
    (z : ∀ t : Cut w.seams, t.val ∈ nulls w.seams → s ≤ t →
      w.high a b (seamCut i j t + g)) :
    IsGuard X [a,b] (g + seamCut i j s) := by
  rw [add_comm]
  apply h.offset_guard ij k (-s.val)
  intro t nt
  have n : (t+s).val ∈ nulls w.seams := by rw [Nonneg.coe_add,← sub_neg_eq_add]; exact nt
  rw [← add_assoc, ← join]
  exact h.dry_guard ij k
    ((Twist.Null.pair i j n).add ng)
    (z _ n (show s.val ≤ _ from le_add_of_nonneg_left t.prop))

variable {s t : Cut w.seams} {p q : Cut w.poles}

lemma under (ij : i ≠ j)
    (z : ∀ g : Cut w.seams, g.val ∈ nulls w.seams → s ≤ g →
      w.high (unaryCut i p) (unaryCut j q) (seamCut i j g)) :
    IsGuard X [unaryCut i p,unaryCut j q] (seamCut i j s) := by
  rw [← zero_add (seamCut ..)]
  exact h.pad ij (.unary ..) s Twist.Null.zero (by simpa only [add_zero])

lemma beside (ij : i ≠ j)
    (z : ∀ x k, (S.view (w.k x) k).Side i j (evalCut s x) (evalCut p x) (evalCut q x)) :
    IsGuard X [seamCut i j s,unaryCut i p] (unaryCut j q) := by
  obtain ⟨_,n,l⟩ := dry_ge s
  obtain ⟨u,rfl⟩ := rest l
  have k := h.bridge_expected ij (.side n p)
  rw [join] at k
  apply (trim h.sound k.ge).mp
  rw [← join]
  apply h.pad ij (.side n p) u (by simp)
  intro g ng lg x j
  rw [evalDrop_add,evalDrop_seam,evalDrop_seam,evalDrop_unary,evalDrop_unary]
  exact z x j _ _ (n x) (ng x) (l x) (by
    change s.val x + u.val x - s.val x ≤ _
    rw [add_sub_cancel_left]
    exact lg x)

lemma edge_pair (ij : i ≠ j) (es : edge s.val) (et : edge t.val)
    (ap : apart s.val t.val) (cost : costEdges s.val t.val q.val) :
    IsGuard X [seamCut i j s,seamCut i j t] (unaryCut j q) := by
  obtain ⟨_,_,n,m,a,l,l'⟩ := dry_ge2 (Seam.separated_of_short es et ap)
  obtain ⟨u,rfl⟩ := rest l
  obtain ⟨v,rfl⟩ := rest l'
  have k := h.bridge_expected ij (.both n m a)
  rw [join,join] at k
  apply (trim_both h.sound k.ge).mp
  rw [← join, ← join, ← join]
  apply h.pad ij (.both n m a) (u+v) (by simp)
  intro g ng lg
  exact high_edges ij es et ap cost n m ng l l' a (by
    rw [Nonneg.coe_add,Nonneg.coe_add,add_sub_cancel_left,add_sub_cancel_left]
    exact lg)

lemma guard {g : Cut w.twists} (k : w.compact a b g) : IsGuard X [a,b] g := by
  rcases k with k|k
  · cases k with
    | costPin ij e cost =>
      exact h.beside ij (fun x _ => (S.guards ..).pin ij
        (Seam.Short.compact e x) (cost x))
    | costEdges ij es et ap cost => exact h.edge_pair ij es et ap cost
    | covers ij _ test =>
      apply h.under ij
      intro g ng l x j
      rw [evalDrop_seam,evalDrop_unary,evalDrop_unary]
      intro σ
      refine ⟨0,fun _ _ _ => (S.guards _ j).anchor ij (ng x) ?_ _⟩
      obtain ⟨p,q,op,oq,p0,q0,t⟩ := test x
      exact ⟨p,q,op,oq,p0,q0,t.mono (l x) le_rfl le_rfl t.left t.right⟩
    | side ij _ test =>
      exact h.beside ij (fun x _ => S.side_high _ _ ij (test x))
  · cases k with
    | @covers i j ij _ _ s e test =>
      apply h.under ij
      intro g ng l x j
      rw [evalDrop_seam,evalDrop_unary,evalDrop_unary]
      exact (S.guards _ j).bonusCovers (s := evalCut s x)
        ij (Seam.Short.compact e x) (test x) _ (ng x) (l x)
    | side ij e test =>
      exact h.beside ij (fun x _ => (S.guards ..).bonusSide ij
        (Seam.Short.compact e x) (test x))

/-- Bar bounds and propagation. -/
lemma frame : IsFrame 0 0 w.compact X :=
  { h.minimal with
    pair := by
      intro a b g k
      apply h.contact
      rcases k with k|k
      · cases k with
        | costPin ij => exact .seam ij _ _
        | costEdges ij es et ap =>
          exact .separated ij (Seam.separated_of_short es et ap)
        | covers ij => exact .unary ij _ _
        | side ij => exact .seam ij _ _
      · cases k with
        | covers ij => exact .unary ij _ _
        | side ij => exact .seam ij _ _
    guard := h.guard }

end Candidate
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
