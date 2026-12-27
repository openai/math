module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Candidate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingTail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotCone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

@[expose] public section
noncomputable section

/-!
# Torsion: Torsion on disjoint dry seams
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

namespace Port
variable (w)

def Pin (p : Cut w.poles) : Prop :=
  ∀ x, ∃ a : Pole, a.IsPin ∧ ordinary P a = p.val x

def PinAt (i : I) (a : Cut w.twists) : Prop :=
  ∃ p, w.Pin p ∧ unaryCut i p = a

def OnBand (p : Cut w.poles) : Prop :=
  ∀ q, w.Pin q → apart p.val q.val

structure Clear (ps : List (Cut w.twists)) : Prop where
  null : ∀ p ∈ ps, p.val.Null

inductive Bridge (i j : I) : Cut w.twists → Cut w.twists → Prop where
  | unary (p q : Cut w.poles) : Bridge i j (unaryCut i p) (unaryCut j q)
  | side {s : Cut w.seams} (n : s.val ∈ nulls w.seams) (p : Cut w.poles) :
      Bridge i j (seamCut i j s) (unaryCut i p)
  | both {s t : Cut w.seams} (n : s.val ∈ nulls w.seams)
      (m : t.val ∈ nulls w.seams) (apart : BSD.P2.apart s.val t.val) :
      Bridge i j (seamCut i j s) (seamCut i j t)

def Knot (i j : I) (ps : List (Cut w.twists)) : Prop :=
  ∃ s t : Cut w.seams, s.val ∈ nulls w.seams ∧ t.val ∈ nulls w.seams ∧
    apart s.val t.val ∧ [seamCut i j s, seamCut i j t] <+~ ps

lemma pinAt_zero {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I ι)
    (i : I) : w.PinAt i 0 :=
  ⟨0, fun _ => ⟨0,.zero,map_zero (ordinary P)⟩, Subtype.ext (unary_zero i)⟩

lemma band {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P}
    {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (d : w.widths) (hd : 0 ≤ d) :
    ∃ p, w.OnBand p ∧ mass p.val = d := by
  let b := ordinaryAtlas P
  let y : w.poles := ⟨_, controlled_ordinaryAtlas P false d.expLin⟩
  refine ⟨⟨y,fun x => map_nonneg (b.ray false) (hd x)⟩, ?_,
    Ctrl.ext (funext fun x => b.mass_ray false (d x))⟩
  intro q h x
  obtain ⟨a,pin,e⟩ := h x
  rw [← e]
  apply RefinesPole.apart_ordinary
  rintro (k|z)
  · left; exact (Pole.after_bandRay _ _).1 k
  · right; exact pin z

@[simp] lemma clear_nil {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I ι)
    : w.Clear [] := ⟨by simp⟩
variable {w}

lemma PinAt.null {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {a : Cut w.twists} {i : I}
    : w.PinAt i a → a.val.Null := by
  rintro ⟨_,_,rfl⟩; simp

lemma PinAt.add {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {a b : Cut w.twists} {i : I}
    : w.PinAt i a → w.PinAt i b → w.PinAt i (a+b) := by
  rintro ⟨p,h,rfl⟩ ⟨q,k,rfl⟩
  refine ⟨p+q,fun x => ?_, Subtype.ext (unary_add i p.val q.val)⟩
  obtain ⟨u,t,e⟩ := h x
  obtain ⟨v,s,f⟩ := k x
  exact ⟨_,t.add s,by rw [map_add,e,f]; rfl⟩

@[simp] lemma clear_cons {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {a : Cut w.twists} {ps : List (Cut w.twists)}
    : w.Clear (a::ps) ↔ a.val.Null ∧ w.Clear ps := by
  rw [show w.Clear (a::ps) ↔ _ from ⟨Clear.null, Clear.mk⟩,
    show w.Clear ps ↔ _ from ⟨Clear.null, Clear.mk⟩, List.forall_mem_cons]

lemma Clear.cons (h : w.Clear ps) (n : a.val.Null) : w.Clear (a::ps) :=
  clear_cons.mpr ⟨n,h⟩

lemma Bridge.dry {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {a b : Cut w.twists} {i j : I}
    (h : w.Bridge i j a b) (ij : i ≠ j) :
    ∃ c d : Cut w.flats, Contact c d ∧ liftCut c = a ∧ liftCut d = b := by
  cases h with
  | unary p q => exact ⟨_,_,.unary ij p q,rfl,rfl⟩
  | side n p => exact ⟨_,_,.seam ij (seamIn _ n) p, liftCut_pair .., rfl⟩
  | @both s t n m apart =>
    have sep : Separated (seamIn s n).val (seamIn t m).val :=
      .of_null (dry_mem _) (dry_mem _) apart
    exact ⟨_,_,.separated ij sep, liftCut_pair .., liftCut_pair ..⟩

lemma Bridge.contact {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {a b : Cut w.twists} {i j : I}
    (h : w.Bridge i j a b) (ij : i ≠ j) : Contact a b := by
  cases h with
  | unary => exact .unary ij _ _
  | side => exact .seam ij _ _
  | both n m apart => exact .separated ij (.of_null n m apart)

lemma Bridge.clear (h : w.Bridge i j a b) (ij : i ≠ j) : w.Clear [a,b] := by
  obtain ⟨_,_,_,rfl,rfl⟩ := h.dry ij
  simp only [clear_cons,coe_liftCut,liftTwist_null,clear_nil,and_self]

lemma Knot.swap {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {ps : List (Cut w.twists)} {i j : I}
    : w.Knot i j ps → w.Knot j i ps := by
  rintro ⟨s,t,n,m,a,p⟩
  refine ⟨revCut s,revCut t,rev_mem_nulls_iff.mpr n, rev_mem_nulls_iff.mpr m,
    apart_rev_iff.mpr a,?_⟩
  rwa [seamCut_rev,seamCut_rev]

lemma Knot.cons {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {ps : List (Cut w.twists)} {i j : I}
    (a) : w.Knot i j ps → w.Knot i j (a::ps) := by
  rintro ⟨_,_,n,m,u,p⟩
  exact ⟨_,_,n,m,u,p.trans (List.sublist_cons_self ..).subperm⟩

private def cutback (s : Cut w.seams) (t : ι → ℝ) : Cut w.seams :=
  ⟨⟨_, s.val.controlled.cut t⟩,fun x => Seam.cut_nonneg (s.property x) _⟩

private lemma cut_pair (ij : i ≠ j) (r : ℕ) {s t : Cut w.seams}
    (a : apart s.val t.val) :
    ∃ u v g : Cut w.seams, edge u.val ∧ edge v.val ∧ apart u.val v.val ∧
      u ≤ s ∧ v ≤ t ∧ s.val - u.val + (t.val - v.val) ≤ g.val ∧
      g.val ∈ nulls w.seams ∧ w.Tiny r (Twist.pair i j (P := w.poles) g.val).width := by
  classical
  let z := (s+t).val
  obtain ⟨L,hL,small⟩ := Seam.exists_tail_time z.controlled (w.fine_pos r) (w.eps_inv r)
  let f := z - (cutback (s+t) L).val
  let g : Cut w.seams := ⟨⟨_, f.controlled.nullUpper⟩,fun x => (f x).nullUpper_nonneg⟩
  have tiny (x) : (f x).Small (w.fine r x) := (small x).2 _ le_rfl
  refine ⟨cutback s L,cutback t L,g, Seam.Short.cut _ hL, Seam.Short.cut _ hL,
    fun x => Seam.apart_cut (Apart.symm (Seam.apart_cut (Apart.symm (a x)) _)) _,
    fun x => Seam.cut_le (s.property x) _,fun x => Seam.cut_le (t.property x) _,
    ?_,fun x => (f x).nullUpper_nulls,fun k => ?_⟩
  · rw [sub_add_sub_comm,show (cutback s L).val + (cutback t L).val =
      (cutback (s+t) L).val from Ctrl.ext (funext fun x => (Seam.add_cut ..).symm)]
    exact fun x => (f x).le_nullUpper
  · rw [width_pair ij]
    split_ifs
    · exact fun x => (tiny x).nullUpper_mu
    · intro x
      change mass (rev (f x).nullUpper) ≤ _
      rw [Seam.mass_rev]
      exact (tiny x).nullUpper_nu
    · exact fun x => (w.fine_pos r x).le

lemma high_edges (ij : i ≠ j) {s t u v g : Cut w.seams}
    (eu : edge u.val) (ev : edge v.val) (ap : apart u.val v.val) {q : Cut w.poles}
    (cost : costEdges u.val v.val q.val)
    (ns : s.val ∈ nulls w.seams) (nt : t.val ∈ nulls w.seams)
    (ng : g.val ∈ nulls w.seams) (ls : u ≤ s) (lt : v ≤ t)
    (st : apart s.val t.val) (lg : s.val-u.val + (t.val-v.val) ≤ g.val) :
    w.high (seamCut i j s) (seamCut i j t) (seamCut i j g + unaryCut j q) := by
  intro x k
  rw [evalDrop_add, evalDrop_unary, evalDrop_seam, evalDrop_seam, evalDrop_seam]
  exact (S.guards _ k).edges (s := evalCut u x) (t := evalCut v x) ij
    (Seam.Short.compact eu x) (Seam.Short.compact ev x) (ap x) (cost x) _ _ _
    (ns x) (nt x) (ng x) (ls x) (lt x) (st x) (lg x)

private lemma tiny_guard (ij : i ≠ j) (r : ℕ) {s t : Cut w.seams}
    (ns : s.val ∈ nulls w.seams) (nt : t.val ∈ nulls w.seams) (a : apart s.val t.val) :
    ∃ v p : Cut w.twists, w.Tiny r v.val.width ∧ v.val.Null ∧ w.PinAt j p ∧
      w.high (seamCut i j s) (seamCut i j t) (v+p) := by
  obtain ⟨u,v,g,eu,ev,b,ls,lt,lg,ng,y⟩ := cut_pair ij r a
  obtain ⟨q,cost⟩ := RefinesPole.exists_costEdges_ctrl P eu ev b
  refine ⟨seamCut i j g,unaryCut j q,y,Twist.Null.pair i j ng,⟨q,?_,rfl⟩,
    high_edges ij eu ev b cost ns nt ng ls lt a lg⟩
  intro x
  obtain ⟨z,e,h⟩ := cost x
  exact ⟨z,h.pin,e⟩

end Port

namespace Candidate
variable (h : Candidate w F X)
include h

omit h [F.Additive] in
lemma slot_cell [F.Additive] {X : ChDiagram w.twists AddCommGrpCat.{u}}
    {ps : List (Cut w.twists)} (h : Candidate w F X)
    (np : w.Clear ps) : Cellular Twist.Null (KSlot X ps) := by
  induction ps with
  | nil => exact h.cell.of_iso (KSlot.nil X).symm
  | cons a ps ih =>
    rw [clear_cons] at np
    have k := ih np.2
    exact (Cellular.cone (Slot.rise a (KSlot X ps))
      (k.precomp (OrderIso.subRight a.val).equivalence
        (fun _ d => d.add np.1)) k).of_iso (Slot.cons a ps X).symm

lemma chinese : Chinese X := by
  intro i p q a
  exact (h.slot_cell (by simp)).acyclic (fun _ d => h.cr_dry i a d)

lemma idle (np : w.Clear ps) (ij : i ≠ j) (k : w.Bridge i j a b) (s : [a,b] <+~ ps)
    {g : Cut w.twists} (ng : g.val.Null) (high : w.high a b g) (d : D.Null) (n : ℤ) :
    (cohom (KSlot X ps) n).map (stepR D g) = 0 := by
  obtain ⟨c,e,t,rfl,rfl⟩ := k.dry ij
  obtain ⟨g,rfl⟩ := (range_cut g).mpr ng
  obtain ⟨ps,rfl⟩ := (range_list ps).mpr np.null
  refine h.mid_guard ⟨t,high⟩ ((List.map_subperm_map_iff ?_).mp s) d n
  intro a b eq
  exact le_antisymm (show liftCut a ≤ liftCut b from eq.le)
    (show liftCut b ≤ liftCut a from eq.ge)

omit h in
/-- Extra dry slots can be added to an eventual vanishing. -/
lemma append_little {T : Type} (cs : T → List (Cut w.twists)) (p : ℕ → T → Prop)
    (k : ∀ D : w.twists, D.Null →
      ∀ᶠ n in atTop, ∀ t, p n t → Blank (KSlot X (cs t)) D)
    (np : w.Clear ps) (d : D.Null) :
    ∀ᶠ n in atTop, ∀ t, p n t → Blank (KSlot X (cs t ++ ps)) D := by
  induction ps generalizing D with
  | nil => simpa using k D d
  | cons a ps ih =>
    rw [clear_cons] at np
    filter_upwards [ih np.2 d, ih np.2 (d.sub np.1)] with n u v qs h i
    rw [Dies.perm List.perm_middle]
    exact (slotLES X _ a).tail (sub_add_cancel ..) (v qs h _) (u qs h _)

lemma shrink_small (np : w.Clear ps) (d : D.Null) :
    ∀ᶠ n in atTop, ∀ v : Cut w.twists, v.val.Null ∧ w.Tiny n v.val.width →
      Blank (KSlot X (v::ps)) D := by
  refine append_little (fun v => [v]) _ ?_ np d
  intro E e
  filter_upwards [h.tiny |E.width|] with n k v t
  exact k v t.1 t.2 E e le_rfl

lemma pin_torsion (np : w.Clear ps) (ij : i ≠ j) (k : w.Knot i j ps) :
    Torsion (KSlot X ps) (w.PinAt i) D := by
  refine (h.slot_cell np).torsion (w.pinAt_zero i)
    (fun _ _ => PinAt.add) (fun _ _ d p => d.add p.null) ?_ D
  intro E e n x
  obtain ⟨s,t,ns,nt,a,u⟩ := k.swap
  obtain ⟨r,k⟩ := (h.shrink_small np e).exists
  obtain ⟨v,p,m,z,pin,hi⟩ := tiny_guard ij.symm r ns nt a
  let H := cohom (KSlot X ps) n
  have y := h.idle np ij.symm (.both ns nt a) u (z.add pin.null) hi (e.sub z) n
  have : IsIso (H.map (backStep E v)) :=
    ((slotLES X ps v).blank_iff (sub_add_cancel ..) (backStep E v)).mp (k v ⟨z,m⟩) _
  have eq : H.map (stepR E p) = 0 := by
    rw [← cancel_epi (H.map (backStep E v)), ← H.map_comp,
      show backStep E v ≫ stepR E p = stepR _ (v+p) ≫ eqToHom
        ((add_assoc _ v.val p.val).symm.trans (congrArg (· + p.val) (sub_add_cancel ..)))
        from Subsingleton.elim _ _,
      H.map_comp,show H.map _ = _ from y, zero_comp, comp_zero]
  exact ⟨p,pin,ConcreteCategory.congr_hom eq x⟩

end Candidate

lemma ab_zero {A : AddCommGrpCat.{u}} (h : ∀ a : A, a = 0) : IsZero A :=
  (IsZero.iff_id_eq_zero _).mpr (ConcreteCategory.hom_ext _ _ h)

lemma ab_eq_zero {A : AddCommGrpCat.{u}} (h : IsZero A) (a : A) : a = 0 :=
  ConcreteCategory.congr_hom (h.eq_of_src (𝟙 A) 0) a

lemma ab_inj {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Mono f] {a : A} (h : f a = 0) : a = 0 :=
  ((AddCommGrpCat.mono_iff_injective f).mp inferInstance) (h.trans (map_zero _).symm)

lemma Candidate.band_shift (h : Candidate w F X) (np : w.Clear ps)
    (ij : i ≠ j) (k : w.Knot i j ps) {p : Cut w.poles} (b : w.OnBand p)
    (D) (n : ℤ) :
    Dies (KSlot X ps) D n ↔ Dies (KSlot X ps) (D + Twist.unary i p.val) n := by
  let c := unaryCut (S := w.seams) i p
  let E := D + c.val
  refine (slotLES X ps c).thru rfl (fun m => ab_zero fun x => ?_) n
  obtain ⟨_,⟨q,pin,rfl⟩,y⟩ := h.pin_torsion (np.cons (a:=c) (by simp [c])) ij (k.cons c) m x
  let a := unaryCut (S := w.seams) i q
  have ac : SlotAcyclic X (a::c::ps) :=
    SlotAcyclic.subperm (h.chinese i (Apart.symm (b q pin)))
      (List.sublist_append_left _ _).subperm
  have := ((slotLES X (c::ps) a).blank_iff rfl (stepR E a)).mp (Blank.iff.mpr (ac _)) m
  exact ab_inj ((cohom _ m).map (stepR E a)) y

end Widen
end BSD.P2

/-!
# Packet: Divisibility and packet change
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

section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {X Y : ChDiagram T AddCommGrpCat.{u}}
variable {a b : Cut T} {d : T} {i : ℤ}
variable {H : T ⥤ AddCommGrpCat.{u}}

def Lifts (H : T ⥤ AddCommGrpCat.{u}) (a : Cut T) {d} (x : H.obj d) : Prop :=
  ∃ y, H.map (backStep d a) y = x

lemma Lifts.antitone {x : H.obj d} (f : Lifts H a x) (p : b ≤ a) :
    Lifts H b x := by
  obtain ⟨y,rfl⟩ := f
  exact ⟨H.map (homOfLE (sub_le_sub_left (show b.val ≤ a.val from p) d)) y,
    by rw [← ConcreteCategory.comp_apply, ← H.map_comp]; rfl⟩

lemma ab_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) {x : B} (k : g x = 0) : ∃ y, f y = x :=
  ((ShortComplex.ab_exact_iff_function_exact _).mp h.exact x).mp k

lemma Cellular.lifts {P : T → Prop} (h : Cellular P X) (a : ℕ → Cut T)
    (k : ∀ d, P d → ∀ᶠ n in atTop, Blank (KSlot X [a n]) d)
    (x : (cohom X i).obj d) :
    ∀ᶠ n in atTop, Lifts (cohom X i) (a n) x := by
  filter_upwards [h.germ (fun n => Slot.res [a n] X)
    (fun d p j => (k d p).mono fun _ t => Dies.iff.mp (t j)) d i x] with n r
  exact ab_exact ((Slot.les (a n) X d).exact₂ i) r

lemma via_cut {N : Type} (c : HCuts X Y a) (x : (cohom X i).obj d)
    (k : (cohom X i).map (stepR d a) x = 0)
    (p : N → Prop) (b : N → Cut T)
    (lift : ∀ {e} (y : (cohom Y (i-1)).obj e), ∃ n, p n ∧ Lifts (cohom Y (i-1)) (b n) y) :
    ∃ n, p n ∧ Lifts (cohom X i) (b n) x := by
  obtain ⟨d,rfl⟩ : ∃ e, d = e - a.val := ⟨_,(add_sub_cancel_right ..).symm⟩
  let H := cohom X i
  have z : H.map (backStep d a) x = 0 := by
    rw [show backStep d a = stepR _ a ≫ eqToHom (sub_add_cancel ..)
      from Subsingleton.elim _ _, H.map_comp, ConcreteCategory.comp_apply,
      show H.map _ x = 0 from k,map_zero]
  obtain ⟨y,rfl⟩ := ab_exact ((c.les d).exact₁' _ _ (sub_add_cancel i 1)) z
  obtain ⟨n,hp,y,rfl⟩ := lift y
  let f : d - (b n).val - a.val ⟶ d - a.val - (b n).val :=
    eqToHom (sub_right_comm ..)
  refine ⟨n,hp,(cohom X i).map f ((c.les _).δ' _ _ (sub_add_cancel ..) y), ?_⟩
  rw [← ConcreteCategory.comp_apply, ← (cohom X i).map_comp]
  exact ConcreteCategory.congr_hom
    ((c.ladder _ (backStep d (b n))).comm₃' ..).symm y

end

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
variable {N : ℤ}

namespace Candidate

variable (h : Candidate w F X)
include h

lemma tiny_lifts (np : w.Clear ps) (ij : i ≠ j) (p : Cut w.poles) (u : unaryCut i p ∈ ps)
    (x : (cohom (KSlot X ps) N).obj D) (a : ℕ → Cut w.seams)
    (n : ∀ k, (a k).val ∈ nulls w.seams) (m : ∀ k, mass (rev (a k).val) ≤ w.fine k) :
    ∀ᶠ k in atTop, Lifts (cohom (KSlot X ps) N) (seamCut i j (a k)) x := by
  classical
  apply (h.slot_cell np).lifts
  intro E e
  let qs := ps.erase (unaryCut i p)
  have nq : w.Clear qs := ⟨fun _ h => np.null _ (List.mem_of_mem_erase h)⟩
  filter_upwards [append_little (fun k => [seamCut i j (a k), unaryCut i p]) Eq
    (fun _ d => (h.pair_tiny ij p d).mono fun k r _ h => h ▸ r (a k) (n k) (m k)) nq e]
    with k g i
  exact Dies.append.mp ((Dies.perm ((List.perm_cons_erase u).cons _)).mpr (g k rfl i))

omit h in
private lemma cheap (s : w.seams) (k : ℕ) :
    ∃ a b : Cut w.seams,
      a.val ∈ nulls w.seams ∧ mass (rev a.val) ≤ w.fine k ∧
      b ≤ a ∧ b.val - s ∈ nulls w.seams := by
  obtain ⟨_,_,z,m⟩ := Ctrl.exists_allowance_le (rev s) (w.fine_pos k) (w.eps_inv k)
  obtain ⟨q,h,rfl,rfl⟩ := Allowance.rev_iff.mp z
  exact ⟨⟨_, h.total_nonneg⟩, ⟨_,h.plus_nonneg true⟩, h.total_null, m,
    (h.plus_le_part true).trans (h.part_le_total true), h.plus_packet true⟩

lemma divisible_unary (np : w.Clear ps) (ij : i ≠ j) {p : Cut w.poles} (u : unaryCut i p ∈ ps)
    (s : w.seams) (x : (cohom (KSlot X ps) N).obj D) :
    ∃ b : Cut w.seams, b.val - s ∈ nulls w.seams ∧
      Lifts (cohom (KSlot X ps) N) (seamCut i j b) x := by
  choose a b n m l t using cheap s
  obtain ⟨k,g⟩ := (h.tiny_lifts np ij p u x a n m).exists
  exact ⟨b k,t k,g.antitone (pair_mono i j (show (b k).val ≤ _ from l k))⟩

lemma divisible (np : w.Clear ps) (ij : i ≠ j) (k : w.Knot i j ps)
    (s : w.seams) (x : (cohom (KSlot X ps) N).obj D) :
    ∃ b : Cut w.seams, b.val - s ∈ nulls w.seams ∧
      Lifts (cohom (KSlot X ps) N) (seamCut i j b) x := by
  obtain ⟨_,⟨p,_,rfl⟩,hx⟩ := h.pin_torsion np ij k N x
  refine via_cut (slotLES X ps (unaryCut i p)) x hx _ _ ?_
  intro _ y
  exact h.divisible_unary (np.cons (by simp)) ij List.mem_cons_self s y

lemma divisible_bridge (ij : i ≠ j) (k : w.Bridge i j a b)
    (s : w.seams) (x : (cohom (KSlot X [a,b]) N).obj D) :
    ∃ c : Cut w.seams, c.val - s ∈ nulls w.seams ∧
      Lifts (cohom (KSlot X [a,b]) N) (seamCut i j c) x := by
  have np := k.clear ij
  cases k with
  | unary => exact h.divisible_unary np ij List.mem_cons_self s x
  | side _ p => exact h.divisible_unary np ij (p := p) (by simp) s x
  | both n m k => exact h.divisible np ij ⟨_,_,n,m,k,.refl _⟩ s x

end Candidate

/-- Vanishing in some degrees at a prescribed packet and width. -/
def Out (X : ChDiagram w.twists AddCommGrpCat.{u}) (p : Set ℤ)
    (s : SeamTuple I w.seams) (v : I → w.widths) : Prop :=
  ∀ ⦃D : w.twists⦄, (D.seam - s).Null → D.width = v → ∀ n ∈ p, Dies X D n

/-- Change of packet, with an interval on the old side. -/
structure Across (X : ChDiagram w.twists AddCommGrpCat.{u})
    (s δ : SeamTuple I w.seams) (u v : I → w.widths) : Prop where
  lower (n) : (∀ x, u ≤ x → x ≤ v → Out X (Set.Iio n) s x) →
    Out X (Set.Iio n) (s+δ) u
  upper (n) : (∀ x, u ≤ x → x ≤ v → Out X (Set.Ioi n) s x) →
    Out X (Set.Ioi n) (s+δ) v

variable {s δ : SeamTuple I w.seams} {l r' : I → w.widths}
variable {Y : ChDiagram w.twists AddCommGrpCat.{u}}

private lemma across_old {A P : Type} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
    [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {X : ChDiagram w.twists AddCommGrpCat.{u}} {a : Cut w.twists}
    {s : SeamTuple I w.seams} {l r' : I → w.widths} {Y : ChDiagram w.twists AddCommGrpCat.{u}}
    (c : HCuts X Y a) (na : a.val.Null)
    {p q : Set ℤ} (i : ∀ n ∈ q, n ∈ p ∧ n+1 ∈ p)
    (old : ∀ x, l ≤ x → x ≤ r' → Out X p s x) :
    ∀ x, l + a.val.width ≤ x → x ≤ r' → Out Y q s x := by
  rintro _ lx xr D d rfl n hn
  have h := width_nonneg a.prop
  apply c.tail (sub_add_cancel ..)
  · exact old _ (le_sub_iff_add_le.mpr lx) ((sub_le_self _ h).trans xr)
      (by rw [seam_sub,sub_right_comm]; exact d.sub na) (width_sub ..) _ (i _ hn).2
  · exact old _ ((le_add_of_nonneg_right h).trans lx) xr d rfl _ (i _ hn).1

lemma Across.strip (c : HCuts X Y a) (na : a.val.Null)
    (b : Cut w.twists) (ba : b ≤ a) (bd : (δ + b.val.seam).Null)
    (f : Cut w.twists) (fa : f ≤ a) (fd : (δ - f.val.seam).Null)
    (wth : l + a.val.width ≤ r')
    (k : Across Y s δ (l+a.val.width) r') : Across X s δ l r' where
  lower n old := by
    have old' := k.lower (n-1) (across_old c na (by simp; omega) old)
    rintro D d rfl i hi
    have y : Dies Y (D+a.val) (i-1) := old'
      (by rw [seam_add,add_sub_right_comm]; exact d.add na) (width_add ..) _
      (Set.mem_Iio.mpr (sub_lt_sub_right (show i < n from hi) 1))
    have z : Dies X (D+b.val) i := old _ (le_add_of_nonneg_right (width_nonneg b.prop))
      ((add_le_add le_rfl (width_mono ba)).trans wth) (by
        rw [seam_add, show D.seam + b.val.seam - s =
          (D.seam - (s+δ)) + (δ + b.val.seam) by abel]; exact d.add bd)
      (width_add ..) _ hi
    let g := homOfLE (add_le_add_right (show b.val ≤ a.val from ba) D)
    have m := ((c.test rfl (stepR D b ≫ g)).mp y).2
    rw [sub_add_cancel] at m
    rw [Functor.map_comp] at m
    have := mono_of_mono ((cohom X i).map (stepR D b)) ((cohom X i).map g)
    exact IsZero.of_mono ((cohom X i).map (stepR D b)) z
  upper n old := by
    have old' := k.upper n (across_old c na (by simp; omega) old)
    rintro D d rfl i hi
    have z : Dies X (D-f.val) i := old _
      (le_sub_iff_add_le.mpr ((add_le_add le_rfl (width_mono fa)).trans wth))
      (sub_le_self _ (width_nonneg f.prop))
      (by
        rw [seam_sub, show D.seam - f.val.seam - s =
          (D.seam - (s+δ)) + (δ - f.val.seam) by abel]; exact d.add fd)
      (width_sub ..) _ hi
    let g := homOfLE (sub_le_sub_left (show f.val ≤ a.val from fa) D)
    have e := ((c.test (sub_add_cancel ..) (g ≫ backStep D f)).mp (old' d rfl i hi)).1
    rw [Functor.map_comp] at e
    have := epi_of_epi ((cohom X i).map g) ((cohom X i).map (backStep D f))
    exact IsZero.of_epi ((cohom X i).map (backStep D f)) z

namespace Candidate
variable (h : Candidate w F X)
include h

lemma out_knot (np : w.Clear ps) (ij : i ≠ j) (k : w.Knot i j ps)
    (α : w.seams) {p : Set ℤ} (old : Out (KSlot X ps) p s l) :
    Out (KSlot X ps) p (s + SeamTuple.pair i j α) l := by
  classical
  rintro D d rfl n hn
  refine ab_zero (fun x => ?_)
  obtain ⟨t,m,y,rfl⟩ := h.divisible np ij k α x
  obtain ⟨a,b,e⟩ := w.band (mass t.val) (map_nonneg _ t.prop)
  obtain ⟨a',b',e'⟩ := w.band (mass (rev t.val)) (map_nonneg _ (rev_nonneg.mpr t.prop))
  suffices z : Dies (KSlot X ps) (D - (seamCut i j t).val) n by
    rw [ab_eq_zero z y,map_zero]
  rw [h.band_shift np ij k b, h.band_shift np ij.symm k.swap b']
  apply old _ _ _ hn
  · rw [seam_add, seam_add, seam_unary, seam_unary, add_zero, add_zero, seam_sub,
      coe_seamCut,seam_pair,
      show D.seam - SeamTuple.pair i j t.val - s =
        (D.seam - (s + SeamTuple.pair i j α)) - SeamTuple.pair i j (t.val - α) by
          rw [SeamTuple.pair_sub]; abel]
    exact d.sub (.pair i j m)
  · rw [width_add,width_add,width_sub,coe_seamCut]
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,width_unary,width_pair ij,e,e']
    by_cases hk : k = i
    · simp [hk,ij]
    · by_cases h' : k = j <;> simp [hk,h',ij.symm]

lemma packet (np : w.Clear ps) (ij : i ≠ j)
    {α : w.seams} {q : SwitchPair w.seams} (hq : q.Fits α)
    (len : l + (SeamTuple.pair i j q.total).offset = r') :
    Across (KSlot X ps) s (SeamTuple.pair i j α) l r' := by
  let x (e) : Cut w.seams := ⟨_, hq.part_nonneg e⟩
  let a (e) : Cut w.twists := seamCut i j (x e)
  have n e : (a e).val.Null := .pair i j (hq.part_null e)
  let δ := SeamTuple.pair i j α
  have strip (e) (u ps) (hu : u + (a e).val.width ≤ r') :
      Across (KSlot X (a e :: ps)) s δ (u + (a e).val.width) r' →
        Across (KSlot X ps) s δ u r' := by
    refine Across.strip (slotLES X ps (a e)) (n e)
      (seamCut i j ⟨_,hq.minus_nonneg e⟩) (pair_mono i j (hq.minus_le_part e)) ?_
      (seamCut i j ⟨_,hq.plus_nonneg e⟩) (pair_mono i j (hq.plus_le_part e)) ?_ hu
    · rw [add_comm,coe_seamCut,seam_pair, show δ = SeamTuple.pair i j α from rfl,← SeamTuple.pair_add]
      exact .pair i j (hq.minus_packet e)
    · rw [coe_seamCut,seam_pair, show δ = SeamTuple.pair i j α from rfl, ← neg_sub,
        ← SeamTuple.pair_sub, SeamTuple.Null.neg_iff]
      exact .pair i j (hq.plus_packet e)
  have full : l + (a false).val.width + (a true).val.width = r' := by
    rw [add_assoc,← width_add]
    change l + (Twist.pair i j (q.part false) + Twist.pair i j (q.part true)
      : w.twists).width = _
    rw [← pair_add]
    have : (Twist.pair i j q.total : w.twists).width =
        (SeamTuple.pair i j q.total).offset := by funext; simp [Twist.width]
    exact (congrArg (l+·) this).trans len
  apply strip false _ _ ((le_add_of_nonneg_right (width_nonneg (a true).prop)).trans full.le)
  apply strip true _ _ full.le
  rw [full]
  have nz := (np.cons (n false)).cons (n true)
  have k : w.Knot i j (a true :: a false :: ps) :=
    ⟨x true, x false, hq.part_null _,hq.part_null _, Apart.symm hq.apart_parts,
     (List.sublist_append_left [a true,a false] ps).subperm⟩
  exact ⟨fun _ t => h.out_knot nz ij k α (t _ le_rfl le_rfl),
         fun _ t => h.out_knot nz ij k α (t _ le_rfl le_rfl)⟩

lemma shift_lower (np : w.Clear ps)
    (bill : D.seam.Fits Set.univ l) (n : ℤ)
    (old : ∀ E : w.twists, E.Null → D.width ≤ E.width → E.width ≤ D.width + l →
      ∀ i < n, Dies (KSlot X ps) E i) :
    ∀ i < n, Dies (KSlot X ps) D i := by
  exact bill.transfer_add (Out (KSlot X ps) (Set.Iio n))
    (fun _ _ _ ij _ _ hq _ => (h.packet np ij hq rfl).lower n) 0 D.width
    (by
      rintro _ a b E e rfl
      rw [sub_zero] at e
      exact old _ e a b)
    (by simp) rfl

lemma shift_upper (np : w.Clear ps)
    (bill : D.seam.Fits Set.univ l) (n : ℤ)
    (old : ∀ E : w.twists, E.Null → D.width - l ≤ E.width → E.width ≤ D.width →
      ∀ i > n, Dies (KSlot X ps) E i) :
    ∀ i > n, Dies (KSlot X ps) D i := by
  exact bill.transfer_sub (Out (KSlot X ps) (Set.Ioi n))
    (fun _ _ _ ij _ _ hq _ => (h.packet np ij hq (sub_add_cancel ..)).upper n) 0 D.width
    (by
      rintro _ a b E e rfl
      rw [sub_zero] at e
      exact old _ e a b)
    (by simp) rfl

end Candidate
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
