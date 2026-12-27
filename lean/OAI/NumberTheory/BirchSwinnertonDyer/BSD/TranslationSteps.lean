module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import Mathlib.Order.Filter.Prod

/-!
# Slot steps with tower operators and sections transmissions

In this file we prove that the somewhat "off the diagonal" movements
between twists on slots, including the maps in the slot stripe exact sequences,
are automatically respected wherever well-defined.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.QSlot

open _root_.CategoryTheory CategoryTheory Limits
open TowerEnd

section General

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Preadditive C] [HasCokernels C]
variable {F : T ⥤ C} {ps qs rs : List (Cut T)} {x y d : T}

@[reassoc]
theorem Move.sat_tower (h : Move F qs rs d) (a : TowerEnd F ps)
    (hq : Live F ps qs) (hr : Live F ps rs) (x y : T) (le) :
    h.sat.app x y le ≫ app rs hr y a = app qs hq x a ≫ h.sat.app x y le := by
  obtain ⟨n, hn⟩ := hq.exists_level
  obtain ⟨m, hm⟩ := hr.exists_level
  have pq := (Restr.level _ _ (le_max_left n m)).trans hn
  have pr := (Restr.level _ _ (le_max_right n m)).trans hm
  have p := Live.level F ps (max n m)
  rw [← cancel_epi ((res F _ _ pq).app x), h.res_sat_assoc pq pr, naturality,
    res_app_assoc a _ _ p, res_app_assoc a _ _ p, h.res_sat pq pr]

theorem Move.append_tower (h : Move F qs rs d) (a : TowerEnd F ps)
    (hq : Live F ps qs) (hr : Live F ps rs) :
    h.sat.append (TowerEnd.slot rs hr a) = h.sat.prepend (TowerEnd.slot qs hq a) := by
  ext
  exact h.sat_tower _ _ _ _ _ _

@[reassoc]
theorem Step.hom_tower (h : Step F x qs y rs) (a : TowerEnd F ps)
    (hq : Live F ps qs) (hr : Live F ps rs) :
    h.hom ≫ app rs hr y a = app qs hq x a ≫ h.hom :=
  h.move.sat_tower a hq hr x y _

end General

section Sections

open P2

variable {I T C : Type*} [Finite I] [Category* C] [Abelian C]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F : Sh I T C} {ps qs rs : List (Cut T)} {x y : T}

namespace Step

/-- Same as `Step.arrow` without `seat`; slots read directly on sections. -/
def sections (h : Step F x ps y qs) :
    (Γ (QSlot F ps)).obj x ⟶ (Γ (QSlot F qs)).obj y :=
  h.arrow

@[reassoc]
theorem sections_tower (h : Step F x qs y rs) (a : TowerEnd F ps)
    (hq : Live F ps qs) (hr : Live F ps rs) :
    h.sections ≫ (Γmap (TowerEnd.slot rs hr a)).app y =
      (Γmap (TowerEnd.slot qs hq a)).app x ≫ h.sections :=
  ((P2.sections I C).map_comp _ _).symm.trans <|
  (congrArg (P2.sections I C).map (h.hom_tower ..)).trans ((P2.sections I C).map_comp _ _)

@[simp]
theorem sections_id (h : Step F x ps x ps) : h.sections = 𝟙 _ :=
  h.arrow_id

@[reassoc (attr := simp)]
theorem sections_trans {z : T} (h : Step F x ps y qs) (k : Step F y qs z rs) :
    h.sections ≫ k.sections = (h.trans k).sections :=
  h.arrow_trans k

theorem sections_zero (h : Step F x ps y qs) {p : Cut T}
    (hk : Killed (QSlot F qs) p) (le : x+p ≤ y) : h.sections = 0 :=
  h.arrow_eq_zero hk le

theorem sections_map (h : Step F x ps y ps) :
    h.sections = (Γ (QSlot F ps)).map (homOfLE h.le) :=
  congrArg (P2.sections I C).map h.hom_eq_map

theorem sections_res (h : Step F x ps x qs) :
    h.sections = (Γmap (res F _ _ (self.mp h))).app x :=
  congrArg (P2.sections I C).map h.hom_eq_res

@[reassoc]
theorem π_sections (h : Step F x ps y qs) :
    (Γmap (π F ps)).app x ≫ h.sections =
    (Γmap (π F qs)).app x ≫ (Γ (QSlot F qs)).map (homOfLE h.le) :=
  ((P2.sections I C).map_comp _ _).symm.trans <|
  (congrArg (P2.sections I C).map h.π_hom).trans ((P2.sections I C).map_comp _ _)

theorem sections_iso (h : Step F x ps y qs) (k : Step F y qs x ps) : IsIso h.sections :=
  ⟨k.sections, by simp⟩

end Step

theorem Move.sections {d : T} (h : Move F ps qs d) (le : x + d ≤ y) :
    h.sat.Γ.app x y le = (Step.ofMove h le).sections :=
  congrArg (P2.sections I C).map (h.sat_app (Step.ofMove h le).move x y _ _)

namespace Stripe

variable (h : Stripe x y ps qs rs) (reg : Regular F rs)
include h reg

theorem sections_mono : Mono (h.fst.step (F := F)).sections :=
  h.arrow_mono reg

variable [LinearOrder I]

theorem sections_exact : ExactPair (h.fst.step (F := F)).sections h.snd.step.sections :=
  h.arrow_exact reg

theorem sections_ses (hc : Concentrated (QSlot F ps) x) :
    IsSES (h.fst.step (F := F)).sections h.snd.step.sections :=
  h.arrow_ses reg hc

end Stripe

end Sections

end BSD.SharedCat.QSlot

namespace BSD.P2.Txn

open SharedCat QSlot _root_.CategoryTheory CategoryTheory Limits Filter

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X : Sh I T C} {Y : Sh J U D} {τ : TMap T U} {F : C ⥤ D}
variable {ps qs : List (Cut T)} {rs ss : List (Cut U)}
variable {S : Txn F τ X Y}
  {R : Txn F τ (QSlot X ps) (QSlot Y rs)}
  {R' : Txn F τ (QSlot X qs) (QSlot Y ss)}
  {x x' d : T} {e : U}

theorem step_comm_epi
    [Epi (F.map ((Γmap (π X ps)).app x))]
    (h : S.NatRel R (π _ _) (π _ _)) (h' : S.NatRel R' (π _ _) (π _ _))
    (a : Step X x ps x' qs) (b : Step Y (τ x) rs (τ x') ss) :
    F.map a.sections ≫ (R'.app x').hom = (R.app x).hom ≫ b.sections := by
  rw [← cancel_epi (F.map ((Γmap (π X ps)).app x)), h.comm_assoc,
    ← F.map_comp_assoc, Step.π_sections, F.map_comp_assoc, R'.naturality,
    h'.comm_assoc, Step.π_sections]

variable {A B : Type} [AddCommGroup A] [PartialOrder A]
  [AddCommGroup B] [PartialOrder B]
  {r : RayData I A T} {s : RayData J B U}

theorem move_comm_high [F.PreservesEpimorphisms]
    (hc : r.ConcentratedHigh (RΓ X)) (reg : Regular X ps)
    (h : S.NatRel R (π _ _) (π _ _)) (h' : S.NatRel R' (π _ _) (π _ _))
    (a : Move X ps qs d) (b : Move Y rs ss e) (fee : Fee τ τ d e) :
    ∀ᶠ x in r.high,
      F.map (a.sat.Γ.app x (x + d) le_rfl) ≫ (R'.app (x+d)).hom =
      (R.app x).hom ≫ b.sat.Γ.app (τ x) (τ (x+d)) (fee le_rfl) := by
  filter_upwards [reg.epi_high hc] with x hx
  rw [a.sections, b.sections]
  exact step_comm_epi h h' _ _

theorem Fee.diff (τ : TMap T U) (x' x : T) :
    Fee τ τ (x' - x) (τ x' - τ x) := by
  have h : τ x' - τ x = τ.lin (x' - x) := by
    rw [sub_eq_iff_eq_add, add_comm, ← τ.add, add_sub_cancel]
  rw [h]
  exact .eq ..

section Rays

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
  [IsOrderedAddMonoid B] [IsDirectedOrder B] [F.PreservesEpimorphisms]

theorem rel_move (rays : τ.Rays r s)
    (hc : r.ConcentratedHigh (RΓ X)) (hw : s.IsWeak Y)
    (reg : Regular X ps)
    (h : S.NatRel R (π _ _) (π _ _)) (h' : S.NatRel R' (π _ _) (π _ _))
    (a : Move X ps qs d) (b : Move Y rs ss e) (fee : Fee τ τ d e) :
    R.Rel R' a.sat b.sat :=
  rel_high rays (hw.qslot _) fee (move_comm_high hc reg h h' a b fee)

@[reassoc]
theorem step_comm (rays : τ.Rays r s)
    (hc : r.ConcentratedHigh (RΓ X)) (hw : s.IsWeak Y)
    (reg : Regular X ps)
    (h : S.NatRel R (π _ _) (π _ _)) (h' : S.NatRel R' (π _ _) (π _ _))
    (a : Step X x ps x' qs) (b : Step Y (τ x) rs (τ x') ss) :
    F.map a.sections ≫ (R'.app x').hom = (R.app x).hom ≫ b.sections :=
  (rel_move rays hc hw reg h h' a.move b.move (.diff ..)).comm x x' (add_sub_cancel ..).le

end Rays

end BSD.P2.Txn

namespace BSD.P2.Stack

open _root_.CategoryTheory CategoryTheory Limits Filter
open SharedCat QSlot

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {A B H : Type} [AddCommGroup A] [PartialOrder A]
  [AddCommGroup B] [PartialOrder B] [AddCommGroup H] [PartialOrder H]
  {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

/-- On any regular slots, their section projections pair epimorphically
for sufficiently high twists. -/
def SlotEpi (μ : BiAdd C D E) (r : RayData I A T) (s : RayData J B U)
    (X : Sh I T C) (Y : Sh J U D) : Prop :=
  ∀ ⦃ps qs⦄, Regular X ps → Regular Y qs →
    ∀ᶠ w in r.high ×ˢ s.high,
      Epi (μ.map ((Γmap (π X ps)).app w.1) ((Γmap (π Y qs)).app w.2))

section

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}
  {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

omit [LinearOrder I] [LinearOrder J] in
theorem SlotEpi.flip (h : SlotEpi μ r s X Y) :
    SlotEpi μ.flip s r Y X :=
  fun {_ _} q p => tendsto_prod_swap.eventually (h p q)

private lemma pair_epi {a a' : C} {b b' : D} (f : a ⟶ a') (g : b ⟶ b') [Epi f] [Epi g]
    (hl : (μ.left a).PreservesEpimorphisms)
    (hr : (μ.right b').PreservesEpimorphisms) : Epi (μ.map f g) := by
  have eq : (μ.left a).map g ≫ (μ.right b').map f = μ.map f g := by
    change μ.map (𝟙 _) _ ≫ μ.map _ (𝟙 _) = _
    rw [μ.comp_map, Category.id_comp, Category.comp_id]
  have : Epi (μ.map (𝟙 a) g) := (μ.left _).map_epi g
  have : Epi (μ.map f (𝟙 b')) := (μ.right _).map_epi f
  rw [← eq]
  exact inferInstanceAs (Epi (μ.map (𝟙 _) g ≫ μ.map f (𝟙 _)))

theorem slotEpi
    (hx : r.ConcentratedHigh (RΓ X)) (hy : s.ConcentratedHigh (RΓ Y))
    (hl : ∀ᶠ x in r.high, (μ.left ((Γ X).obj x)).PreservesEpimorphisms)
    (hr : ∀ qs, Regular Y qs → ∀ᶠ y in s.high,
      (μ.right ((Γ (QSlot Y qs)).obj y)).PreservesEpimorphisms) :
    SlotEpi μ r s X Y := by
  intro ps qs p q
  filter_upwards [Eventually.prod_mk ((p.epi_high hx).and hl) ((q.epi_high hy).and (hr qs q))]
    with w ⟨⟨_,hl⟩,_,hr⟩
  exact pair_epi _ _ hl hr

theorem Fee.diff (τ : TMap₂ T U V) (x' x : T) (y' y : U) :
    Fee τ τ (x'-x) (y'-y) (τ x' y' - τ x y) := by
  have h : τ x' y' - τ x y = τ.lin₁ (x'-x) + τ.lin₂ (y'-y) := by
    rw [sub_eq_iff_eq_add, add_comm _ (τ x y), ← add_assoc, ← τ.add₁,
      ← τ.add₂, add_sub_cancel, add_sub_cancel]
  rw [h]
  exact .eq ..

variable {ps ps' : List (Cut T)} {qs qs' : List (Cut U)} {ls ls' : List (Cut V)}
  {x x' : T} {y y' : U} {S : Stack μ τ X Y Z}
  {L : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z ls)}
  {R : Stack μ τ (QSlot X ps') (QSlot Y qs') (QSlot Z ls')}

theorem step_comm_epi
    [Epi (μ.map ((Γmap (π X ps)).app x) ((Γmap (π Y qs)).app y))]
    (h : S.NatRel L (π _ _) (π _ _) (π _ _))
    (k : S.NatRel R (π _ _) (π _ _) (π _ _))
    (a : Step X x ps x' ps') (b : Step Y y qs y' qs')
    (c : Step Z (τ x y) ls (τ x' y') ls') :
    μ.map a.sections b.sections ≫ (R.app x' y').hom =
      (L.app x y).hom ≫ c.sections := by
  rw [← cancel_epi (μ.map ((Γmap (π X ps)).app x) ((Γmap (π Y qs)).app y)),
    h.comm_assoc, μ.comp_map_assoc, Step.π_sections, Step.π_sections, Step.π_sections,
    ← μ.comp_map_assoc, R.naturality, k.comm_assoc]

variable [IsDirectedOrder A] [IsDirectedOrder B]
variable (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
  (epi : SlotEpi μ r s X Y) (weak : t.IsWeak Z)
  (reg : Regular X ps) (reg' : Regular Y qs)
  (h : S.NatRel L (π _ _) (π _ _) (π _ _))
  (k : S.NatRel R (π _ _) (π _ _) (π _ _))

include rl rr epi weak reg reg' h k

theorem rel_move {d e f}
    (a : Move X ps ps' d) (b : Move Y qs qs' e) (c : Move Z ls ls' f)
    (fee : Fee τ τ d e f) :
    L.Rel R a.sat b.sat c.sat := by
  apply rel_high rl rr (weak.qslot _) fee
  filter_upwards [Eventually.curry (epi reg reg')] with x hx
  filter_upwards [hx] with y hy
  rw [a.sections, b.sections, c.sections]
  exact step_comm_epi h k ..

@[reassoc]
theorem step_comm
    (a : Step X x ps x' ps') (b : Step Y y qs y' qs')
    (c : Step Z (τ x y) ls (τ x' y') ls') :
    μ.map a.sections b.sections ≫ (R.app x' y').hom =
      (L.app x y).hom ≫ c.sections :=
  (rel_move rl rr epi weak reg reg' h k a.move b.move c.move (.diff ..)).comm
    x x' y y' (add_sub_cancel ..).le (add_sub_cancel ..).le

end

universe v

variable {M N O : Type*} [Category.{v} M] [Category.{v} N] [Category.{v} O]
  [Preadditive M] [Preadditive N] [Preadditive O]
  {X : Sh I T (Obj M)} {Y : Sh J U (Obj N)}

theorem slotEpi_day (μ : BiAdd M N O) (hx : IsPMat r X) (hy : IsPMat s Y) :
    SlotEpi μ.day r s X Y := by
  apply slotEpi hx.conc_high hy.conc_high
  · filter_upwards [hx.repr_high] with x e
    have := (day_left_exact μ e).2
    infer_instance
  · exact fun _ _ => Eventually.of_forall (fun y => inferInstance)

end BSD.P2.Stack

end OAI.NumberTheory.BirchSwinnertonDyer
