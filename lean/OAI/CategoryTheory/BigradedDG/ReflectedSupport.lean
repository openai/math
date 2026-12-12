import OAI.CategoryTheory.BigradedDG.GradedSupport
import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.CategoryTheory.BigradedDG.Morita.ThickClosure
import OAI.CategoryTheory.BigradedDG.OrthogonalBlocks

/-!
A support test on a pair of reflected categories detects bijectivity of the two module actions.
-/

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

section
variable {X Y Z : Cochain} {r s t : Degree} {f : Morita.Cohomology X → Morita.Cohomology Y}
  {g : Morita.Cohomology Y → Morita.Cohomology Z} {h : Morita.Cohomology Z → Morita.Cohomology X}

lemma edge (a : Morita.GradedExact r f g) (b : Morita.GradedExact s g h) {k}
    (m : k ∈ Morita.cohomSupport Y) :
    k-r ∈ Morita.cohomSupport X ∨ k+s ∈ Morita.cohomSupport Z := by
  obtain ⟨y, q, n⟩ := m
  by_cases z : g y = 0
  · obtain ⟨x, w, e⟩ := a.graded (d := k-r) (by simpa) z
    left; refine ⟨x, w, ?_⟩
    obtain ⟨l, rfl⟩ := a.linear
    rintro rfl
    exact n (e.symm.trans (map_zero _))
  · right; exact ⟨_, b.degree q, z⟩

end

namespace leftSupport

variable {S : Morita.BundledCategory} (P : Morita.LeftModule S.underlying)

lemma sub {x y} {f : S.cohomology x y} (g : Morita.Homogeneous 0 f)
    (inj : Injective (P.leftAction (j := ()) f)) :
    leftSupport P x ⊆ leftSupport P y :=
  sp_sub (Morita.CohomologyMap.atLeft (P.pairLeft ..) g) inj

lemma add_mem {x y d} (f : S.ShiftedIso x y d) {k}
    (h : k ∈ leftSupport P x) : k + d ∈ leftSupport P y := by
  obtain ⟨u, g, n⟩ := h
  refine ⟨f.val ▷ u, add_comm d k ▸ f.gr.leftAction g, fun z => n ?_⟩
  conv_lhs => rw [←Morita.one_leftAction u, ←f.cancel.2, Morita.leftAction_assoc, z, map_zero]

lemma retract {x y} (r : S.Retract x y) : leftSupport P x ⊆ leftSupport P y := by
  apply sub P r.deg_inl
  apply LeftInverse.injective (g := P.leftAction r.out)
  intro u
  rw [← Morita.leftAction_assoc, r.id, Morita.one_leftAction]

lemma bounds : S.DegreeSupport (leftSupport P) where
  zero {_} z := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨u, _, n⟩
    apply n
    unfold Morita.BundledCategory.one at z
    rw [← Morita.one_leftAction u, z, map_zero]
    rfl
  isomorphic | ⟨e⟩ => (retract P e.retract).antisymm (retract P e.symm.retract)
  shift f _ := ⟨fun h => by simpa using add_mem P f.symm h, add_mem P f⟩
  retract := retract P
  ext t _ k := by
    obtain ⟨_, _, _, e⟩ := t.perfectTriangle; have a := e.left P ()
    simpa [leftSupport] using edge a.fg a.gh k

  lift t _ k := by
    obtain ⟨_, _, _, e⟩ := t.perfectTriangle; have a := e.left P ()
    simpa [leftSupport] using edge a.hf a.fg k
  drop t _ k := by
    obtain ⟨_, _, _, e⟩ := t.perfectTriangle; have a := e.left P ()
    simpa [leftSupport] using edge a.gh a.hf k

end leftSupport

lemma sp_empty_iff {X : Cochain} :
    Morita.cohomSupport X = ∅ ↔ Subsingleton (Morita.Cohomology X) := by
  refine ⟨?_, sp_empty⟩
  intro e
  have z (x : Morita.Cohomology X) : x = 0 := by
    induction x using X.coh.cx.toGrading.induction with
    | A => simp [*]
    | H d x g =>
      by_contra n
      exact Set.notMem_empty d (e ▸ (show d ∈ Morita.cohomSupport X from ⟨x, g, n⟩))
  exact ⟨fun x y => (z x).trans (z y).symm⟩

variable {S : Morita.BundledCategory} {p : S → Set Degree} {α : Type*} {a : α → S}

lemma bounds_vanish (b : S.DegreeSupport p) (gen : S.Generates a) (d : S.IsComplete)
    (h : ∀ i, p (a i) = ∅) (x) : p x = ∅ := by
  refine eq_empty_of_forall_notMem fun _ k => ?_
  obtain ⟨i, _, _, m⟩ := b.exists_generator (gen.build d x) k
  exact Set.notMem_empty _ ((h i) ▸ m)

lemma bounds_top (b : S.DegreeSupport p) (gen : S.Generates a) (D : S.IsComplete)
    (h : ∀ i, Morita.BoundedAbove (p (a i))) (x) : Morita.BoundedAbove (p x) := by
  induction gen.build D x with
  | cell i d _ _ c =>
    obtain ⟨k, hk⟩ := h i
    refine ⟨k+d.1, fun w j => sub_le_iff_le_add.mp (hk (w-d) ?_)⟩
    apply (b.shift c _).mp
    simpa
  | zero _ e =>
    rw [b.zero e]; exact roof_empty
  | retract r _ e =>
    obtain ⟨k, hk⟩ := e
    exact ⟨k, fun w j => hk _ (b.retract r j)⟩
  | ext t _ _ e f =>
    obtain ⟨k, hk⟩ := e
    obtain ⟨l, hl⟩ := f
    refine ⟨max k l, fun w j => ?_⟩
    exact (b.ext t j).elim (fun m => le_max_of_le_left (hk w m))
      (fun m => le_max_of_le_right (hl w m))

variable {T : Morita.BundledCategory}

structure ModuleFamily (S T : Morita.BundledCategory) where
  row : T → Morita.LeftModule S.underlying
  bounds x : T.DegreeSupport (fun y => leftSupport (row y) x)

def LeftBijective (P : Morita.LeftModule A) {i} (a : A.cohomHom i i) : Prop :=
  Bijective (P.leftAction (j := ()) a)

lemma LeftBijective.cone (P : Morita.LeftModule S.underlying) {x} (f : S.cohomology x x)
    {z} (e : S.Cofiber f z) :
    LeftBijective P f ↔ leftSupport P z = ∅ := by
  obtain ⟨_, _, t⟩ := e
  exact (t.left P ()).bijective_iff.trans sp_empty_iff.symm

lemma ModuleFamily.leftBijective (H : ModuleFamily S T)
    (ds : S.IsComplete) (dt : T.IsComplete) {i : α → T} (g : T.Generates i)
    {x} (f : S.cohomology x x) (gf : Morita.Homogeneous 0 f)
    (h : ∀ a, LeftBijective (H.row (i a)) f)
    (y) : LeftBijective (H.row y) f := by
  obtain ⟨z, e⟩ := ds.cofiber gf
  exact (LeftBijective.cone _ _ e).mpr <|
    bounds_vanish (H.bounds z) g dt
      (fun a => (LeftBijective.cone _ _ e).mp (h a)) y

lemma LeftBijective.sub {P : Morita.LeftModule S.underlying} {x y} {u : S.cohomology x y}
    {v : S.cohomology y x}
    (w : LeftBijective P (v ⋄ u)) (g : Morita.Homogeneous 0 u) :
    leftSupport P x ⊆ leftSupport P y :=
  leftSupport.sub P g (fun a b e => w.1
      (by rw [Morita.leftAction_assoc, Morita.leftAction_assoc, e]))

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

lemma move {X Y : Type*} {f : X → X} {g : Y → Y} {e : X → Y}
    (b : Bijective e) (s : ∀ x, g (e x) = e (f x)) :
    Bijective g ↔ Bijective f := by
  rw [← Bijective.of_comp_iff _ b, ← Bijective.of_comp_iff' b f]
  rw [Function.comp_def g, funext s]
  rfl

variable {f : I → J} {F : Morita.QuasiFunctor A B f}

lemma sigL_pull (F : Morita.QuasiFunctor A B f) (P : Morita.LeftModule B) (i) :
    leftSupport (F.bimodule ⊚ P) i = leftSupport P (f i) :=
  (sp_eq (Morita.CohomologyMap.atLeft (Morita.Bimodule.insertPair ..) (F.degree_mark i))
      (F.barPairing_bij P i ())).symm

lemma leftBijective_pull (F : Morita.QuasiFunctor A B f) (P : Morita.LeftModule B) {i}
    (u : A.cohomHom i i) :
    LeftBijective (F.bimodule ⊚ P) u ↔ LeftBijective P (F.mapCohomology u) := by
  unfold LeftBijective
  apply move (F.barPairing_bij P i ())
  intro x
  rw [Morita.barPairing_leftAction, ← F.lift_mark, Morita.barPairing_balance]

lemma sigL_push (ff : F.FullyFaithful) (r : Morita.RightAdjoint F) (P : Morita.LeftModule A) (i) :
    leftSupport (r.bimodule ⊚ P) (f i) = leftSupport P i :=
  (sp_eq (Morita.CohomologyMap.atLeft (Morita.Bimodule.insertPair ..) (r.generator_gr i))
    (r.enter_bij_left ff P i ())).symm

lemma leftBijective_push (ff : F.FullyFaithful) (r : Morita.RightAdjoint F)
    (P : Morita.LeftModule A) {i} (u : A.cohomHom i i) :
    LeftBijective (r.bimodule ⊚ P) (F.mapCohomology u) ↔ LeftBijective P u := by
  unfold LeftBijective
  apply move (r.enter_bij_left ff P i ())
  intro x
  rw [Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance]

def RightBijective (P : Morita.RightModule A) {i} (u : A.cohomHom i i) : Prop :=
  Bijective (P.rightEndAction () u)

lemma rightBijective_pull (r : Morita.RightAdjoint F) (P : Morita.RightModule B) {i}
    (u : A.cohomHom i i) :
    RightBijective (P ⊚ r.bimodule) u ↔ RightBijective P (F.mapCohomology u) := by
  unfold RightBijective Morita.Bimodule.rightEndAction
  apply move (r.enter_bij P () i)
  intro x
  rw [Morita.barPairing_rightAction, ← r.generator_turn, ← Morita.barPairing_balance]

def leftOfOpposite (P : Morita.RightModule A) : Morita.LeftModule A.op :=
  P.transpose.resR (Morita.scalarAlgebra.op.scalar ())

lemma leftOfOpposite_act (P : Morita.RightModule A) {i} {u : A.cohomHom i i}
    (g : Morita.Homogeneous 0 u) (x : P.cohomology () i) :
    ((leftOfOpposite P).leftAction (j := ()) (Morita.opposite A u)) x = x ◁ u := by
  change ((P.pairRight ..).braided.H.e u) x = (P.pairRight ..).H.e x u
  induction x using (P.c () i).coh.cx.toGrading.induction with
  | A =>
    rw [map_add, map_add, LinearMap.add_apply]
    congr 1
  | H d x e => rw [Pairing.braided_H _ e g,koszulSign_zero,one_smul]

lemma sigLeftOfOpposite (P : Morita.RightModule A) (i) :
    leftSupport (leftOfOpposite P) i = rightSupport P i :=
  rfl

lemma leftBijective_leftOfOpposite (P : Morita.RightModule A) {i} (u : A.op.cohomHom i i)
    (g : Morita.Homogeneous 0 u) :
    LeftBijective (leftOfOpposite P) u ↔ RightBijective P u := by
  let v : A.cohomHom i i := u
  change Bijective ((leftOfOpposite P).leftAction (j := ()) (Morita.opposite A v)) ↔ _
  rw [funext (leftOfOpposite_act P (u := v) g)]
  rfl

lemma bijective_rightAction (P : Morita.RightModule A) {i j} (e : Morita.CohomologyIso A i j) :
    Bijective (fun x : P.cohomology () j => x ◁ e.val) := by
  constructor
  · apply LeftInverse.injective (g := fun y => y ◁ e.inv)
    intro x
    dsimp only; rw [Morita.rightAction_assoc, e.inverse_laws.1, Morita.rightAction_one]
  · intro y
    exact ⟨y ◁ e.inv, by dsimp only; rw [Morita.rightAction_assoc, e.inverse_laws.2, Morita.rightAction_one]⟩

lemma rightBijective_move (P : Morita.RightModule A) {i j} (e : Morita.CohomologyIso A i j)
    {u : A.cohomHom i i} {v : A.cohomHom j j} (s : e.val ⋄ u = v ⋄ e.val) :
    RightBijective P u ↔ RightBijective P v := by
  unfold RightBijective Morita.Bimodule.rightEndAction
  apply move (bijective_rightAction P e)
  intro x; rw [Morita.rightAction_assoc, Morita.rightAction_assoc, s]

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

variable {L : Type} {D : Morita.IndexedCategory L}
attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology

lemma run_extend {f : K → L} {F : Morita.QuasiFunctor C D f} (ff : F.FullyFaithful)
    (Q : Morita.Bimodule B C) (j) {x} (v : C.cohomHom x x) :
    Bijective ((Q ⊚ F.bimodule).rightEndAction j (F.mapCohomology v)) ↔
      Bijective (Q.rightEndAction j v) := by
  unfold Morita.Bimodule.rightEndAction
  apply move ((ff.corep x).barPairing_bij Q j)
  intro u
  rw [Morita.barPairing_rightAction, F.lift_mark, ←Morita.barPairing_balance]

lemma run_de {P Q : Morita.Bimodule A C} (e : Morita.DerivedEquivalence P Q)
    (i) {x} (v : C.cohomHom x x) :
    Bijective (Q.rightEndAction i v) ↔ Bijective (P.rightEndAction i v) :=
  move (e.bijective i x) (fun _ => (e.rightAction ..).symm)

lemma run_comp_done {S : Morita.BundledCategory} (d : S.IsComplete)
    (P : Morita.Bimodule A B) (Q : Morita.Bimodule B S.underlying) (i) {x} (v : S.cohomology x x)
    (g : Morita.Homogeneous 0 v) (h : ∀ j, Bijective (Q.rightEndAction j v)) :
    Bijective ((P ⊚ Q).rightEndAction i v) := by
  obtain ⟨_, _, _, t⟩ := d.cofiber g
  exact (t.right _ _).bijective_iff.mpr <|
    Morita.Bimodule.comp_zero_col _ _ _ _ (fun j => (t.right Q j).bijective_iff.mp (h j))

lemma run_comp (s : Morita.PerfectHull C)
    (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i) {x} (v : C.cohomHom x x)
    (g : Morita.Homogeneous 0 v) (h : ∀ j, Bijective (Q.rightEndAction j v)) :
    Bijective ((P ⊚ Q).rightEndAction i v) := by
  refine (run_extend s.fullyFaithful ..).mp <| (run_de (Morita.barAssociator ..) ..).mpr <|
    run_comp_done s.perfect _ _ _ _ (s.inclusion.mapCohomology.map_degree g) ?_
  exact fun j => (run_extend s.fullyFaithful ..).mpr (h j)

section
variable {X : Type*} [AddCommGroup X]

/-- Commuting action, locally nilpotent difference. -/
lemma move_nil (f g : X →+ X) (c : Function.Commute f g)
    (d : ∀ x, ∃ n : ℕ, (⇑(f-g))^[n] x = 0)
    (b : Bijective f) : Bijective g := by
  let h := f - g
  have left : Function.Commute h f := by
    intro x
    dsimp [h]
    rw [map_sub, c x]
  have right : Function.Commute g h := by
    intro x
    dsimp [h]
    rw [map_sub, c x]
  constructor
  · apply (injective_iff_map_eq_zero g).mpr
    intro x e
    obtain ⟨n, hn⟩ := d x
    induction n generalizing x with
    | zero => exact hn
    | succ n ih =>
      have : h x = 0 := ih _ (by rw [right x, e, map_zero]) hn
      apply b.1
      simpa [h, e] using this
  · intro x
    obtain ⟨n, hn⟩ := d x
    induction n generalizing x with
    | zero => exact ⟨0,(map_zero g).trans hn.symm⟩
    | succ n ih =>
      obtain ⟨y, rfl⟩ := b.2 x
      have z : (⇑h)^[n+1] y = 0 :=
        b.1 (by rw [← left.iterate_left (n+1) y, map_zero]; exact hn)
      obtain ⟨w, hw⟩ := ih (h y) z
      exact ⟨y+w, by rw [map_add, hw]; exact add_sub_cancel _ _⟩

end

lemma locallyNilpotent_of_semiconj
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X → X) (g : Y → Y) (e : X →+ Y)
    (he : Semiconj e f g) (h : Morita.LocallyNilpotent f)
    (cover : ∀ y, ∃ x, ∃ d : Y →+ Y, d y = e x ∧ Injective d ∧ Function.Commute d g) :
    Morita.LocallyNilpotent g := by
  intro y
  obtain ⟨x, d, w, b, c⟩ := cover y
  obtain ⟨n, z⟩ := h x
  exact ⟨n, b (by rw [c.iterate_right n y,w, ← he.iterate_right n x,z,
    map_zero, map_zero])⟩

/-- Sliding from an internal to a vacuum window. -/
lemma bijective_action (Q : Morita.Bimodule A C) {B : Morita.IndexedCategory I}
    {F : Morita.QuasiFunctor A B id}
    {S : Set (Morita.EndFamily A)} (l : Morita.IsLocalization S F)
      (c : Morita.BimoduleFractions S F)
    (r : Morita.RightAdjoint F) {x} (v : C.cohomHom x x) (i : I)
    (u : Morita.EndFamily A) (hu : u ∈ S)
    (near : Morita.LocallyNilpotent (fun z : Q.cohomology i x => (u i).val ▷ z - z ◁ v)) :
    Bijective ((r.bimodule ⊚ Q).rightEndAction (id i) v) := by
  let post (s : Morita.EndFamily A) :=
    (r.bimodule ⊚ Q).leftAction (j := x) (F.mapCohomology (s i).val)
  let pre := ((r.bimodule ⊚ Q).rightAction (i := id i)).flip v
  have w := c.left Q r i x
  have commute (s) : Function.Commute (post s) pre :=
    fun z => (Morita.actions_commute (F.mapCohomology (s i).val) z v).symm
  refine move_nil (post u).toAddMonoidHom pre.toAddMonoidHom (commute u) ?_
    (w.action_bijective u hu)

  change Morita.LocallyNilpotent (fun z => post u z - pre z)
  refine locallyNilpotent_of_semiconj _ _ (Morita.barPairing (r.generator i)).toAddMonoidHom ?_ near
    ?_
  · intro z
    change Morita.barPairing (r.generator i) _ = F.mapCohomology (u i).val ▷ (r.generator i ⋈ z) -
      (r.generator i ⋈ z) ◁ v
    rw [map_sub, Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance,
        Morita.barPairing_rightAction]
  intro z
  obtain ⟨s, hs, y, eq⟩ := w.clearsDenominators z
  refine ⟨y, (post s).toAddMonoidHom, eq, (w.action_bijective s hs).1, ?_⟩
  have e : (s i).val ⋄ (u i).val = (u i).val ⋄ (s i).val :=
    congrFun (l.ore.comm hs hu) i
  intro a
  change post s (post u a - pre a) = post u (post s a) - pre (post s a)
  rw [map_sub, commute s a]
  unfold post
  rw [←Morita.leftAction_assoc, ←Morita.leftAction_assoc, ←F.mapCohomology_mul,
      ←F.mapCohomology_mul, e]

lemma near_right {x y z} {u : C.cohomHom x x} {v : C.cohomHom y y} {t : C.cohomHom z z}
    (h : C.LocallyNilpotentCommutator u v)
    (e : Morita.CohomologyIso C z y)
    (s : e.val ⋄ t = v ⋄ e.val) :
    C.LocallyNilpotentCommutator u t := by
  have inj : Injective (fun a : C.cohomHom x z => e.val ⋄ a) := by
    apply LeftInverse.injective (g := fun a => e.inv ⋄ a)
    intro a; dsimp only
    rw [← Morita.cohomComp_assoc, e.inverse_laws.2, Morita.id_cohomComp]
  have se : Semiconj (fun a : C.cohomHom x z => e.val ⋄ a)
      (fun a => t ⋄ a - a ⋄ u) (fun b => v ⋄ b - b ⋄ u) := by
    intro a
    dsimp only
    rw [map_sub, ← Morita.cohomComp_assoc, s, Morita.cohomComp_assoc, Morita.cohomComp_assoc]
  intro a
  obtain ⟨n, b⟩ := h (e.val ⋄ a)
  exact ⟨n, inj ((se.iterate_right n a).trans (b.trans (map_zero _).symm))⟩

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

open DGCat
set_option backward.isDefEq.respectTransparency false

private lemma op_comp (A : DGCategory) (a b c : A.Obj) {x : A.op.homComplex b c}
    {y : A.op.homComplex a b} {i j}
    (hx : x ∈ (A.op.homComplex b c).G i) (hy : y ∈ (A.op.homComplex a b).G j) :
    (A.op.comp a b c).e x y = koszulSign j i • (A.comp c b a).e y x :=
  (A.comp c b a).braided_apply hy hx

private lemma opposite_times (A B : DGCategory) (a b c : (A.op.tensor B.op).Obj)
    (x : (A.op.tensor B.op).homComplex b c) (y : (A.op.tensor B.op).homComplex a b) :
    ((A.op.tensor B.op).comp a b c).e x y =
      ((A.tensor B).op.comp a b c).e x y := by
  induction x using Tensor.ind with
  | ha => erw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply]; congr 1
  | hp x u i j hx hu =>
    induction y using Tensor.ind with
    | ha => erw [map_add,map_add]; congr 1
    | hp y v k l hy hv =>
      rw [DGCategory.comp_prod _ _ _ hu hy, op_comp _ _ _ _ hx hy, op_comp _ _ _ _ hu hv]
      erw [op_comp (A.tensor B) a b c ((product ..).deg hx hu) ((product ..).deg hy hv)]
      erw [DGCategory.comp_prod (A := A) (B := B) c b a hv hx]
      erw [map_smul, map_smul, LinearMap.smul_apply]
      simp only [smul_smul]
      congr 1

      rw [koszulSign_add, add_koszulSign, add_koszulSign, koszulSign_comm k j]
      calc
        _ = koszulSign j k * (koszulSign l j * koszulSign k i) * (koszulSign l i * koszulSign l i) := by rw [koszulSign_sq,mul_one]
        _ = _ := by ac_rfl

def oppositeTensor (A : Morita.IndexedCategory I) (B : Morita.IndexedCategory J) :
    Morita.DGFunctor (A.op ⊠ B.op) ((A ⊠ B).op) where
  obj := id
  map _ _ := Cochain.id _
  map_comp := opposite_times A.toCategory B.toCategory _ _ _
  map_unit _ := rfl

lemma oppositeTensor_h {i i'} (x : (A.op ⊠ B.op).cohomHom i i') :
    (Morita.toQuasiFunctor (oppositeTensor A B)).mapCohomology x = x := by
  rw [Morita.toQuasiFunctor_cohomology]
  change mapH (Cochain.id _) x = x
  rw [mapH_id]; rfl

open Morita.Kunneth in
private lemma bijective_tensorMap {X Y Z W : Cochain}
    (f : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y)
      (g : Morita.Cohomology Z →ₗ[ℂ] Morita.Cohomology W)
    (h : Morita.Cohomology (tensor X Z) →ₗ[ℂ] Morita.Cohomology (tensor Y W))
    (hf : Bijective f) (hg : Bijective g)
    (e : ∀ x z, h (Morita.crossProduct x z) = Morita.crossProduct (f x) (g z)) :
    Bijective h := by
  apply (Bijective.of_comp_iff _ tensorComparison_bijective).mp
  have sq : h ∘ tensorComparison X Z = tensorComparison Y W ∘ TensorProduct.map f g := by
    funext t
    dsimp only [Function.comp_apply]
    induction t using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod => exact e ..
  rw [sq]
  exact tensorComparison_bijective.comp (TensorProduct.map_bijective hf hg)

lemma fullyFaithful_tensor {L : Type} {D : Morita.IndexedCategory L} {f : I → K} {g : J → L}
    {F : Morita.QuasiFunctor A C f} {G : Morita.QuasiFunctor B D g}
    (h : F.FullyFaithful) (k : G.FullyFaithful) :
    (F.tensor G).FullyFaithful := by
  rintro ⟨i, j⟩ ⟨i', j'⟩
  exact bijective_tensorMap F.mapCohomology.toLinearMap G.mapCohomology.toLinearMap
    (F.tensor G).mapCohomology.toLinearMap (h i i') (k j j')
    (Morita.Kunneth.crossProduct_h F G)

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose
set_option genInjectivity false

structure SupportBound
    {f : I → J} (B : Morita.IndexedCategory J)
    (intoned : ∀ i, B.cohomHom (f i) (f i) → Prop)
    (a : Morita.PerfectHull A) (p : a.category → Set Degree) : Prop where
  bounds : a.category.DegreeSupport p
  invariant {i j} (u : B.cohomHom (f i) (f j)) (v : B.cohomHom (f j) (f i)) :
    Morita.Homogeneous 0 u → Morita.Homogeneous 0 v → intoned i (v ⋄ u) →
      p (a.includeObj i) ⊆ p (a.includeObj j)

variable {T : Morita.BundledCategory}

lemma ModuleFamily.supportBound
    (a : Morita.PerfectHull A)
    (H : ModuleFamily a.category T)
    {f : I → J} (r : Morita.QuasiFunctor A B.op f) (ff : r.FullyFaithful)
    (intoned : ∀ i, B.cohomHom (f i) (f i) → Prop)
    (done : T.IsComplete) {g : K → T} (gen : T.Generates g)
    (plays : ∀ {i} (x : A.cohomHom i i), Morita.Homogeneous 0 x → intoned i (r.mapCohomology x) →
      ∀ k, LeftBijective (H.row (g k)) (a.inclusion.mapCohomology x))
    (y) :
    SupportBound B intoned a (leftSupport (H.row y)) := by
  refine ⟨leftSupport.bounds _, ?_⟩
  intro i j u v gu gv it
  let lift {i j} := (r.mapCohomology (i := i) (i' := j)).inv (ff _ _)
  let w : A.cohomHom i i := lift u ⋄ lift v
  have gw : Morita.Homogeneous 0 w := by simpa using (lift.map_degree gu).mul (lift.map_degree gv)
  have e : r.mapCohomology w = Morita.opposite B (v ⋄ u) := by
    unfold w lift
    erw [Morita.QuasiFunctor.mapCohomology_mul, Morita.CohomologyMap.apply_inv,
        Morita.CohomologyMap.apply_inv]
    change (B.compPair ..).braided.H.e u v = (B.compPair ..).H.e v u
    rw [Pairing.braided_H _ gv gu, koszulSign_zero, one_smul]
  have ww := H.leftBijective a.perfect done gen _ (a.inclusion.mapCohomology.map_degree gw)
    (plays w gw (by rw [e]; exact it)) y
  rw [show w = _ ⋄ _ from rfl, Morita.QuasiFunctor.mapCohomology_mul] at ww
  exact ww.sub (a.inclusion.mapCohomology.map_degree (lift.map_degree gv))

section
variable {S : Morita.BundledCategory}

def leftFamily (L : Morita.LeftModule (S.underlying ⊠ T.underlying)) : ModuleFamily S T where
  row y := L.resL (S.underlying.leftFactor T.underlying y)
  bounds x := leftSupport.bounds (L.resL (S.underlying.rightFactor T.underlying x))

def rightFamily (L : Morita.LeftModule (S.underlying ⊠ T.underlying)) : ModuleFamily T S where
  row x := L.resL (S.underlying.rightFactor T.underlying x)
  bounds y := leftSupport.bounds (L.resL (S.underlying.leftFactor T.underlying y))

lemma leftFamily_leftBijective (L : Morita.LeftModule (S.underlying ⊠ T.underlying)) (y) {x}
    (f : S.cohomology x x) :
    LeftBijective ((leftFamily L).row y) f ↔ LeftBijective L (i := (x, y))
      (Morita.crossProduct f (T.one y)) := by
  have e (u : ((leftFamily L).row y).cohomology x ()) :
      f ▷ u = L.leftAction (i := (x, y)) (i' := (x, y)) (j := ()) (Morita.crossProduct f (T.one y)) u := by
    obtain ⟨_, _, rfl⟩ := (((leftFamily L).row y).c x ()).surj u
    obtain ⟨_, _, rfl⟩ := (S.homComplex ..).surj f
    rfl
  unfold LeftBijective
  rw [funext e]; rfl

lemma rightFamily_leftBijective (L : Morita.LeftModule (S.underlying ⊠ T.underlying)) (x) {y}
    (f : T.cohomology y y) :
    LeftBijective ((rightFamily L).row x) f ↔ LeftBijective L (i := (x, y))
      (Morita.crossProduct (S.one x) f) := by
  have e (u : ((rightFamily L).row x).cohomology y ()) :
      f ▷ u = L.leftAction (i := (x, y)) (i' := (x, y)) (j := ()) (Morita.crossProduct (S.one x) f) u := by
    obtain ⟨_, _, rfl⟩ := (((rightFamily L).row x).c y ()).surj u
    obtain ⟨_, _, rfl⟩ := (T.homComplex ..).surj f
    rfl
  unfold LeftBijective
  rw [funext e]; rfl

end

variable {I' J' : Type} {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
variable {f : I → I'} {g : J → J'} {q : I' × J' → K}
variable (a : Morita.PerfectHull A) (b : Morita.PerfectHull B)
variable (F : Morita.QuasiFunctor A A'.op f) (G : Morita.QuasiFunctor B B'.op g)
variable (D : Morita.QuasiFunctor (A' ⊠ B') C q) (P : Morita.RightModule C)

def InvertibleLeft (i : I') (x : A'.cohomHom i i) : Prop :=
  ∀ j, RightBijective P (D.mapCohomology (i := (i, j)) (i' := (i, j))
      (Morita.crossProduct x (B'.one j)))

def InvertibleRight (j : J') (x : B'.cohomHom j j) : Prop :=
  ∀ i, RightBijective P (D.mapCohomology (i := (i, j)) (i' := (i, j))
      (Morita.crossProduct (A'.one i) x))

structure HullSupport
    (a : Morita.PerfectHull A) (b : Morita.PerfectHull B)
    (f : I → I') (g : J → J')
    (D : Morita.QuasiFunctor (A' ⊠ B') C q) (P : Morita.RightModule C) where
  support : a.category → b.category → Set Degree
  evaluates i j : support (a.includeObj i) (b.includeObj j) = rightSupport P (q (f i, g j))
  leftFamily y : SupportBound A' (fun i => InvertibleLeft D P (f i)) a (support · y)
  rightFamily x : SupportBound B' (fun j => InvertibleRight D P (g j)) b (support x)

namespace ReflectionConstruction

variable (r : Morita.RightAdjoint D) (s : Morita.RightAdjoint (a.inclusion.tensor b.inclusion))

abbrev oppositeModule := leftOfOpposite (P ⊚ r.bimodule)

abbrev tensorModule :=
  (Morita.toQuasiFunctor (oppositeTensor A' B')).bimodule ⊚ oppositeModule D P r

abbrev restrictedModule := (F.tensor G).bimodule ⊚ tensorModule D P r

abbrev extendedModule := s.bimodule ⊚ restrictedModule F G D P r

lemma evaluates (i j) :
    leftSupport (extendedModule a b F G D P r s) (a.includeObj i, b.includeObj j) =
      rightSupport P (q (f i, g j)) :=
  (sigL_push (fullyFaithful_tensor a.fullyFaithful b.fullyFaithful) s _ (i,j)).trans <|
  (sigL_pull ..).trans <|
  (sigL_pull ..).trans <|
  (sigLeftOfOpposite ..).trans <|
    rightSupport_comp ..

lemma tensorModule_leftBijective {i : I' × J'} (x : (A'.op ⊠ B'.op).cohomHom i i)
    (h : Morita.Homogeneous 0 x) (u : RightBijective P (D.mapCohomology (i := i) (i' := i) x)) :
    LeftBijective (tensorModule D P r) x := by
  apply (leftBijective_pull ..).mpr
  rw [oppositeTensor_h]
  exact (leftBijective_leftOfOpposite (P ⊚ r.bimodule) (i := i) x h).mpr
    ((rightBijective_pull r P (i := i) x).mpr u)

lemma leftBijective {i j} (x : A.cohomHom i i) (y : B.cohomHom j j) (hx : Morita.Homogeneous 0 x)
    (hy : Morita.Homogeneous 0 y)
    (u : RightBijective P (D.mapCohomology (i := (f i, g j)) (i' := (f i, g j))
          (Morita.crossProduct (F.mapCohomology x) (G.mapCohomology y)))) :
    LeftBijective (extendedModule a b F G D P r s) (i := (a.includeObj i, b.includeObj j))
      (Morita.crossProduct (a.inclusion.mapCohomology x) (b.inclusion.mapCohomology y)) := by
  erw [←Morita.Kunneth.crossProduct_h a.inclusion b.inclusion x y]
  apply (leftBijective_push (fullyFaithful_tensor a.fullyFaithful b.fullyFaithful) s _
      (i := (i, j)) _).mpr
  apply (leftBijective_pull ..).mpr
  erw [Morita.Kunneth.crossProduct_h F G x y]
  exact tensorModule_leftBijective D P r (i := (f i, g j)) _
    ((F.mapCohomology.map_degree hx).crossProduct_zero (G.mapCohomology.map_degree hy)) u

def ofModule (ff : F.FullyFaithful) (gg : G.FullyFaithful) (r : Morita.RightAdjoint D)
    (s : Morita.RightAdjoint (a.inclusion.tensor b.inclusion)) :
    HullSupport a b f g D P where
  support x y := leftSupport (extendedModule a b F G D P r s) (x, y)
  evaluates := evaluates a b F G D P r s
  leftFamily y := (leftFamily (S := a.category) (T := b.category) (extendedModule a b F G D P r s)).supportBound a F ff _ b.perfect b.generates (by
    intro i x h u j
    rw [leftFamily_leftBijective]
    have w := leftBijective a b F G D P r s x (B.one j) h (B.one_degree j) (by
      rw [G.mapCohomology_one]; exact u _)
    rw [b.inclusion.mapCohomology_one] at w
    exact w) y
  rightFamily x := (rightFamily (S := a.category) (T := b.category) (extendedModule a b F G D P r s)).supportBound b G gg _ a.perfect a.generates (by
    intro j y h u i
    rw [rightFamily_leftBijective]
    have w := leftBijective a b F G D P r s (A.one i) y (A.one_degree i) h (by
      rw [F.mapCohomology_one]; exact u _)
    rw [a.inclusion.mapCohomology_one] at w
    exact w) x

end ReflectionConstruction

def reflectedSupport (ff : F.FullyFaithful) (gg : G.FullyFaithful) :
    HullSupport a b f g D P :=
  ReflectionConstruction.ofModule a b F G D P ff gg D.rightAdjointData
    (a.inclusion.tensor b.inclusion).rightAdjointData

lemma HullSupport.top (s : HullSupport a b f g D P)
    (h : ∀ k, Morita.BoundedAbove (rightSupport P k)) (x y) :
    Morita.BoundedAbove (s.support x y) := by
  exact bounds_top (s.leftFamily y).bounds a.generates a.perfect
    (fun i => bounds_top (s.rightFamily (a.includeObj i)).bounds b.generates b.perfect
      (fun j => (s.evaluates i j).symm ▸ h _) y) x

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport
