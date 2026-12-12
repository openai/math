import OAI.CategoryTheory.StrictBar.Functoriality

/-!
We sum signed pin potentials and descend the resulting compatible family to the limit over states.
-/

/-! Limits with potential. -/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BigradedDG.Curved Limits

variable {J : Type} [SmallCategory J]

lemma mem_grade_of_limit {F : J ⥤ Cochain} {c : Cone F} (hc : IsLimit c)
    (d : Degree) (x : ∀ j, F.obj j) (g : ∀ j, x j ∈ (F.obj j).G d)
    (w : ∀ {i j} (f : i ⟶ j), F.map f (x i) = x j) :
    ∃ y : c.pt, y ∈ c.pt.G d ∧ ∀ j, c.π.app j y = x j := by
  let l := isLimitOfPreserves (Chains.graded d ⋙ forget _) hc
  obtain ⟨⟨y, m⟩, h⟩ := ((Types.isLimit_iff _).mp ⟨l⟩
    (fun j => ⟨x j, g j⟩) (fun _ => Subtype.ext (w _))).exists
  exact ⟨y, m, fun j => congrArg Subtype.val (h j)⟩

variable {F : J ⥤ DG.DGCat} {c : Cone F}

lemma elt_ext (hc : IsLimit c) {a b} {x y : c.pt.homComplex a b}
    (h : ∀ j, (c.π.app j).map a b x = (c.π.app j).map a b y) : x = y :=
  Chains.limit_ext
    (show IsLimit (diagonalCone c a b) from fiberLimit hc ..) h

variable {A B D : DG.DGCat}

lemma sends_on {f : A ⟶ B} {p : Potential A} {q : Potential B}
    (t : PreservesPotential p q f) {a b} (e : f.obj a = b) :
    on f e e (p.val a) = q.val b := by subst b; exact t _

lemma limitPotential (hc : IsLimit c)
    (p : ∀ j, Potential (F.obj j))
    (t : ∀ {i j} (f : i ⟶ j), PreservesPotential (p i) (p j) (F.map f)) :
    ∃ q : Potential c.pt, ∀ j, PreservesPotential q (p j) (c.π.app j) := by
  have leg (a : c.pt.Obj) :
      ∃ x, x ∈ (c.pt.homComplex a a).G (0, 2) ∧
        ∀ j, (c.π.app j).map a a x = (p j).val ((c.π.app j).obj a) :=
    mem_grade_of_limit (show IsLimit (diagonalCone c a a) from fiberLimit hc ..) (0, 2)
      (fun j => (p j).val _) (fun j => (p j).deg _)
      (fun f => sends_on (t f) _)
  choose q g h using leg
  refine ⟨⟨q, g, ?_, ?_⟩, fun j a => h a j⟩
  · intro a
    refine elt_ext hc (fun j => ?_)
    exact (((c.π.app j).map a a).comm _).trans
      ((congrArg _ (h a j)).trans (((p j).closed _).trans (CochainMap.map_zero _).symm))
  · intro a b x
    refine elt_ext hc (fun j => ?_)
    refine ((c.π.app j).map_comp ..).trans (Eq.trans ?_ ((c.π.app j).map_comp ..).symm)
    rw [h, h]
    exact (p j).comm _

/-- Test the preservation equation after applying another functor. -/
def PreservesAfter (p : Potential A) (q : Potential B) (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  ∀ a, g.map (f.obj a) (f.obj a) (f.map a a (p.val a)) =
    g.map (f.obj a) (f.obj a) (q.val (f.obj a))

lemma preservesAfter {p : Potential A} {q : Potential B} {f : A ⟶ B} {g : B ⟶ D}
    {r : Potential D} (t : PreservesPotential q r g) (s : PreservesPotential p r (f ≫ g)) :
      PreservesAfter p q f g :=
  fun a => (s a).trans (t _).symm

lemma PreservesAfter.comp {p : Potential A} {q : Potential B} {f : A ⟶ B} {g : B ⟶ D}
    (t : PreservesAfter p q f g) {E : DG.DGCat} (e : D ⟶ E) : PreservesAfter p q f (g ≫ e) :=
  fun a => congrArg (e.map _ _).map (t a)

lemma test_limit (hc : IsLimit c)
    {p : Potential A} {q : Potential c.pt} {f : A ⟶ c.pt}
    (t : ∀ j, PreservesAfter p q f (c.π.app j)) : PreservesPotential p q f :=
  fun a => elt_ext hc (fun j => t j a)

lemma PreservesAfter.limit (hc : IsLimit c)
    {p : Potential A} {q : Potential B} {f : A ⟶ B} {g : B ⟶ c.pt}
    (t : ∀ j, PreservesAfter p q f (g ≫ c.π.app j)) : PreservesAfter p q f g :=
  fun a => elt_ext hc (fun j => t j a)

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG DG.DGCat

open BigradedDG.Curved

namespace PotentialSpace

variable {A B : DG.DGCat}

/-- Potentials as a submodule. -/
def potentials (A : DG.DGCat) : Submodule ℂ (∀ a, A.homComplex a a) where
  carrier := {f |
    (∀ a, f a ∈ (A.homComplex a a).G (0, 2)) ∧
    (∀ a, (A.homComplex a a).d (f a) = 0) ∧
    (∀ {a b} (x : A.homComplex a b),
      (A.comp _ _ _).e (f b) x = (A.comp _ _ _).e x (f a))}
  zero_mem' := ⟨(Potential.zero A).deg, (Potential.zero A).closed, (Potential.zero A).comm⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun a => add_mem (hf.1 _) (hg.1 _), fun a => ?_, fun {a b} x => ?_⟩
    · rw [Pi.add_apply, map_add, hf.2.1, hg.2.1, zero_add]
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, LinearMap.add_apply,
        hf.2.2, hg.2.2]
  smul_mem' z f h := by
    refine ⟨fun a => Submodule.smul_mem _ z (h.1 _), fun a => ?_, fun {a b} x => ?_⟩
    · rw [Pi.smul_apply, map_smul, h.2.1, smul_zero]
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, LinearMap.smul_apply, h.2.2]

def potentialsEquiv (A : DG.DGCat) : Potential A ≃ potentials A where
  toFun p := ⟨p.val, p.deg, p.closed, p.comm⟩
  invFun f := ⟨f.val, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance addGroup : AddCommGroup (Potential A) := (potentialsEquiv A).addCommGroup
scoped instance space : Module ℂ (Potential A) := (potentialsEquiv A).addEquiv.module ℂ

lemma add_val (p q : Potential A) (a) :
    (p + q).val a = p.val a + q.val a := rfl

lemma smul_val (z : ℂ) (p : Potential A) (a) :
    (z • p).val a = z • p.val a := rfl

def eval (a : A.Obj) : Potential A →ₗ[ℂ] A.homComplex a a where
  toFun p := p.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type*} [Fintype I]

lemma sum_val (p : I → Potential A) (a) :
    (∑ i, p i).val a = ∑ i, (p i).val a :=
  map_sum (eval a) p _

variable {f : A ⟶ B} {p p' : Potential A} {q q' : Potential B}

lemma sends_add (h : PreservesPotential p q f) (k : PreservesPotential p' q' f) :
    PreservesPotential (p+p') (q+q') f :=
  fun a => (map_add (f.map a a).map _ _).trans (congrArg₂ (·+·) (h a) (k a))

lemma sends_smul (z : ℂ) (h : PreservesPotential p q f) :
    PreservesPotential (z • p) (z • q) f :=
  fun a => (map_smul (f.map a a).map z _).trans (congrArg (z • ·) (h a))

lemma sends_sum {p : I → Potential A} {q : I → Potential B}
    (h : ∀ i, PreservesPotential (p i) (q i) f) :
    PreservesPotential (∑ i, p i) (∑ i, q i) f := by
  intro a
  rw [sum_val, sum_val]
  exact (map_sum (f.map a a).map (fun i => (p i).val a) _).trans
    (Finset.sum_congr rfl (fun i _ => h i a))

lemma tensorPotential_add (p p' : Potential A) (q q' : Potential B) :
    (p+p').externalTensor (q+q') = p.externalTensor q + p'.externalTensor q' := by
  refine potential_ext fun a => ?_
  rw [add_val]
  simp only [Potential.externalTensor, add_val, CochainMap.map_add]
  exact add_add_add_comm ..

lemma tensorPotential_smul (p : Potential A) (q : Potential B) (z : ℂ) :
    (z • p).externalTensor (z • q) = z • (p.externalTensor q) := by
  refine potential_ext fun a => ?_
  rw [smul_val]
  simp only [Potential.externalTensor, smul_val, CochainMap.map_smul, smul_add]

variable (A B) in
def onLeft : Potential A →ₗ[ℂ] Potential (A ⊗ B) where
  toFun p := p.externalTensor 0
  map_add' p q := by rw [← tensorPotential_add,zero_add]
  map_smul' z p := by rw [RingHom.id_apply,← tensorPotential_smul,smul_zero]

variable (A B) in
def onRight : Potential B →ₗ[ℂ] Potential (A ⊗ B) where
  toFun p := (0 : Potential A).externalTensor p
  map_add' p q := by rw [← tensorPotential_add,zero_add]
  map_smul' z p := by rw [RingHom.id_apply,← tensorPotential_smul,smul_zero]

lemma tensorPotential_eq (p : Potential A) (q : Potential B) :
    p.externalTensor q = PotentialSpace.onLeft A B p + onRight A B q := by
  simpa only [zero_add, add_zero] using! tensorPotential_add p 0 0 q

lemma sends_neg (h : PreservesPotential p q f) : PreservesPotential (-p) (-q) f := by
  simpa only [neg_one_smul] using sends_smul (-1) h

def opLinear (A : DG.DGCat) : Potential A →ₗ[ℂ] Potential (opp.obj A) where
  toFun := opPotential
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalClass (a : A.Obj) : Potential A →ₗ[ℂ] EndClass A a where
  toFun p := p.cls a
  map_add' p q := (A.homComplex a a).cl_add (p.closed a) (q.closed a)
  map_smul' z p := (A.homComplex a a).cl_smul (p.closed a) z

end PotentialSpace

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open BigradedDG.Curved PotentialSpace
open DG.SimplicialTotal (SimplexOp)

variable {P : SplitDiagram (MarkedContext C) DG.DGCat}
  (d : MarkedReduction P) (L : StrandPotentials P)
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {M : State x} {N : State y} {R : State z}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)
  {f : x ⟶ y} {g : x ⟶ z}

open Classical in
def pinPotential (p : StrictBar.Pin x) : Potential (A.term P) :=
  if h : p ∉ M.dark then (p.scale : ℂ) • L.slotPotential d A.markedContext (A.plug p).val
    ((A.plug_marked_iff p).mpr h) else 0

lemma pinPotential_fullyMarked {p} (h : p ∉ M.dark) :
    A.pinPotential d L p = (p.scale : ℂ) • L.slotPotential d A.markedContext (A.plug p).val
      ((A.plug_marked_iff p).mpr h) :=
  dite_eq_left h

lemma pinPotential_dark {p} (h : p ∈ M.dark) : A.pinPotential d L p = 0 :=
  dite_eq_right (not_not.mpr h)

def totalPotential : Potential (A.term P) := ∑ p, A.pinPotential d L p

lemma edge_scale {p} (e : M.peer p ≠ p) :
    (M.peer p).scale = -p.scale := by
  change (if (M.peer p).sign then (M.peer p).weight else -(M.peer p).weight) =
    -(if p.sign then p.weight else -p.weight)
  rw [M.weight_peer]
  have := M.signs _ e
  cases h : (M.peer p).sign <;> cases k : p.sign <;> simp [h, k] at this ⊢

lemma pinPotential_edge {p} (e : M.peer p ≠ p) :
    A.pinPotential d L (M.peer p) = -A.pinPotential d L p := by
  by_cases h : p ∈ M.dark
  · rw [A.pinPotential_dark d L (M.close h), A.pinPotential_dark d L h, neg_zero]
  have t : M.peer p ∉ M.dark := fun k => h ((M.dark_peer _).mp k)
  rw [A.pinPotential_fullyMarked d L t, A.pinPotential_fullyMarked d L h, edge_scale e,
      Complex.ofReal_neg, neg_smul]
  simp only [A.toMatchedExpansion.plug_peer]

open Classical in
lemma totalPotential_restrictDark {K : State x} (e : K ≤ M) :
    A.totalPotential d L = ∑ p, if p ∈ K.dark then 0 else A.pinPotential d L p := by
  unfold totalPotential
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_involution (fun p _ => K.peer p) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun _ _ => K.involutive _)
  · intro p _
    rw [K.dark_peer]
    by_cases h : p ∈ K.dark
    · have k := (State.adds e).stays _ (K.edge h)
      have g : M.peer p ≠ p := by rw [← k]; exact K.edge h
      rw [ite_eq_left h, ite_eq_left h, sub_zero, sub_zero, k, pinPotential_edge d L A g,
          add_neg_cancel]
    · rw [ite_eq_right h, ite_eq_right h, sub_self, sub_self, zero_add]
  · intro p _ ne
    exact K.edge (by by_contra h; exact ne (by rw [ite_eq_right h, sub_self]))

lemma totalPotential_change {K : State x} (B : DecoratedExpansion n K) (e : M ≤ K) :
    PreservesPotential (A.totalPotential d L) (B.totalPotential d L) (A.changeTo P B e) := by
  classical
  rw [B.totalPotential_restrictDark d L e, totalPotential]
  refine sends_sum fun p => ?_
  by_cases h : p ∈ M.dark
  · rw [ite_eq_left h, A.pinPotential_dark d L h]
    exact sendsZero _
  have t : p ∉ K.dark := fun k => h ((State.adds e).reflectsDark k)
  rw [ite_eq_right h, A.pinPotential_fullyMarked d L h, B.pinPotential_fullyMarked d L t]
  apply sends_smul
  have s := compatibleStates_id.mpr e
  have w := A.extensionMap_slotMap B (𝟙 n) s p
  rw [back_id] at w
  exact L.map d (A.extensionMap_active B _ s (.id _)) _ _ w

lemma totalPotential_sendsZero (h : x.Portless) : A.totalPotential d L = 0 :=
  letI := Pin.empty h
  by simp only [totalPotential, Fintype.sum_empty]

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open BigradedDG.Curved PotentialSpace

variable {P : SplitDiagram (MarkedContext C) DG.DGCat}

lemma StrandPotentials.fork_left (L : StrandPotentials P) (d : MarkedReduction P)
    {x y z : MarkedContext C} {f : x ⟶ y} {g : x ⟶ z} (c : Complementary f g)
    {i : Slot x} {j : Slot y}
    (hi : i ∈ x.marked) (hj : j ∈ y.marked)
    (w : slotMap f i = some j) :
    PreservesPotential (L.slotPotential d x i hi) ((L.slotPotential d y j hj).externalTensor
        (.zero _)) (P.fork c) := by
  let p : ActiveFactor f := default
  let q : ActiveFactor g := default
  rw [P.fork_eq c p q]
  have s : i ∈ live p.map := by rw [p.live_map]; exact ⟨_,w⟩
  obtain ⟨k, t⟩ := s
  have u : slotMap p.tail k = some j := by
    rw [← p.w, slotMap_comp, t] at w
    exact w
  exact (L.split_left d (p.cuts q c) hi (p.map.marked t hi) t).comp
    (tensorPotential_map (L.map d p.active _ hj u) (sendsZero _))

private lemma sum_pull {X Y G : Type*} [Fintype X] [Fintype Y] [AddCommMonoid G]
    (f : X → G) (b : Y → X) (i : Function.Injective b)
    (h : ∀ x, f x ≠ 0 → ∃ y, b y = x) :
    ∑ x, f x = ∑ y, f (b y) := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.image b, f x := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro x _ t
      by_contra u
      obtain ⟨y, rfl⟩ := h x u
      exact t (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    _ = _ := Finset.sum_image i.injOn

namespace DecoratedExpansion

open DG.SimplicialTotal (SimplexOp)

variable
  (d : MarkedReduction P) (L : StrandPotentials P)
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {M : State x} {N : State y} {R : State z}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)
  {f : x ⟶ y} {g : x ⟶ z}

abbrev invScalar (k : ℝˣ) : ℂ := ((k : ℝ) : ℂ)⁻¹

lemma invScalar_one : invScalar 1 = 1 := by simp [invScalar]

lemma preimage_weight {r : ℝˣ} (s : WeightedSites.Carries f r) (p : StrictBar.Pin y) :
    ((pullPin f p).scale : ℂ) = invScalar r * (p.scale : ℂ) := by
  have t : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne_zero
  rw [back_scale s p, Complex.ofReal_mul, invScalar, inv_mul_cancel_left₀ t]

def survivingPotential (f : x ⟶ y) : Potential (A.term P) :=
  ∑ p, A.pinPotential d L (pullPin f p)

lemma totalPotential_active (t : CompatibleStates f M N) (a : Active f) :
    A.totalPotential d L = A.survivingPotential d L f :=
  sum_pull (A.pinPotential d L) (pullPin f) (back_injective f) (fun _ h =>
    t.pale_live (fun e => h (A.pinPotential_dark d L e)) (a _))

lemma totalPotential_componentMap (φ : n ⟶ m) (t : ExactState f M N) (a : Active f)
    {r : ℝˣ} (s : WeightedSites.Carries f r) :
    PreservesPotential (A.totalPotential d L) (invScalar r • B.totalPotential d L)
      (A.componentMap P B φ t.compatibleStates a) := by
  rw [A.totalPotential_active d L t.compatibleStates a, survivingPotential, totalPotential,
      Finset.smul_sum]
  refine sends_sum fun p => ?_
  by_cases h : p ∈ N.dark
  · rw [B.pinPotential_dark d L h, A.pinPotential_dark d L ((t.dark _).mpr h), smul_zero]
    exact sendsZero _
  have u : pullPin f p ∉ M.dark := fun d => h ((t.dark p).mp d)
  rw [A.pinPotential_fullyMarked d L u, B.pinPotential_fullyMarked d L h, smul_smul,
      ← preimage_weight s]
  exact sends_smul _ (L.map d _ _ _ (A.extensionMap_slotMap B φ t.compatibleStates p))

lemma totalPotential_pair (c : Complementary f g) (t : CompatibleStates f M N)
    (u : CompatibleStates g M R) :
    A.totalPotential d L = A.survivingPotential d L f + A.survivingPotential d L g := by
  let b : StrictBar.Pin y ⊕ StrictBar.Pin z → StrictBar.Pin x := Sum.elim (pullPin f) (pullPin g)
  have apart (p q) : pullPin f p ≠ pullPin g q := by
    intro e
    have l : (pullPin g q).slot ∈ live g := ⟨_, back_slotMap ..⟩
    rw [← e, c] at l
    exact l ⟨_, back_slotMap ..⟩
  have i : Function.Injective b := by
    rintro (p|p) (q|q) e
    · exact congrArg Sum.inl (back_injective f e)
    · exact (apart p q e).elim
    · exact (apart q p e.symm).elim
    · exact congrArg Sum.inr (back_injective g e)
  have allp (p) (h : A.pinPotential d L p ≠ 0) : ∃ q, b q = p := by
    have k : p ∉ M.dark := fun e => h (A.pinPotential_dark d L e)
    by_cases l : p.slot ∈ live f
    · obtain ⟨q, e⟩ := t.pale_live k l
      exact ⟨Sum.inl q, e⟩
    · obtain ⟨q, e⟩ := u.pale_live k (by rw [c]; exact l)
      exact ⟨Sum.inr q, e⟩
  exact (sum_pull _ b i allp).trans (Fintype.sum_sum_type (fun q => A.pinPotential d L (b q)))

lemma totalPotential_half (φ : n ⟶ m) (ψ : n ⟶ k)
    (c : Cuts f g) (t : ExactState f M N) (u : CompatibleStates g M R) :
    PreservesPotential (A.survivingPotential d L f) (onLeft _ _ (B.totalPotential d L))
      (A.splitComponent P B H φ ψ t.compatibleStates u c.complementary) := by
  rw [survivingPotential, totalPotential, map_sum]
  refine sends_sum fun p => ?_
  by_cases h : p ∈ N.dark
  · rw [B.pinPotential_dark d L h, A.pinPotential_dark d L ((t.dark _).mpr h), map_zero]
    exact sendsZero _
  have v : pullPin f p ∉ M.dark := fun d => h ((t.dark p).mp d)
  rw [A.pinPotential_fullyMarked d L v, B.pinPotential_fullyMarked d L h, map_smul,
    preimage_weight (WeightedSites.carries_proj c.fst), invScalar_one, one_mul]
  exact sends_smul _ (L.fork_left d (A.extensionMap_splays B H φ ψ t.compatibleStates u
        c.complementary)
    _ _ (A.extensionMap_slotMap B φ t.compatibleStates p))

lemma totalPotential_splitComponent (φ : n ⟶ m) (ψ : n ⟶ k)
    (c : Cuts f g) (t : ExactState f M N) (u : ExactState g M R) :
    PreservesPotential (A.totalPotential d L) ((B.totalPotential d L).externalTensor
        (H.totalPotential d L))
      (A.splitComponent P B H φ ψ t.compatibleStates u.compatibleStates c.complementary) := by
  rw [A.totalPotential_pair d L c.complementary t.compatibleStates u.compatibleStates,
      tensorPotential_eq]
  refine sends_add (A.totalPotential_half d L B H φ ψ c t u.compatibleStates) ?_
  rw [splitComponent, P.fork_flip (A.extensionMap_splays H B ψ φ u.compatibleStates
        t.compatibleStates c.flip.complementary)]
  exact (A.totalPotential_half d L H B ψ φ c.flip u t.compatibleStates).comp
    (tensorPotential_flip _ _)

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open BigradedDG.Curved PotentialSpace
open DG.SimplicialTotal (SimplexOp)

variable {P : SplitDiagram (MarkedContext C) DG.DGCat}
  (d : MarkedReduction P) (L : StrandPotentials P)
  {x y z : WeightedSites C true} {n m k : SimplexOp}
  {M : State x} {N : State y} {R : State z}
  (A : DecoratedExpansion n M) (B : DecoratedExpansion m N) (H : DecoratedExpansion k R)
  {f : x ⟶ y} {g : x ⟶ z}

open Limits

lemma limitPotential_exists (n : SimplexOp) (x : WeightedSites C true) :
    ∃ q : Potential (stateLimit P n x),
      ∀ {M : State x} (A : DecoratedExpansion n M), PreservesPotential q (A.totalPotential d L)
        (A.componentProj P) := by
  obtain ⟨q, t⟩ := StrictBar.limitPotential (limit.isLimit (stateDiagram P n x))
    (fun M => (model n M).totalPotential d L)
    (fun f => totalPotential_change d L _ _ (leOfHom f))
  exact ⟨q, fun {M} A => (t M).comp (totalPotential_change d L _ A le_rfl)⟩

def limitPotential (n : SimplexOp) (x : WeightedSites C true) : Potential (stateLimit P n x) :=
  (limitPotential_exists d L n x).choose

lemma limitPotential_componentProj :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x) (A.totalPotential d L)
      (A.componentProj P) :=
  (limitPotential_exists ..).choose_spec _

variable {D : DG.DGCat} {p : Potential D}

lemma test_componentProj {q : Potential (stateLimit P n x)} {r : D ⟶ stateLimit P n x}
    (h : ∀ {M : State x} (A : DecoratedExpansion n M), PreservesAfter p q r (A.componentProj P)) :
    PreservesPotential p q r :=
  test_limit (limit.isLimit (stateDiagram P n x)) (fun M => by
    have := h (model n M)
    rw [model_componentProj] at this
    exact this)

attribute [local instance] left_limits right_limits

lemma test_pair {q : Potential (stateLimit P m y ⊗ stateLimit P k z)}
    {r : D ⟶ stateLimit P m y ⊗ stateLimit P k z}
    (h : ∀ {N : State y} {R : State z} (B : DecoratedExpansion m N) (H : DecoratedExpansion k R),
      PreservesAfter p q r (B.componentProj P ⊗ₘ H.componentProj P)) : PreservesPotential p q r := by
  refine test_limit (isLimitOfPreserves (tensorRight (stateLimit P k z))
    (limit.isLimit (stateDiagram P m y))) (fun N => ?_)
  let B := model m N
  refine PreservesAfter.limit (isLimitOfPreserves (tensorLeft (B.term P))
    (limit.isLimit (stateDiagram P k z))) (fun R => ?_)
  have := h (model m N) (model k R)
  rw [model_componentProj, model_componentProj, tensorHom_def] at this
  exact this

lemma limitPotential_zero (n : SimplexOp) (h : x.Portless) :
    (DecoratedExpansion.limitPotential d L n x).IsZero := by
  have : PreservesPotential (DecoratedExpansion.limitPotential d L n x) 0 (𝟙 _) := by
    refine test_componentProj (fun A => preservesAfter (sendsZero _) ?_)
    rw [id_comp]
    have t := A.limitPotential_componentProj d L
    rw [A.totalPotential_sendsZero d L h] at t
    exact t
  exact fun a => this a

lemma limitPotential_activeMap (φ : n ⟶ m) (a : Active f) {r : ℝˣ} (s : WeightedSites.Carries f r) :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x)
      (invScalar r • DecoratedExpansion.limitPotential d L m y) (activeMap P φ a) := by
  refine test_componentProj (fun {N} B => preservesAfter
      (sends_smul _ (B.limitPotential_componentProj d L)) ?_)
  obtain ⟨M, t⟩ := exactState_active a N
  let A := model n M
  rw [activeMap_componentProj P φ a A B t.compatibleStates]
  exact (A.limitPotential_componentProj d L).comp (A.totalPotential_componentMap d L B φ t a s)

lemma limitPotential_simplex (φ : n ⟶ m) (x) :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x)
      (DecoratedExpansion.limitPotential d L m x) (activeMap P φ (.id x)) := by
  have t := limitPotential_activeMap d L φ (.id x) (WeightedSites.carries_proj (proj_id x))
  rw [invScalar_one, one_smul] at t
  exact t

lemma limitPotential_splitLimit (φ : n ⟶ m) (ψ : n ⟶ k) (c : Cuts f g) :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x)
      ((DecoratedExpansion.limitPotential d L m y).externalTensor
        (DecoratedExpansion.limitPotential d L k z))
      (splitLimit P φ ψ c.complementary) := by
  refine test_pair (fun {N R} B H =>
    preservesAfter (tensorPotential_map (B.limitPotential_componentProj d L) (H.limitPotential_componentProj d L)) ?_)
  obtain ⟨M, t, u⟩ := exactState_pair c.complementary N R
  let A := model n M
  rw [splitLimit_componentProj P φ ψ c.complementary A B H t.compatibleStates u.compatibleStates]
  exact (A.limitPotential_componentProj d L).comp (A.totalPotential_splitComponent d L B H φ ψ c t
      u)

end DecoratedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG OAI.Algebra.BigradedComplex
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DecoratedExpansion

open BigradedDG.Curved PotentialSpace DG.DGCat Limits
open DG.SimplicialTotal (SimplexOp)

variable {P Q : SplitDiagram (MarkedContext C) DG.DGCat}
  (d : MarkedReduction P) (e : MarkedReduction Q)
  {L : StrandPotentials P} {L' : StrandPotentials Q}
  {x : WeightedSites C true} {n : SimplexOp}
  {M : State x} (A : DecoratedExpansion n M)

lemma totalPotential_sends {w : P ⟶ Q} (h : L.SendsPotentials L' w) :
    PreservesPotential (A.totalPotential d L) (A.totalPotential e L') (w.app A.markedContext) := by
  refine sends_sum fun p => ?_
  by_cases t : p ∈ M.dark
  · rw [A.pinPotential_dark d L t, A.pinPotential_dark e L' t]
    exact sendsZero _
  rw [A.pinPotential_fullyMarked d L t, A.pinPotential_fullyMarked e L' t]
  exact sends_smul _ (h.slotPotential d e _)

lemma limitPotential_limitMap {w : P ⟶ Q} (h : L.SendsPotentials L' w) (n : SimplexOp) (x) :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x)
      (DecoratedExpansion.limitPotential e L' n x) (limitMap w n x) := by
  refine test_componentProj (fun B => preservesAfter (B.limitPotential_componentProj e L') ?_)
  rw [limitMap_componentProj]
  exact (B.limitPotential_componentProj d L).comp (B.totalPotential_sends d e h)

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

lemma mirror_pinPotential (J : StrandPotentials Q) (p : StrictBar.Pin x) :
    -(opLinear ((A.mirrorExtension s hs).term Q)
      ((A.mirrorExtension s hs).pinPotential e J (mirrorPin s hs x p))) =
        A.pinPotential (e.mirror s hs) (J.mirror s hs) p := by
  by_cases h : p ∈ M.dark
  · have k := (M.mirrorExtension_dark s hs p).mpr h
    rw [(A.mirrorExtension s hs).pinPotential_dark e J k, map_zero, neg_zero,
      A.pinPotential_dark _ _ h]
  have k := mt (M.mirrorExtension_dark s hs p).mp h
  rw [(A.mirrorExtension s hs).pinPotential_fullyMarked e J k, mirror_scale, Complex.ofReal_neg,
      map_smul, neg_smul, neg_neg]
  rw [A.pinPotential_fullyMarked _ _ h, J.slotPotential_mirror s hs e]
  rfl

lemma mirror_totalPotential (J : StrandPotentials Q) :
    -(opPotential ((A.mirrorExtension s hs).totalPotential e J)) =
      A.totalPotential (e.mirror s hs) (J.mirror s hs) := by
  change -(opLinear ((A.mirrorExtension s hs).term Q) _) = _
  rw [totalPotential, map_sum, ← Finset.sum_neg_distrib]
  exact (Fintype.sum_equiv (mirrorPin s hs x)
    (fun p => A.pinPotential (e.mirror s hs) (J.mirror s hs) p)
    (fun p => -opLinear ((A.mirrorExtension s hs).term Q) ((A.mirrorExtension s hs).pinPotential e J p))
    (fun p => (A.mirror_pinPotential e s hs J p).symm)).symm

local notation "S" => flipped s hs

lemma test_opProjection {D : DG.DGCat} {p : Potential D}
    {q : Potential (opp.obj (stateLimit Q n ((S).obj x)))}
    {r : D ⟶ opp.obj (stateLimit Q n ((S).obj x))}
    (h : ∀ {M : State x} (B : DecoratedExpansion n M), PreservesAfter p q r
        (B.opProjection Q s hs)) :
    PreservesPotential p q r := by
  refine test_limit (isLimitOfPreserves opp
    (limit.isLimit (stateDiagram Q n ((S).obj x)))) (fun N => ?_)
  obtain ⟨M, rfl⟩ := (State.mirrorExtensionIso x s hs).surjective N
  let B := model n M
  change PreservesAfter p q r (opp.map (limitProj Q n _))
  rw [← model_componentProj, ← (B.mirrorExtension s hs).componentProj_change Q _ le_rfl,
      opp.map_comp]
  exact (h B).comp _

lemma limitPotential_opMap {w : P ⟶ (mirrorMarkedContext s hs).obj Q}
    (h : L.SendsPotentials (L'.mirror s hs) w)
    (n : SimplexOp) (x) :
    PreservesPotential (DecoratedExpansion.limitPotential d L n x)
      (-(opPotential (DecoratedExpansion.limitPotential e L' n ((S).obj x))))
      (opMap s hs w n x) := by
  refine test_opProjection s hs (fun B => preservesAfter
      (sends_neg (opPotential_sends ((B.mirrorExtension s hs).limitPotential_componentProj e L')))
      ?_)
  rw [opMap_componentProj s hs w B, B.mirror_totalPotential e s hs]
  exact (B.limitPotential_componentProj d L).comp (B.totalPotential_sends d (e.mirror s hs) h)

end DecoratedExpansion

end

end OAI.CategoryTheory.StrictBar
