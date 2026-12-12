import OAI.Geometry.ExoticSphere.Disk.CoordinateActions

/-!
Invariant projection gives the linear evaluations for the ordinary and twisted disk diagrams.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.EquivariantModules
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  Holonomy
open _root_.CategoryTheory Function
open scoped Classical TensorProduct

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {G : Type} [Group G] {O : CoordinateRing G} {r : RegularGroup O}
variable {K : J → Type} [∀ x, AddCommGroup (K x)] [∀ x, Module ℂ (K x)]
variable {s : EquivariantDiagram r K} {bit : ∀ ⦃x y : J⦄, (x ⟶ y) → Bool}
variable {x y a b o : J}

local notation "L" => SlotSystem.slots J
local notation "V" x:max => rightInvariants (s.act x)

namespace EquivariantDiagram

def diagram (s : EquivariantDiagram r K) : ActiveCat J ⥤ Type where
  obj x := K x.underlying
  map f := ↾(s.map f.active)
  map_id x := by ext k; exact s.map_id _ k
  map_comp f g := by ext k; exact s.map_comp f.active g.active k

private theorem iloc_of_wire {f : x ⟶ y} (hf : Active f) {d : Slot x → Slot y}
    (h : ∀ i, slotMap f i = some (d i)) : (L).targetSlot hf = d :=
  funext fun i => Option.some.inj (((L).loc_active hf i).symm.trans (h i))

private theorem exists_arity (n : ℕ) : ∃ x : AtlasContexts diskAtlas, arity x = n := by
  refine ⟨AtlasContexts.list .unit (n := n) (fun _ => ()), ?_⟩
  change Nat.card (Fin n) = _
  simp

def diskWiring {D : AtlasContexts diskAtlas → Type}
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)]
    (s : EquivariantDiagram r D) (st : s.DiskStable) :
    WiringLaws s (fun _ _ _ => false) where
  mode := false
  comp _ _ := rfl
  proj _ := rfl
  clip _ := rfl
  exists_arity := exists_arity
  route {x y} τ d := by
    obtain ⟨f, h⟩ := AtlasContexts.routes_exist (x := ⟨x⟩) (y := ⟨y⟩) d
    exact ⟨f.underlying, f.active, by simp, iloc_of_wire f.active h⟩
  same {x y f g} hf hg _ e := by
    have st' : AtlasContexts.Stable s.diagram := fun x _ h =>
      (isIso_iff_bijective _).mpr (st x _ h)
    have h := AtlasContexts.map_same (x := ⟨x⟩) (y := ⟨y⟩)
      s.diagram st' ⟨f, hf⟩ ⟨g, hg⟩ e
    exact LinearMap.ext fun k => ConcreteCategory.congr_hom h k

def rightInvariantsWiringLaws {D : ReflectionContexts diskReflections → Type}
    [∀ x, AddCommGroup (D x)] [∀ x, Module ℂ (D x)]
    (s : EquivariantDiagram r D) (st : s.TwistedStable) :
    WiringLaws s (fun _ _ f => ReflectionContexts.flip f) where
  mode := true
  comp _ _ := rfl
  proj hp := ReflectionContexts.flip_proj hp
  clip _ := by simp
  exists_arity n := by
    obtain ⟨x, e⟩ := exists_arity n
    exact ⟨(includeDirect diskReflections).obj x, e⟩
  route {x y} τ d := by
    obtain ⟨f, b, h⟩ := ReflectionContexts.routes_exist (x := ⟨x⟩) (y := ⟨y⟩) τ d
    exact ⟨f.underlying, f.active, by simpa using b, iloc_of_wire f.active h⟩
  same {x y f g} hf hg b e := by
    have st' :
        AtlasContexts.Stable (ReflectionContexts.includeDirectPart ⋙ s.diagram) := fun x _ h =>
      (isIso_iff_bijective _).mpr (st x _ h)
    have h := ReflectionContexts.map_same (x := ⟨x⟩) (y := ⟨y⟩)
      s.diagram st' ⟨f, hf⟩ ⟨g, hg⟩ b e
    exact LinearMap.ext fun k => ConcreteCategory.congr_hom h k

end EquivariantDiagram

namespace WiringLaws

variable (A : WiringLaws s bit)

def union {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (V a × V b) →ₗ[ℂ] V x :=
  (A.mapInvariants false ((L).sourceSlot c.fst)).coprod (A.mapInvariants false
      ((L).sourceSlot c.snd))

def contractCoefficients (a b : J) : (K a ⊗[ℂ] productCoordinates O b) →ₗ[ℂ] V a :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun k φ => ev 1 φ • A.π a k)
    (by intros; simp [smul_add])
    (by intros; simp only [map_smul]; exact smul_comm ..)
    (by intros; simp [add_smul])
    (by intros; simp [mul_smul])

theorem contractCoefficients_tmul (k : K a) (φ : productCoordinates O b) :
    A.contractCoefficients a b (k ⊗ₜ[ℂ] φ) = ev 1 φ • A.π a k := by
  rw [contractCoefficients, TensorProduct.lift.tmul]; rfl

theorem contractCoefficients_one (v : V a) :
    A.contractCoefficients a b (v.val ⊗ₜ[ℂ] 1) = v := by
  rw [A.contractCoefficients_tmul, map_one, one_smul]
  exact (A.invariantProjection a).retract v

theorem π_lift {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (z : K a ⊗[ℂ] productCoordinates O b) :
    A.π x (TensorProduct.lift (s.join c) z) =
      A.mapInvariants false ((L).sourceSlot c.fst) (A.contractCoefficients a b z) := by
  induction z with
  | tmul k φ => rw [TensorProduct.lift.tmul, A.π_join, A.contractCoefficients_tmul, map_smul]
  | add _ _ ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']

theorem joins_one {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (v : V a) (w : V b) :
    s.joins c (v.val ⊗ₜ[ℂ] 1, w.val ⊗ₜ[ℂ] 1) = (A.union c (v, w)).val := by
  simp only [EquivariantDiagram.joins, LinearMap.coprod_apply, TensorProduct.lift.tmul,
    A.join_eq, map_one, A.mul_one]
  rfl

theorem union_bijective (lin : s.Linear)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    Bijective (A.union c) := by
  constructor
  · rintro ⟨v, w⟩ ⟨v', w'⟩ e
    have h := (lin.bijective c).injective
      ((A.joins_one c v w).trans ((congrArg Subtype.val e).trans (A.joins_one c v' w').symm))
    replace h := congrArg (Prod.map (A.contractCoefficients a b) (A.contractCoefficients b a)) h
    simpa only [Prod.map_apply, A.contractCoefficients_one] using h
  · intro v
    obtain ⟨⟨y, z⟩, h⟩ := (lin.bijective c).surjective v.val
    refine ⟨(A.contractCoefficients a b y, A.contractCoefficients b a z), ?_⟩
    have e : A.π x (s.joins c (y, z)) = v := by
      rw [h]; exact (A.invariantProjection x).retract v
    simp only [EquivariantDiagram.joins, LinearMap.coprod_apply, map_add, A.π_lift] at e
    exact e

/-! ## From cuts to slots -/

def collect (o x : J) : (Slot x → V o) →ₗ[ℂ] V x where
  toFun v := ∑ᶠ i, A.mapInvariants false (fun _ => i) (v i)
  map_add' v w := by
    let := Fintype.ofFinite (Slot x)
    simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' t v := by
    let := Fintype.ofFinite (Slot x)
    simp [finsum_eq_sum_of_fintype, Finset.smul_sum]

theorem collect_apply [Fintype (Slot x)] (v : Slot x → V o) :
    A.collect o x v = ∑ i, A.mapInvariants false (fun _ => i) (v i) :=
  finsum_eq_sum_of_fintype _

theorem collect_cut {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (v : Slot x → V o) :
    A.collect o x v =
      A.union c (A.collect o a (v ∘ (L).sourceSlot c.fst),
        A.collect o b (v ∘ (L).sourceSlot c.snd)) := by
  let := Fintype.ofFinite (Slot x)
  let := Fintype.ofFinite (Slot a)
  let := Fintype.ofFinite (Slot b)
  let e : Slot a ⊕ Slot b ≃ Slot x := (L).sum c
  simp only [union, LinearMap.coprod_apply, A.collect_apply, map_sum, A.mapInvariants_mapInvariants]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

theorem collect_cut_bijective (lin : s.Linear)
    {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (ia : Bijective (A.collect o a)) (ib : Bijective (A.collect o b)) :
    Bijective (A.collect o x) := by
  have e : (A.collect o x : _ → _) =
      (A.union c) ∘ Prod.map (A.collect o a) (A.collect o b) ∘ (L).parts c :=
    funext (A.collect_cut c)
  rw [e]
  exact (A.union_bijective lin c).comp ((ia.prodMap ib).comp ((L).parts c).bijective)

theorem collect_one [Unique (Slot x)] (v : Slot x → V o) :
    A.collect o x v = A.mapInvariants false (fun _ => default) (v default) := by
  rw [A.collect_apply, Fintype.sum_unique]

theorem collect_one_bijective [Unique (Slot x)] [Unique (Slot o)] :
    Bijective (A.collect o x) := by
  let inverse (w : V x) (_ : Slot x) : V o := A.mapInvariants false (fun _ => default) w
  have lo (w : Slot x → V o) : inverse (A.collect o x w) = w := by
    funext i
    rw [A.collect_one]
    dsimp only [inverse]
    rw [A.mapInvariants_mapInvariants, Subsingleton.elim i default]
    have e : (fun _ : Slot o => (default : Slot o)) = id :=
      funext fun _ => Subsingleton.elim _ _
    exact (congrArg (fun d => A.mapInvariants false d (w default)) e).trans (A.mapInvariants_id _)
  have hi (w : V x) : A.collect o x (inverse w) = w := by
    rw [A.collect_one]
    dsimp only [inverse]
    rw [A.mapInvariants_mapInvariants]
    have e : (fun _ : Slot x => (default : Slot x)) = id :=
      funext fun _ => Subsingleton.elim _ _
    exact (congrArg (fun d => A.mapInvariants false d w) e).trans (A.mapInvariants_id _)
  exact ⟨LeftInverse.injective lo, RightInverse.surjective hi⟩

theorem collect_bijective (lin : s.Linear) [Unique (Slot o)] (x : J) :
    Bijective (A.collect o x) := by
  induction h : arity x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h0 : n = 0
    · have := arity_eq_zero.mp (h.trans h0)
      have := lin.subsingleton_empty this
      exact ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
    by_cases h1 : n = 1
    · have ho : arity o = 1 := by simp [arity]
      let e := matchSlot ((h.trans h1).trans ho.symm)
      let : Unique (Slot x) := {
        default := e.symm default
        uniq _ := e.injective (Subsingleton.elim _ _)
      }
      exact A.collect_one_bijective
    obtain ⟨a, b, p, q, c, ha, hb⟩ := Splitting.exists_split x 1 (n-1) (by omega)
    exact A.collect_cut_bijective lin c (ih _ (by omega) a ha) (ih _ (by omega) b hb)

theorem collect_self [Unique (Slot o)] (v : Slot o → V o) (i : Slot o) :
    A.collect o o v = v i := by
  have e : (fun _ : Slot o => (default : Slot o)) = id :=
    funext fun _ => Subsingleton.elim _ _
  rw [A.collect_one, e, A.mapInvariants_id, Subsingleton.elim i default]

theorem collect_act (g : Slot x → G) (v : Slot x → V o) :
    A.collect o x (pointwise (diagonalRep s o) x g v) =
      diagonalAction (s.act x) g (A.collect o x v) := by
  let := Fintype.ofFinite (Slot x)
  rw [A.collect_apply, A.collect_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => A.mapInvariants_act false (fun _ => i) g (v i)

variable {z' : G →* G} {hz : IsRegular O O z'} {S : ∀ x, K x →ₗ[ℂ] K x}

theorem twist_collect (b : s.RespectsAutomorphism hz S) (v : Slot x → V o) :
    twist b x (A.collect o x v) = A.collect o x (fun i => twist b o (v i)) := by
  let := Fintype.ofFinite (Slot x)
  simp only [A.collect_apply, map_sum, A.twist_mapInvariants]

theorem mapInvariants_collect [Fintype (Slot x)] (τ : Bool)
    (d : Slot x → Slot y) (v : Slot x → V o) :
    A.mapInvariants τ d (A.collect o x v) =
      A.collect o y (fun j => ∑ i, if d i = j then A.mapInvariants τ id (v i) else 0) := by
  let := Fintype.ofFinite (Slot y)
  rw [A.collect_apply, A.collect_apply]
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (d i)]
  · rw [ite_eq_left rfl, A.mapInvariants_mapInvariants, A.mapInvariants_mapInvariants,
        Bool.xor_false, Bool.false_xor]
    rfl
  · intro j _ h
    rw [ite_eq_right (Ne.symm h), map_zero]
  · simp

/-! ## The reading maps -/

def read (lin : s.Linear) (o : J) [Unique (Slot o)] (x : J) :
    K x →ₗ[ℂ] (Slot x → V o) :=
  (LinearEquiv.ofBijective _ (A.collect_bijective lin (o := o) x)).symm.toLinearMap.comp (A.π x)

variable (lin : s.Linear) (o : J) [Unique (Slot o)]

theorem collect_read (k : K x) :
    A.collect o x (A.read lin o x k) = A.π x k :=
  (LinearEquiv.ofBijective _
    (A.collect_bijective lin (o := o) x)).apply_symm_apply _

theorem equivariantExtension_read (x : J) :
    InducedAction (s.act x) (pointwise (diagonalRep s o) x) (A.read lin o x) where
  intertwinesAlong g k := by
    apply (A.collect_bijective lin x).injective
    rw [A.collect_read, A.collect_act, A.collect_read]
    exact (A.invariantProjection x).equivariantExtension.intertwinesAlong g k
  detect k h := by
    refine (A.invariantProjection x).equivariantExtension.detect k (fun g => ?_)
    change A.π x _ = 0
    rw [← A.collect_read lin o, h, map_zero]
  lift f hf := by
    obtain ⟨k, hk⟩ := (A.invariantProjection x).equivariantExtension.lift _ (hf.map (A.collect o x))
    exact ⟨k, fun g => (A.collect_bijective lin x).injective
      ((A.collect_read lin _ _).trans (hk g))⟩

theorem read_join {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (k : K a) (φ : productCoordinates O b) :
    A.read lin o x (s.join c k φ) =
      Splitting.both c (ev 1 φ • A.read lin o a k) 0 := by
  apply (A.collect_bijective lin x).injective
  rw [A.collect_read, A.π_join, A.collect_cut c, Splitting.left, Splitting.right,
    map_zero, map_smul, A.collect_read]
  simp only [union, LinearMap.coprod_apply, map_smul, map_zero, add_zero]

theorem read_move [Fintype (Slot x)] (τ : Bool)
    (d : Slot x → Slot y) (k : K x) :
    A.read lin o y (A.move τ d k) =
      fun j => ∑ i, if d i = j then
        (if τ then A.projectedDiagram.flip o (A.read lin o x k i) else A.read lin o x k i)
        else 0 := by
  apply (A.collect_bijective lin y).injective
  rw [A.collect_read, A.π_move, ← A.collect_read lin o k, A.mapInvariants_collect]
  cases τ
  · simp only [A.mapInvariants_id, Bool.false_eq_true, ↓reduceIte]
  · rfl

theorem twist_read (b : s.RespectsAutomorphism hz S) (k : K x) :
    (fun i => twist b o (A.read lin o x k i)) = A.read lin o x (S x k) := by
  apply (A.collect_bijective lin x).injective
  rw [← A.twist_collect, A.collect_read, A.collect_read, A.twist_π]

def evaluation : Evaluation A.projectedDiagram o where
  read := A.read lin o
  equivariantExtension := A.equivariantExtension_read lin o
  single k i := (A.collect_self _ i).symm.trans (A.collect_read lin o k)
  map hf k j := by
    rw [← A.via_bit hf]
    exact congrFun (A.read_move lin o _ _ k) j
  fst c k φ i := by
    rw [A.read_join]
    exact congrFun (Splitting.left c _ _) i
  snd c k φ i := by
    rw [A.read_join]
    exact congrFun (Splitting.right c _ _) i
  twist b _ k i := congrArg Subtype.val (congrFun (A.twist_read lin o b k) i)

include A in
theorem admitsProjection : AdmitsProjection s bit :=
  ⟨A.projectedDiagram, fun lin o _ => ⟨A.evaluation lin o⟩⟩

end WiringLaws

theorem diskAssembly : DiskAssembly :=
  fun s st => (s.diskWiring st).admitsProjection

theorem twistedAssembly : TwistedAssembly :=
  fun s st => (s.rightInvariantsWiringLaws st).admitsProjection

end Disk.EquivariantModules

end

end OAI.Geometry.ExoticSphere
