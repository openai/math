module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
## Local isomorphism criterion

If `f : X → Y` induces isomorphisms on cohomology over all sufficiently
small open subsets of Y, then globally. No separation/paracompactness or
local contractibility assumptions.

Proof: want acyclicity of a fiber of a map of raw cochain complexes.
Take a cycle and an open with a primitive, maximal for extension
(Zorn; direct limit step by compactness of cubes).
Extend using a small open and Mayer–Vietoris. This argument is an
abstract acyclicity lemma for systems of complexes.
-/

open Set Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : X → Y} (M : Type) [AddCommGroup M]

/-- Descent conditions on a (flasque-like) system of complexes on Y. -/
structure Descent (A : Set Y → DG)
    (r : ∀ ⦃u v⦄, u ⊆ v → (A v).Hom (A u)) : Prop where
  self {u} (x : A u) : r subset_rfl x = x
  trans {u v w} (h : u ⊆ v) (k : v ⊆ w) (x : A w) : r h (r k x) = r (h.trans k) x
  onto {u v : Set Y} (h : u ⊆ v) : Surjective (r h)
  mv {u v} (hu : IsOpen u) (hv : IsOpen v) :
    DG.Bicart (r (subset_union_left (s := u) (t := v))) (r subset_union_right)
      (r inter_subset_left) (r inter_subset_right)
  detect {ι : Type} (U : ι → Set Y) (op : ∀ i, IsOpen (U i)) (dir : Directed (· ⊆ ·) U)
      (a b : A (⋃ i, U i)) :
    (∀ i, r (subset_iUnion U i) a = r (subset_iUnion U i) b) → a = b
  glue {ι : Type} (U : ι → Set Y) (op : ∀ i, IsOpen (U i)) (dir : Directed (· ⊆ ·) U)
      {k} (x : ∀ i, A (U i)) (d : ∀ i, (A (U i)).Deg k (x i))
      (e : ∀ i j (h : U i ⊆ U j), r h (x j) = x i) :
    ∃ a : A (⋃ i, U i), ∀ i, r (subset_iUnion U i) a = x i

namespace Descent

variable {A B : Set Y → DG}
variable {r : ∀ ⦃u v⦄, u ⊆ v → (A v).Hom (A u)}
  {s : ∀ ⦃u v⦄, u ⊆ v → (B v).Hom (B u)}
variable (ha : Descent A r) (hb : Descent B s)
include ha

theorem fiber (g : ∀ u, (A u).Hom (B u))
    (e : ∀ ⦃u v⦄ (h : u ⊆ v) x, g u (r h x) = s h (g v x))
    (hb : Descent B s) :
    Descent (fun u => (g u).Fiber)
      (fun _ _ h => (g _).fiberMap (g _) (r h) (s h) (e h)) where
  self x := by ext <;> simp [ha.self,hb.self]
  trans h k x := by ext <;> simp [ha.trans,hb.trans]
  onto h x := by
    obtain ⟨a,ea⟩ := ha.onto h x.1
    obtain ⟨b,eb⟩ := hb.onto h x.2
    exact ⟨(a,b),by simp [ea,eb]⟩
  mv hu hv :=
    (ha.mv hu hv).fiber (hb.mv hu hv) _ _ _ _ (e _) (e _) (e _) (e _)
  detect U op dir x y h := by
    apply Prod.ext
    · exact ha.detect U op dir _ _ (fun i => congrArg Prod.fst (h i))
    · exact hb.detect U op dir _ _ (fun i => congrArg Prod.snd (h i))
  glue U op dir k x d h := by
    obtain ⟨a,ea⟩ := ha.glue U op dir (fun i => (x i).1)
      (fun i => ((DG.Hom.Fiber.deg_iff _).mp (d i)).1)
      (fun i j s => congrArg Prod.fst (h i j s))
    obtain ⟨b,eb⟩ := hb.glue U op dir (fun i => (x i).2)
      (fun i => ((DG.Hom.Fiber.deg_iff _).mp (d i)).2)
      (fun i j s => congrArg Prod.snd (h i j s))
    exact ⟨(a,b), fun i => Prod.ext (ea i) (eb i)⟩

private structure Solve (A : Set Y → DG) (r : ∀ ⦃u v⦄, u ⊆ v → (A v).Hom (A u))
    (k : ℤ) (x : A univ) where
  u : Set Y
  op : IsOpen u
  y : A u
  d : (A u).Deg k y
  eq : (A u).d y = r (subset_univ _) x

private theorem solve (k : ℤ) (x : A univ) :
    ∃ m : Solve A r k x, ∀ a : Solve A r k x,
      ∀ h : m.u ⊆ a.u, r h a.y = m.y → a.u ⊆ m.u := by
  let R (m a : Solve A r k x) : Prop := ∃ h : m.u ⊆ a.u, r h a.y = m.y
  let : Std.Refl R := ⟨fun _ => ⟨subset_rfl,ha.self _⟩⟩
  suffices ∃ m, ∀ a, R m a → R a m by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun a h e => (hm a ⟨h,e⟩).choose⟩
  refine exists_maximal_of_chains_bounded ?bound ?trans
  case trans =>
    rintro a b c ⟨h,e⟩ ⟨h',e'⟩
    exact ⟨h.trans h', by rw [← ha.trans h h',e',e]⟩
  intro c hc
  let U (i : c) := i.val.u
  have op (i : c) : IsOpen (U i) := i.val.op
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨a,h,hia,hja⟩ := hc.directedOn _ i.prop _ j.prop
    exact ⟨⟨a,h⟩,hia.choose,hja.choose⟩
  have co (i j : c) (h : U i ⊆ U j) : r h j.val.y = i.val.y := by
    rcases hc.total i.prop j.prop with ⟨_,e⟩ | ⟨_,e⟩
    · exact e
    · rw [← e,ha.trans]
      exact ha.self _
  obtain ⟨y,hy⟩ := ha.glue U op dir _ (fun i => i.val.d) co
  have d : (A _).Deg k y := by
    apply ha.detect U op dir
    intro i
    rw [← DG.Hom.part_apply₀,hy]
    exact i.val.d
  have e : (A _).d y = r (subset_univ _) x := by
    apply ha.detect U op dir
    intro i
    rw [ha.trans,← DG.Hom.d_apply₀,hy]
    exact i.val.eq
  exact ⟨⟨_,isOpen_iUnion op,y,d,e⟩,fun a h =>
    ⟨subset_iUnion U ⟨a,h⟩,hy ⟨a,h⟩⟩⟩

theorem acyclic
    (h : ∀ y : Y, ∃ u, y ∈ u ∧ IsOpen u ∧ ∀ v ⊆ u, IsOpen v → (A v).Acyclic) :
    (A univ).Acyclic := by
  rw [DG.acyclic_iff_vanishes]
  intro k
  rw [DG.vanishes_H_iff]
  intro x dx hx
  obtain ⟨⟨u,op,y,dy,eq⟩,hm⟩ := ha.solve (k-1) x
  have full : u = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨v,av,vop,hv⟩ := h a
    let ru := r (subset_union_left (s := u) (t := v))
    have qi : ru.QI :=
      (ha.mv op vop).flip.qi_iff.mpr
        (DG.Hom.qi_of_acyclic _ (hv v subset_rfl vop)
          (hv _ inter_subset_right (op.inter vop)))
    obtain ⟨z,e,zy⟩ := ru.surjective_qi_iff.mp ⟨ha.onto _,qi⟩ _ y
      ((r (subset_univ _)).cycle hx) (by unfold ru; rw [eq,ha.trans])
    have le : u ∪ v ⊆ u := by
      refine hm ⟨u ∪ v,op.union vop,_,(A _).deg_part (k-1) z,?_⟩ subset_union_left ?_
      · rw [← DG.part_d,e]
        exact (r _).deg₀ dx
      · change ru ((A _).part _ z) = y
        rwa [← DG.Hom.part_apply₀,zy]
    exact le (Or.inr av)
  subst u
  exact ⟨y,eq.trans (ha.self x)⟩

theorem qi (hb : Descent B s)
    (g : ∀ u, (A u).Hom (B u))
    (e : ∀ ⦃u v⦄ (h : u ⊆ v) x, g u (r h x) = s h (g v x))
    (h : ∀ y : Y, ∃ u, y ∈ u ∧ IsOpen u ∧ ∀ v ⊆ u, IsOpen v → (g v).QI) :
    (g univ).QI :=
  (DG.Hom.qi_iff_fiber_acyclic _).mpr ((ha.fiber g e hb).acyclic (by
    intro y
    obtain ⟨u,m,o,k⟩ := h y
    exact ⟨u,m,o,fun v s vop => (DG.Hom.qi_iff_fiber_acyclic _).mp (k v s vop)⟩))

end Descent

/-! The raw cochains satisfy descent (directed limit and MV). -/

namespace Local

variable (f)

abbrev inc {u v : Set Y} (h : u ⊆ v) :
    (Ch (f ⁻¹' u)).Hom (Ch (f ⁻¹' v)) :=
  push (continuous_inclusion (preimage_mono h))

omit [TopologicalSpace Y] in
theorem inj {u v : Set Y} (h : u ⊆ v) :
    Injective (inc f h) :=
  Shape.mapCh_injective _ (inclusion_injective _)

omit [TopologicalSpace Y] in
theorem trans {u v w : Set Y} (h : u ⊆ v) (k : v ⊆ w) (x) :
    inc f k (inc f h x) = inc f (h.trans k) x :=
  push_push _ _ _

variable {f} (hf : Continuous f)
variable {ι : Type} (U : ι → Set Y) (op : ∀ i, IsOpen (U i)) (dir : Directed (· ⊆ ·) U)

include hf op dir in
theorem chain_dir [Nonempty ι] (z : Ch (f ⁻¹' (⋃ i, U i))) :
    ∃ i x, inc f (subset_iUnion U i) x = z := by
  induction z using ch_induction with
  | zero => exact ⟨Classical.ofNonempty,0,map_zero _⟩
  | cube n c hc =>
    have h := continuous_subtype_val.comp hc
    obtain ⟨i,hi⟩ := (isCompact_range (hf.comp h)).elim_directed_cover
      U op (range_subset_iff.mpr (fun x => (c x).prop)) dir
    have h' := h.subtype_mk (p := fun x => x ∈ f ⁻¹' (U i)) (fun t => hi ⟨t,rfl⟩)
    exact ⟨i,cube h',push_cube _ h'⟩
  | neg z h =>
    obtain ⟨i,x,rfl⟩ := h
    exact ⟨i,-x,map_neg _ _⟩
  | add z w h k =>
    obtain ⟨i,x,rfl⟩ := h
    obtain ⟨j,y,rfl⟩ := k
    obtain ⟨l,hl,kl⟩ := dir i j
    exact ⟨l,inc f hl x + inc f kl y, by rw [map_add,trans,trans]⟩

include hf op dir in
theorem glue_chainMap (x : ∀ i, Ch (f ⁻¹' (U i)) →+ M)
    (e : ∀ i j (h : U i ⊆ U j) z, x j (inc f h z) = x i z) :
    ∃ y : Ch (f ⁻¹' (⋃ i, U i)) →+ M,
      ∀ i z, y (inc f (subset_iUnion U i) z) = x i z := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  have ex (z : Ch (f ⁻¹' (⋃ i, U i))) :
      ∃ m, ∀ i a, inc f (subset_iUnion U i) a = z → m = x i a := by
    obtain ⟨i,a,rfl⟩ := chain_dir hf U op dir z
    refine ⟨x i a,fun j b h => ?_⟩
    obtain ⟨k,hk,lk⟩ := dir i j
    rw [← e i k hk, ← e j k lk]
    exact congrArg (x k) (inj f (subset_iUnion U k) (by rw [trans,trans,h]))
  choose y hy using ex
  refine ⟨⟨⟨y,?_⟩, ?_⟩, fun i a => hy _ i a rfl⟩
  · rw [hy _ Classical.ofNonempty 0 (map_zero _),map_zero]
  · intro z w
    change y _ = y _ + y _
    obtain ⟨i,a,rfl⟩ := chain_dir hf U op dir z
    obtain ⟨j,b,rfl⟩ := chain_dir hf U op dir w
    obtain ⟨k,hk,lk⟩ := dir i j
    rw [hy _ k (inc f hk a + inc f lk b) (by rw [map_add,trans,trans]),
      hy _ i a rfl, hy _ j b rfl,map_add,e,e]

include hf in
theorem raw_descent :
    Descent (fun u : Set Y => Raw (f ⁻¹' u) M)
      (fun _ _ h => (inc f h).dualMap M) where
  self x := by
    ext z
    change x (push (continuous_id) z) = x z
    simp
  trans h k x := by
    ext; simp [trans]
  onto _ := Shape.rPull_surjective _ _ (inclusion_injective _)
  mv hu hv :=
    (MV.union (hu.preimage hf) (hv.preimage hf)).ch.dual M
  detect {ι} U op dir a b h := by
    ext z
    cases isEmpty_or_nonempty ι
    · have : IsEmpty (f ⁻¹' (⋃ i, U i)) := ⟨fun x =>
        (mem_iUnion.mp x.prop).elim (fun i => isEmptyElim i)⟩
      rw [Subsingleton.elim z 0,map_zero,map_zero]
    obtain ⟨i,x,rfl⟩ := chain_dir hf U op dir z
    exact DFunLike.congr_fun (h i) x
  glue U op dir k x d h := by
    let x' (i) : Ch (f ⁻¹' U i) →+ M :=
      ⟨⟨x i,map_zero _⟩,map_add _⟩
    obtain ⟨y,e⟩ := glue_chainMap M hf U op dir x'
      (fun i j s => DFunLike.congr_fun (h i j s))
    refine ⟨DG.dual.cut k y, fun i => ?_⟩
    ext z
    rw [DG.Hom.dualMap_apply,DG.dual.cut_apply,DG.Hom.part_apply₀,e]
    exact (d i).dual_part z

end Local

open Local in
/-- Betti isomorphism is local on the target. -/
theorem pull_qi_of_local (hf : Continuous f) (M : Type) [AddCommGroup M]
    (h : ∀ y : Y, ∃ u, y ∈ u ∧ IsOpen u ∧ ∀ v ⊆ u, IsOpen v →
      (pull (hf.restrictPreimage (s := v)) M).QI) :
    (pull hf M).QI := by
  let g := fun u : Set Y => (push (hf.restrictPreimage (s := u))).dualMap M
  have hg : (g univ).QI := by
    refine (raw_descent M continuous_id).qi (raw_descent M hf) g ?_ ?_
    · intro u v s x
      ext z
      change x (inc id s (push hf.restrictPreimage z)) =
        x (push hf.restrictPreimage (inc f s z))
      simp only [inc]
      erw [push_push,push_push]
      rfl
    · intro y
      obtain ⟨u,hy,op,e⟩ := h y
      exact ⟨u,hy,op,fun v s o => (pull_qi_iff_raw ..).mp (e v s o)⟩
  exact (DG.qi_iff_of_square (res univ M) (res (f ⁻¹' univ) M)
    (MV.pull_sq continuous_subtype_val hf.restrictPreimage hf continuous_subtype_val
      (fun _ => rfl) M)
    (pull_qi_homeomorph (Homeomorph.Set.univ _) M)
    (pull_qi_homeomorph (Homeomorph.Set.univ _) M)).mpr
      ((pull_qi_iff_raw ..).mpr hg)

theorem push_qi_of_local (hf : Continuous f)
    (h : ∀ y : Y, ∃ u, y ∈ u ∧ IsOpen u ∧ ∀ v ⊆ u, IsOpen v →
      (push (hf.restrictPreimage (s := v))).QI) :
    (push hf).QI := by
  rw [push_qi_iff]
  intro N _
  apply pull_qi_of_local
  intro y
  obtain ⟨u,hy,op,e⟩ := h y
  exact ⟨u,hy,op,fun v s o => pull_qi_of_push _ (e v s o) N⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
