import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.FilteredDG.Colimits
import OAI.CategoryTheory.FilteredDG.WeakEquivalences

/-!
Filtered boundaries and disks generate a functorial factorization by cell attachments.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

variable {c : GradingBounds} {A B : FilteredCat c}

structure FilteredBoundary (A : FilteredCat c) where
  boundary : DGCat.Boundary A.underlying
  stage : ℕ
  weight : Weight
  mem : boundary.val ∈ ((A.filtration boundary.src boundary.tgt).piece stage weight).σ

lemma FilteredBoundary.ext {x y : FilteredBoundary A} (e : x.boundary = y.boundary)
    (p : x.stage = y.stage) (w : x.weight = y.weight) :
    x = y := by cases x; cases y; cases e; cases p; cases w; rfl

def FilteredBoundary.map (f : A ⟶ B) (x : FilteredBoundary A) : FilteredBoundary B :=
  ⟨x.boundary.map f.underlying, x.stage, x.weight, (f.filteredMap _ _).mem (x := x.boundary.val)
      (n := x.stage) x.mem.1,
    (f.filteredMap _ _).eigenspace (x := x.boundary.val) (w := x.weight) x.mem.2⟩

structure FilteredDisk (A : FilteredCat c) where
  disk : DGCat.Disk A.underlying
  stage : ℕ
  weight : Weight
  mem : disk.val ∈ ((A.filtration disk.src disk.tgt).piece stage weight).σ

namespace FilteredDisk

lemma ext {x y : FilteredDisk A} (e : x.disk = y.disk) (p : x.stage = y.stage)
    (w : x.weight = y.weight) :
    x = y := by cases x; cases y; cases e; cases p; cases w; rfl

def map (f : A ⟶ B) (x : FilteredDisk A) : FilteredDisk B :=
  ⟨x.disk.map f.underlying, x.stage, x.weight, (f.filteredMap _ _).mem (x := x.disk.val)
      (n := x.stage) x.mem.1,
    (f.filteredMap _ _).eigenspace (x := x.disk.val) (w := x.weight) x.mem.2⟩

def filteredBoundary (x : FilteredDisk A) : FilteredBoundary A :=
  ⟨x.disk.bd, x.stage, x.weight, ((A.filtration _ _).piece x.stage x.weight).d_mem
      (x := x.disk.val) x.mem⟩

lemma filteredBoundary_map (f : A ⟶ B) (x : FilteredDisk A) :
    (x.map f).filteredBoundary = x.filteredBoundary.map f :=
  FilteredBoundary.ext (x.disk.bd_map _) rfl rfl

lemma normalize {x : FilteredDisk A} {b : FilteredBoundary A} (h : x.filteredBoundary = b) :
    ∃ y hy my, (A.underlying.homComplex b.boundary.src b.boundary.tgt).d y = b.boundary.val ∧
      FilteredDisk.mk ⟨b.boundary.src, b.boundary.tgt, b.boundary.degree, y,
          hy⟩ b.stage b.weight my = x := by
  subst b
  exact ⟨x.disk.val, x.disk.mem, x.mem, rfl, rfl⟩

end FilteredDisk

def cellGenerators (c : GradingBounds) : CellGenerators (FilteredCat c) where
  point := unitObj c
  boundaries := {
    obj := FilteredBoundary
    map := fun f => ↾(FilteredBoundary.map f)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  disks := {
    obj := FilteredDisk
    map := fun f => ↾(FilteredDisk.map f)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  boundary := {
    app := fun _ => ↾FilteredDisk.filteredBoundary
    naturality := fun _ _ f => by ext x; exact x.filteredBoundary_map f
  }

end FilteredCat

namespace FilteredCells

open FilteredCat

variable {A B : FilteredCat GradingBounds.full} (C : FilteredCells A)

abbrev filteredBoundary (i : C.I) : FilteredBoundary A :=
  ⟨C.boundary i, C.level i, C.weight i, C.boundary_mem i, C.boundary_weight i⟩

abbrev filteredDisk (i : C.I) : FilteredDisk C.attachmentCat :=
  ⟨C.diskGen i, C.level i, C.weight i, C.gen_mem i, C.gen_weight i⟩

section
variable (f : A ⟶ B)
    (y : ∀ i, B.underlying.homComplex (f.underlying.obj (C.src i)) (f.underlying.obj (C.tgt i)))
    (h : ∀ i, y i ∈ (B.underlying.homComplex _ _).G (C.deg i))
    (d : ∀ i, (B.underlying.homComplex _ _).d (y i) = f.underlying.map _ _ (C.attachingCycle i))
    (m : ∀ i, y i ∈ ((B.filtration _ _).piece (C.level i) (C.weight i)).σ)

def liftFiltered : C.attachmentCat ⟶ B where
  underlying := C.lift f.underlying y h d
  filteredMap := C.filteredMap _
    (by erw [AttachingCells.lift_ι]; exact f.filteredMap)
    (fun i => by erw [AttachingCells.lift_gen]; exact (m i).1)
    (fun i => by erw [AttachingCells.lift_gen]; exact (m i).2)

lemma inclusion_lift :
    C.inclusion ≫ C.liftFiltered f y h d m = f :=
  Map.ext (C.lift_ι ..)

lemma lifted (i : C.I) :
    (C.liftFiltered f y h d m).underlying.map _ _ (C.gen i) = y i :=
  C.lift_gen ..

end

def attachment : (cellGenerators _).Attachment C.filteredBoundary where
  obj := C.attachmentCat
  ι := C.inclusion
  gen := C.filteredDisk
  boundary i := FilteredBoundary.ext (C.attachingCycle_gen i) rfl rfl
  lift := by
    intro B f x h
    change C.I → FilteredDisk B at x
    change ∀ i, (x i).filteredBoundary = (C.filteredBoundary i).map f at h
    choose y hy m d e using fun i => FilteredDisk.normalize (h i)
    refine ⟨C.liftFiltered f y hy d m, C.inclusion_lift .., fun i => ?_⟩
    refine Eq.trans ?_ (e i)
    exact FilteredDisk.ext (DGCat.Disk.mk_congr (C.lifted f y hy d m i)) rfl rfl
  ext := fun h k => Map.ext
    (C.disk_ext (congrArg Map.underlying h) fun i => congrArg FilteredDisk.disk (k i))

abbrev ofFilteredBoundary {I : Type} (b : I → FilteredBoundary A) : FilteredCells A where
  toAttachingCells := AttachingCells.ofData (fun i => (b i).boundary)
  level i := (b i).stage
  weight i := (b i).weight
  boundary_mem i := (b i).mem.1
  boundary_weight i := (b i).mem.2

abbrev over (f : A ⟶ B) := ofFilteredBoundary fun i => (C.filteredBoundary i).map f

variable (f : A ⟶ B)

def push : C.attachmentCat ⟶ (C.over f).attachmentCat :=
  C.liftFiltered (f ≫ (C.over f).inclusion) (C.over f).gen (C.over f).gen_gr
    (C.over f).d_gen (fun i => ⟨(C.over f).gen_mem i, (C.over f).gen_weight i⟩)

lemma inclusion_push : C.inclusion ≫ C.push f = f ≫ (C.over f).inclusion :=
  C.inclusion_lift ..

lemma push_gen (i) :
    (C.push f).underlying.map _ _ (C.gen i) = (C.over f).gen i :=
  C.lifted ..

lemma pushout : IsPushout f C.inclusion (C.over f).inclusion (C.push f) :=
  C.attachment.push f (C.over f).attachment _ (fun _ => rfl)
    (C.inclusion_push f).symm fun i =>
      FilteredDisk.ext (DGCat.Disk.mk_congr (C.push_gen f i)) rfl rfl

end FilteredCells

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

open DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {V X : Cochain}

namespace WeightFiltration

variable (P : WeightFiltration V)

lemma piece_total (n : ℕ) (x : (P.stage n).S) :
    ∃ s : Finset Weight, ∀ t : Finset Weight, s ⊆ t →
      ∑ w ∈ t, P.pieceIncl n w (P.pieceProj n w x) = x := by
  obtain ⟨s, h⟩ := P.component_total x.val
  refine ⟨s, fun t e => Subtype.ext ?_⟩
  refine Eq.trans (map_sum (P.F n).subtype _ _) ?_
  exact h t e

end WeightFiltration

namespace PreservesFiltration

variable {P : WeightFiltration V} {Q : WeightFiltration X} {f : V ⟶ X}
  (h : PreservesFiltration P Q f)

lemma proj_piece (n : ℕ) (w : Weight) (x : (P.stage n).S) :
    h.piece n w (P.pieceProj n w x) =
      Q.pieceProj n w (h.stage n x) :=
  Subtype.ext (h.component w x.val).symm

lemma trivialFib_piece {n : ℕ} (t : trivialFib Cochain (h.stage n)) (w : Weight) :
    trivialFib Cochain (h.piece n w) := by
  rw [Chains.trivialFib_iff, Chains.epi_iff] at t ⊢
  refine ⟨?_, h.weakEq_piece t.2 w⟩
  intro y
  obtain ⟨x, e⟩ := t.1 (Q.pieceIncl n w y)
  refine ⟨P.pieceProj n w x, ?_⟩
  rw [proj_piece, e]
  exact Subtype.ext (Q.component_of y.property.2)

lemma trivialFib_stage (n : ℕ) (t : ∀ w, trivialFib Cochain (h.piece n w)) :
    trivialFib Cochain (h.stage n) := by
  rw [trivialFibrations_chain]
  intro i d y hd hy e
  obtain ⟨s, hs⟩ := P.piece_total n d
  obtain ⟨u, hu⟩ := Q.piece_total n y
  choose x hx eq dx using fun w =>
    (trivialFibrations_chain _).mp (t w) i (P.pieceProj n w d) (Q.pieceProj n w y)
      ⟨(P.pieceProj n w).preservesDegree hd.1, ((P.pieceProj n w).comm d).symm.trans
        ((congrArg (P.pieceProj n w) hd.2).trans (map_zero _))⟩
      ((Q.pieceProj n w).preservesDegree hy)
      ((h.proj_piece n w d).trans
        ((congrArg (Q.pieceProj n w) e).trans ((Q.pieceProj n w).comm y)))
  refine ⟨∑ w ∈ s ∪ u, P.pieceIncl n w (x w), ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun w _ => (P.pieceIncl n w).preservesDegree (hx w)
  · change h.stage n _ = _
    rw [map_sum]
    refine Eq.trans ?_ (hu (s ∪ u) Finset.subset_union_right)
    exact Finset.sum_congr rfl fun w _ => congrArg (Q.pieceIncl n w) (eq w)
  · rw [map_sum]
    refine Eq.trans ?_ (hs (s ∪ u) Finset.subset_union_left)
    exact Finset.sum_congr rfl fun w _ => ((P.pieceIncl n w).comm (x w)).symm.trans
      (congrArg (P.pieceIncl n w) (dx w))

lemma lift_layer (g : Function.Surjective h.gr) (n : ℕ)
    (y : (Q.stage n).S) :
    ∃ x, (y - h.stage n x).val ∈ (Q.below n).σ := by
  have sq : Sigma.π P.layer n ≫ h.layer n = h.gr ≫ Sigma.π Q.layer n := by
    refine Sigma.hom_ext _ _ fun m => ?_
    erw [← Category.assoc, Sigma.ι_π, ← Category.assoc (Sigma.ι _ _),
      layer_gr, Category.assoc, Sigma.ι_π]
    by_cases e : m = n
    · cases e; simp
    · simp [e]
  obtain ⟨v, ev⟩ := g (Sigma.ι Q.layer n (Q.quotientMap n y))
  obtain ⟨x, ex⟩ := (P.lower n).range (Sigma.π P.layer n v)
  change P.quotientMap n x = _ at ex
  refine ⟨x, show y - h.stage n x ∈ (Q.lower n).σ from (Q.lower n).projection_eq_zero.mp ?_⟩
  change Q.quotientMap n (y - h.stage n x) = 0
  rw [map_sub]
  apply sub_eq_zero.mpr
  change _ = h.layer n (P.quotientMap n x)
  erw [ex, ← Chains.comp_apply, sq, Chains.comp_apply, ev,
    ← Chains.comp_apply, Sigma.ι_π, dite_eq_left rfl]
  rfl

lemma surjective_gr :
    Function.Surjective h.gr ↔ ∀ n, Function.Surjective (h.stage n) := by
  constructor
  · intro g n
    induction n with
    | zero =>
      intro y
      obtain ⟨x, e⟩ := h.lift_layer g 0 y
      exact ⟨x, (sub_eq_zero.mp (Subtype.ext e)).symm⟩
    | succ n ih =>
      intro y
      obtain ⟨x, e⟩ := h.lift_layer g (n+1) y
      obtain ⟨z, r⟩ := ih ⟨_, e⟩
      let t : (P.stage (n+1)).S := ⟨z.val, P.F_mono (Nat.le_succ n) z.property⟩
      have eq : h.stage (n+1) t = y - h.stage (n+1) x :=
        Subtype.ext (congrArg (fun z : (Q.stage n).S => z.val) r)
      exact ⟨t+x, by rw [map_add, eq, sub_add_cancel]⟩
  · intro g y
    induction y using Q.gr_induction with
    | zero => exact ⟨0,map_zero _⟩
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x+y, map_add ..⟩
    | lc n y hy =>
      obtain ⟨x, e⟩ := g n ⟨y, hy⟩
      exact ⟨_, (h.gr_leadingTerm n x.val x.property).trans (congrArg (Q.lead n) e)⟩

lemma trivialFib_gr :
    trivialFib Cochain h.gr ↔ ∀ n, trivialFib Cochain (h.stage n) := by
  simp only [Chains.trivialFib_iff, Chains.epi_iff, surjective_gr, weakEq_gr, forall_and]

end PreservesFiltration

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

namespace FilteredCat

open MorphismProperty

set_option backward.isDefEq.respectTransparency false

def trivialFib (c : GradingBounds) : MorphismProperty (FilteredCat c) :=
  fun _ _ f => Function.Surjective f.underlying.obj ∧
    ∀ a b n, DG.trivialFib Cochain ((f.filteredMap a b).stage n)

variable {c : GradingBounds} {A B : FilteredCat c}

lemma trivialFib_gr (f : A ⟶ B) :
    DG.trivialFib DG.DGCat ((grTotal c).map f) ↔ FilteredCat.trivialFib c f :=
  and_congr Iff.rfl (forall₂_congr fun a b => (f.filteredMap a b).trivialFib_gr)

lemma cellGenerators_iff (f : A ⟶ B) :
    (cellGenerators c).liftingClass f ↔ Function.Surjective f.underlying.obj ∧
      ∀ (b : FilteredBoundary A) (y : FilteredDisk B), y.filteredBoundary = b.map f →
        ∃ x : FilteredDisk A, x.filteredBoundary = b ∧ x.map f = y := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h b
    obtain ⟨x, e⟩ := h (point b)
    exact ⟨x.underlying.obj (), DGCat.obj_congr (congrArg Map.underlying e) ()⟩
  · intro h y
    obtain ⟨x, e⟩ := h (y.underlying.obj ())
    exact ⟨point x, unitObj_ext e⟩

lemma mem_grading_iff {X : Cochain} (P : Subcomplex X) {i : Degree} {x : P.S} :
    x ∈ P.S.G i ↔ x.val ∈ X.G i :=
  X.cx.mem_restrict _

lemma trivialFib_eq : FilteredCat.trivialFib c = (cellGenerators c).liftingClass := by
  ext A B f
  rw [cellGenerators_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h b y e
    obtain ⟨v, m, p, d, rfl⟩ := FilteredDisk.normalize e
    let t : ((A.filtration b.boundary.src b.boundary.tgt).piece b.stage b.weight).S := ⟨_, b.mem⟩
    obtain ⟨x, g, r, s⟩ := (DGCat.trivialFibrations_chain _).mp
      ((f.filteredMap b.boundary.src b.boundary.tgt).trivialFib_piece (h _ _ b.stage) b.weight)
      b.boundary.degree t ⟨v, p⟩
      ⟨(mem_grading_iff _).mpr b.boundary.mem, Subtype.ext b.boundary.closed⟩
      ((mem_grading_iff _).mpr m) (Subtype.ext d.symm)
    refine ⟨⟨⟨b.boundary.src, b.boundary.tgt, b.boundary.degree, x.val, (mem_grading_iff _).mp g⟩,
          b.stage, b.weight, x.property⟩,
      FilteredBoundary.ext ?_ rfl rfl, FilteredDisk.ext (DGCat.Disk.mk_congr ?_) rfl rfl⟩
    · have z : (A.underlying.homComplex b.boundary.src b.boundary.tgt).d x.val = b.boundary.val :=
        congrArg Subtype.val s
      unfold FilteredDisk.filteredBoundary DGCat.Disk.bd
      cases b with
      | mk bb =>
        cases bb
        simp only [z]
    · exact congrArg Subtype.val r
  · intro h a b n
    refine (f.filteredMap a b).trivialFib_stage n fun w => ?_
    rw [DGCat.trivialFibrations_chain]
    intro i d y c m e
    have cd : (A.underlying.homComplex a b).d d.val = 0 := congrArg Subtype.val c.2
    have ed : f.underlying.map a b d.val = (B.underlying.homComplex _ _).d y.val :=
      congrArg Subtype.val e
    obtain ⟨z, p, r⟩ := h
      ⟨⟨a, b, i, d.val, (mem_grading_iff _).mp c.1, cd⟩, n, w, d.property⟩
      ⟨⟨_, _, i, y.val, (mem_grading_iff _).mp m⟩, n, w, y.property⟩
      (FilteredBoundary.ext (by
        unfold FilteredDisk.filteredBoundary DGCat.Disk.bd FilteredBoundary.map DGCat.Boundary.map
        simp only [ed]) rfl rfl)
    obtain ⟨x, mx, q, s, rfl⟩ := FilteredDisk.normalize p
    exact ⟨⟨x, q⟩, (mem_grading_iff _).mpr mx, Subtype.ext
      (eq_of_heq (DGCat.Disk.heq (congrArg FilteredDisk.disk r))), Subtype.ext s⟩

instance : (FilteredCat.trivialFib c).IsStableUnderRetracts := by rw [trivialFib_eq]; infer_instance

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ FilteredCat GradingBounds.full} {s : Cocone F}

instance : (FilteredCat.trivialFib GradingBounds.full).IsStableUnderColimitsOfShape J where
  condition _ _ _ _ hs ht g h f w := by
    let G := grTotal GradingBounds.full
    apply (trivialFib_gr f).mp
    exact IsStableUnderColimitsOfShape.condition (W := DGCat.trivialFibrations) _ _ _ _
      (isColimitOfPreserves G hs) (isColimitOfPreserves G ht)
      (Functor.whiskerRight g G) (fun j => (trivialFib_gr _).mpr (h j)) _
      (fun j => (G.map_comp ..).symm.trans ((congrArg G.map (w j)).trans
        (G.map_comp ..)))

lemma exists_boundaryRepresentative_of_sections (hs : IsColimit s) (q : FilteredBoundary s.pt)
    (x y : DGCat.Section (F ⋙ total _))
    (hx : ∀ j, (s.ι.app j).underlying.obj (x.obj j) = q.boundary.src)
    (hy : ∀ j, (s.ι.app j).underlying.obj (y.obj j) = q.boundary.tgt) :
    ∃ (j : J) (r : FilteredBoundary (F.obj j)), r.map (s.ι.app j) = q := by
  let S := filteredColimit hs x y hx hy
  let t : (S.target.stage q.stage).S := ⟨q.boundary.val, q.mem.1⟩
  obtain ⟨j, z, c, e⟩ := DGCat.lift_cycle_chain (S.stageColimit q.stage)
    (i := q.boundary.degree + step) (x := t)
    ⟨(mem_grading_iff _).mpr q.boundary.mem, Subtype.ext q.boundary.closed⟩

  let v := (S.source j).component q.weight z.val
  have cv : (S.diagram.obj j).d v = 0 := by
    have d : (S.diagram.obj j).d z.val = 0 := congrArg Subtype.val c.2
    exact (((S.source j).projector q.weight).comm z.val).symm.trans (by rw [d, map_zero])
  have ez : S.cocone.ι.app j z.val = q.boundary.val := congrArg Subtype.val e
  have ev : S.cocone.ι.app j v = q.boundary.val := by
    refine ((S.leg j).component q.weight z.val).symm.trans ?_
    erw [ez]
    exact S.target.component_of q.mem.2
  refine ⟨j, ⟨⟨x.obj j, y.obj j, q.boundary.degree, v,
    ((S.source j).projector q.weight).preservesDegree ((mem_grading_iff _).mp c.1), cv⟩,
    q.stage, q.weight, (S.source j).component_stage q.weight z.property, (S.source j).component_mem ..⟩,
    FilteredBoundary.ext ?_ rfl rfl⟩
  exact DGCat.Boundary.map_mk (y := q.boundary.val) (m' := q.boundary.mem) (c' := q.boundary.closed)
    _ (hx j) (hy j) ev

lemma exists_boundaryRepresentative (hs : IsColimit s) (q : FilteredBoundary s.pt) :
    ∃ (j : J) (r : FilteredBoundary (F.obj j)), r.map (s.ι.app j) = q := by
  let d := (total _).mapCocone s
  obtain ⟨j, x, y, hx, hy⟩ :=
    DGCat.lift_pair (isColimitOfPreserves (total _) hs) q.boundary.src q.boundary.tgt
  obtain ⟨u, r, e⟩ := exists_boundaryRepresentative_of_sections
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j) s).symm hs) q
    (DGCat.tailSection x) (DGCat.tailSection y)
    (DGCat.tail_eq d hx) (DGCat.tail_eq d hy)
  exact ⟨u.right, r, e⟩

def smallObjectArgument : (cellGenerators GradingBounds.full).SmallObjectArgument where
  attach b := (FilteredCells.ofFilteredBoundary b).attachment
  small := exists_boundaryRepresentative

instance : HasCofFactorization (FilteredCat GradingBounds.full) where
  tf := FilteredCat.trivialFib GradingBounds.full
  factor := by rw [trivialFib_eq]; exact smallObjectArgument.factor

lemma cof_eq :
    cof (FilteredCat GradingBounds.full) = (cellGenerators GradingBounds.full).liftingClass.llp :=
  congrArg llp trivialFib_eq

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
