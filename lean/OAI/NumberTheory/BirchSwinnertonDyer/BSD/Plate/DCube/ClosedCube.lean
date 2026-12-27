module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube.CubeAug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Čech cube of a closed union
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube

open CategoryTheory Set Topology TopologicalSpace Sing

variable {I : Type} {P : DCube TopCat.{0} I}
  {M N : Type} [AddCommGroup M] [AddCommGroup N]

@[expose] public section

/-- Union-complement U. -/
def Off (P : DCube TopCat.{0} I) (U : Set (P.X ∅)) : Prop :=
  ∀ x, x ∈ U ↔ ∀ i : I, x ∉ range (P.face (Finset.empty_subset {i}))

structure ClosedCube (P : DCube TopCat.{0} I) (U : Set (P.X ∅)) : Prop where
  off : P.Off U
  metrizable : MetrizableSpace (P.X ∅)
  lc (s) : StronglyLocallyContractibleSpace (P.X s)
  closed (s) : IsClosedEmbedding (P.face (Finset.empty_subset s))
  inter (s x) : x ∈ range (P.face (Finset.empty_subset s)) ↔
    ∀ i ∈ s, x ∈ range (P.face (Finset.empty_subset {i}))

variable [LinearOrder I] {U : Set (P.X ∅)}

theorem Off.faces (h : P.Off U) (a : CoIn U M) : P.FacesZero (Sing M) a.1 := by
  intro i
  change pull (P.face (Finset.empty_subset (insert i ∅))).hom.continuous M a.1 = 0
  rw [show (insert i ∅ : Finset I) = {i} by simp]
  exact pull_zero_of_support _ (fun x hx => (h _).mp (supp_in a hx) i ⟨x,rfl⟩)

variable [Finite I]

namespace Off

/-- Cochains supported on the complement go into the first component. -/
@[instance_reducible]
def includeOpen (h : P.Off U) (M : Type) [AddCommGroup M] :
    (CoIn U M).Hom (P.dia.eval (Sing M)) :=
  P.sow _ (kι _ M) h.faces

theorem includeOpen_apply (h : P.Off U) (a : CoIn U M) :
    h.includeOpen M a = P.seed (Sing M) a.1 := rfl

theorem includeOpen_linear (h : P.Off U) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (h.includeOpen M).Linear R :=
  P.sow_linear (Sing M) _ _ (kι_linear _ M R)

theorem includeOpen_coeff (h : P.Off U) (u : M →+ N) (a : CoIn U M) :
    (tCoeff u).eval P.dia (h.includeOpen M a) = h.includeOpen N (kCoeff _ u a) :=
  P.eval_seed ..

end Off
end

/-! Replace cochains on each closed cell by germs from the ambient. -/

namespace ClosedCube

variable {U : Set (P.X ∅)}

abbrev window (P : DCube TopCat.{0} I) (s : Finset I) :=
  range (P.face (Finset.empty_subset s))

@[instance_reducible]
def overCube (P : DCube TopCat.{0} I) : DCube (Over (P.X ∅)) I :=
  .quick (fun s => Over.mk (P.face (Finset.empty_subset s)))
    (fun h => Over.homMk (P.face h) (P.face_trans ..))
    (fun _ => Over.OverMorphism.ext (P.face_self _))
    (fun _ _ => Over.OverMorphism.ext (P.face_trans ..))

variable {X : TopCat.{0}}

theorem range_subset {Y Z : Over X} (f : Y ⟶ Z) : range Y.hom ⊆ range Z.hom := by
  rw [← Over.w f]
  rintro _ ⟨x,rfl⟩; exact ⟨f.left x,rfl⟩

@[instance_reducible]
def germs (X : TopCat.{0}) (M : Type) [AddCommGroup M] : Theory (Over X) where
  obj Y := CoGerm (range Y.hom) M
  pull f := gShrink (range_subset f) M
  pull_id Y x := by simp [gShrink]
  pull_comp _ _ _ := by rw [gShrink, gShrink, gShrink, gPull_gPull]

theorem hom_cont {X Y : TopCat.{0}} (f : X ⟶ Y) : Continuous f := f.hom.continuous

@[instance_reducible]
def compareGerms (X : TopCat.{0}) (M : Type) [AddCommGroup M] :
    (germs X M).Hom ((Sing M).pre (Over.forget X)) where
  app Y := gRestr (hom_cont Y.hom) subset_rfl M
  natural {Y Z} f a := by
    change gRestr (hom_cont Y.hom) subset_rfl M (gShrink (range_subset f) M a) =
        pull (hom_cont f.left) M (gRestr (hom_cont Z.hom) subset_rfl M a)
    rw [pull_gRestr, gShrink, gRestr_gPull]
    congr 1
    exact gRestr_congr _ _ _ _ _ (fun x => ConcreteCategory.congr_hom (Over.w f).symm x)

variable [LinearOrder I]

theorem res_mk (i : I) (s) (x : Co (P.X ∅) M) :
    (overCube P).res (germs _ M) i s (gMk (window P s) M x)
      = gMk (window P (insert i s)) M x := by
  have h : window P (insert i s) ⊆ window P s :=
    range_subset ((overCube P).face (Finset.subset_insert ..))
  change gShrink h M (gMk (window P s) M x) = _
  rw [gShrink, gPull_gMk, pull_id]
  rfl

section Extend

theorem excise_mk {A : Type} [TopologicalSpace A] [NormalSpace A]
    {S : Set A} (hs : IsClosed S)
    {J : Type} [Finite J] (T : J → Set A) (ht : ∀ j, IsClosed (T j))
    (x : Co A M) :
    ∃ y, gMk S M y = gMk S M x ∧
      ∀ j, gMk (S ∩ T j) M x = 0 → gMk (T j) M y = 0 := by
  let K := {j : J // gMk (S ∩ T j) M x = 0}
  let B := supp x ∩ ⋃ j : K, T j.val
  have hb : IsClosed B := (isClosed_supp x).inter (isClosed_iUnion_of_finite (fun _ => ht _))
  obtain ⟨V,v,sv,vb⟩ := normal_exists_closure_subset hs hb.isOpen_compl (by
    rintro z hz ⟨mx,mt⟩
    obtain ⟨j,tj⟩ := mem_iUnion.mp mt
    exact mx (gMk_eq_zero.mp j.property z ⟨hz,tj⟩))
  have e : gMk S M (cut Vᶜ x) = 0 := by
    refine gMk_eq_zero.mpr (fun _ hz => notMem_supp.mp (fun h => ?_))
    exact (closure_compl.trans (by rw [v.interior_eq]) : closure Vᶜ = Vᶜ).subset
      (supp_cut _ _ h).1 (sv hz)
  refine ⟨cut V x, ?_, fun j hj => gMk_eq_zero.mpr (fun _ hz => notMem_supp.mp (fun h => ?_))⟩
  · exact (by simpa [e] using congrArg (gMk S M) (cut_add_compl V x))
  · exact vb (supp_cut _ _ h).1 ⟨(supp_cut _ _ h).2, mem_iUnion.mpr ⟨⟨j,hj⟩,hz⟩⟩

theorem window_insert (h : P.ClosedCube U) (i j : I) (s : Finset I) :
    window P (insert i s) ∩ window P (insert j s) = window P (insert j (insert i s)) := by
  ext x
  unfold window
  rw [mem_inter_iff, h.inter (insert j (insert i s)), h.inter (insert i s), h.inter (insert j s)]
  simp
  tauto

theorem extend_germs [Finite I] (h : P.ClosedCube U) (M : Type) [AddCommGroup M] :
    (overCube P).Extendible (germs _ M) := by
  have := h.metrizable
  have w (s) : IsClosed (window P s) := (h.closed s).isClosed_range
  intro i s _ x
  obtain ⟨x,rfl⟩ := gMk_surjective (window P (insert i s)) M x
  obtain ⟨y, e, v⟩ := excise_mk (w (insert i s)) (fun j => window P (insert j s)) (fun _ => w _) x
  refine ⟨gMk (window P s) M y, (res_mk ..).trans e, fun j => ?_⟩
  rw [res_mk, res_mk]
  specialize v j
  rw [h.window_insert] at v
  exact v

end Extend

theorem faces_germs (h : P.ClosedCube U) (x : Co (P.X ∅) M) :
    (overCube P).FacesZero (germs _ M) (gMk (window P ∅) M x) ↔ supp x ⊆ U := by
  have one (i : I) :
      ((overCube P).res (germs _ M) i ∅ (gMk (window P ∅) M x) = 0) ↔
        ∀ z ∈ window P {i}, zeroNear z x := by
    rw [res_mk]
    exact gMk_eq_zero.trans (by simp)
  constructor
  · intro e z hz
    exact (h.off z).mpr (fun i hi => hz ((one i).mp (e i) z hi))
  · exact fun e i => (one i).mpr (fun z hz => notMem_supp.mp (fun mx => (h.off z).mp (e mx) i hz))

omit [LinearOrder I] in
theorem compare_gMk_empty (x : Co (P.X ∅) M) :
    (compareGerms _ M).app ((overCube P).X ∅) (gMk (window P ∅) M x) = x := by
  change gRestr (hom_cont (P.face (Finset.empty_subset ∅))) subset_rfl M
    (gMk (range (P.face (Finset.empty_subset ∅))) M x) = x
  rw [gRestr_gMk, face_self]
  exact (Sing M).pull_id (P.X ∅) x

/-- Relative cochains supported away from a closed union compute the
totalized Čech cube. -/
public theorem qi_includeOpen [Finite I] (h : P.ClosedCube U) (M : Type) [AddCommGroup M] :
    (h.off.includeOpen M).QI := by
  let f : (CoIn U M).Hom ((germs _ M).obj ((overCube P).X ∅)) :=
    (gMk (window P ∅) M).comp (kι _ M)
  have v (x) : (overCube P).FacesZero (germs _ M) (f x) := (h.faces_germs _).mpr (supp_in _)
  have eq : h.off.includeOpen M = ((compareGerms _ M).eval (overCube P).dia).comp
      ((overCube P).sow (germs _ M) f v) := by
    symm
    refine DG.Hom.ext (fun x => ?_)
    refine ((overCube P).eval_seed (compareGerms _ M) (f x)).trans ?_
    exact congrArg (P.seed (Sing M)) (compare_gMk_empty _)
  rw [eq]
  apply DG.Hom.QI.comp
  · apply Theory.Hom.eval_qi
    have := h.metrizable
    intro s
    have := h.lc s
    have := h.lc ∅
    exact gRestr_qi_closed (h.closed s) rfl M
  apply qi_sow _ _ _ _ (h.extend_germs M)
  · intro x y e
    exact Subtype.ext ((compare_gMk_empty _).symm.trans
      ((congrArg _ e).trans (compare_gMk_empty _)))
  · intro x
    obtain ⟨x,rfl⟩ := gMk_surjective (window P ∅) M x
    exact fun a => ⟨⟨x,mem_KSub_in.mpr ((h.faces_germs _).mp a)⟩,rfl⟩

end ClosedCube

@[expose] public section

variable [LinearOrder I] [Finite I] {U : Set (P.X ∅)}

/-- The map from an augmented pair sends the first component to
the first component, with no higher terms. -/
theorem Aug.toPair_eval_seed {C : Type*} [Category* C] {Q : DCube C I} {A X : C}
    {j : A ⟶ X} (a : Q.Aug j) (T : Theory C) (x : T.obj X) :
    a.toPair.eval T (x,0) = Q.seed T (T.pull a.main x) := by
  apply Q.eq_seed T
  · refine (a.toPair.get_eval T _ _).trans ?_
    rw [a.toPair_empty, Word.run_single]; rfl
  · intro s hs
    refine (a.toPair.get_eval T _ _).trans ?_
    induction s using lowCases with
    | empty => contradiction
    | single i =>
      rw [a.toPair_single, Word.run_single]
      exact map_zero _
    | large s h =>
      rw [homPair_large _ (by change (1:ℤ) < ↑s.card; exact_mod_cast h), Word.run_zero]

theorem Aug.toPair_kRel_H {C : Type*} [Category* C] {Q : DCube C I} {A X : C} {j : A ⟶ X}
    (a : Q.Aug j) (F : C ⥤ TopCat.{0}) {V : Set (F.obj (Q.X ∅))} (off : (Q.map F).Off V)
    {S : Set (F.obj X)} (dj : range (F.map j).hom ⊆ Sᶜ)
    (hm : (F.map a.main).hom ⁻¹' S ⊆ V)
    (x : BettiIn S M) :
    (a.toPair.map F).B M ((kRelIn (F.map j).hom.continuous dj M).H x) =
      (off.includeOpen M).H ((kPullIn (F.map a.main).hom.continuous hm M).H x) := by
  refine DG.Hom.H_comm (g := (a.toPair.map F).eval (Sing M)) ?_ x
  exact fun y => a.toPair_eval_seed ((Sing M).pre F) y.1

theorem ClosedCube.qi_toPair (h : P.ClosedCube U) {A : TopCat.{0}} [StronglyLocallyContractibleSpace A]
    {j : A ⟶ P.X ∅} (a : P.Aug j) (e : a.main = 𝟙 _)
    (hj : IsClosedEmbedding j) (r : range j = Uᶜ)
    (M : Type) [AddCommGroup M] : (a.toPair.eval (Sing M)).QI := by
  have := h.lc ∅
  have := h.metrizable
  have eq : (a.toPair.eval (Sing M)).comp (kRelIn hj.continuous r.subset M)
      = h.off.includeOpen M := by
    refine DG.Hom.ext (fun x => ?_)
    refine (a.toPair_eval_seed (Sing M) x.1).trans ?_
    rw [e, Theory.pull_id]
    rfl
  apply (kRel_qi_closed hj r M).comp_right_iff.mp
  rw [eq]
  exact h.qi_includeOpen M

open Filter

abbrev Off.includeCompact {X : Type} [TopologicalSpace X] {j : X → P.X ∅}
    (h : P.Off (range j)) (hj : IsOpenEmbedding j) (M : Type) [AddCommGroup M] :
    (CoCompact X M).Hom (P.dia.eval (Sing M)) :=
  (h.includeOpen M).comp (compactInside hj M)

/-- From a supported class on Y, we get a class on the closed cube via
augmentation to a pair. But we can also pull back to compact support
on the open; these classes correspond. -/
theorem Aug.toPair_kRel_compact {C : Type*} [Category* C] {Q : DCube C I} {A Y : C}
    {j : A ⟶ Y} (a : Q.Aug j) (F : C ⥤ TopCat.{0}) [T4Space (F.obj (Q.X ∅))]
    {X : Type} [TopologicalSpace X] {i : X → F.obj (Q.X ∅)} (hi : IsOpenEmbedding i)
    (off : (Q.map F).Off (range i))
    {f : X → F.obj Y} (hf : Continuous f) (e : f = (F.map a.main).hom ∘ i)
    {L : Filter (F.obj Y)} (dj : 𝓟 (range (F.map j)) ≤ L) (t : Tendsto f (cocompact _) L)
    (x : (KCo L M).H) :
    (off.includeCompact hi M).H ((kPull hf t M).H x) =
      (a.toPair.map F).B M ((kRel (F.map j).hom.continuous dj M).H x) := by
  refine DG.Hom.H_comm (g := off.includeCompact hi M) (t := (a.toPair.map F).eval (Sing M)) ?_ x
  intro y
  refine Eq.trans ?_ (a.toPair_eval_seed ((Sing M).pre F) y.1).symm
  suffices (compactPush hi M (kPull hf t M y)).1 = pull (F.map a.main).hom.continuous M y.1 from
    congrArg ((Q.map F).seed (Sing M)) this
  apply compactPush_eq
  · intro z hz
    have nz : (F.map a.main) z ∈ supp y.1 := supp_pull (F.map a.main).hom.continuous _ hz
    refine (off z).mpr fun k hk => ?_
    obtain ⟨w,rfl⟩ := hk
    apply nz
    exact eventually_principal.mp ((kEventually y).filter_mono dj) _ ⟨_,
      ConcreteCategory.congr_hom ((a.map F).comm {k} (by simp)) w⟩
  · subst f
    exact pull_pull ..

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube
