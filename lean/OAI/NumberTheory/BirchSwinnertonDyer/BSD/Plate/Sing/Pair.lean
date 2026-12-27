module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.GermClosed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel

@[expose] public noncomputable section

/-!
# From supports to pairs

`kRel`: send a supported cochain a to relative cochains via (a,0).
For `CoIn` with the complement of an open or closed embedding
(good spaces in the closed case), this map is a quasi-isomorphism.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology TopologicalSpace Filter

/-- QI iff a lifting condition: given a cycle whose image is a boundary db,
lift b up to boundary to a primitive. -/
theorem liftTest {A B : DG} (f : A.Hom B) :
    f.QI ↔ ∀ (a : A) (b : B), A.Cycle a → f a = B.d b →
      ∃ p q, A.d p = a ∧ B.d q = f p - b := by
  constructor
  · intro h a b ha e
    have e' : A.cl a ha = 0 := by
      apply h.injective
      rw [map_zero,DG.Hom.H_cl,DG.cl_eq_zero]; exact ⟨b,e.symm⟩
    obtain ⟨p,rfl⟩ := (DG.cl_eq_zero _).mp e'
    have hb : B.Cycle (b - f p) := by rw [DG.Cycle,map_sub,f.d_apply₀,e,sub_self]
    obtain ⟨x,hx⟩ := h.surjective (B.cl _ hb)
    obtain ⟨c,hc,rfl⟩ := A.exists_cl x
    rw [DG.Hom.H_cl,DG.cl_eq] at hx
    obtain ⟨q,hq⟩ := hx
    exact ⟨c+p,q,by rw [map_add,hc.eq,zero_add],by rw [map_add,hq]; abel⟩
  · intro h
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨a,ha,rfl⟩ := A.exists_cl x
      rw [DG.Hom.H_cl,DG.cl_eq_zero,DG.cl_eq_zero]
      rintro ⟨b,e⟩
      obtain ⟨p,_,hp,_⟩ := h a b ha e.symm
      exact ⟨p,hp⟩
    · intro x
      obtain ⟨b,hb,rfl⟩ := B.exists_cl x
      obtain ⟨p,q,hp,hq⟩ := h 0 b (DG.cycle_zero _) (by rw [map_zero,hb.eq])
      exact ⟨A.cl p hp, by rw [DG.Hom.H_cl,DG.cl_eq]; exact ⟨q,hq⟩⟩

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {f : A → X} {g : B → Y}
  {F F' : Filter X} {G : Filter Y}

theorem pull_kι_zero (hf : Continuous f) (h : 𝓟 (range f) ≤ F) (a : KCo F M) :
    pull hf M a = 0 := by
  apply forall_zeroNear.mp
  have e := eventually_principal.mp ((kEventually a).filter_mono h)
  exact fun x => (e _ (mem_range_self x)).pull hf

/-- Supported to relative cochains, when supports avoid the range of f. -/
def kRel (hf : Continuous f) (h : 𝓟 (range f) ≤ F) (M : Type) [AddCommGroup M] :
    (KCo F M).Hom (Rel hf M) :=
  (pull hf M).toFiber (kι F M) 0 (fun _ _ _ => DG.deg_zero ..)
    (fun a => by simpa using pull_kι_zero hf h a)

abbrev kRelIn {s : Set X} (hf : Continuous f) (h : range f ⊆ sᶜ)
    (M : Type) [AddCommGroup M] : (CoIn s M).Hom (Rel hf M) :=
  kRel hf (principal_mono.mpr h) M

section
variable (hf : Continuous f) (h : 𝓟 (range f) ≤ F)

theorem kRel_apply (a : KCo F M) : kRel hf h M a = (a.1,0) := rfl

@[simp] theorem fst_kRel (a : KCo F M) : (kRel hf h M a).1 = a := rfl
@[simp] theorem snd_kRel (a : KCo F M) : (kRel hf h M a).2 = 0 := rfl

theorem kRel_injective (M : Type) [AddCommGroup M] : Injective (kRel hf h M) :=
  fun _ _ e => Subtype.ext (congrArg Prod.fst e)

theorem kRel_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (kRel hf h M).Linear R := by
  intro _ _; ext <;> simp

@[simp] theorem bRelOut_kRel (a : (KCo F M).H) :
    bRelOut hf M ((kRel hf h M).H a) = (kι F M).H a := by
  induction a using DG.H_induction; simp

theorem kRel_kIncl_H (h' : F ≤ F') (a : (KCo F' M).H) :
    (kRel hf h M).H ((kIncl h' M).H a) = (kRel hf (h.trans h') M).H a := by
  induction a using DG.H_induction; simp; rfl

theorem kRel_kCoeff (u : M →+ N) (a : KCo F M) :
    kRel hf h N (kCoeff F u a) = relCoeff hf u (kRel hf h M a) := by
  simp [relCoeff_apply,kRel_apply]

theorem kRel_kCoeff_H (u : M →+ N) (a : (KCo F M).H) :
    (kRel hf h N).H ((kCoeff F u).H a) = bRelCoeff hf u ((kRel hf h M).H a) :=
  DG.Hom.H_comm (kRel_kCoeff hf h u) a

theorem kRel_kRightWith (p : M →+ N →+ L) (a : KCo F M) (b : Co X N) :
    kRel hf h L (kRightWith F p a b) = relCupWith hf p (kRel hf h M a) b := by
  simp [relCupWith_apply,kRel_apply]

theorem kRel_kRightWith_H (p : M →+ N →+ L) (a : (KCo F M).H) (b : Betti X N) :
    (kRel hf h L).H ((kRightWith F p).H a b) =
      bRelCupWith hf p ((kRel hf h M).H a) b := by
  induction a using DG.H_induction; induction b using DG.H_induction
  simp [kRel_kRightWith]

variable {i : A → B} {x : X → Y}
  (hg : Continuous g) (k : 𝓟 (range g) ≤ G)
  (hi : Continuous i) (hx : Continuous x) (sq : ∀ a, x (f a) = g (i a))
  (ht : Tendsto x F G)

theorem relPull_kRel (a : KCo G M) :
    relPull hf hg hi hx sq M (kRel hg k M a) =
      kRel hf h M (kPull hx ht M a) := by
  simp [relPull_apply,kRel_apply]

theorem bRelPull_kRel (a : (KCo G M).H) :
    bRelPull hf hg hi hx sq M ((kRel hg k M).H a) =
      (kRel hf h M).H ((kPull hx ht M).H a) :=
  DG.Hom.H_comm (relPull_kRel hf h hg k hi hx sq ht) a

end

/-! ## Comparison -/

variable {s : Set X}

/-- If germ restriction to f is QI, then kRel is QI.

Idea: compare the fiber of the pullback with the fiber of gMk
(which is quasi-isomorphic to its kernel by surjectivity of gMk).
-/
theorem kRel_germ (hf : Continuous f) (h : range f ⊆ s)
    (eq : (gRestr hf h M).QI) :
    (kRel hf (principal_mono.mpr h) M).QI := by
  rw [liftTest]
  intro a b _ e
  -- germ of b.1 closed and maps to d b.2
  have db : (Co X M).d b.1 = a := (congrArg Prod.fst e).symm
  have z : (CoGerm s M).Cycle (gMk s M b.1) := by
    rw [DG.Cycle,DG.Hom.d_apply₀,db]; exact (DG.Sub.mkQ_eq_zero _).mpr a.property
  have w : gRestr hf h M (gMk s M b.1) = (Co A M).d b.2 := by
    rw [gRestr_gMk]; exact sub_eq_zero.mp (congrArg Prod.snd e).symm
  obtain ⟨u,v,du,dv⟩ := (liftTest _).mp eq _ _ z w
  obtain ⟨c,rfl⟩ := gMk_surjective s M u
  rw [gRestr_gMk] at dv
  rw [DG.Hom.d_apply₀] at du
  refine ⟨⟨b.1 - (Co X M).d c,(DG.Sub.mkQ_eq _).mp du.symm⟩, (-c,-v), ?_, ?_⟩
  · ext; simp [db]
  · ext <;> simp [dv]; abel

/-- Supports in closed s: compare pair for complement open embedding. -/
theorem kRel_qi_open (hf : IsOpenEmbedding f) (h : range f = sᶜ)
    (M : Type) [AddCommGroup M] :
    (kRelIn hf.continuous h.subset M).QI :=
  kRel_germ _ _ (gRestr_qi_open hf h M)

/-- Supports in open s: compare pair for complement closed embedding. -/
theorem kRel_qi_closed [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] [StronglyLocallyContractibleSpace A]
    (hf : IsClosedEmbedding f) (h : range f = sᶜ)
    (M : Type) [AddCommGroup M] :
    (kRelIn hf.continuous h.subset M).QI :=
  kRel_germ _ _ (gRestr_qi_closed hf h M)

theorem kIncl_bijective_nhds (h : 𝓟 s ≤ F) (h' : F ≤ 𝓝ˢ s) (M : Type) [AddCommGroup M] :
    Bijective (kIncl h M) := by
  refine ⟨kIncl_injective h M, fun a => ⟨⟨a.1,?_⟩,rfl⟩⟩
  apply h'
  exact mem_nhdsSet.mpr ⟨_,subset_rfl,isOpen_zeroNear a.1, a.property⟩

theorem kRel_qi_nhds (hf : Continuous f) (h : 𝓟 (range f) ≤ F) (h' : F ≤ 𝓝ˢ (range f))
    (eq : (gRestr hf subset_rfl M).QI) :
    (kRel hf h M).QI := by
  have e : kRel hf h M =
      (kRel hf (le_refl (𝓟 (range f))) M).comp (kIncl h M) :=
    DG.Hom.ext fun _ => rfl
  rw [e]
  exact (kRel_germ hf subset_rfl eq).comp
    (DG.Hom.qi_of_bijective _ (kIncl_bijective_nhds h h' M))

/-- Sign convention: if da is supported, it maps to minus the relative
connecting class of the restriction. -/
theorem kRel_d (hf : Continuous f) (h : 𝓟 (range f) ≤ F)
    (a : Co X M) (b : KCo F M) (e : (Co X M).d a = b)
    (hb : (KCo F M).Cycle b) (ha : (Co A M).Cycle (pull hf M a)) :
    (kRel hf h M).H ((KCo F M).cl b hb) =
      -bRelIn hf M ((Co A M).cl (pull hf M a) ha) := by
  rw [DG.Hom.H_cl,DG.Hom.H_cl,← DG.cl_neg,DG.cl_eq]
  exact ⟨(a,0), by ext <;> simp [e]⟩

/-! ## External cup and pairs -/

variable {T : Filter (X × Y)} {R : Type} [CommRing R]

/-- External cup with one supported factor. -/
def kOuterRightWith (ht : Tendsto Prod.fst T F) (p : M →+ N →+ L) :
    DG.Pair (KCo F M) (Co Y N) (KCo T L) :=
  (kRightWith T p).comp (kPull continuous_fst ht M) (pull continuous_snd N)

abbrev kOuterRight (ht : Tendsto Prod.fst T F) (R : Type) [CommRing R] :=
  kOuterRightWith ht (.mul : R →+ R →+ R)

@[simp] theorem coe_kOuterRightWith (ht : Tendsto Prod.fst T F) (p : M →+ N →+ L)
    (a : KCo F M) (b : Co Y N) :
    (kOuterRightWith ht p a b : Co (X × Y) L) = outerWith X Y p a b := rfl

theorem kOuterRightWith_eq_H (ht : Tendsto Prod.fst T F) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : Betti Y N) :
    (kOuterRightWith ht p).H a b =
      (kRightWith T p).H ((kPull continuous_fst ht M).H a) (bPull continuous_snd N b) := by
  simp [kOuterRightWith]

theorem kOuterRight_eq_H (ht : Tendsto Prod.fst T F)
    (a : (KCo F R).H) (b : Betti Y R) :
    (kOuterRight ht R).H a b =
      (kRight T R).H ((kPull continuous_fst ht R).H a) (bPull continuous_snd R b) :=
  kOuterRightWith_eq_H ..

theorem kOuterRightWith_bilinear (ht : Tendsto Prod.fst T F) (p : M →+ N →+ L)
    (R : Type) [CommRing R] [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (kOuterRightWith ht p).Bilinear R :=
  (kRightWith_bilinear _ p R hl hr).comp (kPull_linear _ _ _ R) (pull_linear _ _ R)

theorem kOuterRight_bilinear (ht : Tendsto Prod.fst T F) (R : Type) [CommRing R] :
    (kOuterRight ht R).Bilinear R :=
  (kRight_bilinear _ R).comp (kPull_linear _ _ _ R) (pull_linear _ _ R)

theorem kRel_kOuterRightWith (hf : Continuous f) (h : 𝓟 (range f) ≤ F)
    (k : 𝓟 (range (Prod.map f id)) ≤ T) (ht : Tendsto Prod.fst T F)
    (p : M →+ N →+ L) (a : KCo F M) (b : Co Y N) :
    kRel (hf.prodMap continuous_id) k L (kOuterRightWith ht p a b) =
      relOuterWith hf Y p (kRel hf h M a) b := by
  simp [relOuterWith_apply,kRel_apply]

theorem kRel_kOuterRightWith_H (hf : Continuous f) (h : 𝓟 (range f) ≤ F)
    (k : 𝓟 (range (Prod.map f id)) ≤ T) (ht : Tendsto Prod.fst T F)
    (p : M →+ N →+ L) (a : (KCo F M).H) (b : Betti Y N) :
    (kRel (hf.prodMap continuous_id) k L).H ((kOuterRightWith ht p).H a b) =
      bRelOuterWith hf Y p ((kRel hf h M).H a) b := by
  induction a using DG.H_induction; induction b using DG.H_induction
  simp [kRel_kOuterRightWith hf h]

theorem kRel_kOuterRight_H (hf : Continuous f) (h : 𝓟 (range f) ≤ F)
    (k : 𝓟 (range (Prod.map f id)) ≤ T) (ht : Tendsto Prod.fst T F)
    (a : (KCo F R).H) (b : Betti Y R) :
    (kRel (hf.prodMap continuous_id) k R).H ((kOuterRight ht R).H a b) =
      bRelOuter hf Y R ((kRel hf h R).H a) b :=
  kRel_kOuterRightWith_H hf h k ht _ a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
