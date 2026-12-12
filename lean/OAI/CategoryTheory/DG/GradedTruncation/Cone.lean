import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence

/-!
An additive lower cone in the bidegree lattice defines a good truncation of every morphism complex
in a DG category.
-/

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

structure Cone where
  mem : Degree → Prop
  zero : mem 0
  add : ∀ {d e}, mem d → mem e → mem (d+e)
  lower : ∀ {d}, mem d → mem (d-step)

namespace Cone

variable (h : Cone)

local notation "Δ" => step

def subspace (X : Cochain) : Submodule ℂ X where
  carrier := {x | ∀ d, ¬ h.mem d → X.cx.proj d x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun a b d p => by rw [map_add,a d p,b d p,add_zero]
  smul_mem' := fun _ _ a d p => by rw [map_smul,a d p,smul_zero]

lemma subspace_stable (X : Cochain) : X.cx.toGrading.IsGraded (h.subspace X) := by
  intro e x a d p
  by_cases t : d = e
  · subst e; rw [X.cx.proj_idempotent, a d p]
  · exact X.cx.proj_orthogonal d e x t

def subcomplex (X : Cochain) : Morita.Subcomplex X where
  sub := h.subspace X ⊓ Submodule.comap X.d (h.subspace X)
  stable := fun d x a => ⟨h.subspace_stable _ _ _ a.1,
    show X.d _ ∈ h.subspace X from (X.proj_d d x).symm ▸ h.subspace_stable _ _ (X.d x) a.2⟩
  diff := fun _ a => ⟨a.2, by
    change X.d (X.d _) ∈ h.subspace X
    rw [X.dd]
    exact Submodule.zero_mem _⟩

variable {X Y Z : Cochain}

lemma subspace_mem {d} {x : X} (g : x ∈ X.G d) (b : h.mem d) :
    x ∈ h.subspace X :=
  fun _ p => X.cx.proj_eq_zero_of_ne (fun t => p (t.symm ▸ b)) g

lemma subspace_ind (r : X → Prop)
    (z : r 0)
    (add : ∀ x y, r x → r y → r (x+y))
    (g : ∀ d, h.mem d → ∀ x ∈ X.G d, r x) :
    ∀ x ∈ h.subspace X, r x := by
  intro x a
  refine X.cx.induction_proj r z add x (fun d => ?_)
  rcases Classical.em (h.mem d) with b|b
  · exact g d b _ (X.cx.mem_component.mpr (X.cx.proj_idempotent ..))
  · exact (a d b).symm ▸ z

lemma subspace_pair (p : Pairing X Y Z) :
    ∀ x ∈ h.subspace X, ∀ y ∈ h.subspace Y,
      p.e x y ∈ h.subspace Z := by
  apply h.subspace_ind
  · intros; rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · intro x z a b y hy
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (a y hy) (b y hy)
  intro d hd x gx
  apply h.subspace_ind
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y z a b
    rw [map_add]
    exact Submodule.add_mem _ a b
  · intro e he y gy
    exact h.subspace_mem (p.deg gx gy) (h.add hd he)

lemma subcomplex_pair (p : Pairing X Y Z) {x : X} {y : Y}
    (a : x ∈ (h.subcomplex X).sub) (b : y ∈ (h.subcomplex Y).sub) :
    p.e x y ∈ (h.subcomplex Z).sub := by
  refine ⟨h.subspace_pair p x a.1 y b.1, ?_⟩
  change Z.d _ ∈ h.subspace _
  rw [p.deriv]
  apply Submodule.add_mem _ (h.subspace_pair p _ a.2 y b.1)
  refine h.subspace_pair p _ ?_ _ b.2
  refine h.subspace_ind (fun z => X.parity z ∈ h.subspace X) ?_ ?_ ?_ x a.1
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ i j; rw [map_add]; exact Submodule.add_mem _ i j
  · intro _ u _ g; rw [X.parity_G g]; exact Submodule.smul_mem _ _ (h.subspace_mem g u)

lemma mem_subcomplex {d} {x : X} (g : x ∈ X.G d) (c : X.d x = 0) (b : h.mem d) :
    x ∈ (h.subcomplex X).sub :=
  ⟨h.subspace_mem g b, show X.d x ∈ h.subspace X from c.symm ▸ Submodule.zero_mem _⟩

lemma subcomplex_zero_outside {d} {x : (h.subcomplex X).c} (g : x ∈ (h.subcomplex X).c.G d)
    (b : ¬ h.mem d) :
    x = 0 :=
  Subtype.ext ((X.cx.mem_component.mp ((h.subcomplex X).graded.mp g)).symm.trans
    ((Subtype.property x).1 d b))

lemma class_zero_outside {d} {x : Morita.Cohomology (h.subcomplex X).c} (g : Morita.Homogeneous d x)
    (b : ¬ h.mem d) :
    x = 0 := by
  obtain ⟨y, hy, _, rfl⟩ := (h.subcomplex X).c.surj_G g
  obtain rfl := h.subcomplex_zero_outside hy b
  exact (h.subcomplex X).c.cl_zero _

lemma class_inj {d} {x : Morita.Cohomology (h.subcomplex X).c} (g : Morita.Homogeneous d x)
    (n : Morita.CohomologyMap.ofMap (h.subcomplex X).inc x = 0) : x = 0 := by
  rcases Classical.em (h.mem d) with b | b
  · obtain ⟨y, hy, c, rfl⟩ := (h.subcomplex X).c.surj_G g
    obtain ⟨v, hv⟩ := (X.cl_eq0 _).mp n
    have e : X.d (X.cx.proj (d-Δ) v) = (h.subcomplex X).inc y := by
      rw [X.proj_d, hv, sub_add_cancel]
      exact X.cx.mem_component.mp ((h.subcomplex X).inc.preservesDegree hy)
    have m : X.cx.proj (d-Δ) v ∈ (h.subcomplex X).sub :=
      ⟨h.subspace_mem (X.cx.mem_component.mpr (X.cx.proj_idempotent ..)) (h.lower b),
       show X.d _ ∈ h.subspace X from e.symm ▸ (Subtype.property y).1⟩
    exact ((h.subcomplex X).c.cl_eq0 _).mpr ⟨⟨_, m⟩, Subtype.ext e⟩
  · exact h.class_zero_outside g b

lemma class_lift {d} {y : Morita.Cohomology X} (g : Morita.Homogeneous d y) (b : h.mem d) :
    ∃ x, Morita.Homogeneous d x ∧ Morita.CohomologyMap.ofMap (h.subcomplex X).inc x = y := by
  obtain ⟨z, gz, c, rfl⟩ := X.surj_G g
  have cz : (h.subcomplex X).c.d ⟨z, h.mem_subcomplex gz c b⟩ = 0 := Subtype.ext c
  exact ⟨_, (h.subcomplex X).c.cl_G cz ((h.subcomplex X).graded.mpr gz), rfl⟩

lemma class_injective : Function.Injective (Morita.CohomologyMap.ofMap (h.subcomplex X).inc) := by
  let f := Morita.CohomologyMap.ofMap (h.subcomplex X).inc
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  let L := (h.subcomplex X).c.coh.cx.toGrading
  refine L.induction_proj (· = 0) rfl (by simp) x ?_
  intro d
  refine h.class_inj (L.mem_component.mpr (L.proj_idempotent ..)) ?_
  exact (L.map_proj X.coh.cx.toGrading f.toLinearMap (fun _ _ g => f.map_degree g) d x).trans
    ((congrArg (X.coh.cx.proj d) hx).trans (map_zero _))

lemma class_bij (a : ∀ d, ¬ h.mem d → ∀ x : Morita.Cohomology X, Morita.Homogeneous d x → x = 0) :
    Function.Bijective (Morita.CohomologyMap.ofMap (h.subcomplex X).inc) := by
  refine ⟨h.class_injective, ?_⟩
  intro x
  induction x using X.coh.cx.toGrading.induction with
  | A _ _ p q =>
    obtain ⟨x, rfl⟩ := p
    obtain ⟨y, rfl⟩ := q
    exact ⟨x+y, map_add ..⟩
  | H d x g =>
    rcases Classical.em (h.mem d) with b | b
    · obtain ⟨z, _, e⟩ := h.class_lift g b
      exact ⟨z, e⟩
    rw [a d b x g]
    exact ⟨0, map_zero _⟩

variable {I J : Type}

def dg (A : Morita.IndexedCategory I) : Morita.IndexedCategory I where
  homComplex i j := (h.subcomplex (A.homComplex i j)).c
  compPair i j l := (h.subcomplex _).liftPair
    (((A.compPair i j l).arg₁ (h.subcomplex _).inc).arg₂ (h.subcomplex _).inc)
    (fun x y => h.subcomplex_pair (A.compPair i j l) (Subtype.property x) (Subtype.property y))
  assoc _ _ _ := Subtype.ext (A.assoc ..)
  id i := ⟨A.id i, h.mem_subcomplex (A.id_degree i) (A.id_closed i) h.zero⟩
  id_degree i := (h.subcomplex _).graded.mpr (A.id_degree i)
  id_closed i := Subtype.ext (A.id_closed i)
  id_comp _ _ _ := Subtype.ext (A.id_comp ..)
  comp_id _ _ _ := Subtype.ext (A.comp_id ..)

def incl (A : Morita.IndexedCategory I) : Morita.DGFunctor (h.dg A) A where
  obj := id
  map _ _ := (h.subcomplex _).inc
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma subspace_map (f : Hom X Y) :
    ∀ x ∈ h.subspace X, f x ∈ h.subspace Y := by
  refine h.subspace_ind (fun x => f.map x ∈ h.subspace Y) ?_ ?_ ?_
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y a b
    rw [map_add]
    exact Submodule.add_mem _ a b
  · intro d b x g
    exact h.subspace_mem (f.preservesDegree g) b

def truncateMap (f : Hom X Y) :
    Hom (h.subcomplex X).c (h.subcomplex Y).c :=
  (h.subcomplex Y).lift (f.comp (h.subcomplex X).inc) (fun x =>
    ⟨h.subspace_map f _ x.property.1,
      show Y.d (f x.val) ∈ h.subspace Y from
        f.comm x.val ▸ h.subspace_map f _ x.property.2⟩)

open _root_.CategoryTheory

def truncate : DG.DGCat ⥤ DG.DGCat where
  obj A := (h.dg A.bundled.underlying).toCategory
  map f :=
    { obj := f.obj
      map := fun i j => h.truncateMap (f.map i j)
      map_comp := fun x y => Subtype.ext (f.map_comp x.val y.val)
      map_unit := fun i => Subtype.ext (f.map_unit i) }
  map_id _ := rfl
  map_comp _ _ := rfl

def inclusion : h.truncate ⟶ 𝟭 DG.DGCat where
  app A := h.incl A.bundled.underlying
  naturality _ _ _ := rfl

end Cone

end

end OAI.CategoryTheory.DG.GradedTruncation

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

def quadrant : Cone where
  mem d := d.1 ≤ 0 ∧ 0 ≤ d.2
  zero := ⟨le_refl _, le_refl _⟩
  add hd he := ⟨add_nonpos hd.1 he.1, add_nonneg hd.2 he.2⟩
  lower hd := ⟨sub_nonpos.mpr (hd.1.trans (show (0 : ℤ) ≤ 1 by decide)),
    sub_nonneg.mpr hd.2⟩

def zeroQuantum : Cone where
  mem d := d.2 = 0
  zero := rfl
  add hd he := by rw [Prod.snd_add,hd,he,add_zero]
  lower hd := by rw [Prod.snd_sub,hd]; exact sub_zero _

def nonnegQuantum : Cone where
  mem d := 0 ≤ d.2
  zero := le_refl _
  add hd he := add_nonneg hd he
  lower hd := sub_nonneg.mpr hd

def Cone.Supported (h : Cone) (A : DG.DGCat) : Prop :=
  ∀ (i j : A.Obj) (d : Degree) (x : Morita.Cohomology (A.homComplex i j)), Morita.Homogeneous d x →
    ¬ h.mem d → x = 0

abbrev QuadrantSupported := quadrant.Supported

abbrev GradedPiece (d : Degree) (X : Cochain) := {x : Morita.Cohomology X // Morita.Homogeneous d x}

def send (d : Degree) {X Y : Cochain} (f : Hom X Y) :
    GradedPiece d X → GradedPiece d Y :=
  fun x => ⟨mapH f x.val, (mapH f).preservesDegree x.property⟩

open _root_.CategoryTheory

def Cone.FullyFaithfulOn (h : Cone) {A B : DG.DGCat} (f : A ⟶ B) : Prop :=
  ∀ (i j : A.Obj) (d : Degree), h.mem d → Function.Bijective (send d (f.map i j))

structure ZeroQuantumEquiv {A B : DG.DGCat} (f : A ⟶ B) : Prop where
  source : QuadrantSupported A
  target : QuadrantSupported B
  fullyFaithfulAtZero : zeroQuantum.FullyFaithfulOn f
  essentiallySurjective : DGCat.EssSurjH₀ f

end

end OAI.CategoryTheory.DG.GradedTruncation

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

open Function

variable {X Y : Cochain}

theorem quasi_pieces (f : Hom X Y) :
    f.QuasiIso ↔ ∀ d, Bijective (send d f) := by
  rw [quasi_iff_total]
  let F := Morita.CohomologyMap.ofMap f
  change Bijective F ↔ _
  constructor
  · intro h d
    constructor
    · exact fun a b e => Subtype.ext (h.1 (congrArg Subtype.val e))
    · intro b
      obtain ⟨x, hx⟩ := h.2 b.val
      exact ⟨⟨x, F.reflects_degree h.1 (hx.symm ▸ b.property)⟩, Subtype.ext hx⟩
  intro h
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    let L := X.coh.cx.toGrading
    refine L.induction_proj (· = 0) rfl (by simp) x ?_
    intro d
    let y : GradedPiece d X := ⟨L.proj d x, L.mem_component.mpr (L.proj_idempotent ..)⟩
    let z : GradedPiece d X := ⟨0, Submodule.zero_mem _⟩
    suffices e : y = z from congrArg Subtype.val e
    apply (h d).1
    apply Subtype.ext
    change F (L.proj d x) = F 0
    exact (L.map_proj Y.coh.cx.toGrading F.toLinearMap (fun _ _ g => F.map_degree g) d x).trans
      (by change Y.coh.cx.proj d (F x) = _; rw [hx, map_zero, map_zero])

  · intro b
    induction b using Y.coh.cx.toGrading.induction with
    | A _ _ p q =>
      obtain ⟨x, rfl⟩ := p
      obtain ⟨y, rfl⟩ := q
      exact ⟨x+y, map_add ..⟩
    | H d b g =>
      obtain ⟨a, ha⟩ := (h d).2 ⟨b, g⟩
      exact ⟨a.val, congrArg Subtype.val ha⟩

namespace Cone

variable (h : Cone)

theorem bij_inc (X : Cochain) {d : Degree} (b : h.mem d) :
    Bijective (send d (h.subcomplex X).inc) := by
  constructor
  · intro _ _ e
    exact Subtype.ext (h.class_injective (congrArg Subtype.val e))
  · intro y
    obtain ⟨x, g, e⟩ := h.class_lift y.property b
    exact ⟨⟨x, g⟩, Subtype.ext e⟩

theorem bijective_truncateMap_iff (f : Hom X Y) {d : Degree} (b : h.mem d) :
    Bijective (send d (h.truncateMap f)) ↔ Bijective (send d f) := by
  have eq : send d (h.subcomplex Y).inc ∘ send d (h.truncateMap f) =
      send d f ∘ send d (h.subcomplex X).inc := by
    funext x
    apply Subtype.ext
    have :
        mapH ((h.subcomplex Y).inc.comp (h.truncateMap f)) = mapH (f.comp (h.subcomplex X).inc) :=
          rfl
    rw [mapH_comp, mapH_comp] at this
    exact congrArg (fun g => g x.val) this
  exact ((h.bij_inc Y b).of_comp_iff' _).symm.trans
    ((congrArg Bijective eq).to_iff.trans ((h.bij_inc X b).of_comp_iff _))

theorem truncateMap_quasi (f : Hom X Y) :
    (h.truncateMap f).QuasiIso ↔ ∀ d, h.mem d → Bijective (send d f) := by
  rw [quasi_pieces]
  constructor
  · exact fun a d b => (h.bijective_truncateMap_iff _ b).mp (a d)
  · intro a d
    by_cases b : h.mem d
    · exact (h.bijective_truncateMap_iff _ b).mpr (a d b)
    have (Z : Cochain) : Subsingleton (GradedPiece d (h.subcomplex Z).c) :=
      ⟨fun x y => Subtype.ext ((h.class_zero_outside x.property b).trans (h.class_zero_outside y.property b).symm)⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ =>
      ⟨⟨0, Submodule.zero_mem _⟩, Subsingleton.elim _ _⟩⟩

open _root_.CategoryTheory

variable {A B : DG.DGCat}

theorem isoObj_truncate (A : DG.DGCat) (i j : A.Obj) :
    (h.truncate.obj A).bundled.Isomorphic i j ↔ A.bundled.Isomorphic i j := by
  let F := DGCat.HCategory.map true (h.inclusion.app A)
  have : F.Full := by
    constructor
    intro x y v
    obtain ⟨a, ha⟩ :=
      (h.bij_inc (A.homComplex x.obj y.obj) h.zero).2 ⟨v.val, v.property rfl⟩
    refine ⟨⟨a.val, fun _ => a.property⟩, Subtype.ext ?_⟩
    exact (DGCat.HCategory.map_map ..).trans (congrArg Subtype.val ha)

  have : F.Faithful := by
    constructor
    intro x y u v e
    have ee := congrArg Subtype.val e
    unfold F at ee
    rw [DGCat.HCategory.map_map, DGCat.HCategory.map_map] at ee
    exact Subtype.ext (h.class_injective (X := A.homComplex x.obj y.obj) ee)
  let x : DGCat.HCategory true (h.truncate.obj A) := ⟨i⟩
  let y : DGCat.HCategory true (h.truncate.obj A) := ⟨j⟩
  constructor
  · rintro ⟨z⟩
    exact ⟨DGCat.HCategory.toIso (F.mapIso (DGCat.HCategory.ofIso z : x ≅ y))⟩
  · rintro ⟨z⟩
    exact ⟨DGCat.HCategory.toIso (F.preimageIso (DGCat.HCategory.ofIso z) : x ≅ y)⟩

theorem dk_truncate (f : A ⟶ B) :
    DGCat.DKEquivalence (h.truncate.map f) ↔ h.FullyFaithfulOn f ∧ DGCat.EssSurjH₀ f := by
  apply and_congr
  · exact forall_congr' fun i => forall_congr' fun j => h.truncateMap_quasi (f.map i j)
  · exact forall_congr' fun _ => exists_congr fun _ => h.isoObj_truncate _ _ _

attribute [local instance] DGCat.relativeDK

theorem dk_map {f : A ⟶ B} (w : DGCat.DKEquivalence f) :
    DGCat.DKEquivalence (h.truncate.map f) :=
  (h.dk_truncate f).mpr
    ⟨fun i j d _ => (quasi_pieces _).mp (w.1 i j) d, w.2⟩

theorem supported_truncate (A : DG.DGCat) : h.Supported (h.truncate.obj A) :=
  fun i j _ _ g b => h.class_zero_outside (X := A.homComplex i j) g b

theorem supported_iff (A : DG.DGCat) : h.Supported A ↔ DGCat.DKEquivalence (h.inclusion.app A) := by
  constructor
  · intro a
    exact ⟨fun i j => (quasi_iff_total _).mpr
        (h.class_bij (X := A.homComplex i j) (fun _ b _ g => a i j _ _ g b)),
      fun i => ⟨i, ⟨DGCat.HCategory.toIso
        (Iso.refl (⟨i⟩ : DGCat.HCategory true A))⟩⟩⟩
  intro a i j d y g b
  obtain ⟨x, e⟩ := ((quasi_pieces _).mp (a.1 i j) d).2 ⟨y, g⟩
  rw [← show Morita.CohomologyMap.ofMap _ x.val = y from congrArg Subtype.val e,
    h.supported_truncate A i j _ _ x.property b, map_zero]

end Cone

end

end OAI.CategoryTheory.DG.GradedTruncation

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

open _root_.CategoryTheory

attribute [local instance] DGCat.relativeDK

variable {A B C D : DG.DGCat}

theorem Cone.supported_sends (h : Cone) {f : A ⟶ B} (w : DGCat.DKEquivalence f) :
    h.Supported A ↔ h.Supported B := by
  rw [h.supported_iff, h.supported_iff]

  change WeakEq (h.inclusion.app _) ↔ WeakEq (h.inclusion.app _)
  have a : WeakEq ((𝟭 DG.DGCat).map f) := w
  have b : WeakEq (h.truncate.map f) := h.dk_map w
  rw [← a.left, ← h.inclusion.naturality, b.right]

end

end OAI.CategoryTheory.DG.GradedTruncation

namespace OAI.CategoryTheory.DG.GradedTruncation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG

namespace Split

variable {X Y Z : Cochain}

def projectLinear (X : Cochain) : X →ₗ[ℂ] X :=
  X.cx.sumMaps (fun i => if i.2 = 0 then LinearMap.id else 0)

theorem projectLinear_on {x : X} {d : Degree} (g : x ∈ X.G d) :
    projectLinear X x = if d.2 = 0 then x else 0 := by
  rw [projectLinear, X.cx.sumMaps_apply g]
  split <;> rfl

def zeroQuantumProjection (X : Cochain) : Hom X X where
  map := projectLinear X
  preservesDegree _ _ g := by rw [projectLinear_on g]; split; exact g; exact Submodule.zero_mem _
  comm x := by
    induction x using X.cx.toGrading.induction with
    | A _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
    | H d _ g =>
      rw [projectLinear_on g, projectLinear_on (X.cx.d_mem g),
        show (d+step).2 = d.2 from add_zero _]
      split
      · rfl
      · exact (map_zero _).symm

theorem mem (x : X) : projectLinear X x ∈ (zeroQuantum.subcomplex X).sub := by
  induction x using X.cx.toGrading.induction with
  | A _ _ a b =>
    rw [map_add]
    exact Submodule.add_mem _ a b
  | H d _ g =>
    rw [projectLinear_on g]; split
    · rename_i h
      exact ⟨zeroQuantum.subspace_mem g h, zeroQuantum.subspace_mem (X.cx.d_mem g)
        (show d.2 + 0 = 0 from (add_zero _).trans h)⟩
    · exact Submodule.zero_mem _

theorem on_subspace : ∀ x ∈ zeroQuantum.subspace X, projectLinear X x = x := by
  apply zeroQuantum.subspace_ind (fun x => projectLinear X x = x) (map_zero _)
  · intro x y a b; rw [map_add, a, b]
  · intro d h x g; rw [projectLinear_on g, ite_eq_left (show d.2 = 0 from h)]

theorem natural (f : Hom X Y) (x : X) :
    projectLinear Y (f.map x) = f.map (projectLinear X x) := by
  induction x using X.cx.toGrading.induction with
  | A _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | H d _ g =>
    rw [projectLinear_on (f.preservesDegree g), projectLinear_on g]
    split
    · rfl
    · exact (map_zero _).symm

theorem pair (m : Pairing X Y Z) :
    ∀ x ∈ nonnegQuantum.subspace X, ∀ y ∈ nonnegQuantum.subspace Y,
      projectLinear Z (m.e x y) = m.e (projectLinear X x) (projectLinear Y y) := by
  apply nonnegQuantum.subspace_ind
  · intros; rw [map_zero, LinearMap.zero_apply, map_zero,
      map_zero, map_zero, LinearMap.zero_apply]
  · intro x z a b y hy
    rw [map_add, LinearMap.add_apply, map_add, map_add,
      map_add, LinearMap.add_apply, a y hy, b y hy]
  intro d h x g
  apply nonnegQuantum.subspace_ind
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro y z a b
    rw [map_add, map_add, map_add, map_add, a, b]
  intro d' h' y g'
  rw [projectLinear_on (m.deg g g'), projectLinear_on g, projectLinear_on g', Prod.snd_add]
  simp only [add_eq_zero_iff_of_nonneg (show 0 ≤ d.2 from h) (show 0 ≤ d'.2 from h')]
  by_cases e : d.2 = 0 <;> by_cases e' : d'.2 = 0 <;> simp [e, e']

def project (X : Cochain) :
    Hom (nonnegQuantum.subcomplex X).c (zeroQuantum.subcomplex X).c :=
  (zeroQuantum.subcomplex X).lift ((zeroQuantumProjection X).comp (nonnegQuantum.subcomplex X).inc)
    (fun _ => mem _)

theorem extend_subspace : zeroQuantum.subspace X ≤ nonnegQuantum.subspace X :=
  fun _ m d b => m d (fun h => b (show 0 ≤ d.2 from (show d.2 = 0 from h).ge))

def extend (X : Cochain) :
    Hom (zeroQuantum.subcomplex X).c (nonnegQuantum.subcomplex X).c :=
  (nonnegQuantum.subcomplex X).lift (zeroQuantum.subcomplex X).inc (fun x =>
    ⟨extend_subspace x.property.1, extend_subspace x.property.2⟩)

open _root_.CategoryTheory

def inc : zeroQuantum.truncate ⟶ nonnegQuantum.truncate where
  app A :=
    { obj := id
      map := fun i j => extend (A.homComplex i j)
      map_comp := fun _ _ => rfl
      map_unit := fun _ => rfl }
  naturality _ _ _ := rfl

def retraction : nonnegQuantum.truncate ⟶ zeroQuantum.truncate where
  app A :=
    { obj := id
      map := fun i j => project (A.homComplex i j)
      map_comp := fun x y =>
        Subtype.ext (pair (A.comp ..) _ x.property.1 _ y.property.1)
      map_unit := fun i =>
        Subtype.ext ((projectLinear_on (A.bundled.underlying.id_degree i)).trans (ite_eq_left rfl)) }
  naturality _ _ f := DGCat.hom_ext (fun _ => rfl) (fun i j =>
    CochainMap.eq_of_apply_eq (fun x => Subtype.ext (natural (f.map i j) x.val)))

theorem retract : inc ≫ retraction = 𝟙 _ :=
  NatTrans.ext (funext fun _ =>
    DGCat.hom_ext (fun _ => rfl) (fun _ _ =>
      CochainMap.eq_of_apply_eq (fun x => Subtype.ext (on_subspace _ x.property.1))))

end Split

end

end OAI.CategoryTheory.DG.GradedTruncation
