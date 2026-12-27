module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Amplitude


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- An object canonically representing cohomology, with explicit witnesses. -/
structure SplitCohomology (K : CochainComplex C ℤ) (n : ℤ) where
  H : C
  i : H ⟶ K.X n
  p : K.X n ⟶ H
  i_p : i ≫ p = 𝟙 H
  i_d : i ≫ K.d n (n+1) = 0
  d_p : K.d (n-1) n ≫ p = 0
  weak : WeakNull (𝟙 _ - p ≫ i) (K.d n (n+1)) (K.d (n-1) n)

namespace SplitCohomology

attribute [reassoc (attr := simp)] i_p i_d d_p

variable {K L M : CochainComplex C ℤ} {n : ℤ}
  (s : SplitCohomology K n) (t : SplitCohomology L n)
  (u : SplitCohomology M n) {X Y : C}

instance : IsSplitMono s.i := .mk' ⟨_,s.i_p⟩

instance : IsSplitEpi s.p := .mk' ⟨_,s.i_p⟩

@[reassoc]
lemma through (x : X ⟶ K.X n) (y : K.X n ⟶ Y)
    (hx : x ≫ K.d n (n+1) = 0) (hy : K.d (n-1) n ≫ y = 0) :
    x ≫ s.p ≫ s.i ≫ y = x ≫ y := by
  have h := s.weak.sandwich x y hx hy
  rwa [sub_comp,comp_sub,sub_eq_zero,Category.id_comp,Category.assoc,eq_comm] at h

lemma boundary_iff (x : X ⟶ K.X n) (hx : x ≫ K.d n (n+1) = 0) :
    x ≫ s.p = 0 ↔ ∃ y, y ≫ K.d (n-1) n = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := s.weak.factor_left x hx
    exact ⟨y,by rw [hy,comp_sub,← Category.assoc x,h]; simp⟩
  · rintro ⟨y,rfl⟩
    simp

lemma coboundary_iff (y : K.X n ⟶ Y) (hy : K.d (n-1) n ≫ y = 0) :
    s.i ≫ y = 0 ↔ ∃ z, K.d n (n+1) ≫ z = y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := s.weak.factor_right y hy
    exact ⟨z,by simp [hz,sub_comp,h]⟩
  · rintro ⟨z,rfl⟩
    simp

include s in
lemma hasGInv_left : HasGInv (K.d (n-1) n) := by
  obtain ⟨a,b,w⟩ := s.weak
  have e := congrArg (fun x => K.d (n-1) n ≫ x) w
  exact ⟨a, by simpa [comp_sub,comp_add] using e.symm⟩

include s in
lemma hasGInv_right : HasGInv (K.d n (n+1)) := by
  obtain ⟨a,b,w⟩ := s.weak
  exact ⟨b, by simpa [sub_comp,add_comp] using congrArg (· ≫ K.d n (n+1)) w.symm⟩

lemma absKernel (h : K.d (n-1) n = 0) : AbsKernel s.i (K.d n (n+1)) := by
  obtain ⟨a,b,w⟩ := s.weak
  rw [h,comp_zero,zero_add] at w
  exact ⟨⟨s.i_d,s.p,b,by rw [← w,add_sub_cancel]⟩, inferInstance⟩

lemma absCokernel (h : K.d n (n+1) = 0) : AbsCokernel (K.d (n-1) n) s.p := by
  obtain ⟨a,b,w⟩ := s.weak
  rw [h,zero_comp,add_zero] at w
  exact ⟨⟨s.d_p,a,s.i,(sub_eq_iff_eq_add.mp w)⟩, inferInstance⟩

/-- functorial map on split cohomology. -/
def map (f : K ⟶ L) : s.H ⟶ t.H := s.i ≫ f.f n ≫ t.p

@[simp] lemma map_id : s.map s (𝟙 _) = 𝟙 _ := by simp [map]

@[simp] lemma map_zero : s.map t 0 = 0 := by simp [map]

lemma map_add (f g) : s.map t (f+g) = s.map t f + s.map t g := by
  simp [map,add_comp,comp_add]

lemma map_sub (f g) : s.map t (f-g) = s.map t f - s.map t g := by
  simp [map,sub_comp,comp_sub]

@[reassoc]
lemma map_cycle (f : K ⟶ L) (x : X ⟶ K.X n) (hx : x ≫ K.d n (n+1) = 0) :
    x ≫ s.p ≫ s.map t f = x ≫ f.f n ≫ t.p :=
  s.through x (f.f n ≫ t.p) hx (by rw [← f.comm_assoc,t.d_p,comp_zero])

@[reassoc]
lemma map_cocycle (f : K ⟶ L) (y : L.X n ⟶ Y) (hy : L.d (n-1) n ≫ y = 0) :
    s.map t f ≫ t.i ≫ y = s.i ≫ f.f n ≫ y := by
  have h := t.through (s.i ≫ f.f n) y (by simp) hy
  simpa [map] using h

@[reassoc]
lemma map_comp (f : K ⟶ L) (g : L ⟶ M) :
    s.map t f ≫ t.map u g = s.map u (f ≫ g) := by
  have h := t.map_cycle u g (s.i ≫ f.f n) (by simp)
  simpa [map] using h

lemma map_eq_zero_iff (f : K ⟶ L) :
    s.map t f = 0 ↔ WeakNullAt f n := by
  constructor
  · intro h
    refine WeakNull.of_sandwich s.hasGInv_right t.hasGInv_left fun x y hx hy => ?_
    have p := s.map_cycle t f x hx
    rw [h,comp_zero,comp_zero,← Category.assoc] at p
    have q := t.through (x ≫ f.f n) y
      (by rw [Category.assoc,f.comm,← Category.assoc,hx,zero_comp]) hy
    rw [← Category.assoc,← p,zero_comp] at q
    rw [← Category.assoc,← q]
  · intro h
    exact WeakNull.sandwich h _ _ s.i_d t.d_p

lemma map_homotopy {f g : K ⟶ L} (e : Homotopy f g) : s.map t f = s.map t g := by
  rw [← sub_eq_zero,← map_sub,map_eq_zero_iff]
  exact .of_homotopy e n

lemma isZero_iff : IsZero s.H ↔ AbsoluteExactAt K n := by
  rw [← WeakNullAt.id_iff,← map_eq_zero_iff s s,map_id, IsZero.iff_id_eq_zero]

/-- Isomorphism from a homotopy equivalence. -/
def mapEquiv (e : HomotopyEquiv K L) : s.H ≅ t.H where
  hom := s.map t e.hom
  inv := t.map s e.inv
  hom_inv_id := by rw [map_comp,map_homotopy _ _ e.homotopyHomInvId,map_id]
  inv_hom_id := by rw [map_comp,map_homotopy _ _ e.homotopyInvHomId,map_id]

/-- Canonical comparison of two choices. -/
def compare (s' : SplitCohomology K n) : s.H ≅ s'.H := s.mapEquiv s' (.refl K)

lemma compare_hom (s' : SplitCohomology K n) : (s.compare s').hom = s.i ≫ s'.p := by
  change s.map s' (𝟙 _) = _
  simp [map]

@[reassoc]
lemma compare_map (s' : SplitCohomology K n) (t' : SplitCohomology L n) (f : K ⟶ L) :
    (s.compare s').hom ≫ s'.map t' f = s.map t f ≫ (t.compare t').hom := by
  change s.map s' (𝟙 _) ≫ _ = _ ≫ t.map t' (𝟙 _)
  simp [map_comp]

section

variable {D : Type*} [Category* D] [Preadditive D] (F G : C ⥤ D) [F.Additive] [G.Additive]

set_option backward.isDefEq.respectTransparency false
/-- Preservation by any additive functor. -/
def apply : SplitCohomology ((F.mapHomologicalComplex _).obj K) n where
  H := F.obj s.H
  i := F.map s.i
  p := F.map s.p
  i_p := by rw [← F.map_comp,s.i_p,F.map_id]
  i_d := by
    change F.map s.i ≫ F.map _ = 0
    rw [← F.map_comp,s.i_d,F.map_zero]
  d_p := by
    change F.map _ ≫ F.map s.p = 0
    rw [← F.map_comp,s.d_p,F.map_zero]
  weak := by
    have h := s.weak.map F
    rw [F.map_sub,F.map_id,F.map_comp] at h
    exact h

lemma apply_map (f : K ⟶ L) :
    (s.apply F).map (t.apply F) ((F.mapHomologicalComplex _).map f) =
      F.map (s.map t f) := by
  simp [map,apply]

lemma apply_natTrans (α : F ⟶ G) :
    (s.apply F).map (s.apply G) ((α.mapHomologicalComplex _).app K) = α.app s.H := by
  change F.map s.i ≫ α.app _ ≫ G.map s.p = _
  rw [← α.naturality,← Category.assoc,← F.map_comp,s.i_p,F.map_id,Category.id_comp]

end

section

variable [K.HasHomology n]

def toHomology : s.H ⟶ K.homology n :=
  K.liftCycles s.i (n+1) (by simp) s.i_d ≫ K.homologyπ n

def fromHomology : K.homology n ⟶ s.H :=
  K.homologyι n ≫ K.descOpcycles s.p (n-1) (by simp) s.d_p

@[reassoc]
lemma toHomology_ι : s.toHomology ≫ K.homologyι n = s.i ≫ K.pOpcycles n := by
  rw [toHomology,Category.assoc,homology_π_ι,liftCycles_i_assoc]

@[reassoc]
lemma π_fromHomology : K.homologyπ n ≫ s.fromHomology = K.iCycles n ≫ s.p := by
  rw [fromHomology,homology_π_ι_assoc,p_descOpcycles]

/-- Comparison with the chosen mathlib homology object. -/
def homologyIso : s.H ≅ K.homology n where
  hom := s.toHomology
  inv := s.fromHomology
  hom_inv_id := by rw [toHomology,Category.assoc,π_fromHomology,liftCycles_i_assoc,i_p]
  inv_hom_id := by
    rw [← cancel_mono (K.homologyι n), ← cancel_epi (K.homologyπ n),
      Category.id_comp,homology_π_ι,Category.assoc,π_fromHomology_assoc,toHomology_ι]
    exact s.through _ _ (K.iCycles_d ..) (K.d_pOpcycles ..)

@[reassoc]
lemma homologyIso_hom_ι :
    s.homologyIso.hom ≫ K.homologyι n = s.i ≫ K.pOpcycles n := s.toHomology_ι

@[reassoc]
lemma π_homologyIso_inv :
    K.homologyπ n ≫ s.homologyIso.inv = K.iCycles n ≫ s.p := s.π_fromHomology

@[reassoc]
lemma homologyIso_inv_naturality [L.HasHomology n] (f : K ⟶ L) :
    homologyMap f n ≫ t.homologyIso.inv = s.homologyIso.inv ≫ s.map t f := by
  rw [← cancel_epi (K.homologyπ n), homologyπ_naturality_assoc,π_homologyIso_inv,
    cyclesMap_i_assoc,π_homologyIso_inv_assoc]
  exact (s.map_cycle t _ _ (K.iCycles_d ..)).symm

@[reassoc]
lemma homologyIso_naturality [L.HasHomology n] (f : K ⟶ L) :
    s.map t f ≫ t.homologyIso.hom = s.homologyIso.hom ≫ homologyMap f n := by
  rw [← cancel_mono t.homologyIso.inv]
  simp [s.homologyIso_inv_naturality]

end

section

variable {D : Type*} [Category* D] [Abelian D] (F G : C ⥤ D) [F.Additive] [G.Additive]

/-- Realization isomorphism. -/
def iso :
    F.obj s.H ≅ ((F.mapHomologicalComplex _).obj K).homology n :=
  (s.apply F).homologyIso

set_option backward.isDefEq.respectTransparency false

@[reassoc]
lemma iso_naturality (f : K ⟶ L) :
    F.map (s.map t f) ≫ (t.iso F).hom =
      (s.iso F).hom ≫ homologyMap ((F.mapHomologicalComplex _).map f) n := by
  rw [← s.apply_map]
  exact homologyIso_naturality ..

@[reassoc]
lemma iso_natTrans (α : F ⟶ G) :
    α.app s.H ≫ (s.iso G).hom =
      (s.iso F).hom ≫ homologyMap ((α.mapHomologicalComplex _).app K) n := by
  rw [← s.apply_natTrans]
  exact homologyIso_naturality ..

@[reassoc]
lemma iso_hom_ι :
    (s.iso F).hom ≫ HomologicalComplex.homologyι _ n =
      F.map s.i ≫ ((F.mapHomologicalComplex _).obj K).pOpcycles n :=
  (s.apply F).homologyIso_hom_ι

@[reassoc]
lemma π_iso_inv :
    HomologicalComplex.homologyπ _ n ≫ (s.iso F).inv =
      ((F.mapHomologicalComplex _).obj K).iCycles n ≫ F.map s.p :=
  (s.apply F).π_homologyIso_inv

end

/-- If homotopy equivalent to a complex with no incoming or outgoing differential. -/
def ofEquiv (e : HomotopyEquiv K L)
    (hl : L.d (n-1) n = 0) (hr : L.d n (n+1) = 0) : SplitCohomology K n where
  H := L.X n
  i := e.inv.f n
  p := e.hom.f n
  i_p := by
    have h := e.homotopyInvHomId.comm n
    rw [dNext_eq _ (show n+1 = n+1 by rfl),prevD_eq _ (show n-1+1=n by lia),hl,hr] at h
    simpa using h
  i_d := by rw [e.inv.comm,hr,zero_comp]
  d_p := by rw [← e.hom.comm,hl,comp_zero]
  weak := WeakNullAt.of_homotopy e.homotopyHomInvId.symm n

lemma nonempty_iff [IsIdempotentComplete C] (K : CochainComplex C ℤ) (n) :
    Nonempty (SplitCohomology K n) ↔ HasGInv (K.d (n-1) n) ∧ HasGInv (K.d n (n+1)) := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.hasGInv_left,s.hasGInv_right⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨L,e,_,z,_⟩ := exists_trim K
    exact ⟨ofEquiv e (z _ _ hl) (z _ _ hr)⟩

end SplitCohomology

variable {K : CochainComplex C ℤ} {n : ℤ}

lemma Amplitude.nonempty_split (h : Amplitude K {n}) (m : ℤ) :
    Nonempty (SplitCohomology K m) := by
  obtain ⟨L,hl,⟨e⟩⟩ := h
  have z (i j) (w : i + 1 = j) : L.d i j = 0 := by
    by_cases h : i = n
    · exact (hl j (by simp; omega)).eq_of_tgt _ _
    exact (hl i (by simpa)).eq_of_src _ _
  exact ⟨.ofEquiv e (z _ _ (by lia)) (z _ _ rfl)⟩

/-- One choice of split cohomology witnessing amplitude concentrated in a single degree. -/
def Amplitude.split (h : Amplitude K {n}) : SplitCohomology K n :=
  Classical.choice (h.nonempty_split n)

namespace SplitCohomology

variable {J : Type*} [Category* J] {X Y : ChDiagram J C}
  (s : ∀ j, SplitCohomology (X.obj j) n) (t : ∀ j, SplitCohomology (Y.obj j) n)

/-- Objectwise choices give an actual diagram. -/
@[simps]
def diagram : J ⥤ C where
  obj j := (s j).H
  map f := (s _).map (s _) (X.map f)
  map_id _ := by simp
  map_comp _ _ := by rw [map_comp,X.map_comp]

set_option backward.isDefEq.respectTransparency false in
@[simps]
def diagramMap (f : X ⟶ Y) : diagram s ⟶ diagram t where
  app j := (s j).map (t j) (f.app j)
  naturality _ _ _ := by simp [map_comp]

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Realization on diagrams. -/
def diagramIso : diagram s ⋙ F ≅
    X ⋙ F.mapHomologicalComplex _ ⋙ homologyFunctor D _ n :=
  NatIso.ofComponents (fun j => (s j).iso F) (fun f => iso_naturality _ _ F (X.map f))

end SplitCohomology

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
