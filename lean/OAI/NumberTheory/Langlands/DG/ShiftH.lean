module

public import OAI.NumberTheory.Langlands.DG.DGCat.DGShift
public import OAI.NumberTheory.Langlands.DG.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-!
Transport of shifts. Cohomology vs shifted homotopy classes.
-/

open CategoryTheory

theorem Ch.π_surjective (A : Ch) (n) : Function.Surjective (A.π n) :=
  Submodule.mkQ_surjective _

namespace DGCat.Shift

variable {C : DGCat} {X : C.Obj} {m n k : ℤ}

@[instance_reducible]
def refl (X : C.Obj) : C.Shift X 0 :=
  ⟨X,C.id X,C.id X,C.id_deg X,C.id_deg X,C.d_id X,C.id_comp _,C.id_comp _⟩

@[instance_reducible]
def cast (s : C.Shift X n) (e : n = k) : C.Shift X k where
  obj := s.obj
  to_ := s.to_
  from_ := s.from_
  to_deg := by subst k; exact s.to_deg
  from_deg := by subst k; exact s.from_deg
  d_to := s.d_to
  left_inv := s.left_inv
  right_inv := s.right_inv

@[instance_reducible]
def symm (s : C.Shift X n) : C.Shift s.obj (-n) :=
  ⟨X,s.from_,s.to_,by rw [neg_neg]; exact s.from_deg,s.to_deg,s.d_from,
    s.right_inv,s.left_inv⟩

@[instance_reducible]
def trans (s : C.Shift X n) (t : C.Shift s.obj m) : C.Shift X (n+m) where
  obj := t.obj
  to_ := C.comp t.to_ s.to_
  from_ := C.comp s.from_ t.from_
  to_deg := by rw [neg_add_rev]; exact C.comp_deg t.to_deg s.to_deg
  from_deg := C.comp_deg s.from_deg t.from_deg
  d_to := by rw [C.d_comp _ t.to_deg,t.d_to,s.d_to]; simp
  left_inv := by rw [C.assoc,← C.assoc t.from_,t.left_inv,C.id_comp,s.left_inv]
  right_inv := by rw [C.assoc,← C.assoc s.to_,s.right_inv,C.id_comp,t.right_inv]

def isoZero (s : C.Shift X 0) : X ≅ s.obj where
  hom := C.π ⟨_,s.to_deg,s.d_to⟩
  inv := C.π ⟨_,s.from_deg,s.d_from⟩
  hom_inv_id := by
    rw [← C.π_zcomp,← C.π_zid]
    exact congrArg C.π (Subtype.ext s.left_inv)
  inv_hom_id := by
    rw [← C.π_zcomp,← C.π_zid]
    exact congrArg C.π (Subtype.ext s.right_inv)

def iso (s t : C.Shift X n) : s.obj ≅ t.obj :=
  ((s.symm.trans t).cast (neg_add_cancel n)).isoZero

@[instance_reducible]
def map {D : DGCat} (s : C.Shift X n) (F : Strict C D) : D.Shift (F.obj X) n where
  obj := F.obj s.obj
  to_ := F.map s.to_
  from_ := F.map s.from_
  to_deg := F.map.deg s.to_deg
  from_deg := F.map.deg s.from_deg
  d_to := by rw [F.map.d,s.d_to,map_zero]
  left_inv := by rw [← F.map_comp,s.left_inv,F.map_id]
  right_inv := by rw [← F.map_comp,s.right_inv,F.map_id]

/-- Post-compose the target by shift. -/
def postCycles (s : C.Shift X n) (Y : C.Obj) (e : m = k+n) :
    (C.hom Y X).cycles m →ₗ[ℚ] (C.hom Y s.obj).cycles k :=
  (C.comp s.to_).restrict (by
    intro x hx
    refine Ch.mem_cycles.mpr ⟨?_,?_⟩
    · rw [show k = -n + m by omega]
      exact C.comp_deg s.to_deg hx.1
    · rw [C.d_comp _ s.to_deg,s.d_to,hx.2]; simp)

def postH (s : C.Shift X n) (Y : C.Obj) (e : m = k+n) :
    (C.hom Y X).H m →ₗ[ℚ] (C.hom Y s.obj).H k :=
  Submodule.mapQ _ _ (s.postCycles Y e) (by
    rintro x ⟨t,ht,h⟩
    refine ⟨sign (-n) • (C.comp s.to_ t),?_,?_⟩
    · rw [show k-1 = -n + (m-1) by omega]
      exact (C.comp_deg s.to_deg ht).smul _
    · rw [map_smul,C.d_comp _ s.to_deg,s.d_to,map_zero,LinearMap.zero_apply,
        zero_add,h,smul_smul,sign_sq,one_smul]
      rfl)

@[simp] theorem postH_π (s : C.Shift X n) (Y : C.Obj) (e : m = k+n) (x) :
    s.postH Y e ((C.hom _ _).π _ x) = (C.hom _ _).π _ (s.postCycles Y e x) := rfl

theorem symm_postH (s : C.Shift X n) (Y : C.Obj) (e : m = k+n) (x) :
    s.symm.postH Y (show k = m + -n by omega) (s.postH Y e x) = x := by
  obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ x
  rw [postH_π,postH_π]
  apply congrArg ((C.hom _ _).π _)
  apply Subtype.ext
  change C.comp s.from_ (C.comp s.to_ x.1) = _
  rw [← C.assoc,s.left_inv,C.id_comp]

def postEquiv (s : C.Shift X n) (Y : C.Obj) (e : m = k+n) :
    (C.hom Y X).H m ≃ₗ[ℚ] (C.hom Y s.obj).H k where
  __ := s.postH Y e
  invFun := s.symm.postH Y (by omega)
  left_inv := s.symm_postH Y e
  right_inv x := s.symm.symm_postH Y (show k = m + -n by omega) x

/-- Pre-compose the source by inverse shift. -/
def preCycles (s : C.Shift X n) (Y : C.Obj) (e : k = m+n) :
    (C.hom X Y).cycles m →ₗ[ℚ] (C.hom s.obj Y).cycles k :=
  (C.comp.flip s.from_).restrict (by
    intro x hx
    refine Ch.mem_cycles.mpr ⟨?_,?_⟩
    · rw [e]
      exact C.comp_deg hx.1 s.from_deg
    · rw [LinearMap.flip_apply,C.d_comp _ hx.1,s.d_from,hx.2]; simp)

def preH (s : C.Shift X n) (Y : C.Obj) (e : k = m+n) :
    (C.hom X Y).H m →ₗ[ℚ] (C.hom s.obj Y).H k :=
  Submodule.mapQ _ _ (s.preCycles Y e) (by
    rintro x ⟨t,ht,h⟩
    refine ⟨C.comp t s.from_,?_,?_⟩
    · rw [show k-1=m-1+n by omega]; exact C.comp_deg ht s.from_deg
    · rw [C.d_comp _ ht,s.d_from,map_zero,smul_zero,add_zero,h]; rfl)

@[simp] theorem preH_π (s : C.Shift X n) (Y : C.Obj) (e : k = m+n) (x) :
    s.preH Y e ((C.hom _ _).π _ x) = (C.hom _ _).π _ (s.preCycles Y e x) := rfl

theorem symm_preH (s : C.Shift X n) (Y : C.Obj) (e : k = m+n) (x) :
    s.symm.preH Y (show m = k + -n by omega) (s.preH Y e x) = x := by
  obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ x
  rw [preH_π,preH_π]
  apply congrArg ((C.hom _ _).π _)
  apply Subtype.ext
  change C.comp (C.comp x.1 s.from_) s.to_ = _
  rw [C.assoc,s.left_inv,C.comp_id]

def preEquiv (s : C.Shift X n) (Y : C.Obj) (e : k = m+n) :
    (C.hom X Y).H m ≃ₗ[ℚ] (C.hom s.obj Y).H k where
  __ := s.preH Y e
  invFun := s.symm.preH Y (by omega)
  left_inv := s.symm_preH Y e
  right_inv x := s.symm.symm_preH Y (show m = k + -n by omega) x

def target (s : C.Shift X n) (Y : C.Obj) : (C.hom Y X).H n ≃ₗ[ℚ] (Y ⟶ s.obj) :=
  s.postEquiv Y (show n = 0+n by omega)

def source (s : C.Shift X (-n)) (Y : C.Obj) : (C.hom X Y).H n ≃ₗ[ℚ] (s.obj ⟶ Y) :=
  s.preEquiv Y (show 0 = n + -n by omega)

variable {D : DGCat}

theorem map_target (s : C.Shift X n) (Y : C.Obj) (F : Strict C D) (f) :
    (s.map F).target _ ((F.map (X := Y) (Y := X)).homology n f) =
      F.h.map (s.target Y f) := by
  obtain ⟨f,rfl⟩ := Ch.π_surjective _ _ f
  let w : n = 0+n := by omega
  let x := s.postCycles Y w f
  let y := (s.map F).postCycles _ w (F.map.cycles _ f)
  have : F.zmap x = y := Subtype.ext (F.map_comp s.to_ f.1)
  change D.π y = F.h.map (C.π x)
  rw [Strict.h_map_π,this]

theorem map_source (s : C.Shift X (-n)) (Y : C.Obj) (F : Strict C D) (f) :
    (s.map F).source _ ((F.map (X := X) (Y := Y)).homology n f) =
      F.h.map (s.source Y f) := by
  obtain ⟨f,rfl⟩ := Ch.π_surjective _ _ f
  let w : 0 = n + -n := by omega
  let x := s.preCycles Y w f
  let y := (s.map F).preCycles _ w (F.map.cycles _ f)
  have : F.zmap x = y := Subtype.ext (F.map_comp f.1 s.from_)
  change D.π y = F.h.map (C.π x)
  rw [Strict.h_map_π,this]

end DGCat.Shift

theorem bijective_transfer {X X' Y Y' : Type*} (e : X ≃ X') (d : Y ≃ Y')
    {f : X → Y} {g : X' → Y'} (comm : ∀ x, d (f x) = g (e x))
    (b : Function.Bijective g) : Function.Bijective f := by
  have w : f = d.symm ∘ g ∘ e := funext fun x => (d.eq_symm_apply).mpr (comm x)
  rw [w]
  exact d.symm.bijective.comp (b.comp e.bijective)

theorem Strict.qff_of_full_faithful {C : DGCat} {D : DGCat}
    [Stable C] (F : Strict C D) [F.h.Full] [F.h.Faithful] :
    F.QFF := by
  intro X Y n
  let s := C.shift Y n
  exact bijective_transfer (s.target X).toEquiv ((s.map F).target (F.obj X)).toEquiv
    (s.map_target X F)
    ⟨F.h.map_injective,F.h.map_surjective⟩

end OAI.NumberTheory.Langlands.DG
