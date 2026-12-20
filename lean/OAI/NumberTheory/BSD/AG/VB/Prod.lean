module
public import OAI.NumberTheory.BSD.AG.VB.More
public import OAI.NumberTheory.BSD.AG.VB.Section
public import OAI.NumberTheory.BSD.AG.VB.Exact

/-!
# Binary products

`VB.fst E F`, `VB.snd`, `inl`, `inr`. `Hom.prod`, `Hom.coprod`, `VB.prodMap`.
`prodFiber` unpacks fiber of product. Product of exact sequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
open scoped Matrix

variable {X Y : Space} {E F G H E' F' G' : VB X} {p : Point X}

def prodFiber (E F : VB X) (p : Point X) :
    (E.prod F).Fiber p ≃ₗ[p.R] E.Fiber p × F.Fiber p :=
  LinearEquiv.sumArrowLequivProdArrow ..

theorem prodFiber_apply (v : (E.prod F).Fiber p) :
    prodFiber E F p v = (v ∘ Sum.inl, v ∘ Sum.inr) := rfl

theorem prodFiber_symm_apply (v : E.Fiber p × F.Fiber p) :
    (prodFiber E F p).symm v = Sum.elim v.1 v.2 := rfl

theorem prod_regAt (s : (E.prod F).Raw) :
    (E.prod F).RegAt p s ↔ E.RegAt p (s ∘ Sum.inl) ∧ F.RegAt p (s ∘ Sum.inr) := by
  change (∀ i, AG.RegAt p ((((prodFrameAt E F p)⁻¹).val *ᵥ s) i)) ↔ _
  rw [prodFrameAt_eq]
  change (∀ i, AG.RegAt p ((Matrix.fromBlocks _ _ _ _ *ᵥ s) i)) ↔ _
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, add_zero]
  exact Sum.forall

def fst (E F : VB X) : E.prod F ⟶ᵥ E :=
  Hom.ofAct (fun p => LinearMap.fst _ _ _ ∘ₗ (prodFiber E F p).toLinearMap)
    (fun _ _ h => ((prod_regAt _).mp h).1)

def snd (E F : VB X) : E.prod F ⟶ᵥ F :=
  Hom.ofAct (fun p => LinearMap.snd _ _ _ ∘ₗ (prodFiber E F p).toLinearMap)
    (fun _ _ h => ((prod_regAt _).mp h).2)

def Hom.prod (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) : G ⟶ᵥ E.prod F :=
  Hom.ofAct (fun p => (prodFiber E F p).symm.toLinearMap ∘ₗ
    (f.fiber p).prod (g.fiber p))
    (fun _ _ h => (prod_regAt _).mpr ⟨f.regAt h, g.regAt h⟩)

@[simp] theorem fst_prod (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) :
    (fst E F).comp (f.prod g) = f := rfl

@[simp] theorem snd_prod (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) :
    (snd E F).comp (f.prod g) = g := rfl

theorem Hom.prod_comp (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) (k : H ⟶ᵥ G) :
    (f.prod g).comp k = (f.comp k).prod (g.comp k) := rfl

@[simp] theorem fst_fiber (v : (E.prod F).Fiber p) :
    (fst E F).fiber p v = (prodFiber E F p v).1 := rfl

@[simp] theorem snd_fiber (v : (E.prod F).Fiber p) :
    (snd E F).fiber p v = (prodFiber E F p v).2 := rfl

@[simp] theorem Hom.prod_fiber (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) (v : G.Fiber p) :
    (f.prod g).fiber p v = (prodFiber E F p).symm (f.fiber p v, g.fiber p v) := rfl

theorem prod_ext {f g : G ⟶ᵥ E.prod F}
    (hf : (fst E F).comp f = (fst E F).comp g)
    (hs : (snd E F).comp f = (snd E F).comp g) : f = g :=
  Hom.ext fun p => LinearMap.ext fun v =>
    (prodFiber E F p).injective (Prod.ext
      (congrArg (fun m => m.fiber p v) hf)
      (congrArg (fun m => m.fiber p v) hs))

@[simp] theorem prod_fst_snd (E F : VB X) :
    (fst E F).prod (snd E F) = (E.prod F).id :=
  prod_ext rfl rfl

def inl (E F : VB X) : E ⟶ᵥ E.prod F := E.id.prod 0

def inr (E F : VB X) : F ⟶ᵥ E.prod F := (0 : F ⟶ᵥ E).prod F.id

@[simp] theorem fst_inl : (fst E F).comp (inl E F) = E.id := rfl
@[simp] theorem snd_inl : (snd E F).comp (inl E F) = 0 := rfl
@[simp] theorem fst_inr : (fst E F).comp (inr E F) = 0 := rfl
@[simp] theorem snd_inr : (snd E F).comp (inr E F) = F.id := rfl

@[simp] theorem inl_fiber (v : E.Fiber p) :
    (inl E F).fiber p v = (prodFiber E F p).symm (v, 0) := rfl

@[simp] theorem inr_fiber (v : F.Fiber p) :
    (inr E F).fiber p v = (prodFiber E F p).symm (0, v) := rfl

theorem inl_fst_add_inr_snd (E F : VB X) :
    (inl E F).comp (fst E F) + (inr E F).comp (snd E F) = (E.prod F).id := by
  apply prod_ext <;> simp [← Hom.assoc]

theorem coprod_ext {f g : E.prod F ⟶ᵥ G}
    (hl : f.comp (inl E F) = g.comp (inl E F))
    (hr : f.comp (inr E F) = g.comp (inr E F)) : f = g := by
  rw [← Hom.comp_id f, ← Hom.comp_id g, ← inl_fst_add_inr_snd]
  simp [← Hom.assoc, hl, hr]

namespace Hom

def coprod (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) : E.prod F ⟶ᵥ G :=
  f.comp (fst E F) + g.comp (snd E F)

@[simp] theorem coprod_fiber (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) (v : (E.prod F).Fiber p) :
    (f.coprod g).fiber p v =
      f.fiber p (prodFiber E F p v).1 + g.fiber p (prodFiber E F p v).2 := rfl

theorem coprod_prod (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) (a : H ⟶ᵥ E) (b : H ⟶ᵥ F) :
    (f.coprod g).comp (a.prod b) = f.comp a + g.comp b := rfl

@[simp] theorem coprod_inl (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) :
    (f.coprod g).comp (inl E F) = f := by simp [inl, coprod_prod]

@[simp] theorem coprod_inr (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) :
    (f.coprod g).comp (inr E F) = g := by simp [inr, coprod_prod]

theorem comp_coprod (k : G ⟶ᵥ H) (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) :
    k.comp (f.coprod g) = (k.comp f).coprod (k.comp g) := by
  simp [coprod, Hom.assoc]

end Hom

def prodMap (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') : E.prod F ⟶ᵥ E'.prod F' :=
  (f.comp (fst E F)).prod (g.comp (snd E F))

section
variable (f : E ⟶ᵥ E') (g : F ⟶ᵥ F')

@[simp] theorem prodMap_fiber (v : (E.prod F).Fiber p) :
    (prodMap f g).fiber p v = (prodFiber E' F' p).symm
      (f.fiber p (prodFiber E F p v).1, g.fiber p (prodFiber E F p v).2) := rfl

@[simp] theorem fst_prodMap :
    (fst E' F').comp (prodMap f g) = f.comp (fst E F) := rfl

@[simp] theorem snd_prodMap :
    (snd E' F').comp (prodMap f g) = g.comp (snd E F) := rfl

@[simp] theorem prodMap_inl :
    (prodMap f g).comp (inl E F) = (inl E' F').comp f := by
  refine Hom.ext fun p => LinearMap.ext fun v => ?_
  simp

@[simp] theorem prodMap_inr :
    (prodMap f g).comp (inr E F) = (inr E' F').comp g := by
  refine Hom.ext fun p => LinearMap.ext fun v => ?_
  simp

@[simp] theorem prodMap_id (E F : VB X) : prodMap E.id F.id = (E.prod F).id := prod_fst_snd E F

theorem prodMap_comp (a : G ⟶ᵥ E) (b : H ⟶ᵥ F) :
    (prodMap f g).comp (prodMap a b) = prodMap (f.comp a) (g.comp b) := rfl

end

def Iso.prod (e : E ≃ᵥ E') (d : F ≃ᵥ F') : E.prod F ≃ᵥ E'.prod F' where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  inv_hom := by simp [prodMap_comp]
  hom_inv := by simp [prodMap_comp]

/-! ## Exactness -/

@[simp] theorem surj_fst (E F : VB X) : (fst E F).Surj :=
  Hom.surj_of_rightInverse (inl E F) fst_inl

@[simp] theorem surj_snd (E F : VB X) : (snd E F).Surj :=
  Hom.surj_of_rightInverse (inr E F) snd_inr

@[simp] theorem inj_inl (E F : VB X) : (inl E F).Inj :=
  Hom.inj_of_leftInverse _ fst_inl

@[simp] theorem inj_inr (E F : VB X) : (inr E F).Inj :=
  Hom.inj_of_leftInverse _ snd_inr

theorem ses_of_split {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} (r : F ⟶ᵥ E) (s : G ⟶ᵥ F)
    (hzero : g.comp f = 0) (hr : r.comp f = E.id) (hs : g.comp s = G.id)
    (h : f.comp r + s.comp g = F.id) : SES f g where
  inj := Hom.inj_of_leftInverse r hr
  surj := Hom.surj_of_rightInverse s hs
  exact p v := by
    constructor
    · intro hv
      use r.fiber p v
      simpa [hv] using congrArg (fun m => m.fiber p v) h
    · rintro ⟨u, rfl⟩
      exact congrArg (fun m => m.fiber p u) hzero

theorem ses_inl_snd (E F : VB X) : SES (inl E F) (snd E F) :=
  ses_of_split (fst E F) (inr E F) snd_inl fst_inl snd_inr (inl_fst_add_inr_snd E F)

theorem ses_inr_fst (E F : VB X) : SES (inr E F) (fst E F) :=
  ses_of_split (snd E F) (inl E F) fst_inr snd_inr fst_inl
    (by rw [add_comm, inl_fst_add_inr_snd])

namespace Hom
variable {f : E ⟶ᵥ F} {f' : E' ⟶ᵥ F'}

theorem Inj.prodMap (h : f.Inj) (h' : f'.Inj) : (prodMap f f').Inj := by
  intro p x y he
  simp at he
  exact (prodFiber E E' p).injective (Prod.ext (h p he.1) (h' p he.2))

theorem Surj.prodMap (h : f.Surj) (h' : f'.Surj) : (prodMap f f').Surj := by
  intro p y
  obtain ⟨x, hx⟩ := h p (prodFiber F F' p y).1
  obtain ⟨x', hx'⟩ := h' p (prodFiber F F' p y).2
  exact ⟨(prodFiber E E' p).symm (x, x'), by simp [hx, hx']⟩

theorem Exact.prodMap {g : F ⟶ᵥ G} {g' : F' ⟶ᵥ G'}
    (h : f.Exact g) (h' : f'.Exact g') :
    (prodMap f f').Exact (prodMap g g') := by
  intro p y
  constructor
  · intro hy
    simp [Prod.mk_eq_zero] at hy
    obtain ⟨x, hx⟩ := (h p _).mp hy.1
    obtain ⟨x', hx'⟩ := (h' p _).mp hy.2
    exact ⟨(prodFiber E E' p).symm (x, x'), by simp [hx, hx']⟩
  · rintro ⟨x, rfl⟩
    simp [(h p).apply_apply_eq_zero, (h' p).apply_apply_eq_zero]

end Hom

theorem SES.prod {f : E ⟶ᵥ F} {f' : E' ⟶ᵥ F'} {g : F ⟶ᵥ G} {g' : F' ⟶ᵥ G'}
    (h : SES f g) (h' : SES f' g') :
    SES (prodMap f f') (prodMap g g') :=
  ⟨h.inj.prodMap h'.inj, h.exact.prodMap h'.exact, h.surj.prodMap h'.surj⟩

/-! ## Sections -/

def prodΓEquiv (E F : VB X) : (E.prod F).Γ ≃ₗ[O X] E.Γ × F.Γ :=
  LinearEquiv.ofLinearMap ((fst E F).Γ.prod (snd E F).Γ)
    ((inl E F).Γ.coprod (inr E F).Γ)
    (LinearMap.ext fun ⟨x, y⟩ => Prod.ext
      (Γ_ext fun p => by simp)
      (Γ_ext fun p => by simp))
    (LinearMap.ext fun x => Γ_ext fun p => (prodFiber E F p).injective (by simp))

theorem prodΓEquiv_apply (s : (E.prod F).Γ) :
    prodΓEquiv E F s = ((fst E F).Γ s, (snd E F).Γ s) := rfl

theorem prodΓEquiv_symm_eval (s : E.Γ × F.Γ) :
    (E.prod F).eval p ((prodΓEquiv E F).symm s) =
      (prodFiber E F p).symm (E.eval p s.1, F.eval p s.2) := by
  apply (prodFiber E F p).injective
  change prodFiber E F p ((E.prod F).eval p ((inl E F).Γ s.1 + (inr E F).Γ s.2)) = _
  simp

/-! ## Pullback (strict) -/

section
variable (E F) (k : AG.Hom Y X)

theorem fst_pull : (fst E F).pull k = fst (E.pull k) (F.pull k) := rfl

theorem snd_pull : (snd E F).pull k = snd (E.pull k) (F.pull k) := rfl

theorem inl_pull : (inl E F).pull k = inl (E.pull k) (F.pull k) := rfl

theorem inr_pull : (inr E F).pull k = inr (E.pull k) (F.pull k) := rfl
end

theorem Hom.prod_pull (f : G ⟶ᵥ E) (g : G ⟶ᵥ F) (k : AG.Hom Y X) :
    (f.prod g).pull k = (f.pull k).prod (g.pull k) := rfl

theorem Hom.coprod_pull (f : E ⟶ᵥ G) (g : F ⟶ᵥ G) (k : AG.Hom Y X) :
    (f.coprod g).pull k = (f.pull k).coprod (g.pull k) := rfl

theorem prodMap_pull (f : E ⟶ᵥ E') (g : F ⟶ᵥ F') (k : AG.Hom Y X) :
    (prodMap f g).pull k = prodMap (f.pull k) (g.pull k) := rfl

end OAI.NumberTheory.BSD.AG.VB
