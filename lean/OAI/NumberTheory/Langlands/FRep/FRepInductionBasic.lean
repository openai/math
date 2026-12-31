module

public import OAI.NumberTheory.Langlands.FRep.Basic
public import OAI.RepresentationTheory.Langlands.InductionCosetSection
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs
public import OAI.GroupTheory.Langlands.InductionIndex

/-!
# Basic properties of induction
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FRep
open scoped _root_.OAI.GroupTheory.Langlands
open RepresentationTheory.Langlands

variable {k : Type} [Field k] {G H B : Type*} [Group G] [Group H] [Group B]
variable (X : FRep k H) {Y Z : FRep k H} (V : FRep k G)
variable (f : H →* G) [f.range.FiniteIndex]

/-! ## Right adjunction -/

theorem indEval_apply (h : H) (x : X.ind f) :
    X.indEval f (f h) x = X.ρ h (X.indEval f 1 x) := by
  simpa only [mul_one] using X.indEval_mul f h 1 x

/-- Evaluation at `1` as a morphism on the restriction. -/
@[expose] def indCounit : ((X.ind f).comp f).Hom X :=
  ⟨X.indEval f 1, fun h => LinearMap.ext fun x => by
    show X.indEval f 1 ((X.ind f).ρ (f h) x) = X.ρ h (X.indEval f 1 x)
    rw [indEval_ρ, one_mul, indEval_apply]⟩

@[simp]
theorem indCounit_apply (x : X.ind f) : X.indCounit f x = X.indEval f 1 x := rfl

private def toInd (m : (V.comp f).Hom X) : V.Hom (X.ind f) where
  toFun v := indMk (fun g => m (V.ρ g v)) fun h g => by
    rw [map_mul, Module.End.mul_apply]
    exact m.isIntertwining (V.comp f).ρ X.ρ h (V.ρ g v)
  map_add' u v := ind_ext fun g => by rw [map_add, indEval_mk, indEval_mk, indEval_mk, map_add, map_add]
  map_smul' c u := ind_ext fun g => by
    rw [map_smul, indEval_mk, indEval_mk, map_smul, map_smul]
    rfl
  isIntertwining' z := LinearMap.ext fun v => ind_ext fun g => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      indEval_ρ, indEval_mk, map_mul, Module.End.mul_apply]

private theorem eval_toInd (m : (V.comp f).Hom X) (v : V) (g : G) :
    X.indEval f g (toInd X V f m v) = m (V.ρ g v) :=
  indEval_mk ..

/-- Frobenius reciprocity, right adjoint version. -/
def indAdj : (V.comp f).Hom X ≃ₗ[k] V.Hom (X.ind f) where
  toFun := toInd X V f
  map_add' m n := DFunLike.ext _ _ fun v => ind_ext fun g => by
    change _ = X.indEval f g (X.toInd V f m v + X.toInd V f n v)
    rw [map_add, eval_toInd, eval_toInd, eval_toInd]
    rfl
  map_smul' c m := DFunLike.ext _ _ fun v => ind_ext fun g => by
    change _ = X.indEval f g (c • X.toInd V f m v)
    rw [map_smul, eval_toInd, eval_toInd]
    rfl
  invFun m := (X.indCounit f).comp ⟨m.toLinearMap, fun h => m.isIntertwining' (f h)⟩
  left_inv m := DFunLike.ext _ _ fun v => by
    change X.indEval f 1 (toInd X V f m v) = m v
    rw [eval_toInd, map_one, Module.End.one_apply]
  right_inv m := DFunLike.ext _ _ fun v => ind_ext fun g => by
    rw [eval_toInd]
    change X.indEval f 1 (m (V.ρ g v)) = _
    rw [m.isIntertwining V.ρ (X.ind f).ρ, indEval_ρ, one_mul]

@[simp]
theorem indEval_adj (m : (V.comp f).Hom X) (v : V) (g : G) :
    X.indEval f g (X.indAdj V f m v) = m (V.ρ g v) :=
  eval_toInd X V f m v g

@[simp]
theorem indAdj_symm (m : V.Hom (X.ind f)) (v : V) :
    (X.indAdj V f).symm m v = X.indEval f 1 (m v) := by
  unfold indAdj
  rfl

theorem homDim_ind : V.homDim (X.ind f) = (V.comp f).homDim X :=
  (X.indAdj V f).finrank_eq.symm

/-! ## Functoriality -/

variable {X}

/-- Induction on morphisms. -/
def Hom.ind (m : X.Hom Y) : (X.ind f).Hom (Y.ind f) :=
  Y.indAdj (X.ind f) f (m.comp (X.indCounit f))

@[simp]
theorem indEval_ind (m : X.Hom Y) (g : G) (x : X.ind f) :
    Y.indEval f g (m.ind f x) = m (X.indEval f g x) := by
  rw [Hom.ind, indEval_adj, Representation.IntertwiningMap.comp_apply,
    indCounit_apply, indEval_ρ, one_mul]

theorem Hom.ind_id (X : FRep k H) : Hom.ind f (X := X) (Y := X) (.id _) = .id _ :=
  DFunLike.ext _ _ fun _ => ind_ext fun _ => by rw [indEval_ind]; rfl

theorem Hom.ind_comp (m : X.Hom Y) (n : Y.Hom Z) :
    Hom.ind f (X := X) (Y := Z) (n.comp m) = (n.ind f).comp (m.ind f) :=
  DFunLike.ext _ _ fun _ => ind_ext fun _ => by simp [Representation.IntertwiningMap.comp_apply]

theorem Hom.ind_injective {m : X.Hom Y} (hm : Function.Injective m) :
    Function.Injective (m.ind f) := by
  intro x y e
  apply ind_ext
  intro g
  apply hm
  rw [← indEval_ind, ← indEval_ind, e]

theorem Embeds.ind (h : X.Embeds Y) : (X.ind f).Embeds (Y.ind f) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨_, Hom.ind_injective f hm⟩

/-- Induction on equivalences. -/
def Equiv.ind (e : X.Equiv Y) : (X.ind f).Equiv (Y.ind f) where
  toIntertwiningMap := Hom.ind (X := X) (Y := Y) f e.toIntertwiningMap
  invFun := Hom.ind (X := Y) (Y := X) f e.symm.toIntertwiningMap
  left_inv x := ind_ext fun g => by
    change X.indEval f g (Hom.ind f _ (Hom.ind f e.toIntertwiningMap x)) = _
    rw [indEval_ind, indEval_ind]
    exact e.symm_apply_apply _
  right_inv y := ind_ext fun g => by
    change Y.indEval f g (Hom.ind f e.toIntertwiningMap (Hom.ind f _ y)) = _
    rw [indEval_ind, indEval_ind]
    exact e.apply_symm_apply _

@[simp]
theorem indEval_equiv_ind (e : X.Equiv Y) (g : G) (x : X.ind f) :
    Y.indEval f g (e.ind f x) = e (X.indEval f g x) :=
  indEval_ind f e.toIntertwiningMap g x

theorem Iso.ind : X.Iso Y → (X.ind f).Iso (Y.ind f)
  | ⟨e⟩ => ⟨e.ind f⟩

/-! ## Coordinates -/

variable (X)

/-- Restriction to a section of the coset space. We evaluate at the inverse
of the representative because we are working with left cosets. -/
@[expose]
def indCoords (s : CosetSection f) : X.ind f →ₗ[k] (G ⧸ f.range → X) :=
  LinearMap.pi fun i => X.indEval f (s i)⁻¹

theorem indCoords_apply (s : CosetSection f) (x : X.ind f) (i : G ⧸ f.range) :
    X.indCoords f s x i = X.indEval f (s i)⁻¹ x := rfl

theorem indCoords_ρ (s : CosetSection f) (x : X.ind f) (i : G ⧸ f.range) (g : G) :
    X.indCoords f s ((X.ind f).ρ g x) (g • i) =
      X.ρ (s.cocycle g i) (X.indCoords f s x i) := by
  rw [indCoords_apply, indCoords_apply, indEval_ρ, ← indEval_mul]
  congr 2
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, s.mul_cocycle, mul_inv_cancel_right]

theorem indCoords_ρ' (s : CosetSection f) (x : X.ind f) (i : G ⧸ f.range) (g : G) :
    X.indCoords f s ((X.ind f).ρ g x) i =
      X.ρ (s.cocycle g (g⁻¹ • i)) (X.indCoords f s x (g⁻¹ • i)) := by
  simpa only [smul_inv_smul] using X.indCoords_ρ f s x (g⁻¹ • i) g

theorem indEval_eq (s : CosetSection f) (g : G) (x : X.ind f) :
    X.indEval f g x = X.ρ (s.tail g⁻¹)⁻¹ (X.indCoords f s x ↑g⁻¹) := by
  rw [indCoords_apply, ← indEval_mul, map_inv, ← mul_inv_rev, s.mul_tail, inv_inv]

theorem indCoords_injective (s : CosetSection f) : Function.Injective (X.indCoords f s) :=
  fun _ _ h => ind_ext fun _ => by rw [indEval_eq X f s, h, ← indEval_eq]

theorem indCoords_surjective (hf : Function.Injective f) (s : CosetSection f) :
    Function.Surjective (X.indCoords f s) := by
  intro y
  refine ⟨indMk (fun g => X.ρ (s.tail g⁻¹)⁻¹ (y ↑g⁻¹)) ?_, ?_⟩
  · intro h g
    rw [mul_inv_rev, ← map_inv, s.tail_mul_apply hf, mul_inv_rev, inv_inv,
      coset_mul_apply, map_mul, Module.End.mul_apply]
  · funext i
    rw [indCoords_apply, indEval_mk, inv_inv, s.tail_apply hf, inv_one, s.mk_apply, map_one,
      Module.End.one_apply]

variable {f}

/-- Coordinates as a linear equivalence. -/
@[expose]
def indCoordsEquiv (hf : Function.Injective f) (s : CosetSection f) :
    X.ind f ≃ₗ[k] (G ⧸ f.range → X) :=
  LinearEquiv.ofBijective (X.indCoords f s)
    ⟨X.indCoords_injective f s, X.indCoords_surjective f hf s⟩

@[simp]
theorem indCoordsEquiv_apply (hf : Function.Injective f) (s : CosetSection f) (x : X.ind f) :
    X.indCoordsEquiv hf s x = X.indCoords f s x := rfl

@[simp]
theorem indCoords_symm (hf : Function.Injective f) (s : CosetSection f) (y : G ⧸ f.range → X) :
    X.indCoords f s ((X.indCoordsEquiv hf s).symm y) = y :=
  (X.indCoordsEquiv hf s).apply_symm_apply y

theorem indEval_surjective (hf : Function.Injective f) (g : G) :
    Function.Surjective (X.indEval f g) := by
  obtain ⟨s, hs⟩ := CosetSection.exists_apply_eq (f := f) g⁻¹
  intro y
  obtain ⟨x, hx⟩ := X.indCoords_surjective f hf s (fun _ => y)
  exact ⟨x, by simpa [indCoords_apply, hs] using congrFun hx ↑g⁻¹⟩

theorem dim_ind (hf : Function.Injective f) : (X.ind f).dim = f.range.index * X.dim := by
  let := Fintype.ofFinite (G ⧸ f.range)
  unfold dim Subgroup.index
  rw [(X.indCoordsEquiv hf default).finrank_eq]
  simp [Module.finrank_pi_fintype, Nat.card_eq_fintype_card]

theorem dim_ind_le (f : H →* G) [f.range.FiniteIndex] :
    (X.ind f).dim ≤ f.range.index * X.dim := by
  let := Fintype.ofFinite (G ⧸ f.range)
  simpa [dim, Subgroup.index, Nat.card_eq_fintype_card, Module.finrank_pi_fintype] using
    LinearMap.finrank_le_finrank_of_injective (X.indCoords_injective f default)

/-! ## Transitivity -/

section

variable (f) (g : G →* B) [g.range.FiniteIndex]

private def indTransForward : ((X.ind f).ind g).Hom (X.ind (g.comp f)) :=
  X.indAdj _ _ ((X.indCounit f).comp
    ⟨((X.ind f).indCounit g).toLinearMap, fun h => ((X.ind f).indCounit g).isIntertwining' (f h)⟩)

private def indTransBackward : (X.ind (g.comp f)).Hom ((X.ind f).ind g) :=
  (X.ind f).indAdj _ _ (X.indAdj _ _ (X.indCounit (g.comp f)))

private theorem forward_eval (x : (X.ind f).ind g) (b : B) :
    X.indEval (g.comp f) b (X.indTransForward f g x) =
      X.indEval f 1 ((X.ind f).indEval g b x) := by
  rw [indTransForward, indEval_adj]
  change X.indEval f 1 ((X.ind f).indEval g 1 (((X.ind f).ind g).ρ b x)) = _
  rw [indEval_ρ, one_mul]

private theorem backward_eval (x : X.ind (g.comp f)) (b : B) (a : G) :
    X.indEval f a ((X.ind f).indEval g b (X.indTransBackward f g x)) =
      X.indEval (g.comp f) (g a * b) x := by
  rw [indTransBackward, indEval_adj, indEval_adj, indCounit_apply, ρ_comp, indEval_ρ,
    one_mul, indEval_ρ]

/-- Transitivity of induction. -/
def indTrans : ((X.ind f).ind g).Equiv (X.ind (g.comp f)) where
  toIntertwiningMap := X.indTransForward f g
  invFun := X.indTransBackward f g
  left_inv x := ind_ext fun b => ind_ext fun a => by
    change X.indEval f a ((X.ind f).indEval g b
      (X.indTransBackward f g (X.indTransForward f g x))) = _
    rw [backward_eval, forward_eval, indEval_mul, indEval_ρ, one_mul]
  right_inv x := ind_ext fun b => by
    change X.indEval (g.comp f) b (X.indTransForward f g (X.indTransBackward f g x)) = _
    rw [forward_eval, backward_eval, map_one, one_mul]

@[simp]
theorem indEval_trans (x : (X.ind f).ind g) (b : B) :
    X.indEval (g.comp f) b (X.indTrans f g x) = X.indEval f 1 ((X.ind f).indEval g b x) :=
  forward_eval X f g x b

@[simp]
theorem indEval_trans_symm (x : X.ind (g.comp f)) (b : B) (a : G) :
    X.indEval f a ((X.ind f).indEval g b ((X.indTrans f g).symm x)) =
      X.indEval (g.comp f) (g a * b) x :=
  backward_eval X f g x b a

theorem ind_trans : ((X.ind f).ind g).Iso (X.ind (g.comp f)) := ⟨X.indTrans f g⟩

end

/-- If the inducing map is surjective, we recover a representation from its restriction. -/
def compIndSurj (hf : Function.Surjective f) : ((V.comp f).ind f).Equiv V :=
  let m := (V.comp f).indAdj V f (.id _)
  (m.ofBijective <| by
    have e (x : V) (g : G) : (V.comp f).indEval f g (m x) = V.ρ g x :=
      (V.comp f).indEval_adj V f (.id _) x g
    constructor
    · intro x y h
      have := congrArg ((V.comp f).indEval f 1) h
      rwa [e, e, map_one, Module.End.one_apply, Module.End.one_apply] at this
    · intro y
      refine ⟨(V.comp f).indEval f 1 y, ind_ext fun g => ?_⟩
      obtain ⟨h, rfl⟩ := hf g
      rw [e, indEval_apply _ _ _ y, ρ_comp]).symm

theorem comp_ind_surjective (hf : Function.Surjective f) : ((V.comp f).ind f).Iso V :=
  ⟨V.compIndSurj hf⟩

/-- Induction along the identity. -/
theorem ind_id : (X.ind (MonoidHom.id H)).Iso X :=
  X.comp_ind_surjective (f := MonoidHom.id H) (fun h => ⟨h, rfl⟩)

theorem ind_of_equiv (e : H ≃* G) : (X.ind e).Iso (X.comp (e.symm : G →* H)) := by
  apply Iso.trans _ ((X.comp _).comp_ind_surjective (f := (e : H →* G)) e.surjective)
  apply Iso.ind
  exact ⟨.mk (LinearEquiv.refl k X) fun h => LinearMap.ext fun x => by
    change X.ρ h x = X.ρ (e.symm (e h)) x
    rw [e.symm_apply_apply]⟩

end OAI.NumberTheory.Langlands.FRep
