module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineLoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace LineMod

variable (M : LineMod R) {N : LineMod S}

def pair : (M⁻¹).carrier →ₗ[R] M →ₗ[R] R := LinearMap.id

def pair' : M →ₗ[R] (M⁻¹).carrier →ₗ[R] R := M.pair.flip

@[simp] lemma pair'_apply (x : M) (d) : M.pair' x d = M.pair d x := rfl

lemma pair_ext {d d'} (h : ∀ x, M.pair d x = M.pair d' x) : d = d' := LinearMap.ext h

def invMul : (M⁻¹ * M).LEq 1 :=
  Module.Invertible.linearEquiv R M

def mulInv : (M * M⁻¹).LEq 1 :=
  (comm ..).trans M.invMul

@[simp] lemma invMul_tmul (d x) : M.invMul (tmul d x) = M.pair d x := rfl

@[simp] lemma mulInv_tmul (x d) : M.mulInv (tmul x d) = M.pair d x := rfl

def doubleDual : M.LEq (M⁻¹)⁻¹ :=
  Module.evalEquiv R M

@[simp] lemma pair_doubleDual (x d) : (M⁻¹).pair (M.doubleDual x) d = M.pair d x := rfl

lemma ext_pair {x y} (h : ∀ d, M.pair d x = M.pair d y) : x = y :=
  M.doubleDual.injective ((M⁻¹).pair_ext h)

lemma pair_ind {P : R → Prop} (r : R) (pair : ∀ d x, P (M.pair d x))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) : P r := by
  obtain ⟨z,rfl⟩ := M.invMul.surjective r
  induction z using tensor_ind with
  | tmul _ _ => exact pair _ _
  | zero => rw [map_zero]; exact zero
  | add _ _ a b => rw [map_add]; exact add _ _ a b

lemma eq_top_of_dual {D : Submodule R (M⁻¹).carrier}
    (h : ∀ I : Ideal R, (∀ d ∈ D, ∀ x, M.pair d x ∈ I) → I = ⊤) : D = ⊤ := by
  let f := D.subtype.rTensor M
  have : Function.Surjective (M.invMul.toLinearMap.comp f) := by
    apply LinearMap.range_eq_top.mp
    refine h _ (fun d hd x => ⟨?_, ?_⟩)
    · exact TensorProduct.tmul R (⟨d,hd⟩ : D) x
    · rfl
  have surj : Function.Surjective f := fun z => by
    obtain ⟨a,e⟩ := this (M.invMul z)
    exact ⟨a,M.invMul.injective e⟩
  have := (Module.Invertible.rTensor_surjective_iff M).mp surj
  simpa using LinearMap.range_eq_top.mpr this

variable {M} {i : R →+* S}

namespace Trans

variable (t : Trans i M N)

lemma ext_pair {d d'} (h : ∀ x, N.pair d (t x) = N.pair d' (t x)) : d = d' := by
  apply pair_ext
  intro y
  induction y using t.ind <;> simp [*]

/-- Functionals after base change. -/
lemma exists_pair (p : M →ₛₗ[i] S) : ∃ d, ∀ x, N.pair d (t x) = p x := by
  let := i.toAlgebra
  let g : M →ₗ[R] S := {
    toFun := p
    map_add' := map_add p
    map_smul' := p.map_smul' }
  refine ⟨(g.liftBaseChange S).comp t.baseEquiv.symm.toLinearMap, fun x => ?_⟩
  change g.liftBaseChange S (t.baseEquiv.symm (t x)) = g x
  have eq : t.baseEquiv.symm (t x) = TensorProduct.tmul R 1 x := by
    apply t.baseEquiv.injective; simp
  rw [eq, LinearMap.liftBaseChange_tmul, one_smul]

lemma exists_dual : ∃ u : Trans i M⁻¹ N⁻¹, ∀ d x, N.pair (u d) (t x) = i (M.pair d x) := by
  have ex (d) : ∃ e, ∀ x, N.pair e (t x) = i (M.pair d x) :=
    t.exists_pair {
      toFun := fun x => i (M.pair d x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  choose f hf using ex
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_⟩, hf⟩
  · intro d e
    exact t.ext_pair fun x => by simp [hf]
  · intro r d
    change f (r • d) = _ • f d
    exact t.ext_pair fun x => by simp [hf]
  · apply N.eq_top_of_dual
    intro I h
    rw [Ideal.eq_top_iff_one]
    rw [← i.map_one]
    apply M.pair_ind 1 (P := fun r => i r ∈ I)
    · intro d x; rw [← hf]
      exact h _ (Submodule.subset_span ⟨d,rfl⟩) _
    · simp
    · intro _ _ a b; rw [map_add]; exact I.add_mem a b

def dual : Trans i M⁻¹ N⁻¹ := t.exists_dual.choose

@[simp] lemma pair_dual (d x) : N.pair (t.dual d) (t x) = i (M.pair d x) :=
  t.exists_dual.choose_spec d x

lemma ext_pair' {x y} (h : ∀ d, N.pair (t.dual d) x = N.pair (t.dual d) y) : x = y := by
  refine LineMod.ext_pair N fun e => ?_
  induction e using t.dual.ind <;> simp [*]

lemma exists_pair' (p : (M⁻¹).carrier →ₛₗ[i] S) :
    ∃ y, ∀ d, N.pair (t.dual d) y = p d := by
  obtain ⟨x,h⟩ := t.dual.exists_pair p
  obtain ⟨y,rfl⟩ := N.doubleDual.surjective x
  exact ⟨y,h⟩

end Trans

lemma Sq.invMul (t : Trans i M N) :
    Sq (t.dual.tensor t) (.one i) M.invMul N.invMul := by
  intro z
  induction z using tensor_ind <;> simp [*]
  rfl

lemma Sq.doubleDual (t : Trans i M N) :
    Sq t t.dual.dual M.doubleDual N.doubleDual := by
  intro x
  exact t.dual.ext_pair fun d => by simp

variable {M' : LineMod R} {N' : LineMod S}

def dualCongr (f : M.LEq M') : (M⁻¹).LEq (M'⁻¹) :=
  f.symm.dualMap

@[simp] lemma pair_dualCongr (f : M.LEq M') (d x) :
    M'.pair (dualCongr f d) x = M.pair d (f.symm x) := rfl

lemma Sq.dual {t : Trans i M N} {t' : Trans i M' N'}
    {f : M.LEq M'} {g : N.LEq N'} (h : Sq t t' f g) :
    Sq t.dual t'.dual (dualCongr f) (dualCongr g) := by
  intro d
  refine t'.ext_pair fun x => ?_
  rw [t'.pair_dual, pair_dualCongr, pair_dualCongr, ← h.symm _, t.pair_dual]

namespace Frame

lemma of_pair {d x} (h : M.pair d x = 1) : ∃ e : M.Frame, e.val = x := by
  refine ⟨⟨x,?_⟩,rfl⟩
  have surj : Function.Surjective (M.pair d) := fun r => ⟨r • x, by simp [h]⟩
  exact fun y => ⟨M.pair d y, (Module.Invertible.bijective_of_surjective surj).1 (by simp [h])⟩

lemma dual_spans (e : M.Frame) : ∃ u : (M⁻¹).Frame, u.val = e.coord.toLinearMap :=
  of_pair (d := M.doubleDual e.val) e.coord_val

def dual (e : M.Frame) : (M⁻¹).Frame :=
  ⟨e.coord.toLinearMap, by obtain ⟨u,hu⟩ := e.dual_spans; rw [← hu]; exact u.spans⟩

@[simp] lemma pair_dual (e : M.Frame) (x) : M.pair e.dual.val x = e.coord x := rfl

@[simp] lemma map_invMul (e : M.Frame) : (e.dual.mul e).map M.invMul = o :=
  Frame.ext e.coord_val

@[simp] lemma dual_coord (e : M.Frame) (d) : e.dual.coord d = M.pair d e.val := by
  obtain ⟨r,rfl⟩ := e.dual.spans d
  simp

lemma dual_of_pair (e : M.Frame) {u : (M⁻¹).Frame} (h : M.pair u.val e.val = 1) :
    u = e.dual :=
  Frame.ext (e.dual.coord.injective (by rw [coord_val, dual_coord,h]))

@[simp] lemma map_doubleDual (e : M.Frame) : e.map M.doubleDual = e.dual.dual :=
  dual_of_pair _ e.coord_val

@[simp] lemma map_dualCongr (f : M.LEq M') (e : M.Frame) :
    e.dual.map (dualCongr f) = (e.map f).dual :=
  dual_of_pair _ (by simp)

@[simp] lemma smul_dual (r : Rˣ) (e : M.Frame) :
    (r • e).dual = r⁻¹ • e.dual := by
  symm
  exact dual_of_pair _ (by simp)

end Frame

@[simp] lemma Trans.dual_frame (t : Trans i M N) (e : M.Frame) :
    t.dual.frame e.dual = (t.frame e).dual := by
  apply Frame.dual_of_pair
  change N.pair (t.dual _) (t _) = 1
  simp

end LineMod

namespace LineBundle

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T}

@[instance_reducible]
def dual (L : LineBundle X) : LineBundle X where
  fiber x := (L.fiber x)⁻¹
  map i h e := (L.map i h e).dual
  map_id x d := (L.map _ _ (X.map_id x)).ext_pair fun a => by
    rw [LineMod.Trans.pair_dual,L.map_id]
    rfl
  map_map i h e j h' e' d := by
    refine (L.map _ _ (point_triangle e e')).ext_pair fun a => ?_
    rw [LineMod.Trans.pair_dual, ← L.map_map i h e j h' e',
      LineMod.Trans.pair_dual, LineMod.Trans.pair_dual]
    rfl

instance : Inv (LineBundle X) := ⟨dual⟩

variable (L : LineBundle X)

lemma inv_fiber (x : X.pt f) : (L⁻¹).fiber x = (L.fiber x)⁻¹ := rfl

def pair (x : X.pt f) : ((L⁻¹).fiber x) →ₗ[S] (L.fiber x) →ₗ[S] S :=
  (L.fiber x).pair

lemma pair_map {x : X.pt f} {y : X.pt g} (i : S →+* T)
    (h : i.comp f = g) (e : X.map i h x = y) (d a) :
    L.pair y ((L⁻¹).map i h e d) (L.map i h e a) = i (L.pair x d a) :=
  (L.map i h e).pair_dual d a

lemma inv_pull (u : Y ⟶ X) : (L⁻¹).pull u = (L.pull u)⁻¹ := rfl

lemma inv_bc : (L⁻¹).bc f = (L.bc f)⁻¹ := rfl

namespace Iso

def invMul : Iso (L⁻¹ * L) 1 where
  app x := (L.fiber x).invMul
  naturality i h e := LineMod.Sq.invMul (L.map i h e)

def mulInv : Iso (L * L⁻¹) 1 :=
  (comm ..).trans (invMul L)

def doubleDual : Iso L (L⁻¹)⁻¹ where
  app x := (L.fiber x).doubleDual
  naturality i h e := LineMod.Sq.doubleDual (L.map i h e)

@[simp] lemma invMul_app (x : X.pt f) : (invMul L).app x = (L.fiber x).invMul := rfl

@[simp] lemma mulInv_app (x : X.pt f) : (mulInv L).app x = (L.fiber x).mulInv := rfl

@[simp] lemma doubleDual_app (x : X.pt f) : (doubleDual L).app x = (L.fiber x).doubleDual := rfl

variable {L} {M : LineBundle X}

def dual (e : Iso L M) : Iso L⁻¹ M⁻¹ where
  app x := LineMod.dualCongr (e.app x)
  naturality i h a := LineMod.Sq.dual (e.naturality i h a)

@[simp] lemma dual_app (e : Iso L M) (x : X.pt f) :
    e.dual.app x = LineMod.dualCongr (e.app x) := rfl

end Iso
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
