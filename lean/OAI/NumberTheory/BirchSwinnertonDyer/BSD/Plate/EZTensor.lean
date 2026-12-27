module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.PID
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.EZ.EZ
import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DG

/-! Finite free models. -/

variable {A B C D : DG} {R : Type} [CommRing R]
  [Module R A] [Module R B] [Module R C] [Module R D]

open tensor

section
variable [A.Linear R] [B.Linear R] [C.Linear R] [D.Linear R]

namespace Hom

variable {f g : A.Hom C}

variable (B) in
theorem Homotopic.mapLeft (h : Homotopic R f g) (hf : f.Linear R) (hg : g.Linear R) :
    Homotopic R (mapLeft R B f hf) (mapLeft R B g hg) := by
  obtain ⟨s,d,e⟩ := h
  let t : tensor R A B →ₗ[R] tensor R C B := s.rTensor B
  have et x y : t (tmul R A B x y) = tmul R C B (s x) y := LinearMap.rTensor_tmul ..
  apply Homotopic.of_ungraded t
  intro z
  induction z using tensor.induction with
  | tmul x y =>
    rw [et, Pair.d_apply, d.odd, Pair.d_apply, map_add, et, et]
    have := congrArg (fun a => tmul R C B a y) (e x)
    rw [add_add_add_comm]
    simpa using this
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy, map_add, map_add]
    abel

variable (B) in
theorem HE.mapLeft (h : HE R f) : HE R (mapLeft R B f h.linear) := by
  obtain ⟨hf,g,hg,hl,hr⟩ := h
  refine ⟨mapLeft_linear R B f hf, tensor.mapLeft R B g hg, mapLeft_linear R B g hg, ?_, ?_⟩
  · convert hl.mapLeft B (hg.comp hf) (A.id_linear R) using 1 <;>
      exact hom_ext (by simp)
  · convert hr.mapLeft B (hf.comp hg) (C.id_linear R) using 1 <;>
      exact hom_ext (by simp)

theorem swap_he : HE R (swap R A B) :=
  HE.of_bijective (swap_linear R A B) (bijective_swap ..)

private theorem via_swap (hf : f.Linear R) : mapRight R B f hf =
    (swap R C B).comp ((mapLeft R B f hf).comp (swap R B A)) := by
  apply Hom.ext
  intro z
  induction z using tensor.degree_induction with

  | deg i j x y hx hy =>
    apply (bijective_swap R B C).1
    rw [comp_apply, comp_apply, swap_swap, mapRight_tmul]
    simp only [par_zero]
    rw [swap_tmul_left _ _ _ hx, swap_tmul_left _ _ _ hx, mapLeft_tmul]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (B) in
theorem Homotopic.mapRight (h : Homotopic R f g) (hf : f.Linear R) (hg : g.Linear R) :
    Homotopic R (mapRight R B f hf) (mapRight R B g hg) := by
  rw [via_swap, via_swap]
  exact ((h.mapLeft B hf hg).pre (swap_linear R B A)).post (swap_linear R C B)

variable (B) in
theorem HE.mapRight (h : HE R f) : HE R (mapRight R B f h.linear) := by
  rw [via_swap]
  exact swap_he.comp ((h.mapLeft B).comp swap_he)

theorem HE.mapL (h : HE R f) {g : B.Hom D} (k : HE R g) :
    HE R (mapL R f g h.linear k.linear) := by
  convert (h.mapLeft D).comp (k.mapRight A)
  exact Hom.ext (mapL_apply R f g h.linear k.linear)

end Hom

end

/-- Homotopy equivalent to a finite free complex. -/
def HasFiniteFreeModel (A : DG) (R : Type) [CommRing R] [Module R A] : Prop :=
  ∃ (M : DG) (_ : Module R M) (_ : M.Linear R) (_ : Module.Finite R M) (_ : Module.Free R M)
    (f : M.Hom A), f.HE R

theorem finite_H_of_noetherian [A.Linear R] [IsNoetherianRing R] [Module.Finite R A] :
    Module.Finite R A.H := by
  let : Module.Finite R A.cycles.dg :=
    Module.Finite.of_injective (A.cycles.ι_linear R).map Subtype.val_injective
  exact Module.Finite.of_surjective (A.classMap_linear R).map A.surjective_classMap

namespace HasFiniteFreeModel

theorem of_he {f : A.Hom B} (h : f.HE R) (hA : A.HasFiniteFreeModel R) :
    B.HasFiniteFreeModel R := by
  obtain ⟨M,m,l,i,j,g,hg⟩ := hA
  exact ⟨M,m,l,i,j,_, h.comp hg⟩

variable [A.Linear R]

theorem self [Module.Finite R A] [Module.Free R A] : A.HasFiniteFreeModel R :=
  ⟨A,‹_›,‹_›,‹_›,‹_›, A.id, .of_bijective (A.id_linear R) Function.bijective_id⟩

theorem finite_H [IsNoetherianRing R] (h : A.HasFiniteFreeModel R) :
    Module.Finite R A.H := by
  obtain ⟨M,_,_,_,_,f,hf⟩ := h
  let : Module.Finite R M.H := DG.finite_H_of_noetherian
  exact Module.Finite.of_surjective hf.linear.H.map hf.qi.2

theorem of_finite_H [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R A]
    (h : Module.Finite R A.H) : A.HasFiniteFreeModel R :=
  A.exists_finite_he R

theorem tensor [B.Linear R] (hA : A.HasFiniteFreeModel R) (hB : B.HasFiniteFreeModel R) :
    (tensor R A B).HasFiniteFreeModel R := by
  obtain ⟨M,_,_,_,_,f,hf⟩ := hA
  obtain ⟨N,_,_,_,_,g,hg⟩ := hB
  exact ⟨DG.tensor R M N, inferInstance, inferInstance,
    (inferInstance : Module.Finite R (TensorProduct R M N)),
    (inferInstance : Module.Free R (TensorProduct R M N)), _, hf.mapL hg⟩

end HasFiniteFreeModel

end BSD.Plate.DG

namespace BSD.Plate.Sing

open Shape DG

variable {X Y : Type}

namespace Shape.EZ

variable (S : Shape X) (T : Shape Y)

def ez : (tensor ℤ S.ch T.ch).Hom (S.prod T).ch :=
  crossCh.liftTensor crossCh.bilinear_int.balanced

def aw : (S.prod T).ch.Hom (tensor ℤ S.ch T.ch) :=
  lift (tmul ℤ S.ch T.ch)

@[simp] theorem ez_tmul (x y) : ez S T (tmul ℤ S.ch T.ch x y) = crossCh x y :=
  Pair.liftTensor_tmul ..

@[simp] theorem aw_cross (x y) : aw S T (crossCh x y) = tmul ℤ S.ch T.ch x y :=
  split_cross (tmul ℤ S.ch T.ch).toAddMonoidHom x y

@[simp] theorem aw_ez (z) : aw S T (ez S T z) = z := by
  induction z using tensor.induction <;> simp [*]

theorem map_aw {M : Type} [AddCommGroup M] (l : tensor ℤ S.ch T.ch →+ M)
    (p : S.ch →+ T.ch →+ M) (h : ∀ x y, l (tmul ℤ S.ch T.ch x y) = p x y) (z) :
    l (aw S T z) = split p z :=
  map_Δ l _ _ (fun _ _ => h _ _) _

theorem ez_aw (z) : ez S T (aw S T z) = lift crossCh z :=
  map_aw S T (ez S T).toAddMonoidHom _ (ez_tmul S T) _

theorem ez_aw_homotopic :
    ((ez S T).comp (aw S T)).Homotopic ℤ (S.prod T).ch.id := by
  refine .symm ⟨htpy.toIntLinearMap, deg_htpy, fun z => ?_⟩
  change (S.prod T).ch.d (htpy z) + htpy _ = z - ez S T (aw S T z)
  rw [d_htpy, sub_add_cancel, ez_aw]

theorem ez_he : (ez S T).HE ℤ :=
  ⟨Hom.linear_int _, aw S T, Hom.linear_int _,
    .of_eq (Hom.ext fun _ => aw_ez ..), ez_aw_homotopic S T⟩

theorem aw_he : (aw S T).HE ℤ :=
  ⟨Hom.linear_int _, ez S T, Hom.linear_int _,
    ez_aw_homotopic S T, .of_eq (Hom.ext fun _ => aw_ez ..)⟩

end Shape.EZ

variable (X Y) [TopologicalSpace X] [TopologicalSpace Y]

def ez : (tensor ℤ (Ch X) (Ch Y)).Hom (Ch (X × Y)) :=
  (mapCh .prodToSpace).comp (EZ.ez ..)

def aw : (Ch (X × Y)).Hom (tensor ℤ (Ch X) (Ch Y)) :=
  (EZ.aw ..).comp (mapCh .spaceToProd)

@[simp] theorem ez_tmul (x y) : ez X Y (tmul ℤ (Ch X) (Ch Y) x y) = cross x y := by
  rw [ez, Hom.comp_apply, EZ.ez_tmul]
  rfl

theorem ez_eq_liftTensor : ez X Y = cross.liftTensor cross.bilinear_int.balanced :=
  tensor.hom_ext (by simp)

private theorem space_prod (z : ((space X).prod (space Y)).ch) :
    mapCh .spaceToProd (mapCh .prodToSpace z) = z := by
  rw [mapCh_mapCh]
  exact DFunLike.congr_fun (mapCh_id _) z

private theorem prod_space (z : Ch (X × Y)) :
    mapCh .prodToSpace (mapCh .spaceToProd z) = z := by
  rw [mapCh_mapCh]
  exact DFunLike.congr_fun (mapCh_id _) z

@[simp] theorem aw_ez (z) : aw X Y (ez X Y z) = z := by
  simp [aw,ez,space_prod]

@[simp] theorem aw_cross (x y) : aw X Y (cross x y) = tmul ℤ (Ch X) (Ch Y) x y := by
  rw [← ez_tmul, aw_ez]

theorem ez_aw_homotopic :
    ((ez X Y).comp (aw X Y)).Homotopic ℤ (Ch (X × Y)).id :=
  let h := EZ.ez_aw_homotopic (space X) (space Y)
  let k := (h.pre (mapCh .spaceToProd).linear_int).post (mapCh .prodToSpace).linear_int
  k.trans (.of_eq (Hom.ext (prod_space X Y)))

theorem ez_he : (ez X Y).HE ℤ :=
  ⟨Hom.linear_int _, aw X Y, Hom.linear_int _,
    .of_eq (Hom.ext fun _ => aw_ez ..), ez_aw_homotopic X Y⟩

theorem aw_he : (aw X Y).HE ℤ :=
  ⟨Hom.linear_int _, ez X Y, Hom.linear_int _,
    ez_aw_homotopic X Y, .of_eq (Hom.ext fun _ => aw_ez ..)⟩

theorem map_aw {M : Type} [AddCommGroup M] (l : tensor ℤ (Ch X) (Ch Y) →+ M)
    (p : (space (X × Y)).Bi M)
    (h : ∀ x y, l (tmul ℤ (Ch X) (Ch Y) (push continuous_fst x) (push continuous_snd y)) = p x y)
    (z) :
    l (aw X Y z) = Δ z p := by
  rw [aw, Hom.comp_apply, EZ.aw, EZ.lift_apply, EZ.split_apply, Δ_mapCh]
  refine map_Δ _ _ _ (fun x y => ?_) _
  change l (tmul ℤ (Ch X) (Ch Y)
    (mapCh .fst (mapCh .spaceToProd x)) (mapCh .snd (mapCh .spaceToProd y))) = _
  rw [mapCh_mapCh, mapCh_mapCh]
  exact h x y

end BSD.Plate.Sing

end OAI.NumberTheory.BirchSwinnertonDyer
