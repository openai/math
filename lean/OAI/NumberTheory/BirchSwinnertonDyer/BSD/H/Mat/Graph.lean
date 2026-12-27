module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Input

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

/-! Recovering the carrier property for a row from sharp degree bounds. -/

variable {A : Arith.{u}} {X Y Z : A.C} {a b : GenHom X X} {d e : Depth A}

open Category Subobject BSD.SharedCat

/-- The graph lands in a given depth on the second coordinate. -/
def Lands (a : GenHom X X) (d : Depth A) : Prop :=
  ∀ {Z : A.C} (x y : Z ⟶ X), A.η.map x ≫ a = A.η.map y →
  imageSubobject y ≤ d.down X

/-- Linear certificate for this (using a saturated subobject).
Generic graph relations into a bundle Q detecting the second coordinate
of the pair mod d. Stable under tensor by bundles. -/
def Seal (a : GenHom X X) (d : Depth A) : Prop :=
  ∃ (Q : A.C) (_ : Bundle Q) (u v : X ⟶ Q) (r : Q ⟶ d.red X),
    a ≫ A.η.map v = A.η.map u ∧ u ≫ r = 0 ∧ v ≫ r = d.π X

lemma Seal.lands (h : Seal a d) : Lands a d := by
  obtain ⟨Q,_,u,v,r,w,h,k⟩ := h
  intro Z x y e
  have eq : y ≫ v = x ≫ u := generic_map_injective (by
    rw [Functor.map_comp,Functor.map_comp,← e,assoc,w])
  rw [← d.kernel_π,image_le_kernel_iff,← k,← assoc,eq,assoc,h,comp_zero]

lemma Seal.whisker (h : Seal a d) (Y : A.C) [Bundle Y] :
    Seal (genTensor (𝟙 (A.η.obj Y)) a) d := by
  obtain ⟨Q,_,u,v,r,w,h,k⟩ := h
  refine ⟨Y ⊗ Q,inferInstance,Y ◁ u,Y ◁ v,Y ◁ r ≫ (d.redRight ..).inv,?_,?_,?_⟩
  · rw [map_whiskerLeft_genTensor,map_whiskerLeft_genTensor,genTensor_comp,id_comp,w]
  · rw [← assoc, ← MonoidalCategory.whiskerLeft_comp, h]; simp
  · rw [← assoc, ← MonoidalCategory.whiskerLeft_comp,k,← d.π_redRight_hom,assoc,Iso.hom_inv_id,comp_id]

lemma Seal.conjugate (h : Seal a d) (i : Y ≅ X) :
    Seal (A.η.map i.hom ≫ a ≫ A.η.map i.inv) d := by
  obtain ⟨Q,b,u,v,r,w,h,k⟩ := h
  refine ⟨Q,b,i.hom ≫ u,i.hom ≫ v,r ≫ d.redMap i.inv,?_,?_,?_⟩
  · rw [assoc,assoc,← Functor.map_comp,Iso.inv_hom_id_assoc,w,Functor.map_comp]
  · rw [assoc,← assoc u,h,zero_comp,comp_zero]
  · rw [assoc,← assoc v,k,d.π_redMap,Iso.hom_inv_id_assoc]

lemma seal_of_spec [Bundle X] (rat : Rational (graph a))
    (h : d.spec (graph a) ≤ d.spec (graph 0)) : Seal a d := by
  let S := sat (graph a)
  have w : S ≤ kernelSubobject (biprod.snd ≫ d.π X) := by
    rw [← d.π_redMap, kernel_comp, ← push_le_iff_le_pull]
    refine h.trans ?_
    rw [Depth.spec,push_le_iff_le_pull, ← kernel_comp,d.π_redMap,kernel_comp]
    refine le_trans (b := kernelSubobject biprod.snd) ?_ ?_
    · rw [(saturated_kernel _).le_iff,liftCut_kernel]
      refine (liftCut_sat_le _).trans ?_
      rw [le_kernel_iff]
      simpa [Preadditive.comp_sub] using le_kernel_iff.mp
        (show graph (0 : GenHom X X) ≤ kernelSubobject
          ((A.η.map biprod.fst ≫ 0) - A.η.map biprod.snd) from le_rfl)
    · rw [← pull_bot]
      exact pull_mono _ bot_le
  let r : S.quot ⟶ d.red X := cokernel.desc _ _ (le_kernel_iff.mp w)
  have hr : S.proj ≫ r = biprod.snd ≫ d.π X := cokernel.π_desc ..
  refine ⟨S.quot,inferInstance,-(biprod.inl ≫ S.proj),biprod.inr ≫ S.proj,r,?_,?_,?_⟩
  · rw [Functor.map_neg,Functor.map_comp,Functor.map_comp,eq_neg_iff_add_eq_zero,
      ← assoc,← Preadditive.add_comp, ← image_le_kernel_iff, ← liftCut_kernel, ← pull_bot, pull_proj_bot,
      rat.liftCut_sat, graph,image_le_kernel_iff]
    simp [Preadditive.comp_sub,Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp_assoc]
  · rw [Preadditive.neg_comp,assoc,hr,biprod.inl_snd_assoc]; simp
  · rw [assoc,hr]; simp

private lemma of_deg {u : ℝ} {V : Cut X} (h : (u : WithBot ℝ) ≤ cutDegree V) :
    Rational V ∧ u ≤ cutDeg V := by
  unfold cutDegree at h
  split at h
  · exact ⟨by assumption,WithBot.coe_le_coe.mp h⟩
  · simp at h

namespace Input

variable {F : Level} (i : Input A F) {r : Rate}

lemma graph_rational {M : Family F r} (h : Eligible i.speed M) :
    Rational (graph (i.act M)) := by
  obtain ⟨z,t,a,b,c⟩ := h.exists_lead
  have k := (of_deg (i.price h a b c)).1.pull (biprod.lift
    (biprod.lift 0 biprod.fst) biprod.snd)
  rw [row,pullCut,← kernel_comp,Preadditive.comp_sub, Preadditive.comp_add,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp] at k
  simpa [graph,← assoc] using k

open Topology

private lemma close_down [Bundle X] (S : Subobject X) (v : Shift A) {t : ℝ}
    (h : ∀ s, 0 < s → s < t → S ≤ (v s).down X) :
    S ≤ (v t).down X := by
  rcases le_or_gt t 0 with e | e
  · simp [v.of_nonpos e]
  let T := S ⊔ (v t).down X
  have top : liftCut T = ⊤ := by simp [T,liftCut_sup]
  suffices u : subdeg T ≤ subdeg ((v t).down X) by
    rw [eq_of_subdeg_le le_sup_right (by rw [top,Depth.liftCut_down]) u]
    exact le_sup_left
  rw [Depth.subdeg_down,v.cost_apply e.le]
  apply ge_of_tendsto (f := fun s => deg X - mass X * (v.weight * s)) (x := 𝓝[<] t)
  · exact (show Continuous _ by fun_prop).continuousWithinAt
  filter_upwards [Ioo_mem_nhdsLT e] with s hs
  rw [← v.cost_apply hs.1.le, ← Depth.subdeg_down]
  exact subdeg_le (sup_le (h _ hs.1 hs.2)
    (Depth.down_mono (v.monotone hs.2.le) _)) (by rw [top,Depth.liftCut_down])

lemma lands {z : ℕ → F} (hz : Tag i.speed z) (r : Rate) {v : FPlace F} {t : ℝ}
    (h : ∀ s < t, Deep i.speed z v s) :
    Lands (i.act (times r z)) (i.place v t) := by
  intro Z x y e
  apply close_down
  intro s s0 st
  have rat := i.graph_rational hz
  obtain ⟨u,su,ut⟩ := exists_between st
  have k := seal_of_spec rat (i.calibration hz (h u ut) s0 su rat)
  rw [i.compatible _ hz] at e
  exact (((k.conjugate i.unit.symm).whisker _).conjugate
    (ρ_ _).symm).lands x y e

end Input

private lemma gluing (y : Z ⟶ X) (f : kernel y ⟶ Y) [Mono f]
    (hm : mass Y + mass X ≤ mass Z) (hd : deg Y + deg X ≤ deg Z) :
    Epi y ∧ IsIso f := by
  have h : A.weight Y + A.weight X ≤ A.weight Z :=
    Prod.Lex.le_iff.mpr <| hm.lt_or_eq.imp_right (fun e => ⟨e,hd⟩)
  rw [← A.weight.size_kernel_add_rk y,A.weight.size_kernelSubobject] at h
  constructor
  · apply A.weight.epi_of_len_le_rk A.weight_faithful
    · exact le_of_add_le_add_left ((add_le_add_left (A.weight.len_le_of_mono f) _).trans h)
    · exact Contravariant.AddLECancellable
  · apply A.weight.isIso_of_mono_of_len_le A.weight_faithful
    · exact le_of_add_le_add_right (h.trans (add_le_add_right (A.weight.rk_le_len_target y) _))
    · exact Contravariant.AddLECancellable

private lemma carries_desc [Bundle X] (y : Y ⟶ X) [Epi y]
    (h : Carries d 0 (A.η.map y ≫ b)) : Carries d 0 b := by
  rw [Carries.to_zero_iff] at h ⊢
  obtain ⟨g,h⟩ := h
  rw [← Functor.map_comp_assoc,d.naturality,Functor.map_comp_assoc] at h
  have w : kernel.ι (y ▷ d.obj) ≫ g = 0 := generic_map_injective (by
    rw [Functor.map_comp,h,← Functor.map_comp_assoc,kernel.condition]; simp)
  obtain ⟨j,r⟩ := CokernelCofork.IsColimit.desc'
    (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel _)) _ w
  exact ⟨j, by rw [← cancel_epi (A.η.map (y ▷ d.obj)),← h,← Functor.map_comp]; exact congrArg _ r⟩

private lemma kernel_test [Bundle X] [IsIso a]
    (ha : Lands a d) (x y z : Z ⟶ X)
    (faith : ∀ {W : A.C} (f : W ⟶ Z), f ≫ x = 0 → f ≫ y = 0 → f ≫ z = 0 → f = 0)
    (eqn : (A.η.map x ≫ a) + (A.η.map y ≫ b) = A.η.map z)
    (hm : mass X + mass X ≤ mass Z)
    (hd : (deg X - mass X * d.cost) + deg X ≤ deg Z) :
    Carries d 0 (inv a) ∧ Carries d 0 (b ≫ inv a) := by
  have ker : A.η.map (kernel.ι y ≫ x) ≫ a = A.η.map (kernel.ι y ≫ z) := by
    rw [Functor.map_comp, assoc, Functor.map_comp, ← eqn, Preadditive.comp_add,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,kernel.condition]; simp
  have hz := image_le_iff.mp (ha _ _ ker)
  let f := (d.down X).factorThru _ hz
  have rel : f ≫ (d.down X).arrow = kernel.ι y ≫ z := factorThru_arrow ..
  have : Mono f := by
    apply Preadditive.mono_of_cancel_zero
    intro W g h
    rw [← cancel_mono (kernel.ι y),zero_comp]
    have e : (g ≫ kernel.ι y) ≫ z = 0 := by rw [assoc,← rel,← assoc,h,zero_comp]
    refine faith _ (generic_map_injective ?_) (by simp) e
    rw [← cancel_mono a,assoc,Functor.map_comp_assoc,ker,← Functor.map_comp,
      ← assoc,e]; simp
  obtain ⟨_,_⟩ := gluing y f (by rwa [d.mass_down]) (by
    change subdeg _ + _ ≤ _
    rwa [d.subdeg_down])
  -- The entire price is paid by the denominator on ker(y).
  have k : Carries d 0 (inv a) := by
    refine Carries.to_zero_iff.mpr ⟨d.lift X ≫ inv f ≫ kernel.ι y ≫ x, ?_⟩
    rw [← cancel_mono a, Functor.map_comp_assoc, Functor.map_comp_assoc,
      ker,← rel,← Functor.map_comp,IsIso.inv_hom_id_assoc, ← Functor.map_comp,
      d.lift_arrow,assoc,IsIso.inv_hom_id,comp_id]
  refine ⟨k,carries_desc y ?_⟩
  rw [← assoc, show A.η.map y ≫ b = A.η.map z - (A.η.map x ≫ a) by
    rw [← eqn]; abel,
    Preadditive.sub_comp, assoc, IsIso.hom_inv_id, comp_id, sub_eq_add_neg]
  exact ((Carries.map z).comp k).add
    (((Carries.map x).weaken d.nonneg le_rfl).neg)

lemma carr_row [Neutral X] [IsIso a] (hm : mass X = 1) (h : Lands a d)
    (price : ((-d.cost : ℝ) : WithBot ℝ) ≤ cutDegree (row a b)) :
    Carries d 0 (inv a) ∧ Carries d 0 (b ≫ inv a) := by
  let S := sat (row a b)
  obtain ⟨rat,hd⟩ := of_deg price
  refine kernel_test h (S.arrow ≫ biprod.fst ≫ biprod.fst)
    (S.arrow ≫ biprod.fst ≫ biprod.snd) (S.arrow ≫ biprod.snd) ?_ ?_ ?_ ?_
  · intro W f hf hg hi
    rw [← cancel_mono S.arrow, zero_comp]
    ext <;> simp [hf,hg,hi]
  · rw [Functor.map_comp_assoc, Functor.map_comp_assoc A.η S.arrow,
      Functor.map_comp A.η S.arrow, ← Preadditive.comp_add, ← sub_eq_zero,
      ← Preadditive.comp_sub, ← image_le_kernel_iff, ← push_top]
    change pushCut _ _ ≤ row a b
    rw [pushCut_arrow_top,rat.liftCut_sat]
  · rw [rat.mass_sat,row]
    refine (show ∀ g : GenHom ((X ⊞ X) ⊞ X) X, _ ≤ size (kernelSubobject g) from ?_) _
    intro g
    suffices mass X + mass X + rk g ≤ size (kernelSubobject g) + rk g by linarith
    rw [size_kernel_add_rk,len_generic,mass_biprod,mass_biprod]
    exact add_le_add_right (rk_le_len_target _) _
  · rw [Neutral.deg_zero,hm,one_mul,add_zero,zero_sub]
    exact hd

/-! Scalar tools -/

abbrev Scalar (A : Arith.{u}) := GenHom (𝟙_ A.C) (𝟙_ A.C)

lemma isIso_scalar {z : Scalar A} (hz : z ≠ 0) : IsIso z := by
  let U : Cut (𝟙_ A.C) := imageSubobject z
  have nz : size U ≠ 0 := by rwa [Ne,size_eq_zero,image_eq_bot_iff]
  have e : pushCut (ρ_ _).hom (U ⊗ₖ U) = U := by
    rw [tensorCut_eq_inf, pushCut_inf, pushCut_rightUnitor,
      show (ρ_ (𝟙_ A.C)).hom = (λ_ _).hom by monoidal,
      pushCut_leftUnitor,inf_idem]
  have : Epi z := by
    rw [← image_eq_top_iff]
    change U = ⊤
    rw [← size_eq_mass,mass_unit,← mul_right_inj' nz,
      ← size_tensorCut, mul_one, ← size_pushCut_mono (ρ_ _).hom,e]
  exact isIso_of_epi_of_len_le z le_rfl

@[reassoc] lemma byScalar_comp (z w : Scalar A) (X : A.C) :
    byScalar z X ≫ byScalar w X = byScalar (z ≫ w) X := by
  unfold byScalar
  rw [assoc,assoc,← Functor.map_comp_assoc,Iso.hom_inv_id,A.η.map_id,id_comp]
  rw [genTensor_comp_assoc,id_comp]

lemma isIso_byScalar (z : Scalar A) [IsIso z] (X : A.C) :
    IsIso (byScalar z X) := by
  unfold byScalar genTensor; infer_instance

private lemma unit_nat (f : GenHom X Y) :
    genTensor f (𝟙 _) ≫ A.η.map (ρ_ _).hom = A.η.map (ρ_ _).hom ≫ f := by
  unfold genTensor
  rw [Functor.Monoidal.map_rightUnitor,Functor.Monoidal.map_rightUnitor,
    assoc,assoc]
  erw [Iso.hom_inv_id_assoc (Functor.Monoidal.μIso A.η Y (𝟙_ A.C))]
  rw [tensorHom_id,← whisker_exchange_assoc,rightUnitor_naturality,assoc,assoc]
  rfl

@[reassoc] lemma byScalar_comm (z : Scalar A) (f : GenHom X Y) :
    byScalar z X ≫ f = f ≫ byScalar z Y := by
  have h : f ≫ A.η.map (ρ_ _).inv =
      A.η.map (ρ_ _).inv ≫ genTensor f (𝟙 _) := by
    rw [← cancel_epi (A.η.map (ρ_ _).hom), ← Functor.map_comp_assoc,Iso.hom_inv_id,
      A.η.map_id,id_comp,← assoc,← unit_nat, assoc, ← Functor.map_comp,
      Iso.hom_inv_id,A.η.map_id,comp_id]
  unfold byScalar
  rw [← assoc f,h,assoc,assoc,assoc,← unit_nat,
    genTensor_comp_assoc,genTensor_comp_assoc,id_comp,id_comp,comp_id,comp_id]

lemma carries_byScalar {z : Scalar A} (h : Carries d e z) (X : A.C) :
    Carries d e (byScalar z X) :=
  (Carries.map _).comp ((h.left X).comp (Carries.map _))

lemma carries_inv [Bundle X] [IsIso a] (h : Carries d e a) (k : d.cost = e.cost) :
    Carries e d (inv a) := by
  obtain ⟨φ,h⟩ := h
  have : Mono (φ ≫ e.tr X) := (mono_generic_iff _).mp (by rw [h]; infer_instance)
  have : Mono φ := mono_of_mono _ (e.tr X)
  have : IsIso φ := isIso_of_mono_of_deg_le _
    (by simp [Depth.mass_obj]) (by simp [deg_tensor,Depth.mass_obj,Depth.deg_obj,k])
  exact ⟨inv φ, by rw [← cancel_epi (A.η.map φ), ← Functor.map_comp,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc,h,assoc,
    IsIso.hom_inv_id,comp_id]⟩

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
