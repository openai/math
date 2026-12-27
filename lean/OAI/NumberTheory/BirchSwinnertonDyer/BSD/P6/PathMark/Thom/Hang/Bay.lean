module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Bootstrap

/-!
# Projective bundle columns via external products
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
# Cupping into a yard
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)

variable {D E F : Dia (QP R)} {n : ℤ}

abbrev theory := (Sing ℚ).pre (QP.ptFunctor (arch x))

lemma across (f : D.Hom E n) (g : E ⟶ᵈ F) (z) :
    side x (f ≫ᵈ g) z = side x f (side x g z) :=
  DFunLike.congr_fun (Hom.ev_post f g (theory x)) z

lemma before (f : D ⟶ᵈ E) (g : E.Hom F n) (z) :
    side x (g.pre f) z = side x f (side x g z) :=
  DFunLike.congr_fun (Hom.ev_pre g f (theory x)) z

lemma side_inv (e : D.Iso E) (z) :
    side x e.hom (side x e.inv z) = z :=
  e.ev_hom_inv (theory x) z

lemma side_iso (e : D.Iso E) : Bijective (side x e.hom) :=
  ⟨LeftInverse.injective (side_inv x e.symm),fun z => ⟨_,side_inv x e z⟩⟩

variable (D) (X : QP R)

abbrev cross := (of X).ptCup D (arch x) ℚ

def rake (w : localH x X) (z : fiber x D) : fiber x (D.map (ProdCat.left X)) :=
  side x (ofTensor X D).inv (cross x D X w z)

lemma hom_rake (w : localH x X) (z : fiber x D) :
    side x (ofTensor X D).hom (rake x D X w z) = cross x D X w z :=
  side_inv x _ _

variable {D}

lemma rake_space (g : D.Hom E n) (w : localH x X) (hw : (localH x X).par n w = w) (z) :
    side x (g.map (ProdCat.left X)) (rake x E X w z) = rake x D X w (side x g z) := by
  apply (side_iso x (ofTensor X D)).1
  rw [← before, ← ofTensor_natural, across, hom_rake, hom_rake]
  refine (tensorLeft_cupAlong (of X) g (QP.ptFunctor (arch x)) ℚ w z).trans ?_
  exact congrArg (fun u => cross x D X u (side x g z)) hw

lemma rake_change {X Y : QP R} (h : X ⟶ Y) (w : localH x Y) (z : fiber x D) :
    side x (D.nat (ProdCat.leftMap h)) (rake x D Y w z) = rake x D X (back x h w) z := by
  apply (side_iso x (ofTensor X D)).1
  rw [← across, ← ofTensor_natural_of, across, hom_rake, hom_rake]
  exact tensorRight_cupAlong (ofHom h) D (QP.ptFunctor (arch x)) ℚ w z

lemma rake_of (X Y : QP R) (w z) :
    rake x (of Y) X w z = cup x _ (back x (QP.prodFst X Y) w) (back x (QP.prodSnd X Y) z) := by
  apply (side_iso x (ofTensor X (of Y))).1
  rw [hom_rake]
  exact cupAlong_of X Y (QP.ptFunctor (arch x)) ℚ w z

open TensorProduct

lemma grid_tensor {I A : Type} [Fintype I] [AddCommGroup A] [Module ℚ A]
    (u : I → A) (h : Bijective (fun c : I → ℚ => ∑ i, c i • u i))
    (B : Type) [AddCommGroup B] [Module ℚ B] :
    Bijective (fun z : I → B => ∑ i, u i ⊗ₜ[ℚ] z i) := by
  classical
  let f : (I → ℚ) →ₗ[ℚ] A :=
    ⟨⟨(fun c => ∑ i, c i • u i), fun _ _ => by simp [add_smul,Finset.sum_add_distrib]⟩,fun _ _ => by
      simp [mul_smul,Finset.smul_sum]⟩
  let g := LinearEquiv.ofBijective f h
  have b (i : I) : g (Pi.single i 1) = u i := by
    change ∑ j, (Pi.single i 1 : I → ℚ) j • u j = _
    simp [Pi.single_apply]
  let e := (piScalarRight ℚ ℚ B I).symm ≪≫ₗ TensorProduct.comm ℚ _ _ ≪≫ₗ
    TensorProduct.congr g (LinearEquiv.refl ℚ B)
  refine Eq.mpr (congrArg Bijective ?_) e.bijective
  funext z
  conv_rhs => rw [← Finset.univ_sum_single z,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e,LinearEquiv.trans_apply,piScalarRight_symm_single,comm_tmul,congr_tmul,b]
  rfl

lemma rake_bij {I : Type} [Fintype I] (u : I → localH x X)
    (h : Bijective (fun c : I → ℚ => ∑ i, c i • u i)) (D : Dia (QP R)) :
    Bijective (fun z : I → fiber x D => ∑ i, rake x D X (u i) (z i)) := by
  rw [← (side_iso x (ofTensor X D)).of_comp_iff']
  have b : Bijective (fun z : I → fiber x D => ∑ i, DG.tmul ℚ _ _ (u i) (z i)) :=
    grid_tensor u h _
  refine Eq.mpr (congrArg Bijective ?_) (((of X).ptCup_bijective D (arch x) ℚ).comp b)
  funext z
  simp only [Function.comp_apply,map_sum,hom_rake,DG.Pair.liftTensor_tmul]

variable (D) (s : ℕ)

abbrev patch := D.map (ProdCat.left ((QP.ps ℚ (Fin s)).bc a))

lemma deg_fire (i : ℕ) :
    (localH x _).Deg (2*i) (fire a ha x s i) :=
  deg_shine ..

def tine (i : ℕ) : (fiber x D).Hom (fiber x (patch a D s)) (2*i) where
  toAddMonoidHom := (side x (ofTensor _ D).inv).toAddMonoidHom.comp
    (cross x D _ (fire a ha x s i))
  map_deg _ _ d := (side x (ofTensor _ D).inv).deg₀
    (((cross x D _).deg (deg_fire a ha x s i) d).cast (add_comm ..))
  d_map _ := by rw [DG.d_H,DG.d_H,map_zero,tw_zero]

lemma tine_eq (i : ℕ) (z) :
    tine a ha x D s i z = rake x D _ (fire a ha x s i) z := rfl

lemma tine_full : Full (fun i => (tine a ha x D s i).overQ) s :=
  rake_bij x _ _ (fire_basis a ha x s) D

lemma tine_top (z) : tine a ha x D s s z = 0 := by
  rw [tine_eq,fire_high a ha x le_rfl,rake,map_zero]
  exact map_zero _

lemma tine_space {D : Dia (QP R)} (g : D.Hom E n) (i : ℕ) (z) :
    side x (g.map (ProdCat.left ((QP.ps ℚ (Fin s)).bc a))) (tine a ha x E s i z) =
      tine a ha x D s i (side x g z) :=
  rake_space x _ g _ (((deg_fire a ha x s i).par n).trans (tw_even _ ((even_two_mul _).mul_left _))) z

end BSD.P6.PathMark.Thom.Hang

/-!
# Comparing halls and yards
-/

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)

section
variable {C : Type} [Category C] {A B L : C ⥤ QP R}
  {n : ℤ} {D E : Dia C}

abbrev run (A : C ⥤ QP R) (f : D.Hom E n) := side x (f.map A)
abbrev reach (D : Dia C) (α : A ⟶ B) := side x (D.nat α)

lemma reach_comp (D : Dia C) (α : A ⟶ B) (β : B ⟶ L) (z) :
    reach x D (α ≫ β) z = reach x D α (reach x D β z) :=
  side_post x (D.nat α) (D.nat β) z

lemma run_reach (f : D.Hom E n) (α : A ⟶ B) (z) :
    run x A f (reach x E α z) = reach x D α (run x B f z) := by
  unfold run reach
  rw [← across, Dia.naturality, before]

abbrev scopeX (A : C ⥤ QP R) := (theory x).pre A

abbrev gaugeBase (T : Theory (QP R)) (α : A ⟶ B) : Scale C :=
  ⟨T.pre B, T.pre A, fun D => (D.nat α).ev T, fun {D E _} f z => by
    have h := congrArg (fun g => g.ev T z) (Dia.naturality f α)
    rw [Hom.ev_post,Hom.ev_pre] at h
    exact h⟩

abbrev gauge (α : A ⟶ B) := gaugeBase (theory x) α

end

variable (D : Dia (Door R)) (s : ℕ)

abbrev Rooms := D.map (rooms k a ha)
abbrev Yards := D.map (yards k a ha s)
abbrev Halls := D.map (halls k a ha s)
abbrev Fires := of ((bar s).bc a)

abbrev rakeIn (i : ℕ) :
    (fiber x (Rooms k a ha D)).Hom (fiber x (Yards k a ha D s)) (2*i) :=
  tine a ha x (Rooms k a ha D) s i

lemma rake_run (i : ℕ) {E : Dia (Door R)} {n : ℤ} (f : D.Hom E n) (z) :
    run x (yards k a ha s) f (rakeIn k a ha x E s i z) = rakeIn k a ha x D s i (run x (rooms k a ha) f z) :=
  tine_space a ha x s (f.map (rooms k a ha)) i z

lemma rake_step {s t : ℕ} (h : s ≤ t) (i : ℕ) (z) :
    reach x D (stepBar k a ha h) (rakeIn k a ha x D t i z) = rakeIn k a ha x D s i z := by
  refine (rake_change x ((includeBar h).bc a) (fire a ha x t i)
    (D := Rooms k a ha D) z).trans ?_
  rw [fire,shine_bc a ha x (VB.ps_rank _) _ _ (ps_include h).iso]
  rfl

section
variable (v : Door R)

abbrev hallCol := beam a ha x (bank s (view k v).P.hyper)

lemma hallCol_full : Full (hallCol k a ha x s v) (s+1) :=
  beam_bank a ha x s (view k v).P.line

lemma hallCol_exc (i : ℕ) (z) :
    reach x (of v) (exc k a ha s) (hallCol k a ha x s v i z) = rakeIn k a ha x (of v) s i z := by
  refine Eq.trans (b := _) ?_
    (rake_of x ((bar s).bc a) ((view k v).room a) (fire a ha x s i) z).symm
  change back x ((view k v).exc a ha s) _ = _
  rw [hallCol,beam_eq,back_cup, ← back_comp,
    shine_span a ha x _ (VB.ps_rank _) _ (QP.prodFst _ _) ((view k v).isoExc a ha s).symm,
    View.exc_hallπ]

lemma hallCol_step {s t : ℕ} (h : s ≤ t) (i : ℕ) (z) :
    reach x (of v) (step k a ha h) (hallCol k a ha x t v i z) = hallCol k a ha x s v i z := by
  change back x (step0 k a ha h v) _ = _
  rw [hallCol,hallCol,beam_eq,beam_eq,back_cup,
    shine_pull a ha x ((view k v).top s).line _ _ (acts_step k a ha h v).iso, ← back_comp]
  have e : (step0 k a ha h v) ≫ ((bank t (view k v).P.hyper).proj.π.bc a) =
      ((bank s (view k v).P.hyper).proj.π.bc a) :=
    NatTrans.congr_app (step_π k a ha h) v
  rw [e]

lemma exc_of_good (n : ℤ) (h : n < 2*s) :
    (gauge x (exc k a ha s)).Good (of v) n := by
  let g := reach x (of v) (exc k a ha s)
  let b : (localH x ((view k v).room a)).Hom (localH x ((view k v).hall a s)) (2*s) :=
    ⟨(hallCol k a ha x s v s).toAddMonoidHom,beam_deg a ha x _ _,
      fun _ => by rw [DG.d_H,DG.d_H,map_zero,tw_zero]⟩
  obtain ⟨e,surj⟩ : Exact b g ∧ Surjective g :=
    lose _ _ (hallCol_full k a ha x s v) (tine_full a ha x _ s)
      g.overQ (hallCol_exc k a ha x s v) (tine_top a ha x _ s)
  have l : (localH x ((view k v).room a)).Vanishes (n - 2*s) :=
    Sing.Betti_GE _ _ (by omega)
  exact ⟨DG.injective_sliceMap_of_exact e l _ (add_zero n),
    g.surjective_sliceMap surj _ _ (add_zero n)⟩

end

open Filter

theorem exc_high (n : ℤ) :
    ∀ᶠ t in atTop, ∀ x : R →+* Qbar, Bijective ((reach x D (exc k a ha t)).slice n) := by
  let I := ℕ × (R →+* Qbar)
  let F := Filter.comap (fun i : I => i.1) atTop
  let r (i : I) := gauge i.2 (exc k a ha i.1)
  have h : ∀ᶠ i in F, (r i).Good D n := by
    refine Scale.advance F r ?_ D n
    intro v m
    rw [eventually_comap]
    filter_upwards [eventually_ge_atTop (m.toNat + 1)] with t ht i e using
      exc_of_good k a ha i.2 i.1 v m (by omega)
  rw [eventually_comap] at h
  filter_upwards [h] with t e x using e (t,x) rfl

end BSD.P6.PathMark.Thom.Hang

end OAI.NumberTheory.BirchSwinnertonDyer
