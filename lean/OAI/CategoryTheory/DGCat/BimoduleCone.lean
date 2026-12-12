import OAI.CategoryTheory.DGCat.BarGenerators

/-!
Pointwise cones relate quasi-isomorphisms of bimodules to acyclicity of their Hom complexes.
-/

/-! ## Pointwise cones and h-projective maps -/

namespace OAI.CategoryTheory.DGCat.BimoduleHom

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
namespace MappingCone
open BigradedDG.DoubleComplex _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex
variable {A B : Semicategory} {P Q R U : Bimodule A B}

variable (f : Bimodule.Map P Q)

/-- The cone complex at a pair of objects. -/
abbrev componentCone (i j) := Cochain.bundle (f.f i j).cone

open LinearMap

def rightLinear (a b d) : componentCone f b d →ₗ[ℂ] A.homComplex a b →ₗ[ℂ] componentCone f a d :=
  LinearMap.flip (prodMapLinear ℂ _ _ _ _ ℂ ∘ₗ ((P.rightAct a b d).e.flip.prod
        (Q.rightAct a b d).e.flip))

def leftLinear (i j k) : B.homComplex j k →ₗ[ℂ] componentCone f i j →ₗ[ℂ] componentCone f i k :=
 (prodMapLinear ℂ _ _ _ _ ℂ).comp (((P.leftAct i j k).e.comp (B.homComplex j k).parity).prod
   (Q.leftAct i j k).e)

set_option backward.isDefEq.respectTransparency false in
private def rightAction (a b d) :
    Pairing (componentCone f b d) (A.homComplex a b) (componentCone f a d) where
 e := rightLinear f a b d
 deg i j x y h u :=
   let q := (f.f b d).mem_cone_component.mp h
   ((f.f a d).mem_cone_component).mpr ⟨(show i+step+j = i+j+step by abel) ▸ (P.rightAct ..).deg q.1 u, (Q.rightAct ..).deg q.2 u⟩
 diff i x h y := by
   let X := P.rightAct a b d
   let Y := Q.rightAct a b d
   obtain ⟨v, w⟩ := ((f.f b d).mem_cone_component).mp h
   apply Prod.ext
   · change - (P.C a d).d (X.e (x : _×_).1 y) = X.e (- (P.C b d).d (x : _×_).1) y +
       sign ℂ i • X.e (x : _×_).1 _
     let z : P.C b d := (x : P.C b d×Q.C b d).1
     change - (P.C ..).d (X.e z y) = X.e (- (P.C ..).d z) y+ sign ℂ i • X.e z
       ((A.homComplex ..).d y)
     have h : z ∈ (P.C ..).G (i+step) := v
     rw [X.diff h y, map_neg, LinearMap.neg_apply, sign_add, sign_step ]; simp; abel
   · change f.f a d (X.e (x : _×_).1 y) + (Q.C ..).d (Y.e (x : _×_).2 y) = Y.e (f.f b d _ + _) y +
       sign ℂ i • Y.e (x : _×_).2 ((A.homComplex ..).d y)
     rw [f.right_natural, Y.diff w y, map_add]
     simp; abel

private def leftAction (j k d) :
    Pairing (B.homComplex k d) (componentCone f j k) (componentCone f j d) where
 e := leftLinear f j k d
 deg i l x y h u :=
   let q := ((f.f j k).mem_cone_component).mp u
   ((f.f j d).mem_cone_component).mpr
     ⟨(show i+(l+step) = i+l+step by abel) ▸ ((P.leftAct ..).deg
       (by rw [(B.homComplex _ _).parity_G h]; exact ( (B.homComplex ..).G i).smul_mem _ h)
       q.1), (Q.leftAct ..).deg h q.2⟩
 diff i x h t := by
   let p : P.C j k × Q.C j k := t
   apply Prod.ext
   · change -(P.C j d).d ((P.leftAct j k d).e ((B.homComplex ..).parity x) p.1) =
        (P.leftAct ..).e ((B.homComplex ..).parity ((B.homComplex ..).d x)) p.1 + sign ℂ i •
          (P.leftAct ..).e ((B.homComplex ..).parity x) (- (P.C ..).d p.1)
     rw [(B.homComplex ..).parity_d, (P.leftAct j k d).diff (show _ ∈ (B.homComplex k d).G i from (by rw [(B.homComplex _ _).parity_G h];exact ((B.homComplex _ _).G i).smul_mem _ h))]
     simp; abel
   · change f.f j d ((P.leftAct j k d).e ((B.homComplex ..).parity x) p.1) +
       (Q.C j d).d ((Q.leftAct ..).e x p.2) = (Q.leftAct ..).e ((B.homComplex ..).d x) p.2 + _
     rw [f.left_natural, (B.homComplex ..).parity_G h, (Q.leftAct ..).diff h, map_smul,
         LinearMap.smul_apply]
     change _ = _ + sign ℂ i • (Q.leftAct j k d).e x (f.f j k p.1 + (Q.C j k).d p.2)
     simp only [map_add, smul_add]; abel

def bimoduleCone : Bimodule A B where
 C := fun x y => componentCone f x y
 rightAct := rightAction f
 leftAct := leftAction f
 assocLeft i := @fun j k l x y z => by
   let t := f
   apply Prod.ext
   · change (P.leftAct _ _ _).e ((B.homComplex ..).parity x) ((P.leftAct _ _ _).e
         ((B.homComplex ..).parity y) (z : _ × _).1) = (P.leftAct _ _ _).e
       ((B.homComplex ..).parity _) _
     rw [Pairing.parity_e]; exact P.assocLeft i _ _ _
   · exact Q.assocLeft i x y (Prod.snd z)
 assocRight := @fun a b c d x y z => Prod.ext (P.assocRight ..) (Q.assocRight ..)
 assoc' := @fun a b i j q x p => Prod.ext (P.assoc' ((B.homComplex ..).parity q) (x : _ × _).1 p) (Q.assoc' q (x : _×_).2 p)

theorem cone_unital {u : A.Units} {v : B.Units} (a : P.Unital u v) (b : Q.Unital u v) :
 (bimoduleCone f).Unital u v := by
 constructor
 · intro x' s p
   let r : P.C s x' × Q.C s x' := p
   exact Prod.ext (a.a x' s r.1) (b.a x' s r.2)
 intro j k p; let r : P.C j k × Q.C j k := p
 apply Prod.ext
 · change (P.leftAct j k k).e ((B.homComplex ..).parity (v.u k)) r.1 = _
   rw [(B.homComplex ..).parity_G (v.deg k), sign_zero, one_smul]
   exact a.b j k r.1
 · exact b.b j k r.2

namespace HomComparison
variable (U)

def fstGraded {i} (θ : GradedMap U (bimoduleCone f) i) : GradedMap U P (i+step) := by
 let X a b := (θ.val a b).val
 refine ⟨fun a b => ⟨ LinearMap.fst ℂ _ _ ∘ₗ X a b, ?_⟩, ?_⟩
 · intro j x hx
   rw [add_right_comm]; exact (((f.f a b).mem_cone_component).mp (HomComplex.map_degree (θ.val a b) hx)).1
 constructor
 · intro a b c x y
   exact congrArg Prod.fst (θ.right_natural ..)
 intro a b c x y j h
 have e := congrArg (@Prod.fst (P.C a c) (Q.C ..)) (θ.left_natural a b c x y h)
 change ((θ.val a c).val ((U.leftAct ..).e x y)).1 = _ at e ⊢
 rw [e]; change koszulSign i j • (P.leftAct ..).e ((B.homComplex ..).parity x) _ = _
 rw [(B.homComplex ..).parity_G h, map_smul, LinearMap.smul_apply, smul_smul, add_koszulSign,
     step_koszulSign]
 rfl

def sndGraded {i} (θ : GradedMap U (bimoduleCone f) i) : GradedMap U Q i :=
  ⟨fun a b => ⟨LinearMap.snd ℂ _ _ ∘ₗ (θ.val a b).val,
      fun _ x h=> ((f.f a b).mem_cone_component.mp (HomComplex.map_degree (θ.val a b) h)).2⟩, by
      constructor
      · exact fun a b c x y => congrArg (@Prod.snd (P.C ..) (Q.C a c)) (θ.right_natural ..)
      exact fun a b c x y j h => congrArg (@Prod.snd (P.C ..) (Q.C a c)) (θ.left_natural a b c x y h)⟩

@[simp] lemma fstGraded_apply {i} (θ : GradedMap U (bimoduleCone f) i) a b x :
    ((fstGraded U f θ).val a b).val x = Prod.fst ((θ.val a b).val x) := rfl

@[simp] lemma sndGraded_apply {i} (θ : GradedMap U (bimoduleCone f) i) a b x :
    ((sndGraded U f θ).val a b).val x = Prod.snd ((θ.val a b).val x) := rfl

def assemble {i} (θ : GradedMap U P (i+step)) (φ : GradedMap U Q i) :
    GradedMap U (bimoduleCone f) i :=
 ⟨fun a b => ⟨(θ.val a b).val.prod (φ.val a b).val, fun j x h =>
   ((f.f a b).mem_cone_component).mpr ⟨(show i+step+j=i+j+step by abel) ▸ (HomComplex.map_degree (θ.val a b) h),HomComplex.map_degree (φ.val a b) h⟩⟩, by
   constructor
   · intro a b c x y
     apply Prod.ext (θ.right_natural ..) (φ.right_natural ..)
   intro a b c x y j h
   apply Prod.ext
   · change (θ.val a c).val _ = koszulSign i j • (P.leftAct ..).e ((B.homComplex ..).parity x) _
     rw [θ.left_natural _ _ _ _ _ h, add_koszulSign, step_koszulSign, (B.homComplex ..).parity_G h,
         map_smul, LinearMap.smul_apply, smul_smul]
     rfl
   exact φ.left_natural _ _ _ _ _ h
 ⟩

def first (i) : GradedMap U (bimoduleCone f) i →ₗ[ℂ] GradedMap U P (i+step) where
 toFun := fstGraded U f
 map_add' _x _y := GradedMap.ext (fun _ _ _ => rfl)
 map_smul' _c _x := GradedMap.ext (fun _ _ _ => rfl)

def second (i) : GradedMap U (bimoduleCone f) i →ₗ[ℂ] GradedMap U Q i where
 toFun := sndGraded U f
 map_add' _x _y := GradedMap.ext (fun _ _ _ => rfl)
 map_smul' _c _x := GradedMap.ext (fun _ _ _ => rfl)

variable {i : Degree}

lemma fst_eq (φ : GradedMap U P (i+step)) (θ : GradedMap U Q i) : first _ _ i (assemble U f φ θ)=φ :=
 GradedMap.ext (fun _ _ _ => rfl)

lemma snd_eq (φ : GradedMap U P (i+step)) (θ : GradedMap U Q i) :
    second _ _ i (assemble U f φ θ) = θ :=
 GradedMap.ext (fun _ _ _ => rfl)

lemma ext {x y : GradedMap U (bimoduleCone f) i} (a : first _ _ i x= first _ _ i y) (b : second _ _ i x= second _ _ i y) : x=y :=
 GradedMap.ext fun j k z=> Prod.ext (by change ((first U f i x).val j k).val z= ((first U f i y).val j k).val z;rw [a])
   (by change ((second U f i x).val j k).val z = ((second U f i y).val j k).val z;rw [b])

abbrev postcompCone : Cochain := Cochain.bundle (postcomp U f).cone

def comparisonLinear : space U (bimoduleCone f) →ₗ[ℂ] postcompCone U f := GradedSum.desc fun i => ((inclusion (i+step)).comp (first _ _ i)).prod ((inclusion i).comp (second U f i))

lemma comparisonLinear_inclusion (θ : GradedMap U (bimoduleCone f) i) :
    comparisonLinear U f (inclusion i θ) = (inclusion _ (fstGraded _ _ θ),
        inclusion _ (sndGraded _ _ θ)) :=
  GradedSum.desc_inclusion ..

lemma comparisonLinear_degree {x} (h : x ∈ (space U (bimoduleCone f)).G i) :
    comparisonLinear U f x ∈ (postcompCone U f).G i := by
 obtain ⟨x, rfl⟩ := exists_graded_map h
 rw [comparisonLinear_inclusion]; exact (postcomp U f).mem_cone_component.mpr ⟨inclusion_degree _, inclusion_degree _⟩

lemma fst_boundary (x : GradedMap U (bimoduleCone f) i) :
    inclusion _ (fstGraded U f (boundary U _ _ x)) = - (space U P).d
      (inclusion _ (fstGraded U f x)) := by
 rw [d_inclusion]
 apply ext_of_eval
 intro a b y
 rw [componentMap_inclusion, CochainMap.map_neg, componentMap_inclusion, map_neg]
 rw [HomComplex.ev_inclusion, HomComplex.ev_inclusion]
 change ((DGCat.HomComplex.boundary _ ((bimoduleCone f).C a b) _ _).val y).1 = -
   (DGCat.HomComplex.boundary _ _ _ (fstGraded U f x|>.val a b)).val y
 rw [HomComplex.boundary_apply, HomComplex.boundary_apply]
 change - (P.C a b).d _ - sign ℂ i • _ = -((P.C ..).d _- _ • _)
 simp only [fstGraded_apply, sign_add, sign_step, mul_neg_one, neg_smul, neg_sub]
 abel_nf
 exact add_comm _ _

lemma snd_boundary (x : GradedMap U (bimoduleCone f) i) :
    inclusion _ (sndGraded U f (boundary U _ _ x)) = postcomp U f (inclusion _ (fstGraded U f x)) +
      (space U Q).d (inclusion _ (sndGraded U f x)) := by
 rw [d_inclusion]
 apply ext_of_eval
 intro a b y
 rw [CochainMap.map_add, map_add, LinearMap.add_apply]
 rw [HomComplex.eval_postcomp]
 rw [componentMap_inclusion, componentMap_inclusion, componentMap_inclusion, HomComplex.comp_ev,
     HomComplex.eval_ofChainMap, HomComplex.ev_inclusion, HomComplex.ev_inclusion,
     HomComplex.ev_inclusion]
 change ((DGCat.HomComplex.boundary _ ((bimoduleCone f).C a b) _ _).val y).2 = f.f a b _ +
   (DGCat.HomComplex.boundary _ _ _ (sndGraded U f x|>.val a b)).val y
 rw [HomComplex.boundary_apply, HomComplex.boundary_apply]
 change f.f a b _ + (Q.C ..).d _ - sign ℂ i • _ = _
 simp only [fstGraded_apply, sndGraded_apply]
 abel_nf
 exact (add_assoc _ _ _).symm.trans (add_comm _ _)

def comparison : Hom (space U (bimoduleCone f)) (postcompCone U f) where
 map := comparisonLinear U f
 preservesDegree _ _ := comparisonLinear_degree U f
 comm x := by
   induction x using BimoduleHom.HomComplex.induction with
   | zero => simp
   | add => simp only [map_add, *]
   | letter i x =>
     change comparisonLinear U f ((space U (bimoduleCone f)).d (inclusion i x)) =
       (postcompCone U f).d _
     rw [d_inclusion, comparisonLinear_inclusion, comparisonLinear_inclusion]
     exact Prod.ext (fst_boundary ..) (snd_boundary ..)

lemma surjective_on_degree {k y} (h : y ∈ (postcompCone U f).G k) :
    ∃ x ∈ (space U (bimoduleCone f)).G k, comparison U f x = y := by
 have h' : y ∈ (postcomp U f).cone.component k := h
 obtain ⟨v, w⟩ := (postcomp U f).mem_cone_component.mp h'
 obtain ⟨r, t⟩ := exists_graded_map v;obtain ⟨a, b⟩ := exists_graded_map w
 refine ⟨_, inclusion_degree (assemble U f r a), ?_⟩
 change comparisonLinear U f _ = y
 rw [comparisonLinear_inclusion]
 exact Prod.ext ((congrArg (inclusion _) (fst_eq U f r a)).trans t)
   ((congrArg (inclusion _) (snd_eq U f r a)).trans b)

lemma injective_on_degree (a b : space U (bimoduleCone f)) (ha : a ∈ (space U (bimoduleCone f)).G i)
    (hb : b ∈ (space U (bimoduleCone f)).G i) (e : comparison U f a = comparison U f b) : a =
      b := by
 obtain ⟨x, rfl⟩ := exists_graded_map ha; obtain ⟨y, rfl⟩ := exists_graded_map hb
 change comparisonLinear U f _ = comparisonLinear U f _ at e
 rw [comparisonLinear_inclusion, comparisonLinear_inclusion] at e
 exact congrArg (inclusion i) (ext U f
   (injective_inclusion _ (Prod.mk_inj.mp e).1) (injective_inclusion _ (Prod.mk_inj.mp e).2))

set_option maxHeartbeats 1600000 in
theorem quasi_comparison : (comparison U f).QuasiIso := by
 intro i
 constructor
 · apply ((comparison U f).injective_iff _).mpr
   intro x h u; obtain ⟨y, t, r⟩ := u; obtain ⟨z, w, e⟩ := surjective_on_degree U f t
   refine ⟨z, w, ?_⟩
   apply injective_on_degree U f _ _ ((space U (bimoduleCone f)).cx.d_mem_component (by simp) w) h.1
   rw [CochainMap.commute_d, e]; exact r
 apply ((comparison U f).surjective_iff _).mpr
 intro y h; obtain ⟨x, v, rfl⟩ := surjective_on_degree U f h.1
 refine ⟨x, ⟨v, ?_⟩, ?_⟩
 · change (space U (bimoduleCone f)).d x = 0
   refine injective_on_degree U f _ _ ((space U (bimoduleCone f)).cx.d_mem v)
     ((space U (bimoduleCone f)).cx.component _).zero_mem ?_
   rw [CochainMap.commute_d, CochainMap.map_zero]; exact h.2
 simp

end HomComparison

end MappingCone

open _root_.OAI.CategoryTheory.DGCat.BimoduleHom.HomComplex
namespace HomotopyProjective
variable {A B : DGCategory} (P Q R : Bimodule A.toSemicategory B.toSemicategory)

lemma HProjective.quasi_postcomp (hP : HProjective P)
    (hQ : Q.Unital A.units B.units) (hR : R.Unital A.units B.units)
    (f : Bimodule.Map Q R) (q : ∀ i j, (f.f i j).QuasiIso) : (postcomp P f).QuasiIso := by
 have u := hP.acyclic_hom _ (MappingCone.cone_unital f hQ hR)
     (fun i j => (f.f i j).quasiIso_iff_acyclic_cone.mp (q i j))
 have k := MappingCone.HomComparison.quasi_comparison P f
 apply (postcomp P f).quasiIso_iff_acyclic_cone.mpr
 intro i; exact (Vanishing.vanishesAt_iff_of_quasi k i).1 (u i)

end HomotopyProjective

end

end OAI.CategoryTheory.DGCat.BimoduleHom
