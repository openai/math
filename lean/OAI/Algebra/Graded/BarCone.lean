import OAI.CategoryTheory.BigradedDG.BarMappingCone

/-!
For a map of right modules, the two-sided bar construction on its pointwise cone is isomorphic to
the cone of the induced bar map. The isomorphism on the shifted summand uses the parity of the bar
length.
-/

namespace OAI.Algebra.Graded.BarMap

noncomputable section

set_option maxHeartbeats 850000
open scoped Classical TensorProduct
open Function BigradedComplex OAI.CategoryTheory.BigradedDG

variable {D : Semicategory} (L : LeftModule D) {R Q V : RightModule D}

abbrev pairing (R : RightModule D) : BarData := ⟨D, R, L⟩

variable (f : ∀a, R.C a →ₗ[ℂ] Q.C a)

def layerMap (n : ℕ) : (pairing L R).layer n →ₗ[ℂ] (pairing L Q).layer n :=
  Coprod.casesL (fun a => Tensor.linear (X := R.C a) (Y := L.T n a)
      (((pairing L Q).pairLayer n a).e.comp (f a)))

theorem layerMap_tmul (n : ℕ) (a : D.Obj) (z : R.C a) (k : L.T n a) :
    layerMap L f n (((pairing L R).pairLayer n a).e z k) = ((pairing L Q).pairLayer n a).e
      (f a z) k := by
  change Coprod.casesL _ (Coprod.put (fun b => tensor (R.C b) (L.T n b)) a ((product _ _).e z k)) =
    _
  rw [Coprod.casesL_put, Tensor.linear_prod]
  rfl

variable (act : ∀ {a b} (z : R.C b) (x : D.homComplex a b), f a ((R.act a b).e z x) =
    (Q.act a b).e (f b z) x)

include act in
theorem map_firstFace (n : ℕ) (b : D.Obj) (z : R.C b) (k : L.T (n+1) b) :
    layerMap L f n (((pairing L R).first n b).e z k)=((pairing L Q).first n b).e (f b z) k := by
  induction k using L.cons_induction with
  | _zero => simp
  | _add u v hu hv => simp only [map_add,hu,hv]
  | _cons a x k => rw [BarData.first_cons,layerMap_tmul,BarData.first_cons,act]

include act in
theorem map_faceSum (n : ℕ) (x : (pairing L R).layer (n+1)) :
    layerMap L f n ((pairing L R).faceSum n x) = (pairing L Q).faceSum n
      (layerMap L f (n+1) x) := by
  induction x using (pairing L R).layer_induction with
  | _zero => simp
  | _add a b ha hb => simp only [CochainMap.map_add,map_add,ha,hb]
  | _box b z k => rw [BarData.face_pairLayer,map_sub,map_firstFace L f act,layerMap_tmul,layerMap_tmul,BarData.face_pairLayer]

def barMap : (pairing L R).bar →ₗ[ℂ] (pairing L Q).bar :=
  (pairing L R).lengthComplex.caseL (fun n => ((pairing L Q).inc n).comp (layerMap L f n))

theorem barMap_inclusion (n : ℕ) (x : (pairing L R).layer n) :
    barMap L f ((pairing L R).inc n x) = (pairing L Q).inc n (layerMap L f n x) := by
  change (pairing L R).lengthComplex.caseL _ ((pairing L R).lengthComplex.inc n x) = _
  erw [DoubleComplex.caseL_inc]
  rfl

end

end OAI.Algebra.Graded.BarMap

namespace OAI.Algebra.Graded.BarCone

noncomputable section

set_option maxRecDepth 13500
set_option maxHeartbeats 1300000
open scoped Classical TensorProduct
open Function BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.BarMap (pairing layerMap layerMap_tmul map_faceSum)

variable {D : Semicategory} {R S : RightModule D} (f : RightModule.Morphism R S) (L : LeftModule D)

abbrev pointwiseCone := f.cone

abbrev fst (a : D.Obj) : (pointwiseCone f).C a →ₗ[ℂ] R.C a := LinearMap.fst ℂ _ _

abbrev snd (a : D.Obj) : (pointwiseCone f).C a →ₗ[ℂ] S.C a := LinearMap.snd ℂ _ _

abbrev inl (a : D.Obj) : R.C a →ₗ[ℂ] (pointwiseCone f).C a := LinearMap.inl ℂ _ _

abbrev inr (a : D.Obj) : S.C a →ₗ[ℂ] (pointwiseCone f).C a := LinearMap.inr ℂ _ _

abbrev sourceBar := pairing L R

abbrev targetBar := pairing L S

abbrev coneBar := pairing L (pointwiseCone f)

abbrev fstLayer (n : ℕ) := BarMap.layerMap L (fst f) n

abbrev sndLayer (n : ℕ) := BarMap.layerMap L (snd f) n

abbrev inlLayer (n : ℕ) := BarMap.layerMap L (inl f) n

abbrev inrLayer (n : ℕ) := BarMap.layerMap L (inr f) n

abbrev layerMap (n : ℕ) := BarMap.layerMap L (fun a => (f.hom a).map) n

theorem fstLayer_tmul (n : ℕ) (a : D.Obj) (z : (pointwiseCone f).C a) (k : L.T n a) :
    fstLayer f L n (((coneBar f L).pairLayer n a).e z k) = ((sourceBar (R := R) L).pairLayer n a).e
      (fst f a z) k :=
  BarMap.layerMap_tmul L (R := pointwiseCone f) (Q := R) (fst f) n a z k

theorem sndLayer_tmul (n : ℕ) (a : D.Obj) (z : (pointwiseCone f).C a) (k : L.T n a) :
    sndLayer f L n (((coneBar f L).pairLayer n a).e z k) = ((targetBar (S := S) L).pairLayer n a).e
      (snd f a z) k :=
  BarMap.layerMap_tmul L (R := pointwiseCone f) (Q := S) (snd f) n a z k

theorem inlLayer_tmul (n : ℕ) (a : D.Obj) (z : R.C a) (k : L.T n a) :
    inlLayer f L n (((sourceBar (R := R) L).pairLayer n a).e z k) = ((coneBar f L).pairLayer n a).e
      (inl f a z) k :=
  BarMap.layerMap_tmul L (R := R) (Q := pointwiseCone f) (inl f) n a z k

theorem inrLayer_tmul (n : ℕ) (a : D.Obj) (z : S.C a) (k : L.T n a) :
    inrLayer f L n (((targetBar (S := S) L).pairLayer n a).e z k) = ((coneBar f L).pairLayer n a).e
      (inr f a z) k :=
  BarMap.layerMap_tmul L (R := S) (Q := pointwiseCone f) (inr f) n a z k

theorem layerMap_tmul (n : ℕ) (a : D.Obj) (z : R.C a) (k : L.T n a) :
    BarCone.layerMap f L n (((sourceBar (R := R) L).pairLayer n a).e z k) =
      ((targetBar (S := S) L).pairLayer n a).e (f.hom a z) k :=
  BarMap.layerMap_tmul L (R := R) (Q := S) (fun a => (f.hom a).map) n a z k

private theorem fst_parity (a : D.Obj) (z : (pointwiseCone f).C a) :
    fst f a (((pointwiseCone f).C a).parity z)=-(R.C a).parity (fst f a z) := by
  induction z using ((pointwiseCone f).C a).cx.toGrading.induction with
  | A x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,neg_add]
  | H i x hx =>
    rw [Cochain.parity_G _ hx, map_smul]
    change sign ℂ i • x.1 = -(R.C a).parity x.1
    rw [Cochain.parity_G _ ((f.hom a).mem_cone_component.mp hx).1, sign_add, sign_step, mul_neg_one,
        neg_smul, neg_neg]

private theorem snd_parity (a : D.Obj) (z : (pointwiseCone f).C a) :
    snd f a (((pointwiseCone f).C a).parity z) = (S.C a).parity (snd f a z) := by
  induction z using ((pointwiseCone f).C a).cx.toGrading.induction with
  | A x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | H i x hx =>
    rw [Cochain.parity_G _ hx, map_smul]
    change sign ℂ i • x.2 = (S.C a).parity x.2
    rw [Cochain.parity_G _ ((f.hom a).mem_cone_component.mp hx).2]

theorem inl_fst_add_inr_snd (n : ℕ) (y : (coneBar f L).layer n) :
    inlLayer f L n (fstLayer f L n y)+inrLayer f L n (sndLayer f L n y) = y := by
  induction y using (coneBar f L).layer_induction with
  | _zero => simp only [map_zero,add_zero]
  | _add a b ha hb => simp only [map_add]; rw [add_add_add_comm,ha,hb]
  | _box a z k =>
    rw [fstLayer_tmul, sndLayer_tmul, inlLayer_tmul, inrLayer_tmul]
    have split : inl f a (fst f a z)+inr f a (snd f a z) = z :=
      Prod.ext (add_zero _) (zero_add _)
    exact (map_add (((coneBar f L).pairLayer n a).e.flip k) _ _).symm.trans
      (congrArg (fun v => ((coneBar f L).pairLayer n a).e v k) split)

theorem fst_differential (n : ℕ) (y : (coneBar f L).layer n) :
    fstLayer f L n (((coneBar f L).layer n).d y)=-((sourceBar (R := R) L).layer n).d
      (fstLayer f L n y) := by
  induction y using (coneBar f L).layer_induction with
  | _zero => simp only [map_zero,neg_zero]
  | _add a b ha hb => simp only [map_add,neg_add,ha,hb]
  | _box a z k =>
    rw [Pairing.deriv, map_add]
    rw [fstLayer_tmul, fstLayer_tmul, fstLayer_tmul, Pairing.deriv, fst_parity]
    have dh : fst f a (((pointwiseCone f).C a).d z)=-(R.C a).d (fst f a z) := rfl
    rw [dh]
    change (((sourceBar (R := R) L).pairLayer n a).e.flip k) (-((R.C a).d (fst f a z)))+
      (((sourceBar (R := R) L).pairLayer n a).e.flip ((L.T n a).d k)) (-((R.C a).parity (fst f a z))) = _
    rw [map_neg, map_neg, neg_add]
    rfl

theorem snd_differential (n : ℕ) (y : (coneBar f L).layer n) :
    sndLayer f L n (((coneBar f L).layer n).d y) = BarCone.layerMap f L n (fstLayer f L n y)+
      ((targetBar (S := S) L).layer n).d (sndLayer f L n y) := by
  induction y using (coneBar f L).layer_induction with
  | _zero => simp only [map_zero,add_zero]
  | _add a b ha hb => simp only [map_add,ha,hb]; abel
  | _box a z k =>
    rw [Pairing.deriv, map_add]
    rw [sndLayer_tmul, sndLayer_tmul, fstLayer_tmul, BarCone.layerMap_tmul, sndLayer_tmul,
        Pairing.deriv, snd_parity]
    have dh :
        snd f a (((pointwiseCone f).C a).d z) = f.hom a (fst f a z)+(S.C a).d (snd f a z) := rfl
    rw [dh]
    change (((targetBar (S := S) L).pairLayer n a).e.flip k) ((f.hom a) (fst f a z)+(S.C a).d
        (snd f a z))+_ = _
    rw [map_add, add_assoc]
    rfl

theorem projections_faceSum (n : ℕ) (y : (coneBar f L).layer (n+1)) :
    fstLayer f L n ((coneBar f L).faceSum n y) = (sourceBar (R := R) L).faceSum n
      (fstLayer f L (n+1) y) ∧
    sndLayer f L n ((coneBar f L).faceSum n y) = (targetBar (S := S) L).faceSum n
      (sndLayer f L (n+1) y) :=
  ⟨map_faceSum L (fst f) (fun _ _ => rfl) n y, map_faceSum L (snd f) (fun _ _ => rfl) n y⟩

end

end OAI.Algebra.Graded.BarCone

namespace OAI.Algebra.Graded.BarConeComparison

noncomputable section

set_option maxRecDepth 14500
set_option maxHeartbeats 1750000
open scoped Classical TensorProduct
open Function BigradedComplex OAI.CategoryTheory.BigradedDG
open BarMap (pairing layerMap layerMap_tmul)
open BarCone (fst snd fstLayer sndLayer fst_differential snd_differential projections_faceSum)

variable {D : Semicategory} {R S : RightModule D} (f : RightModule.Morphism R S) (L : LeftModule D)
local notation "X" => R.barData L
local notation "Y" => S.barData L
local notation "Z" => f.cone.barData L
local notation "W" => f.barMap L
abbrev mappingCone := Cochain.bundle (f.barMap L).onBar.cone

private theorem barMap_tail_eq_self (n : ℕ) (a : D.Obj) (k : L.T n a) : (W).T n a k = k := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    induction k using L.cons_induction with
    | _zero => exact ((W).T _ a).map_zero
    | _add x y hx hy => exact (((W).T _ a).map_add x y).trans (congrArg₂ (·+·) hx hy)
    | _cons b x k => exact ((W).T_cons n b a x k).trans (congrArg _ (ih b k))

private theorem barMap_layer (n : ℕ) (v : (X).layer n) :
    (W).layer n v = BarCone.layerMap f L n v := by
  induction v using (X).layer_induction with
  | _zero => exact ((W).layer n).map_zero.trans (map_zero _).symm
  | _add x y hx hy => exact (((W).layer n).map_add x y).trans ((congrArg₂ (·+·) hx hy).trans (map_add _ _ _).symm)
  | _box a z k =>
    let emit : L.T n a→ₗ[ℂ](Y).layer n := ((Y).pairLayer n a).e ((f.hom a) z)
    have quoted := BarMap.layerMap_tmul L (R := R) (Q := S) (fun b => (f.hom b).map) n a z k
    exact ((W).layer_box n a z k).trans ((congrArg emit (barMap_tail_eq_self f L n a k)).trans
        quoted.symm)

private theorem layerMap_mem_grade {P Q : RightModule D} (g : ∀a, P.C a→ₗ[ℂ]Q.C a) (d : Degree)
    (local_ : ∀a i x, x ∈ (P.C a).G i → g a x ∈ (Q.C a).G (i+d))
    (n : ℕ) {i : Degree} {v : (pairing L P).layer n} (hv : v ∈ ((pairing L P).layer n).G i) :
    BarMap.layerMap L g n v ∈ ((pairing L Q).layer n).G (i+d) := by
  let src (a : D.Obj) := tensor (P.C a) (L.T n a)
  let G := ((pairing L Q).layer n).G (i+d)
  let bill : coprod src→ₗ[ℂ](pairing L Q).layer n := BarMap.layerMap L g n
  refine Coprod.on_degree (A := src) (p := fun x => bill x ∈ G)
    ((map_zero bill).symm ▸ G.zero_mem) ?_
    (fun x y px py => (map_add bill x y).symm ▸ G.add_mem px py) hv
  intro a x hx
  let arm : src a→ₗ[ℂ](pairing L Q).layer n := bill.comp (Coprod.put src a).map
  refine Tensor.on_degree (P.C a) (L.T n a) (i := i) (fun y => arm y ∈ G)
    ((map_zero arm).symm ▸ G.zero_mem) ?_
    (fun x y px py => (map_add arm x y).symm ▸ G.add_mem px py) hx
  intro r s eq x h y hy
  change BarMap.layerMap L g n (((pairing L P).pairLayer n a).e x y) ∈ ((pairing L Q).layer n).G
    (i+d)
  rw [BarMap.layerMap_tmul]
  exact (show r+d+s = i+d by rw [eq];abel) ▸ ((pairing L Q).pairLayer n a).deg (local_ a r x h) hy

abbrev comparisonLayer (n : ℕ) : (Z).layer n→ₗ[ℂ]mappingCone f L :=
  (((-1 : ℂ)^n) • (((X).inc n).comp (fstLayer f L n))).prod (((Y).inc n).comp (sndLayer f L n))

private theorem comparisonLayer_mem_grade (n : ℕ) {i : Degree} {x : (Z).layer n}
    (h : x ∈ ((Z).layer n).G i) :
    comparisonLayer f L n x ∈ (mappingCone f L).G (i+DoubleComplex.degreeShift n) := by
  apply (W).onBar.mem_cone_component.mpr
  constructor
  · apply ((X).bar.G ((i+DoubleComplex.degreeShift n)+step)).smul_mem
    have g :=
      layerMap_mem_grade L (fst f) step (fun a _ _ h => (f.hom a).mem_cone_component.mp h |>.1) n h
    exact (show i+step+DoubleComplex.degreeShift n = i+DoubleComplex.degreeShift n+step by abel) ▸
      (X).lengthComplex.inc_G g
  have g :=
    layerMap_mem_grade L (snd f) 0 (fun a i _ h => (add_zero i).symm ▸
        ((f.hom a).mem_cone_component.mp h).2) n h
  exact (Y).lengthComplex.inc_G ((add_zero i) ▸ g)

private theorem comparisonLayer_differential_zero (v : (Z).layer 0) :
    (mappingCone f L).d (comparisonLayer f L 0 v) = comparisonLayer f L 0 (((Z).layer 0).d v) := by
  apply Prod.ext
  · change -(X).bar.d ((-1 : ℂ)^0 • (X).inc 0 (fstLayer f L 0 v)) = (-1 : ℂ)^0 • (X).inc 0 _
    rw [pow_zero, one_smul, one_smul, (X).d_inc_zero, fst_differential, map_neg]
  change (W).onBar ((-1 : ℂ)^0 • (X).inc 0 (fstLayer f L 0 v))+(Y).bar.d
    ((Y).inc 0 (sndLayer f L 0 v)) = (Y).inc 0 _
  rw [pow_zero, one_smul, (W).onBar_inc, barMap_layer, (Y).d_inc_zero, snd_differential, map_add]

private theorem comparisonLayer_differential_succ (n : ℕ) (v : (Z).layer (n+1)) :
    (mappingCone f L).d (comparisonLayer f L (n+1) v) =
    comparisonLayer f L n ((Z).faceSum n v)+(-1 : ℂ)^(n+1) • comparisonLayer f L (n+1)
      (((Z).layer (n+1)).d v) := by
  obtain ⟨front, rear⟩ := projections_faceSum f L n v
  have reflect : (-1 : ℂ)^(n+1) = -((-1 : ℂ)^n) := (pow_succ _ _).trans (mul_neg_one _)
  apply Prod.ext
  · change -(X).bar.d ((-1 : ℂ)^(n+1) • (X).inc (n+1) (fstLayer f L (n+1) v)) =
      (-1 : ℂ)^n • (X).inc n (fstLayer f L n ((Z).faceSum n v))+
      (-1 : ℂ)^(n+1) • ((-1 : ℂ)^(n+1) • (X).inc (n+1) (fstLayer f L (n+1) (((Z).layer (n+1)).d v)))
    rw [map_smul, (X).d_inc_succ, smul_add, neg_add, front, fst_differential, map_neg, smul_neg,
        smul_neg, reflect, neg_smul, neg_neg]
  change (W).onBar ((-1 : ℂ)^(n+1) • (X).inc (n+1) (fstLayer f L (n+1) v))+
    (Y).bar.d ((Y).inc (n+1) (sndLayer f L (n+1) v)) =
    (Y).inc n (sndLayer f L n ((Z).faceSum n v))+
    (-1 : ℂ)^(n+1) • (Y).inc (n+1) (sndLayer f L (n+1) (((Z).layer (n+1)).d v))
  rw [(W).onBar.map_smul, (W).onBar_inc, barMap_layer, (Y).d_inc_succ, rear, snd_differential,
      map_add, smul_add]
  abel

def comparison : Hom (Z).bar (mappingCone f L) :=
  (Z).lengthComplex.outer (comparisonLayer f L) (@comparisonLayer_mem_grade _ _ _ f L)
    (comparisonLayer_differential_zero f L) (comparisonLayer_differential_succ f L)

theorem comparison_inclusion (n : ℕ) (v : (Z).layer n) :
    comparison f L ((Z).inc n v) = comparisonLayer f L n v :=
  (Z).lengthComplex.outer_inc _ _ _ _ _ _

end

end OAI.Algebra.Graded.BarConeComparison

namespace OAI.Algebra.Graded.BarConeIso

noncomputable section

set_option maxRecDepth 13000
set_option maxHeartbeats 1750000
open scoped Classical TensorProduct
open Function BigradedComplex OAI.CategoryTheory.BigradedDG
open BarMap (pairing layerMap_tmul)
open BarCone (fstLayer sndLayer inlLayer inrLayer inlLayer_tmul inrLayer_tmul inl_fst_add_inr_snd)
open BarCone (fstLayer_tmul sndLayer_tmul)
open BarConeComparison (comparison comparison_inclusion comparisonLayer mappingCone)

variable {D : Semicategory} {R S : RightModule D} (f : RightModule.Morphism R S) (L : LeftModule D)
local notation "X" => R.barData L
local notation "Y" => S.barData L
local notation "Z" => f.cone.barData L

private theorem projections_inl (n : ℕ) (x : (X).layer n) :
    fstLayer f L n (inlLayer f L n x) = x ∧ sndLayer f L n (inlLayer f L n x) = 0 := by
  induction x using (X).layer_induction with
  | _zero => simp only [map_zero,and_self]
  | _add x y hx hy => simp only [map_add,hx.1,hx.2,hy.1,hy.2,add_zero,and_self]
  | _box a z k =>
    rw [inlLayer_tmul, fstLayer_tmul, sndLayer_tmul]
    exact ⟨rfl, map_zero ((((Y).pairLayer n a).e).flip k)⟩

private theorem projections_inr (n : ℕ) (y : (Y).layer n) :
    fstLayer f L n (inrLayer f L n y) = 0 ∧ sndLayer f L n (inrLayer f L n y) = y := by
  induction y using (Y).layer_induction with
  | _zero => simp only [map_zero,and_self]
  | _add x y hx hy => simp only [map_add,hx.1,hx.2,hy.1,hy.2,add_zero,and_self]
  | _box a z k =>
    rw [inrLayer_tmul, fstLayer_tmul, sndLayer_tmul]
    exact ⟨map_zero ((((X).pairLayer n a).e).flip k), rfl⟩

abbrev inl := (X).lengthComplex.caseL (fun n => ((-1 : ℂ)^n) • (((Z).inc n).comp (inlLayer f L n)))

abbrev inr := (Y).lengthComplex.caseL (fun n => ((Z).inc n).comp (inrLayer f L n))

abbrev inverseMap : mappingCone f L→ₗ[ℂ](Z).bar := (BarConeIso.inl f L).coprod (BarConeIso.inr f L)

private theorem parity_sq (n : ℕ) : (-1 : ℂ)^n*(-1 : ℂ)^n = 1 := by rw [←mul_pow];norm_num

private theorem inl_inclusion (n : ℕ) (v : (X).layer n) :
    BarConeIso.inl f L ((X).inc n v) = (-1 : ℂ)^n • (Z).inc n (inlLayer f L n v) :=
      (X).lengthComplex.caseL_inc _ _ _

private theorem inr_inclusion (n : ℕ) (v : (Y).layer n) :
    BarConeIso.inr f L ((Y).inc n v) = (Z).inc n (inrLayer f L n v) :=
      (Y).lengthComplex.caseL_inc _ _ _

private theorem comparison_inl (x : (X).bar) : comparison f L (BarConeIso.inl f L x) = (x, 0) := by
  induction x using (X).lengthComplex.induction with
  | _zero => rw [map_zero,CochainMap.map_zero]; rfl
  | _add a b ha hb => rw [map_add,CochainMap.map_add,ha,hb];exact Prod.ext rfl (zero_add 0)
  | _inc n x =>
    change comparison f L (BarConeIso.inl f L ((X).inc n x)) = ((X).inc n x, 0)
    rw [inl_inclusion f L n x, CochainMap.map_smul, comparison_inclusion f L n (inlLayer f L n x)]
    obtain ⟨a, b⟩ := projections_inl f L n x
    apply Prod.ext
    · change (-1 : ℂ)^n • ((-1 : ℂ)^n • (X).inc n _) = _
      rw [a, smul_smul, parity_sq, one_smul]
    change (-1 : ℂ)^n • (Y).inc n _ = 0
    rw [b, map_zero, smul_zero]

private theorem comparison_inr (x : (Y).bar) : comparison f L (BarConeIso.inr f L x) = (0, x) := by
  induction x using (Y).lengthComplex.induction with
  | _zero => rw [map_zero,CochainMap.map_zero];rfl
  | _add a b ha hb => rw [map_add,CochainMap.map_add,ha,hb];exact Prod.ext (zero_add 0) rfl
  | _inc n x =>
    change comparison f L (BarConeIso.inr f L ((Y).inc n x)) = (0, (Y).inc n x)
    rw [inr_inclusion f L n x, comparison_inclusion f L n (inrLayer f L n x)]
    obtain ⟨a, b⟩ := projections_inr f L n x
    apply Prod.ext
    · change (-1 : ℂ)^n • (X).inc n _ = 0
      rw [a, map_zero, smul_zero]
    exact congrArg ((Y).inc n) b

theorem comparison_inverse (y : mappingCone f L) : comparison f L (inverseMap f L y) = y := by
  change comparison f L (BarConeIso.inl f L y.1+BarConeIso.inr f L y.2) = y
  rw [CochainMap.map_add, comparison_inl, comparison_inr]
  exact Prod.ext (add_zero _) (zero_add _)

theorem inverse_comparison (v : (Z).bar) : inverseMap f L (comparison f L v) = v := by
  induction v using (Z).lengthComplex.induction with
  | _zero => exact (congrArg (inverseMap f L) (comparison f L).map_zero).trans (map_zero (inverseMap f L))
  | _add a b ha hb =>
    exact (congrArg (inverseMap f L) ((comparison f L).map_add a b)).trans
      (((inverseMap f L).map_add _ _).trans (congrArg₂ (·+·) ha hb))
  | _inc n v =>
    change inverseMap f L (comparison f L ((Z).inc n v)) = (Z).inc n v
    rw [comparison_inclusion f L n v]
    change BarConeIso.inl f L ((-1 : ℂ)^n • (X).inc n (fstLayer f L n v))+
      BarConeIso.inr f L ((Y).inc n (sndLayer f L n v)) = (Z).inc n v
    let x := fstLayer f L n v
    let y := sndLayer f L n v
    let s : ℂ := (-1 : ℂ)^n
    have first : BarConeIso.inl f L (s • (X).inc n x)=(Z).inc n (inlLayer f L n x) :=
      ((BarConeIso.inl f L).map_smul s ((X).inc n x)).trans
        ((congrArg (s • ·) (inl_inclusion f L n x)).trans
          ((smul_smul s s _).trans ((congrArg (fun t : ℂ => t • (Z).inc n (inlLayer f L n x))
            (parity_sq n)).trans (one_smul ℂ _))))
    exact (congrArg₂ (·+·) first (inr_inclusion f L n y)).trans
      ((((Z).inc n).map_add (inlLayer f L n x) (inrLayer f L n y)).symm.trans
        (congrArg ((Z).inc n) (inl_fst_add_inr_snd f L n v)))

def inverseHom : Hom (mappingCone f L) (Z).bar where
  map := inverseMap f L
  comm x := by
    apply Function.LeftInverse.injective (inverse_comparison f L)
    exact (comparison_inverse f L _).trans (((comparison f L).comm _).trans
        (congrArg (mappingCone f L).d (comparison_inverse f L x))).symm
  preservesDegree i x hx := by
    apply (Z).bar.cx.mem_component.mpr
    apply Function.LeftInverse.injective (inverse_comparison f L)
    exact (hom_proj (comparison f L) i _).trans ((congrArg ((mappingCone f L).cx.proj i)
          (comparison_inverse f L x)).trans
      (((mappingCone f L).cx.mem_component.mp hx).trans (comparison_inverse f L x).symm))

def barConeIso : Iso (Z).bar.cx (mappingCone f L).cx :=
  ⟨comparison f L, inverseHom f L, inverse_comparison f L, comparison_inverse f L⟩

end

end OAI.Algebra.Graded.BarConeIso
