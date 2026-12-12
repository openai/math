import OAI.CategoryTheory.BigradedDG.Bar

/-!
Balanced pairings augment the two-sided bar complex. Resolving the left module identifies this bar
with a strict coend.
-/

/-! ## Strict balanced tensor universal property -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable (M : BarData)

/-- Strict (chain level) balance, in tensor order. -/
def Balanced {X : Type} [AddCommGroup X] [Module ℂ X]
    (b : ∀ a, M.R.C a →ₗ[ℂ] M.L.C a →ₗ[ℂ] X) : Prop :=
  ∀ {a c} z x w,
    b a ((M.R.act a c).e z x) w = b c z ((M.L.act a c).e x w)

/-- Chain-level balanced pairing. -/
structure CoendPair (X : Cochain) where
  p : ∀ a, Pairing (M.R.C a) (M.L.C a) X
  is_balanced : Balanced M (fun a => (p a).e)

variable {M} {X Y : Cochain}

namespace CoendPair
variable (p : CoendPair M X)

def Universal : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] (b : ∀ a, M.R.C a →ₗ[ℂ] M.L.C a →ₗ[ℂ] E),
  Balanced M b → ∃! f : X →ₗ[ℂ] E, ∀ a x y, f ((p.p a).e x y) = b a x y

variable {E : Type} [AddCommGroup E] [Module ℂ E]

def send (f : X →ₗ[ℂ] E) (a) : M.R.C a →ₗ[ℂ] M.L.C a →ₗ[ℂ] E :=
  (p.p a).e.compr₂ f

lemma send_balanced (f : X →ₗ[ℂ] E) : Balanced M (p.send f) :=
  fun z x w => congrArg f (p.is_balanced z x w)

namespace Universal
variable {p}

lemma ext (h : p.Universal) {f g : X →ₗ[ℂ] E}
    (e : ∀ a x y, f ((p.p a).e x y) = g ((p.p a).e x y)) : f = g :=
  (h _ _ (p.send_balanced g)).unique e (fun _ _ _ => rfl)

lemma ext_hom (h : p.Universal) {f g : Hom X Y}
    (e : ∀ a x y, f ((p.p a).e x y) = g ((p.p a).e x y)) : f = g :=
  CochainMap.eq_of_apply_eq fun t => DFunLike.congr_fun (h.ext (f := f.map) (g := g.map) e) t

lemma projective (h : p.Universal) (r : CoendPair M Y) :
    ∃ f : Hom X Y, ∀ a x y, f ((p.p a).e x y) = (r.p a).e x y := by
  obtain ⟨f, e, _⟩ := h _ _ r.is_balanced
  change ∀ a x y, f ((p.p a).e x y) = (r.p a).e x y at e
  have hd : f.comp X.d = Y.d.comp f :=
    h.ext fun a x y => by rw [LinearMap.comp_apply,LinearMap.comp_apply,e,Pairing.deriv,
      map_add, e, e, Pairing.deriv]
  have hg (i) : f.comp (X.cx.proj i) = (Y.cx.proj i).comp f := by
    apply h.ext
    intro a x y
    induction x using (M.R.C a).cx.toGrading.induction with
    | A u v hu hv => rw [map_add, LinearMap.add_apply,map_add,map_add,hu,hv]
    | H j x hx =>
      induction y using (M.L.C a).cx.toGrading.induction with
      | A u v hu hv => rw [map_add,map_add,map_add,hu,hv]
      | H l y hy =>
        rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
        by_cases k : i = j+l
        · subst i; rw [X.cx.mem_component.mp ((p.p a).deg hx hy),
            Y.cx.mem_component.mp ((r.p a).deg hx hy), e]
        · rw [X.cx.proj_eq_zero_of_ne k ((p.p a).deg hx hy),
            Y.cx.proj_eq_zero_of_ne k ((r.p a).deg hx hy), map_zero]

  refine ⟨⟨f, ?_, fun x => DFunLike.congr_fun hd x⟩, e⟩
  intro i x hx
  have hh := DFunLike.congr_fun (hg i) x
  rw [LinearMap.comp_apply, X.cx.mem_component.mp hx] at hh
  exact Y.cx.mem_component.mpr hh.symm

/-- Lift out of the coend. Preserves grading and differential. -/
def desc (h : p.Universal) (r : CoendPair M Y) : Hom X Y :=
  (h.projective r).choose

@[simp] lemma desc_pair (h : p.Universal) (r : CoendPair M Y) (a x y) :
    h.desc r ((p.p a).e x y) = (r.p a).e x y := (h.projective r).choose_spec ..

variable {r : CoendPair M Y}

lemma desc_desc (h : p.Universal) (k : r.Universal) : ∀ x, k.desc p (h.desc r x) = x := by
  have e : (k.desc p).comp (h.desc r) = X.id := h.ext_hom (by simp [Cochain.id])
  exact DFunLike.congr_fun e

lemma desc_quasi (h : p.Universal) (k : r.Universal) : (h.desc r).QuasiIso := by
  intro i
  have one : ∀ {M : BarData} {X Y : Cochain} {p : CoendPair M X} {r : CoendPair M Y}
      (h : p.Universal) (k : r.Universal),
      Function.LeftInverse ((k.desc p).cohomologyMap i) ((h.desc r).cohomologyMap i) := by
    intro M X Y p r h k
    have e : (k.desc p).comp (h.desc r) = X.id := CochainMap.eq_of_apply_eq (h.desc_desc k)
    intro x
    rw [← LinearMap.comp_apply, ← CochainMap.cohomologyMap_comp, e]
    simp [Cochain.id]
  exact ⟨(one h k).injective, (one k h).surjective⟩

end Universal

end CoendPair

end

end OAI.CategoryTheory.BigradedDG

/-! ## Projection out of the full bar using strictly balanced comparisons -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace CoendPair
variable {M : BarData} {X : Cochain} (p : CoendPair M X)

def lengthZero : Hom (M.layer 0) X := M.cases (n := 0) p.p

lemma lengthZero_box (b z x) : p.lengthZero ((M.pairLayer 0 b).e z x) = (p.p b).e z x :=
  M.cases_pairLayer (n := 0) p.p b z x

lemma sign_cancel (t : M.layer 1) : p.lengthZero (M.faceSum 0 t) = 0 := by

  refine M.layer_induction (n := 0+1) (fun t => p.lengthZero (M.faceSum 0 t) = 0)
    (by simp) (fun b z k => ?_) (by intros; simp [*]) t
  induction k using M.L.cons_induction with
  | _zero => simp
  | _add => simp [*]
  | _cons a f w =>
    rw [M.face_pairLayer, M.first_cons, CochainMap.map_sub, p.lengthZero_box, p.lengthZero_box,
        M.L.τ_zero]
    exact sub_eq_zero.mpr (p.is_balanced z f w)

/-- Standard augmentation, nonzero only at length zero. -/
def augment : Hom M.bar X :=
  M.lengthComplex.augment p.lengthZero p.sign_cancel

@[simp] lemma augment_zero (t) : p.augment (M.inc 0 t) = p.lengthZero t :=
  M.lengthComplex.augment_inc ..

@[simp] lemma augment_plus (n t) : p.augment (M.inc (n+1) t) = 0 :=
  M.lengthComplex.augment_inc ..

@[simp] lemma augment_at0 (a z w) :
    p.augment ((M.at0 a).e z w) = (p.p a).e z w :=
  (p.augment_zero _).trans (p.lengthZero_box a z w)

end CoendPair

end

end OAI.CategoryTheory.BigradedDG

/-!
## The bar is the coend against the one-sided bar replacement

For unital categories and unital modules.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

namespace BarData
variable (M : BarData)

def resolveLeft : BarData := ⟨M.D, M.R, M.L.resolve⟩

open DoubleComplex

def combine (b) : Act (M.R.C b) (M.L.leftLevels b) M.lengthComplex where
  p n := M.first n b
  horz n x t := M.face_first n b x t

def intoBar : CoendPair M.resolveLeft M.bar where
  p b := (M.combine b).total
  is_balanced := @fun a b z f k =>
    ((M.L.action a b).compose (M.combine b) (M.combine a) (M.R.act a b)
      (fun n => M.first_act n) z f k).symm

def beta (b) : Pairing (M.R.C b) (M.L.resolve.C b) M.bar := M.intoBar.p b

lemma beta_insert {a i z} (hz : z ∈ (M.R.C a).G i) (n t) :
    (M.beta a).e z (M.L.insert n a t) = braid i n • M.inc n ((M.first n a).e z t) :=
  (M.combine a).use_total hz ..

lemma beta_balanced {a b} (z f w) :
    (M.beta a).e ((M.R.act a b).e z f) w = (M.beta b).e z ((M.L.resolve.act a b).e f w) :=
  M.intoBar.is_balanced z f w

variable {X : Cochain} (r : CoendPair M X)

lemma aug_beta (a z k) :
    r.augment ((M.beta a).e z k) = (r.p a).e z (M.L.augmentation a k) := by
  induction k using M.L.resolve_induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n y =>
    induction z using (M.R.C a).cx.toGrading.induction with
    | A => simp [*]
    | H i z hz =>
      rw [M.beta_insert hz, CochainMap.map_smul]
      cases n with
      | succ => rw [CoendPair.augment_plus,smul_zero,M.L.augmentation_plus,map_zero]
      | zero =>
        rw [braid_zero, one_smul, M.L.augmentation_zero, CoendPair.augment_zero]
        induction y using M.L.cons_induction with
        | _zero => rw [map_zero,CochainMap.map_zero,CochainMap.map_zero]; exact (map_zero _).symm
        | _add => simp only [map_add,CochainMap.map_add, *]; exact (map_add _ _ _).symm
        | _cons =>
          rw [M.first_cons, r.lengthZero_box, M.L.τ_zero]
          exact r.is_balanced ..

variable {E : Type} [AddCommGroup E] [Module ℂ E] (u : M.D.Units)
-- Formula for any strictly balanced pairing at the replacement.
def includeResolved (n a) : M.L.T n a →ₗ[ℂ] M.L.resolve.C a :=
  (M.L.insert n a).comp (M.L.insertUnit u n a).map

lemma insert_cons (n) {a b} {y i} (hy : y ∈ (M.D.homComplex a b).G i) (t) :
    M.L.insert n b ((M.L.cons n a b).e y t) =
      braid i n • (M.L.resolve.act a b).e y (M.includeResolved u n a t) := by
  change _ = _ • (M.L.resolve.act _ _).e y (M.L.insert n a ((M.L.cons n a a).e (u.u a) t))
  rw [M.L.act_insert hy, smul_smul, braid_sq, one_smul, LeftModule.act_cons, u.before]

lemma unit_pairLayer (un : M.R.Unital u) {a z i} (hz : z ∈ (M.R.C a).G i) (n t) :
    (M.beta a).e z (M.includeResolved u n a t) = braid i n • M.inc n ((M.pairLayer n a).e z t) := by
  change (M.beta a).e z (M.L.insert n a ((M.L.cons n a a).e (u.u a) t)) = _
  rw [M.beta_insert hz, M.first_cons, un]

-- Explicit lift on all generators.
variable (q : ∀ a, M.R.C a →ₗ[ℂ] M.L.resolve.C a →ₗ[ℂ] E)

def evalLayer (n a) : M.R.C a →ₗ[ℂ] M.L.T n a →ₗ[ℂ] E :=
  (M.R.C a).cx.sumMaps fun i => braid i n • ((q a).flip.comp (M.includeResolved u n a)).flip

def linear : M.bar →ₗ[ℂ] E :=
  M.lengthComplex.caseL fun n =>
    Coprod.casesL (A := fun a => tensor (M.R.C a) (M.L.T n a))
    (fun a => Tensor.linear (M.evalLayer u q n a))

lemma linear_pairLayer {i a z} (hz : z ∈ (M.R.C a).G i) (n t) :
    M.linear u q (M.inc n ((M.pairLayer n a).e z t)) =
      braid i n • q a z (M.includeResolved u n a t) := by
  unfold linear
  change M.lengthComplex.caseL _ (M.lengthComplex.inc _ _) = _
  erw [DoubleComplex.caseL_inc]
  let g := fun a => Tensor.linear (M.evalLayer u q n a)
  let v := ((product (M.R.C a) (M.L.T n a)).e z t)
  refine (Coprod.casesL_put (A := fun a => tensor (M.R.C a) (M.L.T n a)) g a v).trans ?_
  unfold g v
  rw [Tensor.linear_prod, evalLayer, Grading.sumMaps_apply _ hz]; rfl

lemma linear_unit (un : M.R.Unital u) (a z n t) :
    M.linear u q ((M.beta a).e z (M.includeResolved u n a t)) =
      q a z (M.includeResolved u n a t) := by
  induction z using (M.R.C a).cx.toGrading.induction with
  | A => simp [*]
  | H i z hz => rw [M.unit_pairLayer u un hz,map_smul,M.linear_pairLayer u q hz,smul_smul,braid_sq,one_smul]

lemma linear_pair (un : M.R.Unital u) (b : Balanced M.resolveLeft q) (a z k) :
    M.linear u q ((M.beta a).e z k) = q a z k := by
  induction k using M.L.resolve_induction with
  | _zero => simp
  | _add => simp [*]
  | _inc n y =>
    induction y using M.L.cons_induction with
    | _zero => simp
    | _add => simp [*]
    | _cons c f t =>
      induction f using (M.D.homComplex c a).cx.toGrading.induction with
      | A => simp [*]
      | H i f hf =>
        rw [M.insert_cons u n hf t, map_smul, map_smul, map_smul, ← M.beta_balanced,
            M.linear_unit u q un]
        exact congrArg _ (b ..)

lemma universal (un : M.R.Unital u) : M.intoBar.Universal := by
  intro E _ _ q b
  change ∀ a, M.R.C a →ₗ[ℂ] M.L.resolve.C a →ₗ[ℂ] E at q
  refine ⟨M.linear u q, M.linear_pair u q un b, fun f e => ?_⟩
  apply LinearMap.ext
  intro x
  change M.bar →ₗ[ℂ] E at f
  change ∀ a z k, f ((M.beta a).e z k) = q a z k at e
  refine M.lengthComplex.induction (fun x => f x = M.linear u q x) ?_ ?_ ?_ x
  · exact (map_zero f).trans (map_zero _).symm
  · intro n y
    change f (M.inc n y) = M.linear u q (M.inc n y)
    refine M.layer_induction (n := n)
      (fun y => f (M.inc n y) = M.linear u q (M.inc n y)) ?_ ?_ ?_ y
    · simp
    · intro a z t
      induction z using (M.R.C a).cx.toGrading.induction with
      | A => simp [*]
      | H i z hz =>
        have v := M.unit_pairLayer u un hz n t
        rw [M.linear_pairLayer u q hz, ← e, v, map_smul, smul_smul, braid_sq, one_smul]
    · intros; simp [*]
  · intro x y hx hy
    exact (map_add f x y).trans ((congrArg₂ (·+·) hx hy).trans (map_add _ x y).symm)

end BarData

end

end OAI.CategoryTheory.BigradedDG
