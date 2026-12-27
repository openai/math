module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Many
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiBlock

/-!
# Many blocks on Pads

Companion to `Sky.multi` (`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Many`) and
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Multi`.
Same conventions as `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MultiBlock`. Operands indexed by
a finite type ι; result on ι × α wires. Also magic tags
as for Sky. The packed version on bands: `Sky.multiBand`.

Here coherence, geometry, convergence of finite tensors.
Further API (view etc) later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open CAT Dance Multi
namespace World

variable {S : World} {I : Span}
variable {ι J K C α β : Type} [Finite α] [Finite β]

namespace Ambient

/-- Tensor many blocks, indexed by finite (possibly empty) ι. -/
def multi [Finite ι] (x : ι → S.Ambient I α) : S.Ambient I (ι × α) :=
  (S.ambientSystem I).power x

section
variable [Finite ι] [Finite J] [Finite K] (x : ι → S.Ambient I α)

lemma multi_unique [Unique ι] :
    (multi x).perm (Equiv.uniqueProd ..) = x default :=
  (S.ambientSystem I).power_unique x

lemma multi_one [Unique ι] :
    multi x = (x default).perm (Equiv.uniqueProd ..).symm :=
  (perm_eq_iff ..).mp (multi_unique x)

lemma multi_split (e : J ⊕ K ≃ ι) :
    (multi x).perm (weave e α).symm =
      (multi (fun j => x (e (.inl j)))).ten (multi (fun k => x (e (.inr k)))) :=
  (S.ambientSystem I).power_split x e

lemma multi_weave (e : J ⊕ K ≃ ι) :
    multi x =
      ((multi (fun j => x (e (.inl j)))).ten
        (multi (fun k => x (e (.inr k))))).perm (weave e α) :=
  (perm_eq_iff (weave e α).symm _ _).mp (multi_split x e)

end

lemma dist_sq_multi [f : Fintype ι] (x y : ι → S.Ambient I α) :
    dist (multi x) (multi y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  induction ι, f using fintype_split with
  | empty => rw [Subsingleton.elim (multi x) (multi y)]; simp
  | single => rw [multi_one x, multi_one y, dist_perm, Fintype.sum_unique]
  | split _ _ _ e hj hk =>
    rw [multi_weave x e, multi_weave y e, dist_perm, dist_sq_ten, hj, hk,
      ← e.sum_comp, Fintype.sum_sum_type]

lemma isometry_multi [Fintype ι] :
    Isometry (fun x : PiLp 2 (fun _ : ι => S.Ambient I α) => multi x.ofLp) :=
  isometry_of_dist_sq (fun _ _ => by rw [dist_sq_multi, pi_dist_sq])

@[fun_prop] lemma continuous_multi [Finite ι] :
    Continuous (multi : (ι → S.Ambient I α) → _) := by
  let := Fintype.ofFinite ι
  exact isometry_multi.continuous.comp (PiLp.continuous_toLp ..)

lemma dist_multi_const (ι : Type) [Finite ι] (x y : S.Ambient I α) :
    dist (multi (fun _ : ι => x)) (multi (fun _ => y)) = √(Nat.card ι) * dist x y := by
  let := Fintype.ofFinite ι
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_multi]
  simp [Nat.card_eq_fintype_card, mul_pow]

lemma multi_step (ι : Type) [f : Finite ι] (k : ℤ) :
    multi (fun _ : ι => S.step I α k) = S.step I _ k := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single => rw [multi_one, perm_step]
  | split _ _ _ e hj hk =>
    rw [multi_weave _ e, hj, hk, ten_step, perm_step]

end Ambient

namespace Pad

/-- Tensor many blocks, indexed by finite (possibly empty) ι. -/
def multi [Finite ι] (x : ι → S.Pad I α) : S.Pad I (ι × α) :=
  (S.padSystem I).power x

section
variable [Finite ι] [Finite J] [Finite K] (x : ι → S.Pad I α)

lemma multi_unique [Unique ι] :
    (multi x).perm (Equiv.uniqueProd ..) = x default :=
  (S.padSystem I).power_unique x

lemma multi_one [Unique ι] :
    multi x = (x default).perm (Equiv.uniqueProd ..).symm :=
  (perm_eq_iff ..).mp (multi_unique x)

lemma multi_split (e : J ⊕ K ≃ ι) :
    (multi x).perm (weave e α).symm =
      (multi (fun j => x (e (.inl j)))).ten (multi (fun k => x (e (.inr k)))) :=
  (S.padSystem I).power_split x e

lemma multi_weave (e : J ⊕ K ≃ ι) :
    multi x =
      ((multi (fun j => x (e (.inl j)))).ten
        (multi (fun k => x (e (.inr k))))).perm (weave e α) :=
  (perm_eq_iff (weave e α).symm _ _).mp (multi_split x e)

lemma multi_empty [IsEmpty ι] :
    (multi x).perm (Equiv.equivOfIsEmpty ..) = S.padUnit I :=
  Subsingleton.elim ..

lemma multi_reindex (e : J ≃ ι) :
    (multi x).perm (e.symm.prodCongr (.refl α)) = multi (fun j => x (e j)) :=
  (S.padSystem I).power_reindex x e

lemma multi_perm (e : ι → α ≃ β) :
    (multi x).perm (Equiv.prodCongrRight e) = multi (fun i => (x i).perm (e i)) :=
  (S.padSystem I).power_put x e

lemma multi_perm_const (e : α ≃ β) :
    (multi x).perm (Equiv.prodCongr (.refl ι) e) = multi (fun i => (x i).perm e) :=
  multi_perm x (fun _ => e)

lemma multi_ten (y : ι → S.Pad I β) :
    (multi (fun i => (x i).ten (y i))).perm (Equiv.prodSumDistrib ..) =
      (multi x).ten (multi y) :=
  (S.padSystem I).power_ten x y

lemma multi_curry (x : ι × J → S.Pad I α) :
    (multi x).perm (Equiv.prodAssoc ..) = multi (fun i => multi (fun j => x (i,j))) :=
  (S.padSystem I).power_curry x

end

/-! ### Tag trick for coherence with multi; compare Sky.tag

Labeling the axes by elements of C, we can encode Pad states in a
commutative monoid; tensor or multi becomes a product. To prove
coherence, use `apply Pad.tag_ext` then the lemmas below, reducing
the goal to tag combinatorics.
-/

def tag (x : S.Pad I α) (p : α → C) : (S.padSystem I).Token (output C) :=
  (S.padSystem I).tagOut x p

lemma tag_ext {x y : S.Pad I α} (h : x.tag (fun a => a) = y.tag (fun a => a)) : x = y :=
  (S.padSystem I).tagOut_ext h

lemma tag_perm (e : α ≃ β) (x : S.Pad I α) (p : β → C) :
    (x.perm e).tag p = x.tag (fun a => p (e a)) :=
  (S.padSystem I).tagOut_put e x p

lemma tag_ten (x : S.Pad I α) (y : S.Pad I β) (p : α ⊕ β → C) :
    (x.ten y).tag p = x.tag (fun a => p (.inl a)) * y.tag (fun b => p (.inr b)) :=
  (S.padSystem I).tagOut_ten x y p

lemma tag_unit (p : Empty → C) :
    (S.padUnit I).tag p = 1 :=
  (S.padSystem I).tagOut_unit p

lemma tag_empty [IsEmpty α] (x : S.Pad I α) (p : α → C) :
    x.tag p = 1 := by
  rw [Subsingleton.elim x ((S.padUnit I).perm (Equiv.equivOfIsEmpty ..)), tag_perm, tag_unit]

lemma tag_multi [Fintype ι] (x : ι → S.Pad I α) (p : ι × α → C) :
    (multi x).tag p = ∏ i, (x i).tag (fun a => p (i,a)) :=
  (S.padSystem I).tagOut_power x p

/-! ### Geometry -/

lemma val_multi [f : Finite ι] (x : ι → S.Pad I α) :
    (multi x).val = Ambient.multi (fun i => (x i).val) := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single => rw [multi_one, Ambient.multi_one, val_perm]
  | split _ _ _ e hj hk =>
    rw [multi_weave _ e, Ambient.multi_weave _ e, val_perm, val_ten, hj, hk]

lemma dist_sq_multi [Fintype ι] (x y : ι → S.Pad I α) :
    dist (multi x) (multi y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [← dist_val, val_multi, val_multi, Ambient.dist_sq_multi]
  rfl

lemma isometry_multi [Fintype ι] :
    Isometry (fun x : PiLp 2 (fun _ : ι => S.Pad I α) => multi x.ofLp) :=
  isometry_of_dist_sq (fun _ _ => by rw [dist_sq_multi, pi_dist_sq])

@[fun_prop] lemma continuous_multi [Finite ι] :
    Continuous (multi : (ι → S.Pad I α) → _) := by
  let := Fintype.ofFinite ι
  exact isometry_multi.continuous.comp (PiLp.continuous_toLp ..)

lemma dist_multi_const (ι : Type) [Finite ι] (x y : S.Pad I α) :
    dist (multi (fun _ : ι => x)) (multi (fun _ => y)) = √(Nat.card ι) * dist x y := by
  let := Fintype.ofFinite ι
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_multi]
  simp [Nat.card_eq_fintype_card, mul_pow]

variable [f : Finite ι]

lemma multi_inj {x y : ι → S.Pad I α} :
    multi x = multi y ↔ x = y := by
  let := Fintype.ofFinite ι
  simpa using (isometry_multi (S := S) (I := I)).injective.eq_iff
    (a := WithLp.toLp 2 x) (b := WithLp.toLp 2 y)

lemma multi_mix (t : ℝ) (x y : ι → S.Pad I α) :
    multi (fun i => mix t (x i) (y i)) = mix t (multi x) (multi y) := by
  let := Fintype.ofFinite ι
  simpa only [pi_mix] using Isometry.catMix isometry_multi t (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma isDisk_multi {x : ι → ℂ → S.Pad I α} (h : ∀ i, W.IsDisk (x i)) :
    W.IsDisk (fun z => multi (fun i => x i z)) := by
  induction ι, f using finite_split with
  | empty ι =>
    convert W.isDisk_const (Classical.ofNonempty : S.Pad I (ι × α)) using 1
    exact Subsingleton.elim ..
  | single =>
    simp only [multi_one]
    exact (preserves_perm _).disk (h _)
  | split _ _ _ e hj hk =>
    simp only [multi_weave _ e]
    exact (preserves_perm _).disk (preserves_ten.disk
      (hj (x := fun j => x (e (.inl j))) (fun _ => h _))
      (hk (x := fun k => x (e (.inr k))) (fun _ => h _)))

lemma preserves_multi {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    {p : ι → X → S.Pad I α} (h : ∀ i, W.Preserves (p i)) :
    W.Preserves (fun x => multi (fun i => p i x)) :=
  ⟨continuous_multi.comp (continuous_pi fun i => (h i).continuous),
    fun hf => isDisk_multi (fun i => (h i).disk hf)⟩

end Pad
end World

/-! ## Pull one copy -/

section
variable {ι α : Type}

namespace Multi

open Classical in
def pull (i : ι) (α : Type) : α ⊕ {j : ι // j ≠ i} × α ≃ ι × α where
  toFun := Sum.elim (fun a => (i,a)) (fun p => (p.1,p.2))
  invFun q := if h : q.1 = i then .inl q.2 else .inr (⟨q.1,h⟩, q.2)
  left_inv := by rintro (a|⟨⟨j,hj⟩,a⟩) <;> simp_all
  right_inv := by rintro ⟨j,a⟩; by_cases h : j = i <;> simp [h]

@[simp] lemma pull_inl (i : ι) (a : α) :
    pull i α (.inl a) = (i,a) := rfl

@[simp] lemma pull_inr (i : ι) (p) :
    pull i α (.inr p) = (p.1.val,p.2) := rfl

end Multi

namespace World.Pad

variable {S : World} {I : Span} [Finite α] [Finite ι]

lemma multi_pull (x : ι → S.Pad I α) (i : ι) :
    multi x = ((x i).ten (multi (fun j : {j // j ≠ i} => x j))).perm (pull i α) := by
  classical
  let := Fintype.ofFinite ι
  apply tag_ext
  rw [tag_multi, tag_perm, tag_ten, tag_multi]
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

end World.Pad
end

namespace World

open Labels

/-! ## Pack bands -/

variable {S : World} {I : Span}
variable {ι J K α : Type} [Finite α]

namespace Sky

def multiBand [Finite ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) : S.Sky (Labels b) :=
  (multi x).perm (show (∀ i, Labels (b ∘ Prod.mk i)) ≃ _ from (pack b).toEquiv)

lemma multiBand_one [Finite ι] [Unique ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) :
    multiBand b x =
      (x default).perm (EquivLike.toEquiv (relabel (Equiv.uniqueProd ..).symm b)) := by
  let := Fintype.ofFinite ι
  apply tag_ext
  rw [multiBand, tag_perm, tag_perm, tag_multi, Fintype.prod_unique]
  rfl

lemma multiBand_weave [Finite ι] [Finite J] [Finite K] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) (e : J ⊕ K ≃ ι) :
    multiBand b x =
      (pairBand (b ∘ weave e α)
        (multiBand _ (fun j => x (e (.inl j))))
        (multiBand _ (fun k => x (e (.inr k))))).perm
          (EquivLike.toEquiv (relabel (weave e α) b)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  apply tag_ext
  simp only [multiBand, pairBand, tag_perm, tag_ten, tag_multi]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

lemma dist_sq_multiBand [Fintype ι] (b : ι × α → Band)
    (x y : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) :
    dist (multiBand b x) (multiBand b y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [multiBand,multiBand,dist_perm,dist_sq_multi]

lemma multiBand_step [f : Finite ι] (b : ι × α → Band) (I : Span) (k : ℤ) :
    multiBand b (fun _ => S.stepBand I _ k) = S.stepBand I b k := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single => erw [multiBand_one, relabel_step]
  | split _ _ _ e hj hk =>
    erw [multiBand_weave _ _ e, hj, hk, pairBand_step, relabel_step]

lemma netLen_multiBand [Fintype ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) (I : Span) :
    (multiBand b x).netLen I = ∑ i, (x i).netLen I := by
  let := Fintype.ofFinite α
  simp [multiBand, netLen, len_multi, Span.baseLen, Fintype.sum_prod_type,
    Finset.sum_sub_distrib, finsum_eq_sum_of_fintype, ← Finset.sum_mul]

end Sky

namespace Ambient

lemma insertBand_multiBand [f : Finite ι] (b : ι × α → Band)
    (x : ∀ i, S.Sky (Labels (b ∘ Prod.mk i))) (I : Span) :
    insertBand I (Sky.multiBand b x) = multi (fun i => insertBand I (x i)) := by
  induction ι, f using finite_split with
  | empty => exact Subsingleton.elim ..
  | single => erw [Sky.multiBand_one, multi_one, insertBand_perm]
  | split _ _ _ e hj hk =>
    erw [Sky.multiBand_weave _ _ e, multi_weave _ e,
      insertBand_perm, insertBand_pairBand, hj, hk]

lemma Conv.multi [Finite ι] (b : ℕ → ι × α → Band) {x : ι → S.Ambient I α}
    {X : ∀ i n, S.Sky (Labels (b n ∘ Prod.mk i))}
    (h : ∀ i, (x i).Conv (X i)) :
    (Ambient.multi x).Conv (fun n => Sky.multiBand (b n) (fun i => X i n)) := by
  constructor
  · apply bands_wide.mpr
    rintro ⟨i,a⟩
    exact bands_wide.mp (h i).wide a
  · simp only [insertBand_multiBand]
    exact (continuous_multi.tendsto x).comp (tendsto_pi_nhds.mpr (fun i => (h i).tends))

end Ambient

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
