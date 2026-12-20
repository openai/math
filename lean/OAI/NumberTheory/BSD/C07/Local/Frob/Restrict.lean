module
import OAI.NumberTheory.BSD.C12.Amp.ThetaQuad
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Air.Weight
public import OAI.NumberTheory.BSD.AG.Curve.Monomial

/-!
# Affine values of theta sections

Bridge the AG unary monomial basis with the polynomial model `Air`.
Sections are represented if all affine values are given by the polynomial.
Via the basis, each section has an affine representative of matching
weight, each such polynomial represents a unique section, and the two
have the same monomial coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob

open AG Curve
open RankCircuits.EC (Geo Weight weights mem_weights)

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B]

abbrev Patch (E : Geo) (A : Type) [CommRing A] := Air E A false
abbrev FamilyE (E : Geo) (A : Type) [CommRing A] := Curve.over E (Spec A)
abbrev Raw (E : Geo) (A : Type) [CommRing A] := Val (FamilyE E A)

abbrev theta (E : Geo) (A : Type) [CommRing A] := θOver E (Spec A)
abbrev On {E : Geo} {A : Type} [CommRing A] (t : Raw E A) (n : ℕ) : Prop :=
  (n • theta E A).Section t

/-- `s` represents `t` on the affine patch. -/
def Rep (t : Raw E A) (s : Patch E A) : Prop :=
  ∀ ⦃R : LR⦄ (i : Patch E A →+* R) (x : Curve E R), Z E x = 1 →
    X E x = i Air.x → Y E x = i Air.y →
    t (i.comp (algebraMap A _), x) = i s

abbrev extend (f : A →+* B) : Raw E A →+* Raw E B :=
  (bc E (Spec.map f)).val

variable {t t' : Raw E A} {s s' : Patch E A} {n m : ℕ}

lemma On.extend (ht : On t n) (f : A →+* B) : On (Frob.extend f t) n := by
  have h := ht.pull (bc E (Spec.map f))
  rw [Line.nsmul_pull] at h
  exact h

lemma On.mul (ht : On t n) (ht' : On t' m) :
    On (t*t') (n+m) := by
  rw [On, add_smul]
  exact Line.Section.mul ht ht'

lemma On.pow (ht : On t n) (d : ℕ) :
    On (t^d) (d*n) := by
  rw [On, mul_smul]
  exact Line.Section.pow ht d

namespace Rep

lemma unique [CoordAPI] [Smooth E A] (h : Rep t s) (h' : Rep t s') :
    s = s' := by
  apply eq_of_lr
  intro R i
  have := Smooth.map E (i.comp (algebraMap A _))
  have hc : IsCoord E 1 (i Air.x) (i Air.y) := IsCoord.affine (by
    rw [← map_pow, Air.equation, Air.map_curve]; rfl)
  obtain ⟨hz,hx,hy⟩ := coords_mk (R:=R) hc
  exact (h i _ hz hx hy).symm.trans (h' i _ hz hx hy)

lemma zero : Rep 0 (0 : Patch E A) :=
  fun _ i _ _ _ _ => (map_zero i).symm

lemma add (h : Rep t s) (h' : Rep t' s') : Rep (t+t') (s+s') := by
  intro R i x a b c
  rw [map_add, ← h i x a b c, ← h' i x a b c]; rfl

lemma sum {ι : Type*} (t : ι → Raw E A) (s : ι → Patch E A)
    (J : Finset ι) (h : ∀ j ∈ J, Rep (t j) (s j)) :
    Rep (∑ j ∈ J, t j) (∑ j ∈ J, s j) := by
  intro R i x a b c
  change Val.eval _ _ = _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj i x a b c

lemma mul (h : Rep t s) (h' : Rep t' s') : Rep (t*t') (s*s') := by
  intro R i x a b c
  rw [map_mul, ← h i x a b c, ← h' i x a b c]; rfl

lemma pow (h : Rep t s) (d : ℕ) : Rep (t^d) (s^d) := by
  intro R i x a b c
  rw [map_pow, ← h i x a b c]; rfl

lemma smul (h : Rep t s) (r : A) : Rep (r • t) (r • s) := by
  intro R i x a b c
  rw [Algebra.smul_def _ s, map_mul, ← h i x a b c]; rfl

lemma extend (h : Rep t s) (f : A →+* B) :
    Rep (extend f t) (Air.map f s) := by
  intro R i x a b c
  change t ((i.comp (algebraMap B _)).comp f, x) = _
  rw [show (i.comp (algebraMap B _)).comp f =
      (i.comp (Air.map f)).comp (algebraMap A _) by ext; simp]
  exact h _ x a (by simp [b]) (by simp [c])

lemma monomial (i : Weight n) :
    Rep (monOver E (Spec A) n i) (Air.mon i) := by
  intro R f x a b c
  rw [monOver_apply, Curve.mon_apply]
  dsimp only
  rw [a, b, c, Air.mon_eq (mem_weights.mp i.property).2, map_mul, map_pow, map_pow,
    one_pow, one_mul]

end Rep

variable [Smooth E A] [MonomialAPI]

/-- Affine restriction is the monomial basis identification. -/
def aff (E : Geo) (A : Type) [CommRing A] [Smooth E A] (n : ℕ) :
    (n • theta E A).Γ ≃ₗ[A] Air.filtration E A n :=
  (monBasis E A n).equiv (Air.weightBasis E A n) (Equiv.refl _)

lemma coeff_aff (t : (n • theta E A).Γ) (i : Weight n) :
    Air.wtCoeff i (aff E A n t).val = (monBasis E A n).repr t i :=
  by rw [← Air.weightBasis_repr]; simp [aff, Module.Basis.equiv]

lemma aff_rep (t : (n • theta E A).Γ) :
    Rep t.val (aff E A n t).val := by
  rw [← (monBasis E A n).sum_repr t, map_sum, Submodule.coe_sum, Submodule.coe_sum]
  apply Rep.sum
  intro i _
  rw [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  apply Rep.smul
  rw [monBasis_val, aff, Module.Basis.equiv_apply, Equiv.refl_apply, Air.weightBasis_apply]
  exact Rep.monomial i

omit [Smooth E A] [MonomialAPI] in
/-- Affine restriction when defined. -/
def poly (t : Raw E A) : Patch E A := Classical.epsilon (Rep t)

lemma On.rep (ht : On t n) : Rep t (poly t) :=
  Classical.epsilon_spec ⟨_, aff_rep (n:=n) ⟨t,ht⟩⟩

variable [CoordAPI]

lemma Rep.aff_eq (r : Rep t s) (ht : On t n) :
    (aff E A n ⟨t,ht⟩).val = s :=
  (aff_rep _).unique r

lemma Rep.inj (r : Rep t s) (r' : Rep t' s) (ht : On t n) (ht' : On t' n) :
    t = t' :=
  congrArg Subtype.val ((aff E A n).injective
    (Subtype.ext ((r.aff_eq ht).trans (r'.aff_eq ht').symm)))

lemma Rep.wt (r : Rep t s) (ht : On t n) : Air.Wt s n := by
  rw [← r.aff_eq ht]
  exact Subtype.property _

lemma Rep.coeff (r : Rep t s) (ht : On t n) (i : Weight n) :
    Air.wtCoeff i s = (monBasis E A n).repr ⟨t,ht⟩ i := by
  rw [← r.aff_eq ht, coeff_aff]

lemma Rep.expand (r : Rep t s) (ht : On t n) :
    ∑ i : Weight n, Air.wtCoeff i s • monOver E (Spec A) n i = t := by
  simp_rw [r.coeff ht]
  rw [← monBasis_sum, Module.Basis.sum_repr]

end OAI.NumberTheory.BSD.C07.Frob

/-!
## Rank test via a pencil

A block matrix on theta sections. If its entries are multiplication
by products of two pencils (input-index pencil and output-index pencil),
its kernel embeds in sections of the input line minus the input-index
pencil line, giving a rank lower bound by RR. Use the monomial
identification to check the matrix entries affinely.
-/

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Curve Function
open RankCircuits.EC (Geo Weight weights mem_weights)

def PairGood {X : Space} (f : Bool → Val X) : Prop :=
  ∀ ⦃R : LR⦄ (x : X R), IsUnit (f false x) ∨ IsUnit (f true x)

lemma PairGood.pull {X Y : Space} {f : Bool → Val X}
    (h : PairGood f) (a : Hom Y X) :
    PairGood (fun i => a.val (f i)) :=
  fun _ y => h (a y)

lemma PairGood.unit_mul {X : Space} {f : Bool → Val X}
    (h : PairGood f) {u : Val X} (hu : IsUnit u) :
    PairGood (fun i => u * f i) :=
  fun _ x => (h x).imp (hu.map (Val.eval x)).mul (hu.map (Val.eval x)).mul

lemma PairGood.cancel {X : Space} {f : Bool → Val X}
    (h : PairGood f) {x : Val X} (hx : ∀ i, f i * x = 0) : x = 0 := by
  ext R p
  obtain hu|hu := h p
  all_goals
    refine hu.mul_left_cancel ?_
    rw [Val.zero_apply, mul_zero, ← Val.mul_apply, hx, Val.zero_apply]


private lemma PairGood.coeffs {X : Space} {f : Bool → Val X} (h : PairGood f) :
    IsCoprime (f false) (f true) := by
  have hc : ∀ (R : LR) (p : X R), IsCoprime (f false p) (f true p) := by
    intro R p
    obtain hu|hu := h p
    · exact ⟨hu.unit⁻¹.val,0, by rw [zero_mul, add_zero]; exact hu.unit.inv_mul⟩
    · exact ⟨0,_, by rw [zero_mul, zero_add]; exact hu.unit.inv_mul⟩
  choose a b h using hc
  exact ⟨⟨fun p => a _ p⟩, ⟨fun p => b _ p⟩, Val.ext _ _ (fun p => h _ p)⟩

private lemma PairGood.section {X : Space} {f : Bool → Val X} (h : PairGood f)
    {L M : Line X} {t : Val X}
    (hf : ∀ i, M.Section (f i)) (ht : ∀ i, L.Section (f i * t)) :
    (L - M).Section t := by
  intro p
  obtain ⟨i,hi⟩ : ∃ i, IsUnit (f i p.x) :=
    (h p.x).elim (fun hh => ⟨_,hh⟩) (fun hh => ⟨_,hh⟩)
  rw [sub_eq_add_neg, add_comm]
  exact (((hf i p).inv hi).mul (ht i p)).congr
    (((hf i p).eventually_unit hi).mono (fun _ hu => Ring.inverse_mul_cancel_left _ _ hu))

variable {k : Type} [Field k]

set_option backward.isDefEq.respectTransparency false in
private lemma PairGood.kernel {X : Space} [Over k X] {f : Bool → Val X} (h : PairGood f)
    {L M : Line X} {V : Type} [AddCommGroup V] [Module k V]
    (x : Bool → V →ₗ[k] Val X) (hf : ∀ i, M.Section (f i)) (hx : ∀ i v, L.Section (x i v))
    (hi : ∀ v, (∀ i, x i v = 0) → v = 0)
    (hz : ∀ v, ∑ i, f i * x i v = 0) :
    ∃ j : V →ₗ[k] (L - M).Γ, Injective j := by
  obtain ⟨a,b,hab⟩ := h.coeffs
  let t := (Algebra.lmul k _ a).comp (x true) - (Algebra.lmul k _ b).comp (x false)
  simp only [Fintype.sum_bool] at hz
  have ht0 v : f false * t v = x true v := by
    change f false * (a * x true v - b * x false v) = _
    linear_combination x true v * hab - b * hz v
  have ht1 v : f true * t v = -x false v := by
    change f true * (a * x true v - b * x false v) = _
    linear_combination -(x false v) * hab + a * hz v
  refine ⟨t.codRestrict ((L-M).sections.restrictScalars k) ?_, ?_⟩
  · intro v; apply h.section hf; rintro (_|_)
    · rw [ht0]; apply hx
    · rw [ht1]; exact (hx false v).neg
  · rw [injective_iff_map_eq_zero]
    intro v e
    have d : t v = 0 := congrArg Subtype.val e
    apply hi
    rintro (_|_)
    · rw [← neg_eq_zero, ← ht1, d, mul_zero]
    · rw [← ht0, d, mul_zero]

variable [MonomialAPI] [RRAPI] {E : Geo} [Smooth E k] {n m d : ℕ}
  {f g : Bool → Raw E k}

private theorem rank_test_aux
    (L : Line (FamilyE E k)) (hn : 0 < n) (hl : degree L < n)
    (hs : ∀ j, L.Section (f j)) (hf : PairGood f) (hg : PairGood g)
    (T : Matrix (Bool × Weight m) (Bool × Weight n) k)
    (ht : ∀ i j a,
      g i * f j * (monBasis E k n a).val =
        ∑ b, T (i,b) (j,a) • (monBasis E k m b).val) :
    (n:ℤ) + degree L ≤ T.rank := by
  let V := LinearMap.ker T.mulVecLin
  let x (j : Bool) : V →ₗ[k] Raw E k := {
    toFun v := ∑ a, v.val (j,a) • (monBasis E k n a).val
    map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]
  }
  let M := n • theta E k
  have hx j v : M.Section (x j v) :=
    Line.mem_sections.mp (M.sections.sum_mem fun a _ =>
      (Line.Γ.isSection (monBasis E k n a)).smul _)
  have hi v (h : ∀ j, x j v = 0) : v = 0 := by
    ext ⟨j,a⟩
    have h' : (monBasis E k n).equivFun.symm (fun a => v.val (j,a)) = 0 := by
      rw [Module.Basis.equivFun_symm_apply]
      ext1
      rw [Submodule.coe_sum]
      exact h j
    rw [EmbeddingLike.map_eq_zero_iff] at h'
    exact congrFun h' a
  have hz (v : V) : ∑ j, f j * x j v = 0 := by
    apply hg.cancel
    intro i
    have hv (b) : ∑ y, v.val y * T (i,b) y = 0 := by
      simp_rw [mul_comm (v.val _)]
      exact congrFun (LinearMap.mem_ker.mp v.property) (i,b)
    simp only [x,LinearMap.coe_mk,AddHom.coe_mk]
    simp_rw [Finset.mul_sum, ← mul_assoc, mul_smul_comm, ht]
    rw [← Fintype.sum_prod_type']
    simp_rw [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_smul, hv, zero_smul]
  obtain ⟨j,hj⟩ := hf.kernel x hs hx hi hz
  have := RRAPI.finite (M-L)
  have hde : degree (M-L) = n - degree L := by simp [M,theta]
  have hr : (Module.finrank k V:ℤ) ≤ n - degree L := by
    rw [← hde, ← RRAPI.rank (by rw [hde]; omega)]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hj
  have hn' : T.rank + Module.finrank k V = 2*n := by
    simpa only [Matrix.rank, V, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_coe, RankCircuits.EC.card_weights hn]
      using T.mulVecLin.finrank_range_add_finrank_ker
  omega

theorem rank_test [CoordAPI]
    (L : Line (FamilyE E k)) (hn : 0 < n) (hd : d+n=m) (hl : degree L < n)
    (hs : ∀ j, L.Section (f j)) (hf : PairGood f) (hg : PairGood g)
    (hon : ∀ i j, On (g i * f j) d)
    {z : Bool → Bool → Patch E k} (hz : ∀ i j, Rep (g i * f j) (z i j))
    (T : Matrix (Bool × Weight m) (Bool × Weight n) k)
    (ht : ∀ i b j a,
      T (i,b) (j,a) = Air.wtCoeff b (z i j * Air.mon a)) :
    (n:ℤ) + degree L ≤ T.rank := by
  subst m
  apply rank_test_aux L hn hl hs hf hg
  intro i j a
  have ha : Rep (monBasis E k n a).val (Air.mon a) := by
    rw [monBasis_val]
    exact Rep.monomial a
  have r := ((hz i j).mul ha).expand
    ((hon i j).mul (Line.Γ.isSection (monBasis E k n a)))
  simpa only [ht, monBasis_val] using r.symm

end OAI.NumberTheory.BSD.C07.Frob

/-!
## Integral dilation sections

Rigidify theta power isos for multiplication-by-n, then dilate
unary sections at any base via these isos. (Only need the existence
and rigidification for the iso on the universal curve.)
-/

namespace OAI.NumberTheory.BSD.C07.Frob

open AG Curve
open RankCircuits.EC (Geo)

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B]

abbrev nmap (E : Geo) (n : ℕ) : Hom (Curve E) (Curve E) := n • Hom.id _

lemma nmap_apply (n : ℕ) {R : LR} (x : Curve E R) :
    nmap E n x = n • x := by simp [nmap]

structure ScaleSpec (E : Geo) (n : ℕ) (u : (Val (Curve E))ˣ) : Prop where
  isSection : (n^2 • θ E - (θ E).pull (nmap E n)).Section u.val
  rigid (R : LR) : u.val (0 : Curve E R) = 1

def scaleUnit (E : Geo) (n : ℕ) : (Val (Curve E))ˣ := Classical.epsilon (ScaleSpec E n)

lemma scale_spec [CubeAPI] (E : Geo) (n : ℕ) : ScaleSpec E n (scaleUnit E n) := by
  apply Classical.epsilon_spec
  obtain ⟨e⟩ : Nonempty (Line.Iso ((θ E).pull (nmap E n)) (n^2 • θ E)) :=
    Pic.cl_eq.mp (by rw [map_nsmul]; exact (isQuad_θ ..).nsmul n _)
  let z : Hom (Curve E) (Curve E) := 0
  refine ⟨e.unit * (e.symm.pull z).unit, ?_, ?_⟩
  · have hz : (nmap E n).comp z = 0 := by ext1; simp [z]
    have h := e.isSection.mul (e.symm.pull z).isSection
    rw [Line.Iso.pull_val, ← Line.pull_comp, hz, θ_pull_zero, Line.nsmul_pull, θ_pull_zero,
      smul_zero, sub_self, add_zero] at h
    exact h
  · intro R
    exact congrArg (fun t => t (0 : Curve E R)) e.val_mul_symm

lemma scale_pull [CubeAPI] {X : Space} (x : Hom X (Curve E)) (m n : ℕ) :
    ((m*n^2) • (θ E).pull x - m • (θ E).pull (n • x)).Section
      (x.val (scaleUnit E n).val ^ m) := by
  have h := ((scale_spec E n).isSection.pull x).pow m
  have hx : (nmap E n).comp x = n • x := by ext1; simp
  rwa [Line.sub_pull, Line.nsmul_pull, ← Line.pull_comp, hx, smul_sub, ← mul_smul] at h

def nbase (E : Geo) (A : Type) [CommRing A] (n : ℕ) :
    Hom (FamilyE E A) (FamilyE E A) :=
  (Hom.fst ..).pair (n • Hom.snd ..)

def dilate (m n : ℕ) (t : Raw E A) : Raw E A :=
  (Hom.snd _ _).val (scaleUnit E n).val ^ m * (nbase E A n).val t

lemma dilate_apply (m n : ℕ) (t : Raw E A) {R : LR} (x : FamilyE E A R) :
    dilate m n t x = (scaleUnit E n).val x.2 ^ m * t (x.1, n • x.2) := by
  change _ * t (x.1,(n • Hom.snd _ _) x) = _
  rw [Hom.nsmul_apply]
  rfl

lemma extend_dilate (m n : ℕ) (t : Raw E A) (f : A →+* B) :
    extend f (dilate m n t) = dilate m n (extend f t) := by
  ext R x
  change dilate m n t (bc E (Spec.map f) x) = _
  rw [dilate_apply, dilate_apply]; rfl

lemma On.dilate [CubeAPI] {m : ℕ} {t : Raw E A} (ht : On t m) (n : ℕ) :
    On (dilate m n t) (m*n^2) := by
  have h := (scale_pull (Hom.snd (Spec A) (Curve E)) m n).mul (ht.pull (nbase E A n))
  have he : (theta E A).pull (nbase E A n) =
      (θ E).pull (n • Hom.snd _ _) := rfl
  rw [Line.nsmul_pull, he, sub_add_cancel] at h
  exact h

end OAI.NumberTheory.BSD.C07.Frob

/-!
## Integral split probe

Take pencils at `v = x ± y` of theta weight 2 (input-index pencil).
By the parallelogram identity, there is also an output-index pencil
(from the other sign) for the complementary line inside the split line
with weights (4,4). Their product is split: we can express this product
as a sum of products of unary sections, even over the valuation ring.
We keep this specific decomposition to track categorical actions.
-/

namespace OAI.NumberTheory.BSD.C07.Frob

open AG Curve
open RankCircuits.EC (Geo Weight)

variable {E : Geo} {A : Type} [CommRing A]

/-- `true` represents the plus test. -/
def testSum {T : Type*} [Add T] [Sub T] (b : Bool) (x y : T) : T :=
  if b then x + y else x - y

abbrev Bi (E : Geo) (A : Type) [CommRing A] :=
  Curve.over E (FamilyE E A)

namespace Bi

def x : Hom (Bi E A) (Curve E) := (Hom.snd ..).comp (Hom.fst ..)
def y : Hom (Bi E A) (Curve E) := Hom.snd ..

def line (b : Bool) : Line (Bi E A) :=
  (2 : ℕ) • (θ E).pull (testSum b x y)

def box : Line (Bi E A) :=
  (4 : ℕ) • (θ E).pull x + (4 : ℕ) • (θ E).pull y

lemma pencil [ThetaAPI] [CoordAPI] (b : Bool) :
    ∃ f : Bool → Val (Bi E A), (∀ i, (line b).Section (f i)) ∧ PairGood f := by
  let w : Hom (Bi E A) _ := testSum b x y

  refine ⟨fun i => if i then w.val (X E) else w.val (Z E) ^ 2, ?_, ?_⟩
  · rintro (_|_)
    · exact (section_pull_Z w).pow 2
    · exact section_pull_X w
  · intro R p
    exact (coord (w p)).raw.cover.imp_left (fun h => h.pow 2)

lemma complement [CubeAPI] (b : Bool) :
    Nonempty (Line.Iso (line (E:=E) (A:=A) (!b)) (box - line b)) := by
  apply Pic.cl_eq.mp
  have h := (isQuad_θ E (Bi E A)).parallelogram x y
  rw [map_sub, eq_sub_iff_add_eq]
  simp only [line,box,map_nsmul,map_add]
  rw [← smul_add]
  cases b
  · simp only [Bool.not_false, testSum, ↓reduceIte, Bool.false_eq_true, h]
    abel
  · rw [add_comm (Pic.cl _)]
    simp only [Bool.not_true,testSum,↓reduceIte,Bool.false_eq_true,h]
    abel

end Bi

/-- A split decomposition of four binary probe sections. -/
structure Probe (E : Geo) (A : Type) [CommRing A] (b : Bool) where
  f : Bool → Val (Bi E A)
  g : Bool → Val (Bi E A)
  first (j) : (Bi.line b).Section (f j)
  last (i) : (Bi.box - Bi.line b).Section (g i)
  pair_f : PairGood f
  pair_g : PairGood g
  part (i j : Bool) : Weight 4 → Raw E A
  on_part (i j k) : On (part i j k) 4
  split (i j : Bool) : g i * f j = monSum E (part i j)

lemma probe_exists [CubeAPI] [CoordAPI] [ThetaAPI] [MonomialAPI]
    (E : Geo) (A : Type) [CommRing A] [Smooth E A] (b : Bool) :
    Nonempty (Probe E A b) := by
  obtain ⟨f, hf, hpf⟩ := Bi.pencil (E:=E) (A:=A) b
  obtain ⟨g, hg, hpg⟩ := Bi.pencil (E:=E) (A:=A) (!b)
  obtain ⟨e⟩ := Bi.complement (E:=E) (A:=A) b
  have H i j : ∃ c : Weight 4 → Raw E A,
      (∀ k, On (c k) 4) ∧ (e.val * g i) * f j = monSum E c := by
    have hz := (e.transport (hg i)).mul (hf j)
    rw [sub_add_cancel] at hz
    refine (MonomialAPI.expansion (L:=(4:ℕ) • theta E A)
      ((good_spec E A).prod (Curve E)) ?_).exists
    rw [Line.nsmul_pull]
    exact hz
  choose c hc h using H
  exact ⟨⟨f,fun i => e.val * g i,hf,fun i => e.transport (hg i),
    hpf,hpg.unit_mul e.isUnit,c,hc,h⟩⟩

namespace Probe

variable {b : Bool} (P : Probe E A b)

def tail (_P : Probe E A b) (k : Weight 4) : Raw E A :=
  monOver E _ 4 k

lemma on_tail [ThetaAPI] (k) : On (P.tail k) 4 :=
  section_monOver E _ k.property

variable {X : Space} (u : Hom X (Spec A)) (x y : Hom X (Curve E))

def grid (u : Hom X (Spec A)) (x y : Hom X (Curve E)) : Hom X (Bi E A) := (u.pair x).pair y

lemma grid_first (j) :
    ((2:ℕ) • (θ E).pull (testSum b x y)).Section
      ((grid u x y).val (P.f j)) := by
  have h := (P.first j).pull (grid u x y)
  rw [Bi.line, Line.nsmul_pull] at h
  cases b <;> exact h

lemma grid_last (i) :
    ((4:ℕ) • (θ E).pull x + (4:ℕ) • (θ E).pull y -
      (2:ℕ) • (θ E).pull (testSum b x y)).Section
      ((grid u x y).val (P.g i)) := by
  have h := (P.last i).pull (grid u x y)
  simp only [Bi.box, Bi.line, Line.sub_pull, Line.add_pull, Line.nsmul_pull] at h
  cases b <;> exact h

lemma grid_split (i j) :
    (grid u x y).val (P.g i) * (grid u x y).val (P.f j) =
      ∑ k, (u.pair x).val (P.part i j k) * (u.pair y).val (P.tail k) := by
  rw [← map_mul, P.split, monSum, map_sum]; rfl

end Probe
end OAI.NumberTheory.BSD.C07.Frob
