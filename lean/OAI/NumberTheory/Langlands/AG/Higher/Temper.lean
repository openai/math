module

public import OAI.NumberTheory.Langlands.AG.Higher.Spectrum
public import OAI.NumberTheory.Langlands.AG.Higher.FacetsChart
public import OAI.NumberTheory.Langlands.AG.Higher.Chisel

/-!
# Normalized annihilators

Assign to each coordinate a dilation weight, a linear form on rays.
Scale each coordinate by a monomial in new variables indexed by the
sampled rays. Transform a polynomial equation by dividing out the gcd
monomial after substitution. For ray sets coherent for sign tests given
by weight differences of the polynomial monomials, some monomial is
cheapest simultaneously in every one of those rays. Thus even allowing
their variables to be specialized to zero (others nonzero), we get a
nonzero polynomial equation. Assemble over subtuples: transformed
systems therefore still guarantee a dimension bound on fibers over
such choices of scaling variables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open MvPolynomial

variable {k : Type} [Field k] {ι α : Type} {F : Set (Chord ι)}

instance Band.enum (b : Band F) : Fintype b.J := Fintype.ofFinite _

/-- Monomial multiplier as a function of dilation coordinates. -/
def glaze (b : Band F) {R : Type} [CommMonoid R] (y : b.J → R) (v : Ray ι → ℕ) : R :=
  ∏ j, y j ^ v (b.val j)

lemma map_glaze (b : Band F) {R T : Type} [CommMonoid R] [CommMonoid T] {M : Type*}
    [FunLike M R T] [MonoidHomClass M R T] (f : M) (y : b.J → R) (v) :
    f (glaze b y v) = glaze b (fun j => f (y j)) v := by simp [glaze]

variable (k) in
structure Etch (ι α : Type) where
  p : MvPolynomial α k
  ne : p ≠ 0
  v : α → Ray ι →+ ℕ

namespace Etch
variable (e : Etch k ι α) (b : Band F)

/-- Weight of a monomial. -/
def cost (d : α →₀ ℕ) : Ray ι →+ ℕ where
  toFun w := ∑ i ∈ d.support, e.v i w * d i
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

def duel (a : (α →₀ ℕ) × (α →₀ ℕ)) : Chord ι where
  toFun w := (e.cost a.1 w : ℤ) - e.cost a.2 w
  map_zero' := by simp
  map_add' x y := by simp; abel

def forms : Set (Chord ι) := e.duel '' ((e.p.support : Set _) ×ˢ (e.p.support : Set _))

lemma forms_finite : e.forms.Finite :=
  (e.p.support.finite_toSet.prod e.p.support.finite_toSet).image _

set_option backward.isDefEq.respectTransparency.types false in
private lemma glazes (d : α →₀ ℕ) (y : b.J → k) :
    ∏ i ∈ d.support, glaze b y (e.v i) ^ d i = glaze b y (e.cost d) := by
  simp only [glaze,cost,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← Finset.prod_pow, ← pow_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]

def low (w : Ray ι) :=
  e.p.support.inf' (support_nonempty.mpr e.ne) (fun d => e.cost d w)

def extra (d : α →₀ ℕ) (w : Ray ι) := e.cost d w - e.low w

private lemma strip (y : b.J → k) {d} (h : d ∈ e.p.support) :
    glaze b y e.low * glaze b y (e.extra d) = glaze b y (e.cost d) := by
  rw [glaze,glaze,glaze,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : e.low (b.val j) ≤ e.cost d (b.val j) := Finset.inf'_le _ h
  rw [← pow_add,extra, Nat.add_sub_of_le this]

/-- Transform: substitute monomial scalings and divide out common monomial. -/
def transform (y : b.J → k) : MvPolynomial α k :=
  ∑ d ∈ e.p.support, monomial d (e.p.coeff d * glaze b y (e.extra d))

lemma val_transform (y : b.J → k) (x : α → k) :
    eval x (e.transform b y) = ∑ d ∈ e.p.support,
      e.p.coeff d * glaze b y (e.extra d) * ∏ i ∈ d.support, x i ^ d i := by
  rw [transform,map_sum]
  simp only [eval_monomial,Finsupp.prod]

lemma glaze_transform (y : b.J → k) (x : α → k) :
    eval x (e.transform b y) * glaze b y e.low =
      eval (fun i => x i * glaze b y (e.v i)) e.p := by
  rw [val_transform,eval_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow,Finset.prod_mul_distrib, glazes]
  rw [← strip _ _ y hd]
  ac_rfl

lemma undipped {y : b.J → k} (h : ∀ j, y j ≠ 0) (x : α → k) :
    eval x (e.transform b y) = 0 ↔
      eval (fun i => x i * glaze b y (e.v i)) e.p = 0 := by
  have : glaze b y e.low ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (h _)
  rw [← glaze_transform,mul_eq_zero,or_iff_left this]

lemma cheap (hf : e.forms ⊆ F) {S : Set b.J} (h : b.Tone S) :
    ∃ d ∈ e.p.support, ∀ j ∈ S, e.extra d (b.val j) = 0 := by
  classical
  obtain ⟨d,hd,c⟩ := e.p.support.exists_min_image (fun d =>
    ∑ j ∈ S.toFinset, e.cost d (b.val j)) (support_nonempty.mpr e.ne)
  refine ⟨d,hd,fun j hj => Nat.sub_eq_zero_of_le (Finset.le_inf' _ _ (fun a ha => ?_))⟩
  rcases h (e.duel (d,a)) (hf ⟨_,⟨hd,ha⟩,rfl⟩) with u | u
  · by_contra! n
    refine (c _ ha).not_gt (Finset.sum_lt_sum (fun j' hj' => ?_)
      ⟨j,Set.mem_toFinset.mpr hj,n⟩)
    have : 0 ≤ (e.cost d (b.val j') : ℤ) - e.cost a (b.val j') := u (Set.mem_toFinset.mp hj')
    omega
  · have : (e.cost d (b.val j) : ℤ) - e.cost a (b.val j) ≤ 0 := u hj
    omega

lemma survives (hf : e.forms ⊆ F) {S : Set b.J} (h : b.Tone S)
    {y : b.J → k} (hy : ∀ j ∉ S, y j ≠ 0) : e.transform b y ≠ 0 := by
  classical
  obtain ⟨d,hd,t⟩ := e.cheap b hf h
  have v : glaze b y (e.extra d) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    by_cases s : j ∈ S
    · rw [t j s,pow_zero]; exact one_ne_zero
    exact pow_ne_zero _ (hy _ s)
  have c : e.p.coeff d ≠ 0 := mem_support_iff.mp hd
  have : (e.transform b y).coeff d ≠ 0 := by simp [transform,coeff_monomial,hd,c,v]
  exact fun eq => this (by rw [eq]; simp)

variable {D : Space k} (y : D ⟶ plane k b.J) (x : D ⟶ plane k α)

set_option backward.isDefEq.respectTransparency.types false in
def texture : D ⟶ axis k where
  app {A} z := show A from ∑ d ∈ e.p.support,
    algebraMap k A (e.p.coeff d) * glaze b (y.app z) (e.extra d) *
      ∏ i ∈ d.support, (x.app z) i ^ d i
  naturality f z := by simp [map_glaze,Hom.naturality]; rfl

set_option backward.isDefEq.respectTransparency.types false in
open scoped RatTopology in
lemma closed [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k] :
    IsClosed {z : D.BasePts | eval (x.app z) (e.transform b (y.app z)) = 0} := by
  convert k_eql (e.texture b y x)
    (baseConst D (show (axis k).BasePts from (0 : k))) using 1
  ext z
  simp only [Set.mem_ofPred_eq,val_transform,baseConst_base]; rfl

end Etch

variable (k) in
structure Score (ι α : Type) (d : ℤ) where
  v : α → Ray ι →+ ℕ
  p (a : Set α) : d < (Nat.card a : ℤ) → MvPolynomial a k
  ne (a) (h) : p a h ≠ 0

namespace Score

variable {d : ℤ} (e : Score k ι α d) (b : Band F)

def etch (a : Set α) (h : d < (Nat.card a : ℤ)) : Etch k ι a :=
  ⟨e.p a h,e.ne a h,fun i => e.v i.val⟩

def forms := ⋃ a, ⋃ h, (e.etch a h).forms

lemma finite [Finite α] : e.forms.Finite :=
  Set.finite_iUnion fun a => Set.finite_iUnion fun h => (e.etch a h).forms_finite

def Rest (x : α → k) : Prop :=
  ∀ a h, eval (fun i => x i.val) (e.p a h) = 0

theorem compose {X : Space k} {f : α → (X ⟶ axis k)}
    {s : Set X.BasePts} (h : Scribes f s d) (v : α → Ray ι →+ ℕ) :
    ∃ e : Score k ι α d, e.v = v ∧
      ∀ x ∈ s, e.Rest (fun i => (f i).app x) := by
  choose p n p0 using h
  exact ⟨⟨v,p,n⟩,rfl,fun x hx a ha => p0 a ha x hx⟩

def Reads (y : b.J → k) (x : α → k) : Prop :=
  ∀ a h, eval (fun i => x i.val) ((e.etch a h).transform b y) = 0

lemma reads {y : b.J → k} (hy : ∀ j, y j ≠ 0) {x : α → k}
    (h : e.Rest (fun i => x i * glaze b y (e.v i))) :
    e.Reads b y x :=
  fun a ha => ((e.etch a ha).undipped b hy _).mpr (h a ha)

lemma heard {X : Space k} {f : α → (X ⟶ axis k)}
    {s : Set X.BasePts} {y : b.J → k} (hf : e.forms ⊆ F)
    {S : Set b.J} (hs : b.Tone S) (hy : ∀ j ∉ S, y j ≠ 0)
    (h : ∀ x ∈ s, e.Reads b y (fun i => (f i).app x)) :
    Scribes f s d :=
  fun a ha => ⟨_, (e.etch a ha).survives b (fun _ u => hf (Set.mem_iUnion₂.mpr ⟨a,ha,u⟩)) hs hy,
    fun x hx => h x hx a ha⟩

open scoped RatTopology in
lemma closed [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k]
    {X : Space k} (f : α → (X ⟶ axis k)) (y : X ⟶ plane k b.J) :
    IsClosed {x : X.BasePts | e.Reads b (y.app x) (fun i => (f i).app x)} := by
  simp only [Reads,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun h =>
    (e.etch a h).closed b y (project f a)
