module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# Vertical nondegeneracy by changing the signs of the pair radicals

The argument for vertical nondegeneracy under the slope
constraint (ADS §H). We do the sign flip algebraically at the generic
design, with the help of a complex line in the slope hyperplane through
the design. For this we also provide the countable field used for
genericity (`AlgebraBase`).

This file is at design level (ordinary real numbers). As in `WGeo.Book`,
we use unscaled masses.

For the vertical Hessian we state three rank properties at the end.
They reduce to a positivity argument after flipping all pair radicals.
To do this algebraically:
* separate one radical from any combination of the others, by an
  order-of-vanishing argument;
* use a very simple analysis of towers of square roots and construct
  an *additive* map that implements the desired signs on scalar
  multiplication. (We don't need to actually build automorphisms.)
  Compose these for all pairs. This gives the contract `FlipTheory`.
* Given a kernel witness, transport *it* along such a map, and
  now use the positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Reverse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open WGeo
open scoped Real

variable {n : ℕ}

@[expose] public section

/-- Half-variance conventions are not used here; the V and C
polynomials are as in `Book`. -/
def meet (p : Plan n) (i j : Fin n) := p.V i (p.tau i j)

def tune (p : Plan n) (i : Fin n) := p.kick i / √(p.C i)

def distSize (p : Plan n) (i j : Fin n) :=
  √((p.T i - p.T j)^2 + (p.R i + p.R j)^2)

/-- Constants, *independent* of the widths. -/
def seeds (p : Plan n) (i j : Fin n) : List ℝ :=
  [p.T i, p.R i, p.m i, p.cross i, p.tau i j, p.g, p.C i, √π, π,
   distSize p i j, meet p i j, tune p i]

def rad (u : Fin n → ℝ) (a b : ℝ) (i j : Fin n) :=
  a * u i ^ 2 + b * u j ^ 2

/-- Cleared pair Gaussian radical. -/
def joinRoot (p : Plan n) (i j : Fin n) :=
  √(rad p.ip (meet p j i) (meet p i j) i j)

/-- Cleared external Gaussian radical (i for angular spread,
j for radial crossing width). -/
def airRoot (p : Plan n) (i j : Fin n) :=
  √(rad p.ip (p.C j) p.g⁻¹ i j)

/-- Commutation of an additive map with a scalar. -/
def Keeps (L : ℂ →+ ℂ) (a : ℝ) := ∀ z, L (a * z) = a * L z

/-- Sign reversal. -/
def Flips (L : ℂ →+ ℂ) (a : ℝ) := ∀ z, L (a * z) = -(a : ℂ) * L z

structure Flip (p : Plan n) (L : ℂ →+ ℂ) : Prop where
  keep (i j : Fin n) : ∀ r ∈ seeds p i j, Keeps L r
  width (i : Fin n) : Keeps L (p.ip i)
  air (i j : Fin n) : Keeps L (airRoot p i j)
  pair (i j : Fin n) : i ≠ j → Flips L (joinRoot p i j)

/-- For transporting kernel witnesses, we don't need an automorphism
of ℂ. Just an additive map, that commutes or anticommutes with the
indicated scalars; and keeps any one specified nonzero number nonzero. -/
class FlipTheory [AlgebraBase] : Prop where
  transport {n : ℕ} (p : Plan n) : p.Good → p.Widths →
    ∀ z : ℂ, z ≠ 0 → ∃ L : ℂ →+ ℂ, L z ≠ 0 ∧ Flip p L

end

def constants (p : Plan n) : Set ℝ := ⋃ i, ⋃ j, {r | r ∈ seeds p i j}
def ground (p : Plan n) := Subfield.closure (constants p)

lemma small (p : Plan n) : Countable (ground p) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  apply (Subfield.cardinalMk_closure_le_max _).trans
  apply max_le _ le_rfl
  rw [Cardinal.mk_le_aleph0_iff]
  exact Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
    (List.finite_toSet _).countable

@[instance_reducible] public def geometry : AlgebraBase where
  base g p := ground ⟨p,g,0,0⟩
  countable _ _ := small _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Reverse.geometry
attribute [local instance] geometry

lemma seed_mem (p : Plan n) (i j) {r} (hr : r ∈ seeds p i j) :
    r ∈ ground p := Subfield.subset_closure (Set.mem_iUnion₂.mpr ⟨i,j,hr⟩)

/-! ## Quadratic extensions

We will separate one pair radical from the others.
It's enough to show that its product with *any subset*
of the other radicals is not in the base field (here meaning
the field including the widths). This is elementary by
adjoining one square root at a time.
-/

def Span2 (F : Subfield ℝ) (r x : ℝ) := ∃ a ∈ F, ∃ b ∈ F, x = a + b*r

lemma split2 {F : Subfield ℝ} {r a b : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) (h : r ∉ F) (mem : a + b*r ∈ F) : b = 0 := by
  by_contra ne
  apply h
  have := F.div_mem (F.sub_mem mem ha) hb
  rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ ne] at this

lemma radicalStep {F : Subfield ℝ} {r : ℝ} (hr : r^2 ∈ F) :
    ∃ G : Subfield ℝ, F ≤ G ∧ r ∈ G ∧
    ∀ x, x^2 ∈ F → x ∈ G → x ∈ F ∨ x*r ∈ F := by
  by_cases rm : r ∈ F
  · exact ⟨F, le_rfl, rm, fun _ _ h => Or.inl h⟩
  have base {x} (hx : x ∈ F) : Span2 F r x :=
    ⟨x,hx,0,F.zero_mem,by ring⟩
  have inv {x} : Span2 F r x → Span2 F r (x⁻¹) := by
    by_cases hx : x = 0
    · rw [hx, inv_zero]
      exact fun _ => base F.zero_mem
    rintro ⟨a,ha,b,hb,rfl⟩
    have hm := F.sub_mem (F.pow_mem ha 2) (F.mul_mem (F.pow_mem hb 2) hr)
    have ne : a-b*r ≠ 0 := by
      intro e
      have mem : a + -b*r ∈ F := by rw [neg_mul, ← sub_eq_add_neg, e]; exact F.zero_mem
      have := split2 ha (F.neg_mem hb) rm mem
      rw [neg_eq_zero] at this
      exact hx (by simpa [this] using e)
    refine ⟨_, F.div_mem ha hm, _, F.div_mem (F.neg_mem hb) hm, ?_⟩
    have fac : a^2 - b^2*r^2 = (a+b*r)*(a-b*r) := by ring
    rw [fac]
    field_simp
    ring
  let G : Subfield ℝ := {
    carrier := {x | Span2 F r x}
    zero_mem' := base F.zero_mem
    one_mem' := base F.one_mem
    add_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      exact ⟨_, F.add_mem ha hc, _, F.add_mem hb hd, by ring⟩
    neg_mem' := by
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact ⟨_, F.neg_mem ha, _, F.neg_mem hb, by ring⟩
    mul_mem' := by
      rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
      exact ⟨_, F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd) hr),
        _, F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc), by ring⟩
    inv_mem' := fun _ => inv }
  refine ⟨G, fun _ => base, ⟨0,F.zero_mem,1,F.one_mem,by ring⟩, ?_⟩
  rintro x hx ⟨a,ha,b,hb,rfl⟩
  have fac : (a+b*r)^2 = (a^2 + b^2*r^2) + 2*(a*b)*r := by ring
  rw [fac] at hx
  have h := split2 (F.add_mem (F.pow_mem ha _) (F.mul_mem (F.pow_mem hb _) hr))
    (F.mul_mem (show (2:ℝ) ∈ F from ofNat_mem _ _) (F.mul_mem ha hb)) rm hx
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
  rcases h with rfl|rfl
  · right; rw [zero_add, mul_assoc, ← sq]; exact F.mul_mem hb hr
  · left; simpa using ha

lemma separate (F : Subfield ℝ) (P : ℝ → Prop)
    (hp : ∀ x, P x → x^2 ∈ F ∧ x ∉ F)
    (s : Finset ℝ)
    (hr : ∀ r ∈ s, r^2 ∈ F ∧ ∀ x, P x → P (x*r)) :
    ∃ G : Subfield ℝ, F ≤ G ∧ (∀ r ∈ s, r ∈ G) ∧ ∀ x, P x → x ∉ G := by
  induction s using Finset.induction_on with
  | empty => exact ⟨F, le_rfl, by simp, fun x h => (hp x h).2⟩
  | @insert r s _ ih =>
    obtain ⟨G,hg,hgs,hgp⟩ := ih (fun a ha => hr _ (Finset.mem_insert_of_mem ha))
    obtain ⟨hsq,hm⟩ := hr r (Finset.mem_insert_self ..)
    obtain ⟨H,hH,hrH,hstep⟩ := radicalStep (hg hsq)
    refine ⟨H,hg.trans hH,?_,fun x px hx => ?_⟩
    · simpa only [Finset.mem_insert] using
        (fun t (h : t = r ∨ t ∈ s) =>
          h.elim (fun e => e.symm ▸ hrH) (fun he => hH (hgs _ he)))
    · rcases hstep x (hg (hp x px).1) hx with hx|hx
      · exact hgp _ px hx
      · exact hgp _ (hm _ px) hx

/-- Antisymmetrize a functional over the smaller field. -/
lemma anti (G : Subfield ℝ) (r : ℝ) (hsq : r^2 ∈ G) (hr : r ∉ G)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ L : ℂ →+ ℂ, L z ≠ 0 ∧ (∀ a ∈ G, Keeps L a) ∧ Flips L r := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one G hz
  let g (w : ℂ) := ((f w : ℝ) : ℂ)
  have add (x y) : g (x + y) = g x + g y := by simp [g]
  have mul (a : ℝ) (ha : a ∈ G) (x : ℂ) : g (a * x) = a * g x := by
    have : f ((a : ℂ) * x) = (⟨a,ha⟩ : G) * f x := by
      rw [← Complex.real_smul]
      exact f.map_smul ⟨a,ha⟩ x
    simp [g,this]
  let L : ℂ →+ ℂ := {
    toFun w := r*g w - g (r*w)
    map_zero' := by simp [g]
    map_add' := by intros; rw [add, mul_add (r : ℂ) _ _, mul_add, add]; ring }
  refine ⟨L,?_,?_,?_⟩
  · intro e
    have gx : g z = 1 := by simp [g,hf]
    change (r : ℂ)*g z - _ = _ at e
    rw [gx, mul_one, sub_eq_zero] at e
    apply hr
    rw [Complex.ofReal_injective e]
    exact Subtype.property _
  · intro a ha x
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [mul_left_comm (r : ℂ) (a : ℂ) x, mul a ha, mul a ha]
    ring
  · intro x
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← mul_assoc (r:ℂ) (r:ℂ), ← sq, ← Complex.ofReal_pow, mul _ hsq, Complex.ofReal_pow]
    ring

/-! ## A polynomial path

A ring of scalars can be evaluated either at the design, or along
a line. Both evaluations are injective: the first by genericity,
and the second follows since the line passes through the design.
-/

open Polynomial

structure Path where
  R : Type
  [ring : CommRing R]
  now : R →+* ℝ
  move : R →+* ℂ[X]
  now_inj : Function.Injective now
  move_inj : Function.Injective move

attribute [local instance] Path.ring

namespace Path

variable (p : Path)

def Lift (x : ℝ) (X : ℂ[X]) := ∃ a, p.now a = x ∧ p.move a = X

def field := Subfield.closure (p.now.range : Set ℝ)

variable {p} {x y : ℝ} {P Q : ℂ[X]}

lemma Lift.mem (hx : p.Lift x P) : x ∈ p.field :=
  Subfield.subset_closure (by obtain ⟨a,h,_⟩ := hx; exact ⟨a,h⟩)

lemma Lift.mul (hx : p.Lift x P) (hy : p.Lift y Q) : p.Lift (x*y) (P*Q) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a*b,map_mul .., map_mul ..⟩

lemma Lift.sq (hx : p.Lift x P) : p.Lift (x^2) (P^2) := by
  simpa only [pow_two] using hx.mul hx

lemma Lift.add (hx : p.Lift x P) (hy : p.Lift y Q) : p.Lift (x+y) (P+Q) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a+b,map_add .., map_add ..⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} {g : ι → ℂ[X]}
    (h : ∀ i ∈ s, p.Lift (f i) (g i)) : p.Lift (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨0, map_zero _, map_zero _⟩
  | @insert _ _ ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Order-one root obstruction to being a square. -/
def Simple (p : Path) (x : ℝ) :=
  ∃ P : ℂ[X], p.Lift (x^2) P ∧ P.natTrailingDegree = 1

lemma Simple.out (hx : p.Simple x) : x ∉ p.field := by
  obtain ⟨_, ⟨a, h, rfl⟩, one⟩ := hx
  have na : p.move a ≠ 0 := by intro e; simp [e] at one
  have nx : x ≠ 0 := by
    intro e
    have : a = 0 := p.now_inj (by rw [h, map_zero, e]; norm_num)
    exact na (by rw [this,map_zero])
  intro hm
  obtain ⟨y,hy,z,hz,frac⟩ := Subfield.mem_closure_iff.mp hm
  have sub : Subring.closure (p.now.range : Set ℝ) ≤ p.now.range :=
    Subring.closure_le.mpr (fun _ h => h)
  obtain ⟨b,rfl⟩ := sub hy
  obtain ⟨c,rfl⟩ := sub hz
  rw [← frac, div_ne_zero_iff] at nx
  have e : b*b = a * (c*c) := p.now_inj (by
    rw [map_mul, map_mul, map_mul, h, (div_eq_iff nx.2).mp frac]
    ring)
  have eq := congrArg natTrailingDegree (congrArg p.move e)
  have ne {r} (hr : p.now r ≠ 0) : p.move r ≠ 0 :=
    fun h => hr (by rw [p.move_inj (h.trans (map_zero _).symm), map_zero])
  rw [map_mul, map_mul, map_mul, natTrailingDegree_mul (ne nx.1) (ne nx.1),
      natTrailingDegree_mul na (mul_ne_zero (ne nx.2) (ne nx.2)),
      natTrailingDegree_mul (ne nx.2) (ne nx.2)] at eq
  omega

def Away (p : Path) (x : ℝ) :=
  ∃ P : ℂ[X], p.Lift (x^2) P ∧ P.coeff 0 ≠ 0

lemma Simple.mul (hx : p.Simple x) (hy : p.Away y) : p.Simple (x*y) := by
  obtain ⟨P,hp,p1⟩ := hx
  obtain ⟨Q,hq,q0⟩ := hy
  refine ⟨P*Q, (mul_pow x y 2).symm ▸ hp.mul hq, ?_⟩
  have pn : P ≠ 0 := by rintro rfl; simp at p1
  have qn : Q ≠ 0 := by rintro rfl; simp at q0
  rw [natTrailingDegree_mul pn qn, p1, natTrailingDegree_eq_zero.mpr (Or.inr q0), add_zero]

lemma Simple.punch (hx : p.Simple x) (s : Finset ℝ) (z : ℂ) (hz : z ≠ 0) :
    ∃ L : ℂ →+ ℂ, L z ≠ 0 ∧ Flips L x ∧
      (∀ a ∈ p.field, Keeps L a) ∧ (∀ a ∈ s, p.Away a → Keeps L a) := by
  classical
  have mem {x} (hx : p.Simple x) : x^2 ∈ p.field := by
    obtain ⟨_,h,_⟩ := hx
    exact h.mem
  have roots (a) (ha : a ∈ s.filter p.Away) :
      a^2 ∈ p.field ∧ ∀ x, p.Simple x → p.Simple (x*a) := by
    have hr := (Finset.mem_filter.mp ha).2
    refine ⟨?_, fun _ h => h.mul hr⟩
    obtain ⟨_,h,_⟩ := hr
    exact h.mem
  obtain ⟨G,ge,inc,out⟩ := separate p.field p.Simple (fun _ h => ⟨mem h,h.out⟩) _ roots
  obtain ⟨L,Lz,k,f⟩ := anti G x (ge (mem hx)) (out x hx) z hz
  exact ⟨L,Lz,f, fun _ ha => k _ (ge ha),
    fun a ha aw => k a (inc a (Finset.mem_filter.mpr ⟨ha,aw⟩))⟩

end Path

lemma interpolation {ι : Type} (F : Subfield ℝ) (x : ι → ℝ)
    (ind : AlgebraicIndependent F x) (f : ι → ℂ[X]) (through : ∀ i, (f i).eval 1 = x i) :
    ∃ p : Path, (∀ a ∈ F, p.Lift a (C a)) ∧ ∀ i, p.Lift (x i) (f i) := by
  let g := C.comp (Complex.ofRealHom.comp F.subtype)
  let now := (MvPolynomial.aeval (R := F) x).toRingHom
  let move := MvPolynomial.eval₂Hom g f
  have commute : (evalRingHom 1).comp move = Complex.ofRealHom.comp now := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [move, g, now]
      rfl
    · intro i
      simp [move, now, through]
  have inj : Function.Injective move := by
    have n : Function.Injective now := ind
    intro a b e
    apply n
    apply Complex.ofReal_injective
    change (Complex.ofRealHom.comp now) a = (Complex.ofRealHom.comp now) b
    rw [← commute]
    exact congrArg (evalRingHom 1) e
  refine ⟨⟨_,now,move,ind,inj⟩, ?_, ?_⟩
  · intro a ha
    exact ⟨MvPolynomial.C (⟨a,ha⟩ : F), MvPolynomial.aeval_C _ _, MvPolynomial.eval₂Hom_C _ _ _⟩
  · intro i
    refine ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _, ?_⟩
    simp [move]

/-! ## The slope hyperplane -/
open Complex (I)

def segment (u v : ℂ) : ℂ[X] := C u + C (v-u)*X

lemma segment_zero (u v) : (segment u v).coeff 0 = u := by simp [segment]
lemma segment_one (u v) : (segment u v).coeff 1 = v-u := by simp [segment]

lemma segment_sum (c x : Fin n → ℝ) (u : Fin n → ℂ)
    (hx : ∑ k, c k * x k = 0) (hu : ∑ k, c k * u k = 0) :
    ∑ k, C (c k : ℂ) * segment (u k) (x k) = 0 := by
  have eq : ∑ k, (c k : ℂ) * x k = 0 := by exact_mod_cast hx
  simp only [segment, mul_add, ← mul_assoc, ← map_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← map_sum, mul_sub, Finset.sum_sub_distrib, eq, hu]
  simp

lemma viaSlope (F : Subfield ℝ) (c x : Fin n → ℝ) (i : Fin n)
    (ind : AlgebraicIndependent F (fun k : {k // k ≠ i} => x k.1))
    (cm : ∀ k, c k ∈ F) (cn : c i ≠ 0) (hx : ∑ k, c k * x k = 0)
    (u : Fin n → ℂ) (hu : ∑ k, c k * u k = 0) :
    ∃ p : Path, (∀ a ∈ F, p.Lift a (C a)) ∧ ∀ k, p.Lift (x k) (segment (u k) (x k)) := by
  let line k := segment (u k) (x k)
  obtain ⟨p,base,h⟩ := interpolation _ _ ind (fun k => line k.1) (by intro; simp [line,segment])
  refine ⟨p,base,?_⟩
  have sum : ∑ k, C (c k : ℂ) * line k = 0 := segment_sum c x u hx hu
  have rest : p.Lift (∑ k ∈ Finset.univ.erase i, c k * x k)
      (∑ k ∈ Finset.univ.erase i, C (c k : ℂ) * line k) :=
    Path.sum fun k hk => (base _ (cm k)).mul (h ⟨k,(Finset.mem_erase.mp hk).1⟩)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hx sum
  rw [eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left sum] at rest
  have recover := (base _ (F.neg_mem (F.inv_mem (cm i)))).mul rest
  rw [neg_mul_neg, inv_mul_cancel_left₀ cn, Complex.ofReal_neg, map_neg, neg_mul_neg,
    ← mul_assoc, ← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ cn,
    Complex.ofReal_one, map_one, one_mul] at recover
  intro k
  rcases eq_or_ne k i with rfl|ne
  · exact recover
  · exact h ⟨k,ne⟩

/-! ## Not colliding with the other radicals

In the complexified hyperplane, we aim for a zero of just
one radicand. Take our two selected coordinates orthogonal as real
vectors, in the correct ratio of lengths, such that their weighted
sum is real. Take all other coordinates real and nonzero. They'll
be distinguished from either of the selected coordinates, both of
which have *nonreal* square.
-/

structure Aim (i j : Fin n) (a b : ℝ) (u : Fin n → ℂ) : Prop where
  ne : i ≠ j
  pa : 0 < a
  pb : 0 < b
  hit : a * u i ^ 2 + b * u j ^ 2 = 0
  side : ((u i)^2).im ≠ 0
  real (k) : k ≠ i → k ≠ j → ∃ x : ℝ, u k = x ∧ x ≠ 0

lemma pairAim {a b c d : ℝ} (pa : 0 < a) (pb : 0 < b) (cn : c ≠ 0) (dn : d ≠ 0) :
    ∃ x y : ℂ, ∃ s : ℝ, a*x^2 + b*y^2 = 0 ∧ (x^2).im ≠ 0 ∧ c*x + d*y = s ∧ s ≠ 0 := by
  let t := √(a/b)
  have pt : 0 < t := by unfold t; positivity
  let x := (c : ℂ) - I * (d*t : ℝ)
  refine ⟨x, I*t*x, c^2 + (d*t)^2, ?_, ?_, ?_, by positivity⟩
  · have h : t^2 * b = a := by
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ pb.ne']
    rw [mul_pow, mul_pow, Complex.I_sq, ← h]
    push_cast; ring
  · rw [sq, Complex.mul_im, mul_comm x.im, ← two_mul]
    simp [x,cn,dn,pt.ne']
  · unfold x
    push_cast
    linear_combination -(d*t)^2 * Complex.I_sq

variable {a b : ℝ} {i j k l : Fin n}

lemma aim (pa : 0 < a) (pb : 0 < b) (ne : i ≠ j) (many : 2 < n)
    (c : Fin n → ℝ) (nz : ∀ i, c i ≠ 0) :
    ∃ u, Aim i j a b u ∧ ∑ k, c k * u k = 0 := by
  obtain ⟨x,y,s,hit,side,eq,se⟩ := pairAim pa pb (nz i) (nz j)
  let rest := (Finset.univ.erase i).erase j
  have jm : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_univ _⟩
  have rn : (rest.card : ℝ) ≠ 0 := by
    norm_cast
    rw [Finset.card_erase_of_mem jm, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  let r := -s / rest.card
  let u (k) : ℂ := if k = i then x else if k = j then y else (r / c k : ℝ)
  have ui : u i = x := ite_eq_left rfl
  have uj : u j = y := by simp [u,ne.symm]
  refine ⟨u, ⟨ne,pa,pb, by rwa [ui,uj], by rwa [ui], ?_⟩, ?_⟩
  · intro k ki kj
    exact ⟨r / c k, by simp [u,ki,kj],
      div_ne_zero (div_ne_zero (neg_ne_zero.mpr se) rn) (nz k)⟩
  · have tail : ∑ k ∈ rest, c k * u k = (-s : ℝ) := by
      trans ∑ _k ∈ rest, (r:ℂ)
      · apply Finset.sum_congr rfl
        intro k km
        rw [show u k = (r / c k : ℝ) from by
          have ⟨kj,hk⟩ := Finset.mem_erase.mp km
          simp [u,kj,(Finset.mem_erase.mp hk).1]]
        exact_mod_cast mul_div_cancel₀ _ (nz k)
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact_mod_cast mul_div_cancel₀ _ rn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ jm,
      tail, ui, uj, ← add_assoc, eq, Complex.ofReal_neg, add_neg_cancel]

lemma imag_eq {a b : ℝ} {x y : ℂ} (h : a*x+b*y = 0) : a*x.im + b*y.im = 0 := by
  simpa using congrArg Complex.im h

namespace Aim

variable {u : Fin n → ℂ} (h : Aim i j a b u)
include h

lemma also : (u j ^ 2).im ≠ 0 := by
  intro e
  have he := imag_eq h.hit
  rw [e,mul_zero,add_zero] at he
  exact mul_ne_zero h.pa.ne' h.side he

lemma flag (k) : (u k ^ 2).im ≠ 0 ↔ k = i ∨ k = j := by
  constructor
  · contrapose!
    rintro ⟨ki,kj⟩
    obtain ⟨_,he,_⟩ := h.real k ki kj
    rw [he, ← Complex.ofReal_pow, Complex.ofReal_im]
  · rintro (rfl|rfl)
    · exact h.side
    · exact h.also

lemma ratio {c d : ℝ} (eq : c*u i ^ 2 + d*u j ^ 2 = 0) : a*d = b*c := by
  apply mul_right_cancel₀ h.side
  linear_combination d * imag_eq h.hit - b * imag_eq eq

lemma miss {c d : ℝ} (pc : 0 < c) (pd : 0 < d)
    (fwd : k = i → l = j → a*d ≠ b*c)
    (back : k = j → l = i → a*c ≠ b*d) :
    c*u k ^ 2 + d*u l ^ 2 ≠ 0 := by
  intro eq
  have ee := imag_eq eq
  by_cases mk : k = i ∨ k = j
  · have nz := (h.flag k).mpr mk
    have ne : k ≠ l := by
      rintro rfl
      rw [← add_mul] at ee
      exact mul_ne_zero (add_pos pc pd).ne' nz ee
    have ml : (u l ^ 2).im ≠ 0 := by
      intro e
      rw [e,mul_zero,add_zero] at ee
      exact mul_ne_zero pc.ne' nz ee
    rcases mk with rfl|rfl <;> rcases (h.flag l).mp ml with rfl|rfl
    · exact ne rfl
    · exact fwd rfl rfl (h.ratio eq)
    · exact back rfl rfl (h.ratio ((add_comm ..).trans eq))
    · exact ne rfl
  · have zk : (u k ^ 2).im = 0 := not_not.mp (mt (h.flag k).mp mk)
    rw [zk,mul_zero,zero_add] at ee
    have ml := mt (h.flag l).mpr (not_not.mpr ((mul_eq_zero.mp ee).resolve_left pd.ne'))
    obtain ⟨x,ex,nx⟩ := h.real k (not_or.mp mk).1 (not_or.mp mk).2
    obtain ⟨y,ey,_⟩ := h.real l (not_or.mp ml).1 (not_or.mp ml).2
    rw [ex,ey] at eq
    apply (show 0 < c*x^2 + d*y^2 by positivity).ne'
    exact_mod_cast eq

lemma cross {x y : ℝ} (nx : x ≠ 0) :
    a*x*u i + b*y*u j ≠ (0:ℂ) := by
  intro e
  have q : ((a*x : ℂ)^2 * u i ^ 2) = (b*y : ℂ)^2 * u j ^ 2 := by
    rw [← mul_pow, ← mul_pow, eq_neg_of_add_eq_zero_left e, neg_sq]
  have r := h.ratio (c := (a*x)^2) (d := -(b*y)^2) (by
    push_cast
    rw [q, neg_mul, add_neg_cancel])
  have := h.pa
  have := h.pb
  rw [mul_neg] at r
  exact (show -(a*(b*y)^2) ≤ 0 from neg_nonpos.mpr (by positivity)).not_gt
    (r.symm ▸ show 0 < b*(a*x)^2 by positivity)

end Aim

def throughPoly (u : Fin n → ℂ) (x : Fin n → ℝ) (i j : Fin n) (a b : ℝ) : ℂ[X] :=
  C (a:ℂ) * (segment (u i) (x i))^2 + C (b:ℂ) * (segment (u j) (x j))^2

variable {u : Fin n → ℂ} {x : Fin n → ℝ}

lemma throughLift (p : Path) (l : ∀ k, p.Lift (x k) (segment (u k) (x k)))
    (la : p.Lift a (C a)) (lb : p.Lift b (C b)) (pa : 0 < a) (pb : 0 < b) :
    p.Lift (√(rad x a b i j)^2) (throughPoly u x i j a b) := by
  unfold rad
  rw [Real.sq_sqrt (by positivity)]
  exact (la.mul (l i).sq).add (lb.mul (l j).sq)

lemma throughZero :
    (throughPoly u x i j a b).coeff 0 = a*u i ^ 2 + b*u j ^ 2 := by
  simp [throughPoly, segment_zero, sq]

lemma throughOne (h : Aim i j a b u) (ne : x i ≠ 0) :
    (throughPoly u x i j a b).coeff 1 ≠ 0 := by
  intro e
  simp only [throughPoly, coeff_add, coeff_C_mul] at e
  simp only [sq, mul_coeff_one,
    segment_zero, segment_one] at e
  apply h.cross (y := x j) ne
  linear_combination e/2 + h.hit

lemma throughSimple (p : Path) (l : ∀ k, p.Lift (x k) (segment (u k) (x k)))
    (la : p.Lift a (C a)) (lb : p.Lift b (C b))
    (h : Aim i j a b u) (ne : x i ≠ 0) :
    p.Simple √(rad x a b i j) := by
  refine ⟨_, throughLift p l la lb h.pa h.pb, ?_⟩
  have hi := throughOne h ne
  have lo : (throughPoly u x i j a b).coeff 0 = 0 := throughZero.trans h.hit
  apply Nat.le_antisymm (natTrailingDegree_le_of_ne_zero hi)
  apply Nat.one_le_iff_ne_zero.mpr
  intro hz
  rw [(natTrailingDegree_eq_zero.mp hz).resolve_right (not_not.mpr lo), coeff_zero] at hi
  exact hi rfl

lemma throughAway (p : Path) (ll : ∀ k, p.Lift (x k) (segment (u k) (x k)))
    (h : Aim i j a b u)
    {c d : ℝ} (pc : 0 < c) (pd : 0 < d) (lc : p.Lift c (C c)) (ld : p.Lift d (C d))
    (fwd : k = i → l = j → a*d ≠ b*c)
    (back : k = j → l = i → a*c ≠ b*d) :
    p.Away √(rad x c d k l) :=
  ⟨_, throughLift p ll lc ld pc pd, by rw [throughZero]; exact h.miss pc pd fwd back⟩

/-! ## Application to a plan -/
variable {p : Plan n}

public lemma meet_pos (g : p.Good) (i j) : 0 < meet p i j := by
  have := g.R_pos i
  have := g.g_pos
  unfold meet Plan.V
  positivity

public lemma C_pos (g : p.Good) (i) : 0 < p.C i :=
  Real.sqrt_pos.mp ((div_pos_iff_of_pos_right (g.ip_pos i)).mp (g.width_pos i))

lemma tune_ne (g : p.Good) (i) : tune p i ≠ 0 := by
  have := g.R_pos i
  have := g.m_pos i
  have := g.T_ne i
  have := C_pos g i
  unfold tune Pattern.kick
  exact div_ne_zero (div_ne_zero (mul_ne_zero (by positivity)
    (pow_ne_zero _ (neg_ne_zero.mpr (g.T_ne i)))) (by positivity)) (by positivity)

lemma slope (g : p.Good) : ∑ i, tune p i * p.ip i = 0 := by
  rw [← g.cancel]
  unfold Plan.slope Plan.width tune
  apply Finset.sum_congr rfl
  intros
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

public lemma tau_swap (p : Pattern n) (i j) : p.tau i j = p.tau j i := by
  conv_lhs => unfold Pattern.tau; rw [← neg_div_neg_eq]
  unfold Pattern.tau
  congr 1 <;> ring

lemma ratios (g : p.Good) (ne : i ≠ j) :
    meet p j i * p.g⁻¹ ≠ meet p i j * p.C j := by
  unfold meet
  rw [tau_swap, ← div_eq_mul_inv]
  exact (g.separate i j ne).symm

public lemma join_symm (p : Plan n) (i j) : joinRoot p i j = joinRoot p j i := by
  unfold joinRoot rad
  rw [add_comm]

structure Flipped (p : Plan n) (L : ℂ →+ ℂ) (s : Finset (Fin n × Fin n)) : Prop where
  keep (i j : Fin n) : ∀ r ∈ seeds p i j, Keeps L r
  width (i : Fin n) : Keeps L (p.ip i)
  air (i j : Fin n) : Keeps L (airRoot p i j)
  pair (i j : Fin n) : i < j →
    if (i,j) ∈ s then Flips L (joinRoot p i j) else Keeps L (joinRoot p i j)

lemma single (g : p.Good) (w : p.Widths) (ne : i < j) (z : ℂ) (hz : z ≠ 0) :
    ∃ L, Flipped p L {(i,j)} ∧ L z ≠ 0 := by
  obtain ⟨u,h,hu⟩ := aim (meet_pos g j i) (meet_pos g i j) ne.ne
    (lt_of_lt_of_le (by decide) g.many) (tune p) (tune_ne g)
  obtain ⟨q,base,l⟩ := viaSlope (ground p) _ _ i (w i)
    (fun k => seed_mem p k k (by simp [seeds])) (tune_ne g i) (slope g) u hu
  have liftMeet (k l) := base (meet p k l) (seed_mem p k l (by simp [seeds]))
  have hit : q.Simple (joinRoot p i j) :=
    throughSimple q l (liftMeet ..) (liftMeet ..) h (g.ip_pos i).ne'
  let roots (f : Fin n → Fin n → ℝ) := Finset.univ.image (Function.uncurry f)
  have mem (f) (k l : Fin n) : f k l ∈ roots f :=
    Finset.mem_image.mpr ⟨(k,l), Finset.mem_univ _, rfl⟩
  obtain ⟨L,Lz,f,k,aw⟩ := hit.punch (roots (airRoot p) ∪ roots (joinRoot p)) z hz
  refine ⟨L, ⟨fun i j _ hr => k _ (base _ (seed_mem p i j hr)).mem,
    fun i => k _ (l i).mem, ?_, ?_⟩, Lz⟩
  · intro m n
    apply aw _ (Finset.mem_union_left _ (mem ..))
    refine throughAway q l h (C_pos g _) (inv_pos.mpr g.g_pos)
      (base _ (seed_mem p n n (by simp [seeds])))
      (base _ ((ground p).inv_mem (seed_mem p i i (by simp [seeds])))) ?_ ?_
    · rintro rfl rfl
      exact ratios g ne.ne
    · rintro rfl rfl
      exact (ratios g ne.ne.symm).symm
  · intro m n mn
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    split
    · next e => obtain ⟨rfl,rfl⟩ := e; exact f
    next e =>
      apply aw _ (Finset.mem_union_right _ (mem ..))
      refine throughAway q l h (meet_pos g ..) (meet_pos g ..)
        (liftMeet ..) (liftMeet ..) ?_ ?_
      · rintro rfl rfl; exact (e ⟨rfl,rfl⟩).elim
      · rintro rfl rfl; exact (lt_asymm ne mn).elim

lemma Keeps.comp {L M : ℂ →+ ℂ} {r : ℝ} (l : Keeps L r) (m : Keeps M r) :
    Keeps (L.comp M) r := by
  intro x
  rw [AddMonoidHom.comp_apply, m, l]
  rfl

lemma multiple (g : p.Good) (w : p.Widths) (z : ℂ) (hz : z ≠ 0)
    (s : Finset (Fin n × Fin n)) (ord : ∀ a ∈ s, a.1 < a.2) :
    ∃ L, Flipped p L s ∧ L z ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have k (r) : Keeps (AddMonoidHom.id _) r := fun _ => rfl
    exact ⟨_, ⟨fun _ _ r _ => k r, fun _ => k _, fun _ _ => k _,
      fun _ _ _ => by simpa only [Finset.notMem_empty, ↓reduceIte] using k _⟩,hz⟩
  | @insert a s ne ih =>
    obtain ⟨i,j⟩ := a
    obtain ⟨M,m,mz⟩ := ih (fun a ha => ord _ (Finset.mem_insert_of_mem ha))
    obtain ⟨L,l,lz⟩ := single g w (ord _ (Finset.mem_insert_self ..)) (M z) mz
    refine ⟨L.comp M, ⟨fun i j r h => (l.keep i j r h).comp (m.keep i j r h),
      fun i => (l.width i).comp (m.width i), fun i j => (l.air i j).comp (m.air i j), ?_⟩, lz⟩
    intro a b h
    have mm := m.pair a b h
    have ll := l.pair a b h
    simp only [Finset.mem_singleton] at ll
    simp only [Finset.mem_insert]
    by_cases e : (a,b) = (i,j)
    · rw [ite_eq_left (Or.inl e)]
      rw [ite_eq_left e] at ll
      rw [ite_eq_right (by rw [e]; exact ne)] at mm
      intro x
      rw [AddMonoidHom.comp_apply, mm, ll]
      rfl
    rw [ite_eq_right e] at ll
    simp only [or_iff_right e]
    split
    · next h =>
        rw [ite_eq_left h] at mm
        intro x
        rw [AddMonoidHom.comp_apply, mm, neg_mul, map_neg, ll, neg_mul]
        rfl
    · next h =>
        rw [ite_eq_right h] at mm
        exact ll.comp mm

public theorem theory : @FlipTheory geometry where
  transport p g w z hz := by
    obtain ⟨L,h,Lz⟩ := multiple g w z hz (Finset.univ.filter (fun a => a.1 < a.2))
      (fun _ ha => (Finset.mem_filter.mp ha).2)
    refine ⟨L,Lz, h.keep, h.width, h.air, ?_⟩
    have pair (i j) (ne : i < j) : Flips L (joinRoot p i j) := by simpa [ne] using h.pair i j ne
    intro i j ne
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact pair i j ij
    rw [join_symm]
    exact pair j i ji

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Reverse.theory

end

open WGeo
open scoped Real ComplexConjugate

variable {n : ℕ}

@[expose] public section

/-! ## Nondegeneracy

The limiting Hessians. Negative pair squares, positive external
diagonal. In the k=0 block we give two rows (`hZ` for displacement,
`hY` for boost); in k=1 there is just the tilt row. Coordinates in
the raw-mass convention.
-/

variable (p : Plan n)

def pairWeight (i j : Fin n) :=
  let d := distSize p i j
  p.m i * p.m j * 4 * |(p.T i - p.T j) / d|^3 / d *
    (p.ip i * p.ip j / (√π * joinRoot p i j))

def tiltWeight (i j : Fin n) :=
  ((p.tau i j - p.T i)^2 + p.R i ^ 2) / 2 * pairWeight p i j

def cusp (i : Fin n) := p.T i ^ 2 / (p.T i^2 + p.R i ^ 2)

def rise (i : Fin n) :=
  p.m i * ∑ j, p.m j * cusp p j *
    (2 * p.ip i * p.ip j / (√π * airRoot p i j))

def height (z y : Fin n → ℂ) (i j : Fin n) := z i + p.tau i j * y i

def kickZ (z y : Fin n → ℂ) (i j : Fin n) :=
  -(pairWeight p i j * (height p z y i j - height p z y j i))

def hZ (z y : Fin n → ℂ) (i : Fin n) := ∑ j, kickZ p z y i j

def hY (z y : Fin n → ℂ) (i : Fin n) :=
  (∑ j, p.tau i j * kickZ p z y i j) + rise p i * y i

def hTilt (v : Fin n → ℂ) (i : Fin n) :=
  (∑ j, -(tiltWeight p i j * (v i - v j))) + (rise p i / 2 : ℝ) * v i

end

section
variable {L : ℂ →+ ℂ} {a b : ℝ}

lemma Keeps.mul (ha : Keeps L a) (hb : Keeps L b) : Keeps L (a*b) := by
  intro
  rw [Complex.ofReal_mul, mul_assoc, ha, hb, mul_assoc]

lemma Keeps.sub (ha : Keeps L a) (hb : Keeps L b) : Keeps L (a-b) := by
  intro
  rw [Complex.ofReal_sub, sub_mul, map_sub, ha, hb, sub_mul]

lemma Keeps.add (ha : Keeps L a) (hb : Keeps L b) : Keeps L (a+b) := by
  intro
  rw [Complex.ofReal_add, add_mul, map_add, ha, hb, add_mul]

lemma Keeps.pow (ha : Keeps L a) (n : ℕ) : Keeps L (a^n) := by
  induction n with
  | zero => intro; simp
  | succ n ih => rw [pow_succ]; exact ih.mul ha

lemma Keeps.abs (ha : Keeps L a) : Keeps L |a| := by
  rcases abs_choice a with h|h <;> rw [h]
  · exact ha
  intro
  rw [Complex.ofReal_neg, neg_mul, map_neg, ha, neg_mul]

lemma Keeps.num (n : ℕ) [n.AtLeastTwo] : Keeps L ofNat(n) := by
  intro z
  simpa only [nsmul_eq_mul, Complex.ofReal_ofNat, Nat.cast_ofNat] using map_nsmul L ofNat(n) z

lemma Keeps.sum (f : Fin n → ℝ) (h : ∀ i, Keeps L (f i)) : Keeps L (∑ i, f i) := by
  intro
  rw [Complex.ofReal_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i _

lemma Keeps.div (ha : Keeps L a) (hb : Keeps L b) : Keeps L (a/b) := by
  rcases eq_or_ne b 0 with rfl|ne
  · intro; simp
  intro z
  have nz := Complex.ofReal_ne_zero.mpr ne
  apply mul_left_cancel₀ nz
  rw [← hb, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ nz, ha,
    ← mul_assoc, mul_div_cancel₀ _ nz]

lemma Keeps.div_flip (ha : Keeps L a) (hb : Flips L b) : Flips L (a/b) := by
  rcases eq_or_ne b 0 with rfl|ne
  · intro; simp
  intro z
  have nz := Complex.ofReal_ne_zero.mpr ne
  apply mul_left_cancel₀ (neg_ne_zero.mpr nz)
  rw [← hb, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _ nz, ha,
    ← mul_assoc, neg_mul_neg, mul_div_cancel₀ _ nz]

lemma Keeps.mul_flip (ha : Keeps L a) (hb : Flips L b) : Flips L (a*b) := by
  intro
  rw [Complex.ofReal_mul, mul_assoc, ha, hb, ← mul_assoc, mul_neg]

end

variable {p : Plan n}

namespace Flip
variable {L : ℂ →+ ℂ} (h : Flip p L)
include h

lemma keeps_T (i) : Keeps L (p.T i) := h.keep i i _ (by simp [seeds])
lemma keeps_R (i) : Keeps L (p.R i) := h.keep i i _ (by simp [seeds])
lemma keeps_m (i) : Keeps L (p.m i) := h.keep i i _ (by simp [seeds])
lemma keeps_cross (i) : Keeps L (p.cross i) := h.keep i i _ (by simp [seeds])
lemma keeps_tau (i j) : Keeps L (p.tau i j) := h.keep i j _ (by simp [seeds])

lemma weight (i j) (ne : i ≠ j) : Flips L (pairWeight p i j) := by
  have d := h.keep i j (distSize p i j) (by simp [seeds])
  have pi := h.keep i i (√π) (by simp [seeds])
  have s := (((h.keeps_T i).sub (h.keeps_T j)).div d).abs.pow 3
  exact (((((h.keeps_m i).mul (h.keeps_m j)).mul (.num 4)).mul s).div d).mul_flip
    (((h.width i).mul (h.width j)).div_flip (pi.mul_flip (h.pair i j ne)))

lemma tilt (i j) (ne : i ≠ j) : Flips L (tiltWeight p i j) :=
  (((((h.keeps_tau i j).sub (h.keeps_T i)).pow 2).add ((h.keeps_R i).pow 2)).div
    (.num 2)).mul_flip (h.weight i j ne)

lemma keeps_rise (i) : Keeps L (rise p i) := by
  have pi := h.keep i i (√π) (by simp [seeds])
  unfold rise cusp
  refine (h.keeps_m i).mul (Keeps.sum _ (fun j => ?_))
  have t := (h.keeps_T j).pow 2
  exact ((h.keeps_m j).mul (t.div (t.add ((h.keeps_R j).pow 2)))).mul
    ((((Keeps.num 2).mul (h.width i)).mul (h.width j)).div (pi.mul (h.air i j)))

end Flip

public lemma pair_diag (p : Plan n) (i) : pairWeight p i i = 0 := by
  simp [pairWeight]

public lemma pair_symm (p : Plan n) (i j) : pairWeight p i j = pairWeight p j i := by
  have d : distSize p i j = distSize p j i := by
    unfold distSize
    rw [add_comm (p.R i), ← neg_sub (p.T j) (p.T i), neg_sq]
  simp only [pairWeight, abs_div]
  rw [d, abs_sub_comm, join_symm, mul_comm (p.ip i), mul_comm (p.m i)]

public lemma height_radius (g : p.Good) (i j) :
    (p.tau i j - p.T i)^2 + p.R i ^ 2 = (p.tau i j - p.T j)^2 + p.R j ^ 2 := by
  rcases eq_or_ne i j with rfl|ne
  · rfl
  have e := div_mul_cancel₀ (p.T i ^ 2 + p.R i ^ 2 - (p.T j ^ 2 + p.R j ^ 2))
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (g.T_inj.ne ne)))
  change p.tau i j * _ = _ at e
  linear_combination -e

public lemma tilt_symm (g : p.Good) (i j) : tiltWeight p i j = tiltWeight p j i := by
  unfold tiltWeight
  rw [height_radius g, tau_swap, pair_symm]

section
variable (g : p.Good)
include g

public lemma distSize_pos (i j) : 0 < distSize p i j := by
  have := g.R_pos i
  have := g.R_pos j
  unfold distSize; positivity

public lemma joinRoot_pos (i j) : 0 < joinRoot p i j := by
  have := meet_pos g i j
  have := meet_pos g j i
  have := g.ip_pos i
  unfold joinRoot rad; positivity

public lemma airRoot_pos (i j) : 0 < airRoot p i j := by
  have := C_pos g j
  have := g.ip_pos i
  have := g.g_pos
  unfold airRoot rad; positivity

public lemma pair_pos (i j) (ne : i ≠ j) : 0 < pairWeight p i j := by
  have := g.m_pos i
  have := g.m_pos j
  have := g.ip_pos i
  have := g.ip_pos j
  have := sub_ne_zero.mpr (g.T_inj.ne ne)
  have := distSize_pos g i j
  have := joinRoot_pos g i j
  unfold pairWeight; dsimp; positivity

lemma tilt_pos (i j) (ne : i ≠ j) : 0 < tiltWeight p i j := by
  have := pair_pos g i j ne
  have := g.R_pos i
  unfold tiltWeight; positivity

public lemma cusp_pos (i) : 0 < cusp p i := by
  have := g.T_ne i
  unfold cusp; positivity

public lemma rise_pos (i) : 0 < rise p i := by
  apply mul_pos (g.m_pos _)
  apply Finset.sum_pos _ ⟨i, Finset.mem_univ _⟩
  intro j _
  have := g.m_pos j
  have := cusp_pos g j
  have := airRoot_pos g i j
  have := g.ip_pos i
  have := g.ip_pos j
  positivity

end

def edge (a : Fin n → Fin n → ℝ) (q : Fin n → Fin n → ℂ)
    (L : ℂ →+ ℂ) (i j : Fin n) :=
  conj (L (q i j)) * L (-(a i j * (q i j - q j i)))

lemma edge_pos (a : Fin n → Fin n → ℝ) (sym : ∀ i j, a i j = a j i)
    (q : Fin n → Fin n → ℂ) (L : ℂ →+ ℂ)
    (flip : ∀ i j, i ≠ j → Flips L (a i j)) (i j : Fin n) :
    edge a q L i j + edge a q L j i =
      (a i j : ℂ) * Complex.normSq (L (q i j - q j i)) := by
  unfold edge
  rcases eq_or_ne i j with rfl|ne
  · simp
  rw [sym j i, map_neg, map_neg, flip i j ne, flip i j ne,
    ← Complex.mul_conj, map_sub, map_sub, map_sub]
  ring

lemma positive (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ)
    (sym : ∀ i j, a i j = a j i)
    (pa : ∀ i j, i ≠ j → 0 < a i j)
    (pb : ∀ i, 0 < b i)
    (q : Fin n → Fin n → ℂ) (y : Fin n → ℂ) (L : ℂ →+ ℂ)
    (flip : ∀ i j, i ≠ j → Flips L (a i j))
    (keep : ∀ i, Keeps L (b i))
    (zero : (∑ i, ∑ j, edge a q L i j) + (∑ i, conj (L (y i)) * L (b i * y i)) = 0) :
    (∀ i, L (y i) = 0) ∧ (∀ i j, L (q i j - q j i) = 0) := by
  let A i j := a i j * Complex.normSq (L (q i j - q j i))
  let B i := b i * Complex.normSq (L (y i))
  have en : (∑ i, ∑ j, A i j) + (∑ i, 2 * B i) = 0 := by
    apply Complex.ofReal_injective
    have eq (i j) : (A i j : ℂ) = edge a q L i j + edge a q L j i :=
      (Complex.ofReal_mul ..).trans (edge_pos a sym q L flip i j).symm
    have bq (i) : (B i : ℂ) = conj (L (y i)) * L (b i * y i) := by
      unfold B
      rw [keep i, Complex.ofReal_mul, ← Complex.mul_conj]
      ring
    push_cast
    simp_rw [eq,bq, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => edge a q L j i), ← Finset.mul_sum]
    linear_combination 2*zero
  have na i j : 0 ≤ A i j := by
    rcases eq_or_ne i j with rfl|ne
    · simp [A]
    exact mul_nonneg (pa i j ne).le (Complex.normSq_nonneg _)
  have nb i : 0 ≤ 2 * B i := mul_nonneg (by norm_num)
    (mul_nonneg (pb i).le (Complex.normSq_nonneg _))
  have na' i : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => na i j
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => na' i)
    (Finset.sum_nonneg fun i _ => nb i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => na' i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nb i)] at en
  constructor
  · intro i
    simpa [B,(pb i).ne'] using en.2 i (Finset.mem_univ _)
  · intro i j
    rcases eq_or_ne i j with rfl|ne
    · simp
    simpa [A,(pa i j ne).ne'] using
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => na i j)).mp
        (en.1 i (Finset.mem_univ _)) j (Finset.mem_univ _)

variable [AlgebraBase] [FlipTheory] (g : p.Good) (w : p.Widths)
include g w

lemma testFlips (x : ℂ) (h : ∀ L, Flip p L → L x = 0) : x = 0 := by
  by_contra ne
  obtain ⟨_,hn,hf⟩ := FlipTheory.transport p g w x ne
  exact hn (h _ hf)

/-- Nondegeneracy in the tilt block. -/
public theorem tilt_rank (v : Fin n → ℂ) (he : ∀ i, hTilt p v i = 0) (i) :
    v i = 0 := by
  apply testFlips g w
  intro L h
  refine (positive (tiltWeight p) (fun j => rise p j / 2)
    (tilt_symm g) (tilt_pos g) (fun j => half_pos (rise_pos g j))
    (fun j _ => v j) v L h.tilt (fun j => (h.keeps_rise j).div (.num 2)) ?_).1 i
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold edge
  rw [← Finset.mul_sum, ← map_sum, ← mul_add, ← map_add]
  change _ * L (hTilt p v j) = 0
  rw [he, map_zero, mul_zero]

variable (z y : Fin n → ℂ)

omit [AlgebraBase] [FlipTheory] g w in
lemma row (L : ℂ →+ ℂ) (h : Flip p L) (i) :
    (∑ j, edge (pairWeight p) (height p z y) L i j) +
      conj (L (y i)) * L (rise p i * y i) =
    conj (L (z i)) * L (hZ p z y i) + conj (L (y i)) * L (hY p z y i) := by
  unfold hY hZ
  rw [map_add, mul_add, ← add_assoc, add_left_inj, map_sum, map_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change conj (L (_ + _)) * L (kickZ p z y i j) = _
  rw [map_add, h.keeps_tau, h.keeps_tau, map_add, map_mul, Complex.conj_ofReal]
  ring

lemma kernel (eq : ∀ L, Flip p L → ∑ i,
    (conj (L (z i)) * L (hZ p z y i) + conj (L (y i)) * L (hY p z y i)) = 0) :
    (∀ i, y i = 0) ∧ ∀ i j, z i = z j := by
  have core (L) (h : Flip p L) := positive
    (pairWeight p) (rise p) (pair_symm p) (pair_pos g) (rise_pos g)
    (height p z y) y L h.weight h.keeps_rise (by
      rw [← Finset.sum_add_distrib]
      simp_rw [row z y L h]
      exact eq L h)
  have flat (i) := testFlips g w (y i) (fun L h => (core L h).1 i)
  refine ⟨flat, fun i j => sub_eq_zero.mp ?_⟩
  apply testFlips g w
  intro L h
  simpa [height,flat] using (core L h).2 i j

/-- Nondegeneracy after imposing zero momentum and quotienting by
simultaneous translation. -/
public theorem reduced_rank (c : ℂ)
    (momentum : ∑ i, p.m i * y i = 0)
    (hz : ∀ i, hZ p z y i = 0)
    (hy : ∀ i, hY p z y i = p.m i * c) :
    (∀ i, y i = 0) ∧ (∀ i j, z i = z j) ∧ c = 0 := by
  have orth (L) (h : Flip p L) : ∑ i,
      (conj (L (z i)) * L (hZ p z y i) + conj (L (y i)) * L (hY p z y i)) = 0 := by
    trans conj (L (∑ i, p.m i * y i)) * L c
    · rw [map_sum, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hz, map_zero, mul_zero, zero_add, hy, h.keeps_m, h.keeps_m, map_mul, Complex.conj_ofReal]
      ring
    · rw [momentum, map_zero, map_zero, zero_mul]
  obtain ⟨flat,constant⟩ := kernel g w z y orth
  refine ⟨flat,constant,?_⟩
  let i : Fin n := ⟨0,lt_of_lt_of_le (by decide) g.many⟩
  have drop j : kickZ p z y i j = 0 := by
    unfold kickZ height
    rw [flat, flat, mul_zero, mul_zero, constant i j, sub_self, mul_zero, neg_zero]
  simpa [hY,drop,flat,(g.m_pos i).ne'] using (hy i).symm

/-- Nondegeneracy of restriction to the radial observation kernel. -/
public theorem radial_rank
    (dark : ∀ i, z i + p.cross i * y i = 0)
    (null : ∀ i, hY p z y i = p.cross i * hZ p z y i) :
    (∀ i, y i = 0) ∧ (∀ i, z i = 0) := by
  have flat : ∀ i, y i = 0 := by
    refine (kernel g w z y ?_).1
    intro L h
    apply Finset.sum_eq_zero
    intro i _
    rw [null, eq_neg_of_add_eq_zero_left (dark i), map_neg, h.keeps_cross, h.keeps_cross,
      map_neg, map_mul, Complex.conj_ofReal]
    ring
  exact ⟨flat, fun i => by simpa [flat] using dark i⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Reverse
