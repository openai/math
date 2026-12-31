module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge.SmithExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Couple
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The price of a coefficient, compared to its principal model

All coefficients squarefree. Normalize the coffer (finite jet input)
to frequency 1 and volume factor 1. The model is exactly the plane
wave coffer of the tree calculus at the observation point. By
holomorphy (in zoom arc calculus) on a disk much larger than the
wavelength, the actual inputs compare well with the model including
at the empty label. A graded relation compares the density
coefficients, propagating any relative accuracy required of the
nonempty field inputs. Grades have split discounts so that the
comparison can then be applied recursively to tree constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.FPrice
section

open ZoomCalc Elastic.Taylor Elastic.Taylor.Oven Raw Filter
open scoped Classical Matrix

open Solo

variable {a b d e w N : ℝ} {σ : Type}

/-! ## Comparing with an error gain -/

section

structure Pair {A : Type} [Prices A] [Sub A] (d a : ℝ) (x y : A) : Prop where
  left : Price a x
  right : Price a y
  err : Price (a+d) (x-y)

namespace Pair
section

variable {A : Type} [Prices A]

lemma mono [Sub A] {x y : A} (h : Pair d a x y) (le : b ≤ a) :
    Pair d b x y :=
  ⟨h.left.mono le, h.right.mono le, h.err.mono (by gcongr)⟩

variable [AddCommGroup A] [PriceGroup A] {x y x' y' : A}

lemma symm (h : Pair d a x y) : Pair d a y x :=
  ⟨h.right, h.left, h.err.sub_symm⟩

lemma of (hx : Price a x) (he : Price (a+d) (x-y)) (hd : 0 ≤ d) :
    Pair d a x y := by
  refine ⟨hx, ?_, he⟩
  rw [← sub_sub_self x y]
  exact hx.sub (he.mono (le_add_of_nonneg_right hd))

lemma refl (d) (hx : Price a x) : Pair d a x x :=
  ⟨hx, hx, by rw [sub_self]; exact .zero⟩

lemma zero : Pair d a (0 : A) 0 := refl d Price.zero

lemma tiny (hx : Price (a+d) x) (hd : 0 ≤ d) : Pair d a x 0 :=
  ⟨hx.mono (le_add_of_nonneg_right hd), .zero, by rw [sub_zero]; exact hx⟩

lemma add (h : Pair d a x y) (h' : Pair d a x' y') :
    Pair d a (x+x') (y+y') :=
  ⟨h.left.add h'.left, h.right.add h'.right, by rw [add_sub_add_comm]; exact h.err.add h'.err⟩

lemma neg (h : Pair d a x y) : Pair d a (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [← neg_sub']; exact h.err.neg⟩

lemma sub (h : Pair d a x y) (h' : Pair d a x' y') :
    Pair d a (x-x') (y-y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

lemma sum {ι : Type} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, Pair d a (f i) (g i)) :
    Pair d a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨.sum fun i hi => (h i hi).left, .sum fun i hi => (h i hi).right,
    by rw [← Finset.sum_sub_distrib]; exact .sum fun i hi => (h i hi).err⟩

lemma low (h : Pair d a x y) (l : Low b x) (lt : b < a+d) : Low b y := by
  rw [← sub_sub_self x y]
  exact l.sub (h.err.high lt)

lemma smul {R : Type} [Ring R] [Module R A] [Prices R] [PriceSMul R A] {c c' : R}
    (g : Pair d a c c') (h : Pair d b x y) :
    Pair d (a+b) (c • x) (c' • y) := by
  refine ⟨g.left.smul h.left, g.right.smul h.right, ?_⟩
  apply Price.sub_trans (b := c • y)
  · rw [← smul_sub, add_assoc]
    exact g.left.smul h.err
  · rw [← sub_smul, add_right_comm]
    exact g.err.smul h.right

lemma one [One A] [PriceOne A] : Pair d 0 (1 : A) 1 := refl d .one

end

lemma mul {R : Type} [Ring R] [Prices R] [PriceGroup R] [PriceMul R] {x y x' y' : R}
    (h : Pair d a x y) (h' : Pair d b x' y') :
    Pair d (a+b) (x*x') (y*y') := h.smul h'

variable [Zoom] {x y : KM} {u v : z}

lemma apply (h : Pair d a u v) (i) : Pair d a (u i) (v i) :=
  ⟨h.left.apply i, h.right.apply i, h.err.apply i⟩

lemma pi (h : ∀ i, Pair d a (u i) (v i)) : Pair d a u v :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).err⟩

lemma entry (h : Pair d a x y) (i j) : Pair d a (x i j) (y i j) :=
  ⟨h.left.entry i j, h.right.entry i j, h.err.entry i j⟩

lemma mat (h : ∀ i j, Pair d a (x i j) (y i j)) : Pair d a x y :=
  ⟨fun i j => (h i j).left, fun i j => (h i j).right, fun i j => (h i j).err⟩

lemma transpose (h : Pair d a x y) : Pair d a xᵀ yᵀ :=
  .mat fun i j => h.entry j i

lemma dot {u' v' : z} (h : Pair d a u v) (g : Pair d b u' v') :
    Pair d (a+b) (u ⬝ᵥ u') (v ⬝ᵥ v') :=
  .sum fun i _ => (h.apply i).mul (g.apply i)

lemma outer {u' v' : z} (h : Pair d a u v) (g : Pair d b u' v') :
    Pair d (a+b) (Matrix.vecMulVec u u') (Matrix.vecMulVec v v') :=
  .mat fun i j => (h.apply i).mul (g.apply j)

lemma mulVec (h : Pair d a x y) (g : Pair d b u v) :
    Pair d (a+b) (x *ᵥ u) (y *ᵥ v) :=
  .pi fun i => Pair.dot (.pi (h.entry i)) g

lemma inv {r s : KC} {c : ℝ} (h : Pair d a r s) (l : Low b r) (l' : Low b s)
    (le : c ≤ -b) (le' : c ≤ a-b-b) :
    Pair d c r⁻¹ s⁻¹ := by
  refine ⟨l.inv.mono le, l'.inv.mono le, ?_⟩
  fprice +diff [h.err, l, l'] with [le']

lemma prod {ι : Type} {s : Finset ι} {f g : ι → KC} (h : ∀ i ∈ s, Pair d 0 (f i) (g i)) :
    Pair d 0 (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))).mono (by simp)

lemma det (h : Pair d 0 x y) : Pair d 0 x.det y.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  exact .sum fun σ _ =>
    ((refl d (.intCast _)).mul (.prod fun i _ => h.entry (σ i) i)).mono (by simp)

lemma minv (h : Pair d 0 x y) (l : Low 0 x.det) (l' : Low 0 y.det) :
    Pair d 0 x⁻¹ y⁻¹ := by
  have a : Price 0 x⁻¹ := by simpa using h.left.matrix_invZ l
  have b : Price 0 y⁻¹ := by simpa using h.right.matrix_invZ l'
  refine ⟨a,b,?_⟩
  have e : x⁻¹ - y⁻¹ = x⁻¹ * (y-x) * y⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ l.ne_zero.isUnit, mul_assoc,
      Matrix.mul_nonsing_inv _ l'.ne_zero.isUnit, mul_one, one_mul]
  rw [e]
  exact ((a.mul h.err.sub_symm).mul b).mono (by simp)

end Pair

end

variable [Zoom] {n : K}

/-! ## Volume and negative determinant -/

namespace Bar.Hot
variable {b : Bar σ} (h : b.Hot w) {x : K4} (hx : x ∈ b.S)
include h hx

lemma detExact : ExactPrice 0 (b.g x).det := by
  zprice [h.det x hx, h.pos]

lemma neg : 0 < (-(b.g x).det).re := by
  zprice +sign [h.det x hx, h.pos, KC.add_re (b.g x).det 1, KC.one_re,
    KC.neg_re (b.g x).det]

lemma absVol : ExactPrice 0 (vol b.g x) := by
  have e : vol b.g x ^ 2 = - (b.g x).det := KC.sq_sqrt (h.neg hx)
  zprice [e, h.detExact hx]

lemma drift : Price (w/100) (vol b.g x - 1) := by
  have e : (vol b.g x - 1) * (vol b.g x + 1) = - ((b.g x).det + 1) := by
    have e : vol b.g x ^ 2 = - (b.g x).det := KC.sq_sqrt (h.neg hx)
    rw [mul_comm, ← sq_sub_sq, e, one_pow, neg_add, sub_eq_add_neg]
  have hp : 0 < (vol b.g x).re := KC.sqrt_re_pos (h.neg hx)
  have l : Low 0 (vol b.g x + 1) := by
    zprice +sign [hp, KC.add_re (vol b.g x) 1, KC.one_re]
  zprice [e, l, h.det x hx]

lemma cheapInv : Price 0 (b.g x)⁻¹ := by
  simpa using (h.price x hx).matrix_invZ (h.detExact hx).low

end Bar.Hot

lemma half : Price 0 (EE.half : KC) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

/-! ## Grading -/

namespace Account

/-- A grade is superadditive in the spending convention
(subadditive in price-exponent convention) on the subsets of `L`. -/
structure Grade (L : Finset σ) (m : Finset σ → ℝ) : Prop where
  dc : m ∅ = 0
  join [DecidableEq σ] {I J : Finset σ} :
    I ∪ J ⊆ L → Disjoint I J → m (I ∪ J) ≤ m I + m J

variable {L : Finset σ} {m : Finset σ → ℝ} (g : Grade L m)

def bill (g : Grade L m) (d : ℝ) : Bill σ (Unit → KC) (Unit → KC) where
  r I _ f h := I ⊆ L → Pair d (m I) (f ()) (h ())
  mono h _ := h
  add h k hi := (h hi).add (k hi)
  neg h hi := (h hi).neg
  mul hd h k hi :=
    ((h (Finset.union_subset_iff.mp hi).1).mul (k (Finset.union_subset_iff.mp hi).2)).mono
      (g.join hi hd)
  zero _ _ := .zero
  one _ := Pair.one.mono (le_of_eq g.dc)
  half _ := by
    have e : (EE.half : Unit → KC) () = EE.half :=
      EE.map_half (Pi.evalRingHom (fun _ : Unit => KC) ())
    rw [e]
    exact (Pair.refl _ half).mono (le_of_eq g.dc)

structure RodPair (d a : ℝ) (r s : Rod KC) : Prop where
  metric : Pair d a r.g s.g
  first (i) : Pair d a (r.dg i) (s.dg i)
  second (i j) : Pair d a (r.ddg i j) (s.ddg i j)

include g in
lemma density [Finite σ] [FolioTheory] (u v : Coffer σ KC)
    (hl : Pair d 0 u.Λ v.Λ) (hv : Pair d 0 u.μ v.μ)
    (hj : ∀ I, I ⊆ L → RodPair d (m I) (u.jet I) (v.jet I))
    (hu : Low 0 u.root.det) (hw : Low 0 v.root.det) :
    Pair d (m L) (u.density L) (v.density L) := by
  have dt := (hj _ (Finset.empty_subset _)).metric
  rw [g.dc, Coffer.jet_empty_g, Coffer.jet_empty_g] at dt
  have inv : Pair d 0 u.di v.di := dt.det.inv hu hw (by simp) (by simp)
  have input : (bill g d).Input L (fun _ => u) (fun _ => v) :=
    { Λ := fun _ => hl.mono (le_of_eq g.dc)
      μ := fun _ => hv.mono (le_of_eq g.dc)
      di := fun _ => inv.mono (le_of_eq g.dc)
      unit := fun _ => (inv.mul dt.det).mono (by simp [g.dc])
      jet := fun I hi =>
        ⟨fun i j _ => (hj I hi).metric.entry i j,
          fun k i j _ => ((hj I hi).first k).entry i j,
          fun k l i j _ => ((hj I hi).second k l).entry i j⟩ }
  exact .mat fun i j => input.pay.density i j (Finset.Subset.refl _)

end Account

/-! ## Scaled derivative jets -/

def step (n : K) := (KC.ofK n)⁻¹

/-- Frequency valuation. -/
structure HighScale (w N : ℝ) (n : K) : Prop where
  pos : 0 < w
  high : 100*w ≤ N
  exact : ExactPrice (-N) n

lemma HighScale.step (hs : HighScale w N n) :
    ExactPrice N (step n) := by unfold Forge.step; zprice [hs.exact]

lemma HighScale.obtain' (hw : 0 < w) (hn : Low (-100*w) n) :
    ∃ N, HighScale w N n := by
  obtain ⟨M,hM⟩ := exists_exact hn.ne_zero
  exact ⟨-M, hw, by zprice [hM,hn], by simpa⟩

namespace Space

lemma derHol [ArcTheory] {U : Set K4} (wide : WideZ U) {p : Hz} {y : MF}
    (hp : Hol p U) (hy : Hol y U) (i) : Hol (der p i y) U :=
  (hy.hol_difZ_const wide _).add
    (((Hol.const KC.I).mul ((hp.apply i).linear (Algebra.linearMap K KC))).smul' hy)

lemma dif_price [ArcTheory] {x t : K4} {y : MF}
    (hy : Hol y (disc w x)) (ha : PriceOn (disc w x) a y)
    (ht : t ∈ disc w x) (i : Fin 4) :
    Price (a-w) (difZ y t (Pi.single i 1)) := by
  have h : Price 0 (Pi.single i 1 : K4) := by
    intro j; rw [Pi.single_apply]; split
    · exact .one
    · exact .zero
  simpa only [add_zero] using hy.price_difZ_disc ha ht h

def pitch (n : K) (p : Hz) (x : K4) : z := step n • cvec (p x)

/-- Data for a single jet comparison; `m` is target jet price,
`e` is the upper bound on normalized momentum expense. -/
structure Stem (w : ℝ) (n : K) (x : K4) (d m e : ℝ)
    (p : Hz) (q : z) (y : MF) (Y : KM) : Prop where
  nonneg : 0 ≤ e
  freq : Hol p (disc w x)
  hol : Hol y (disc w x)
  cost : PriceOn (disc w x) (-e) (pitch n p)
  rate : PriceOn (disc w x) (m+2*e) y
  model : Pair d (-e) (pitch n p x) q
  metric : Pair d (m+2*e) (y x) Y

namespace Stem
variable {p : Hz} {q : z} {x : K4} {y : MF} {Y : KM} {m : ℝ}
  (h : Stem w n x d m e p q y Y)

include h

lemma firstRate [ArcTheory] (hs : HighScale w N n) (i) :
    PriceOn (disc w x) (m+e-N) (der p i y) := by
  intro t ht
  have c := (h.cost t ht).apply i
  change Price (-e) (step n * KC.ofK (p t i)) at c
  rw [der]
  apply Price.add ((dif_price h.hol h.rate ht i).mono (by price [h.nonneg, hs.high, hs.pos]))
  zprice [c, hs.step, h.rate t ht]

lemma next (v : KC) (i) {f : MF} {F : KM}
    (hf : Pair d a (v • f x) F) (hd : 0 ≤ d)
    (dif : Price (a-e+d) ((step n * v) • difZ f x (Pi.single i 1))) :
    Pair d (a-e) ((step n * v) • der p i f x) (KC.I • (q i • F)) := by
  have rot : (step n * v) • ((KC.I * KC.ofK (p x i)) • f x) =
      KC.I • ((pitch n p x i) • (v • f x)) := by
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; change _ = KC.I * (step n * KC.ofK (p x i)) * v; ring
  have r := ((Pair.refl d ExactPrice.I.price).smul ((h.model.apply i).smul hf)).mono
    (show a-e ≤ _ from by price [])
  rw [der, smul_add, rot]
  simpa only [zero_add] using (Pair.tiny dif hd).add r

variable [ArcTheory] (hs : HighScale w N n) (hd : 0 ≤ d) (le : d ≤ N-w)
include hs hd le

lemma first (i) :
    Pair d (m+e) (step n • der p i y x) (KC.I • (q i • Y)) := by
  have s : Pair d (m+2*e) ((1 : KC) • y x) Y := by rw [one_smul]; exact h.metric
  rw [← mul_one (step n)]
  refine (h.next 1 i s hd ?_).mono (by price [])
  rw [mul_one]
  exact (hs.step.price.smul (dif_price h.hol h.rate mem_disc_self i)).mono (by price [le, h.nonneg])

lemma pair : Account.RodPair d m ((rod p y x).scale (step n)) ((Rod.plane q Y).scale KC.I) where
  metric := h.metric.mono (by price [h.nonneg])
  first i := (h.first hs hd le i).mono (by price [h.nonneg])
  second i j := by
    change Pair d m (step n ^ 2 • der p i (der p j y) x) (KC.I ^ 2 • ((q i * q j) • Y))
    rw [sq, sq, mul_smul (q i), mul_smul KC.I, smul_comm KC.I (q i)]
    refine (h.next _ i (h.first hs hd le j) hd ?_).mono (by price [])
    exact ((hs.step.price.mul hs.step.price).smul (dif_price
      (derHol (.disc ..) h.freq h.hol j) (h.firstRate hs j) mem_disc_self i)).mono
        (by price [le, h.nonneg])

end Stem
end Space

namespace Bar

def normalization (b : Bar σ) (n : K) (x : K4) : KC :=
  (vol b.g x)⁻¹ * step n ^ 2

def T (b : Bar σ) (n : K) (I : Finset σ) (x : K4) : KM :=
  b.normalization n x • b.op I x

def seed (b : Bar σ) (n : K) (I : Finset σ) (x : K4) : KM :=
  b.normalization n x • b.pre I x

variable {b : Bar σ} {x : K4}

lemma Hz_hol (h : b.Hot w) (hx : x ∈ b.S) (I) :
    Hol (b.Hz I) (disc w x) := by
  rw [Hz, Finset.sum_fn]
  exact .sum fun i _ => h.stamped i x hx

open Space Account

variable (h : b.Hot w) (hx : x ∈ b.S)
  (hs : HighScale w N n) (hd : 0 < d) (le : d ≤ N-w)
include h hx

lemma normal (hs : HighScale w N n) :
    ExactPrice (2*N) (b.normalization n x) := by
  rw [normalization]
  zprice [h.absVol hx, hs.step]

lemma dc {g : KM} (hg : Pair d 0 (b.g x) g) :
    Stem w n x d 0 0 0 0 b.g g := by
  have z (t) : pitch n 0 t = 0 := by funext i; simp [pitch, cvec]

  exact
    { nonneg := le_rfl
      freq := .const _
      hol := h.hol x hx
      cost := fun t _ => by rw [z]; exact .zero
      rate := fun t ht => by simpa using h.price t (h.disc x hx ht)
      model := by rw [z]; exact .zero
      metric := by simpa }

lemma low (hd : 0 < d) {g : KM} (hg : Pair d 0 (b.g x) g) : Low 0 g.det :=
  hg.det.low (h.detExact hx).low (by simpa)

lemma minv (hd : 0 < d) {g : KM} (hg : Pair d 0 (b.g x) g) :
    Pair d 0 (b.g x)⁻¹ g⁻¹ :=
  hg.minv (h.detExact hx).low (low h hx hd hg)

-- Comparing a coffer over any finite alphabet, for both
-- the linear (singleton) and nonlinear applications.

variable [ArcTheory] [FolioTheory]
include hs hd le

lemma compare {τ : Type} [Finite τ] {L : Finset τ} {m : Finset τ → ℝ} (gm : Grade L m)
    {p : Finset τ → Space.Hz} {y : Finset τ → MF} (p0 : p ∅ = 0) (y0 : y ∅ = b.g)
    {q : τ → z} {Y : Finset τ → KM} (root : Pair d 0 (b.g x) (Y ∅))
    (data : ∀ I, I ⊆ L → I.Nonempty →
      Stem w n x d (m I) e (p I) (Tree.mom q I) (y I) (Y I)) :
    Pair d (m L) (b.normalization n x • (b.batch p y x).density L)
      (Tree.current q Y L) := by
  let r := rack (step n ^ 2 * b.Λ) 1 (fun J => (rod (p J) (y J) x).scale (step n))
  have rj (J) : r.jet J = (rod (p J) (y J) x).scale (step n) := rack_jet ..
  have rot : (b.batch p y x).Rotation r L (step n) (vol b.g x)⁻¹ (fun _ => 1) :=
    ⟨rfl, (inv_mul_cancel₀ (h.absVol hx).ne_zero).symm,
      fun J _ => by rw [Finset.prod_const_one, one_smul, batch_jet, rj]⟩
  have re : r.density L = b.normalization n x • (b.batch p y x).density L := by
    rw [rot.facts.density, Finset.prod_const_one, mul_one, normalization]
  have wave : (Coffer.wave KC.I 1 q Y).density L = Tree.current q Y L := by
    rw [Coffer.wave_density, KC.I_sq, one_mul, neg_neg, one_smul]
  rw [← re, ← wave]
  refine Account.density gm _ _ ?_ Pair.one ?_ ?_ ?_
  · change Pair d 0 (step n ^ 2 * b.Λ) 0
    refine .tiny ?_ hd.le
    zprice [hs.step, hs.high, hs.pos, le, h.lam]
  · intro I hi
    rw [rj, Coffer.wave_jet]
    rcases I.eq_empty_or_nonempty with rfl|hn
    · rw [gm.dc, p0, y0, Tree.mom, Finset.sum_empty]
      exact (dc h hx root).pair hs hd.le le
    · exact (data I hi hn).pair hs hd.le le
  · rw [← Coffer.jet_empty_g, rj, y0]
    exact (h.detExact hx).low
  · rw [← Coffer.jet_empty_g, Coffer.wave_jet]
    exact low h hx hd root

end Bar

/-! ## Linear symbol via a single leg -/

namespace Bar
open Space Account

-- Single positive label, so no split.

omit [Zoom] in
lemma single_grade [DecidableEq σ] (i : σ) (r : ℝ) :
    Grade {i} (fun J => if J = ∅ then 0 else r) where
  dc := ite_eq_left rfl
  join {_ I J} hi hd := by
    obtain ⟨h,k⟩ := Finset.union_subset_iff.mp hi
    rcases Finset.subset_singleton_iff.mp h with rfl|rfl
    · rw [Finset.empty_union, ite_eq_left rfl, zero_add]
    rcases Finset.subset_singleton_iff.mp k with rfl|rfl
    · simp
    · simp at hd

variable {b : Bar σ} {x : K4} {I : Finset σ}
  [ArcTheory] [FolioTheory] [Tree.Theory]

lemma symbol (h : b.Hot w) (hx : x ∈ b.S)
    (hs : HighScale w N n) (hd : 0 < d) (le : d ≤ N-w)
    (hi : I.Nonempty) (he : 0 ≤ e)
    (hk : PriceOn b.S (-e) (b.k n I)) (hy : PriceOn b.S a (b.y I))
    {g : KM} (hg : EE.IsMetric g) (root : Pair d 0 (b.g x) g)
    {q : z} (mq : Pair d (-e) (b.k n I x) q) :
    Pair d (a-2*e) (b.T n I x) (EE.symbol g g⁻¹ q (b.y I x)) := by
  let p (J : Finset Unit) := if J = ∅ then 0 else b.Hz I
  let y (J : Finset Unit) := if J = ∅ then b.g else b.y I
  let Y (J : Finset Unit) := if J = ∅ then g else b.y I x
  have p0 : p ∅ = 0 := ite_eq_left rfl
  have y0 : y ∅ = b.g := ite_eq_left rfl
  have Y0 : Y ∅ = g := ite_eq_left rfl
  have ne : ({()} : Finset Unit) ≠ ∅ := by simp
  have p1 : p {()} = b.Hz I := ite_eq_right ne
  have y1 : y {()} = b.y I := ite_eq_right ne
  have Y1 : Y {()} = b.y I x := ite_eq_right ne
  have ok : Tree.FieldOK Y {()} := by
    constructor
    · rw [Y0]; exact hg
    · intro J _; unfold Y; split
      · exact hg.isSymm
      · exact h.fields hi x hx
  have sy := (ok.fieldFacts (fun _ => q)).singleton rfl
  rw [Y0, Y1] at sy
  have den := batch_one y0 p0 (h.metric x hx) (h.absVol hx).ne_zero ()
  rw [p1,y1] at den
  let m (J : Finset Unit) := if J = ∅ then 0 else a-2*e
  have m1 : m {()} = a-2*e := ite_eq_right ne
  rw [← sy, T, op, ← den, ← m1]
  refine compare (e := e) h hx hs hd le (single_grade ..) p0 y0 (by rw [Y0]; exact root) ?_
  intro J hj hn
  obtain rfl := (Finset.subset_singleton_iff.mp hj).resolve_left hn.ne_empty
  rw [p1, y1, Y1, Tree.mom, Finset.sum_singleton, ite_eq_right ne]
  exact
    { nonneg := he
      freq := Hz_hol h hx I
      hol := (h.wave hi x hx).1
      cost := fun t ht => hk t (h.disc x hx ht)
      rate := by rw [sub_add_cancel]; exact fun t ht => hy t (h.disc x hx ht)
      model := mq
      metric := by rw [sub_add_cancel]; exact Pair.refl _ (hy x hx) }

end Bar

/-! ## Source grades, with an optional pole -/

def rate (e : ℝ) (f : σ → ℝ) (I : Finset σ) :=
  (∑ i ∈ I, f i) - 10000*(I.card-1 : ℝ)*e

def toll (δ : ℝ) (L I : Finset σ) : ℝ :=
  if I.card + 1 ≥ L.card ∧ 2*I.card > L.card then δ else 0

variable {f : σ → ℝ} {δ : ℝ} {L I J : Finset σ}

section
omit [Zoom]

lemma rate_singleton (e) (f : σ → ℝ) (i) : rate e f {i} = f i := by simp [rate]

lemma rate_le [Finite σ] (he : 0 ≤ e) :
    (∑ i ∈ I, f i) - loss σ e ≤ rate e f I := by
  let := Fintype.ofFinite σ
  rw [rate, loss, Nat.card_eq_fintype_card]
  price [he, Finset.card_le_univ I]

lemma toll_zero (L I : Finset σ) : toll 0 L I = 0 := by simp [toll]

lemma toll_self (hl : L.Nonempty) : toll δ L L = δ := by
  rw [toll, ite_eq_left]
  have := hl.card_pos
  omega

lemma toll_union [DecidableEq σ] (pos : 0 ≤ δ)
    (sub : I ∪ J ⊆ L) (h : Disjoint I J) :
    toll δ L I + toll δ L J ≤ toll δ L (I ∪ J) := by
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint h] at le
  unfold toll
  rw [Finset.card_union_of_disjoint h]
  split_ifs <;> first | omega | price [pos]

def gradeOf (e δ : ℝ) (f : σ → ℝ) (L I : Finset σ) :=
  if I = ∅ then 0
  else rate e f I - toll δ L I + if I = L then 5000*e else -2*e

lemma grade_empty : gradeOf e δ f L ∅ = 0 := ite_eq_left rfl

lemma grade_strict (hi : I ⊂ L) (hn : I.Nonempty) :
    gradeOf e δ f L I + 2*e = rate e f I - toll δ L I := by
  rw [gradeOf, ite_eq_right hn.ne_empty, ite_eq_right hi.ne]
  price []

lemma grade_self (hl : L.Nonempty) :
    gradeOf e δ f L L = rate e f L - δ + 5000*e := by
  rw [gradeOf, ite_eq_right hl.ne_empty, toll_self hl, ite_eq_left rfl]

lemma grade_bounds (he : 0 ≤ e) (hn : I.Nonempty) (f : σ → ℝ) (δ) (L) :
    rate e f I - toll δ L I - 2*e ≤ gradeOf e δ f L I ∧
    gradeOf e δ f L I ≤ rate e f I - toll δ L I + 5000*e := by
  rw [gradeOf, ite_eq_right hn.ne_empty]
  split <;> price [he]

lemma grade (he : 0 ≤ e) (pos : 0 ≤ δ) (f : σ → ℝ) (L) :
    Account.Grade L (gradeOf e δ f L) where
  dc := grade_empty
  join {_ I J} sub h := by
    rcases I.eq_empty_or_nonempty with rfl|hi
    · rw [Finset.empty_union, grade_empty, zero_add]
    rcases J.eq_empty_or_nonempty with rfl|hj
    · rw [Finset.union_empty, grade_empty, add_zero]
    have split : rate e f I + rate e f J = rate e f (I ∪ J) + 10000*e := by
      rw [rate, rate, rate, Finset.sum_union h, Finset.card_union_of_disjoint h]
      price []
    have hu : (I ∪ J).Nonempty := hi.mono Finset.subset_union_left
    price [split, toll_union pos sub h, he, (grade_bounds he hi f δ L).1,
      (grade_bounds he hj f δ L).1, (grade_bounds he hu f δ L).2]

end

namespace Bar

variable {b : Bar σ} {x : K4}

lemma k_sum (b : Bar σ) (n : K) (x) (I) :
    b.k n I x = ∑ i ∈ I, b.k n {i} x := by
  funext j
  simp [k, Hz, cvec, Finset.sum_apply, KC.ofK_sum, Finset.mul_sum]

variable [Finite σ] [FolioTheory]

section
variable [ArcTheory]
  (eqs : b.Equations) (h : b.Hot w) (paid : b.Paid w e n f)
  (hl : L.Nonempty) (hs : HighScale w N n)
include eqs h paid hl hs

/-- Comparison of the pre-solve source and a model density with zero
full-label input. `δ` pays for the possible pole on one codimension-one
label. -/
lemma seed_compare (hx : x ∈ b.S)
    (hd : 0 < d) (le : d ≤ N-w) (pos : 0 ≤ δ)
    {p : σ → z} {Y : Finset σ → KM} (yl : Y L = 0)
    (root : Pair d 0 (b.g x) (Y ∅))
    (mom : ∀ I, I ⊆ L → Pair d (-e) (b.k n I x) (Tree.mom p I))
    (bound : ∀ I, I ⊂ L → I.Nonempty →
      PriceOn b.S (rate e f I - toll δ L I) (b.y I))
    (cmp : ∀ I, I ⊂ L → I.Nonempty →
      Pair d (rate e f I - toll δ L I) (b.y I x) (Y I)) :
    Pair d (rate e f L - δ + 5000*e) (b.seed n L x) (Tree.current p Y L) := by
  rw [seed, eqs.pre_eq hl hx, ← strict_density, ← grade_self hl]
  refine compare (e := e) h hx hs hd le (grade paid.fee.le pos f L)
    b.Hz_empty (ite_eq_left rfl) root ?_
  intro I hi hn
  have freq := Hz_hol h hx I
  have cost : PriceOn (disc w x) (-e) (b.k n I) :=
    fun t ht => paid.slope I t (h.disc x hx ht)
  have model := mom I hi
  rw [strict, ite_eq_right hn.ne_empty]
  rcases hi.eq_or_ssubset with rfl|lt
  · rw [yl, ite_eq_right (by simp)]
    exact ⟨paid.fee.le, freq, .const _, cost, fun _ _ => .zero, model, .zero⟩
  · rw [ite_eq_left lt]
    refine ⟨paid.fee.le, freq, (h.wave hn x hx).1, cost, ?_, model, ?_⟩
    · rw [grade_strict lt hn]
      exact fun t ht => bound I lt hn t (h.disc x hx ht)
    · rw [grade_strict lt hn]
      exact cmp I lt hn

lemma seed_price (bound : ∀ I, I ⊂ L → I.Nonempty →
      PriceOn b.S (rate e f I) (b.y I)) :
    PriceOn b.S (rate e f L + 5000*e) (b.seed n L) := by
  intro x hx
  let p i := b.k n {i} x
  let Y I := b.strict L I x
  suffices s : Pair w (rate e f L - 0 + 5000*e) (b.seed n L x) (Tree.current p Y L) by
    simpa only [sub_zero] using s.left
  apply seed_compare eqs h paid hl hs hx h.pos (by price [hs.high, hs.pos]) le_rfl
  · simp [Y, strict, hl.ne_empty]
  · simpa only [Y, strict, ite_true] using Pair.refl w (h.price x hx)
  · intro I _
    rw [show Tree.mom p I = _ from (b.k_sum n x I).symm]
    exact .refl _ (paid.slope I x hx)
  · intro I hi hn
    rw [toll_zero, sub_zero]
    exact bound I hi hn
  · intro I hi hn
    rw [toll_zero, sub_zero, show Y I = b.y I x by
      simp [Y, strict, hn.ne_empty, hi]]
    exact .refl _ (bound I hi hn x hx)

end

/-- Model-only bound, without paying for poles, e.g., when the
model omits all codimension-one inputs. -/
lemma model_price (hl : L.Nonempty) (he : 0 ≤ e)
    {p : σ → z} {Y : Finset σ → KM} (yl : Y L = 0)
    (root : Price 0 (Y ∅)) (det : Low 0 (Y ∅).det)
    (mom : ∀ I, I ⊆ L → Price (-e) (Tree.mom p I))
    (bound : ∀ I, I ⊂ L → I.Nonempty → Price (rate e f I) (Y I)) :
    Price (rate e f L + 5000*e) (Tree.current p Y L) := by
  let r := Coffer.flat p Y
  have det' : Low 0 r.root.det := by simpa only [r, Coffer.flat_root]
  suffices pr : Pair 0 (gradeOf e 0 f L L) (r.density L) (r.density L) by
    simpa only [r, Coffer.flat_density, price_neg_iff, grade_self hl, sub_zero] using pr.left
  refine Account.density (grade he le_rfl f L) r r Pair.zero Pair.one ?_ det' det'
  intro I hi
  rw [show r.jet I = _ from Coffer.flat_jet p Y I]
  rcases I.eq_empty_or_nonempty with rfl|hn
  · rw [grade_empty, Tree.mom, Finset.sum_empty]
    refine ⟨.refl _ root, ?_, ?_⟩
    · intro i; simp only [Rod.plane, Rod.dg, Pi.zero_apply, zero_smul]; exact .zero
    · intro i j; simp only [Rod.plane, Rod.ddg, Pi.zero_apply, mul_zero, zero_smul]; exact .zero
  · have py : Price (gradeOf e 0 f L I + 2*e) (Y I) := by
      rcases hi.eq_or_ssubset with rfl|lt
      · rw [yl]; exact .zero
      rw [grade_strict lt hn, toll_zero, sub_zero]
      exact bound I lt hn
    have k := (mom I hi).apply
    exact
     ⟨.refl _ (py.mono (by price [he])),
      fun i => .refl _ (((k i).smul py).mono (by price [he])),
      fun i j => .refl _ ((((k i).mul (k j)).smul py).mono (by price []))⟩

end Bar

end

/-!
# Recovering the coefficients from symbol tests
-/

section

open ZoomCalc Elastic.Taylor Elastic.Taylor.Oven Raw Filter
open scoped Classical Matrix

variable [Zoom] {σ : Type}
open Solo
variable {w N d e δ a r : ℝ} {n : K}

lemma axisPrice : Price 0 (axis : z) := by
  intro i
  rw [axis, Pi.single_apply]
  split
  · exact .one
  · exact .zero

lemma axisDot (p : z) : p ⬝ᵥ axis = p 0 := by simp [axis]

/-! ## Virtual inversion -/

/-- Raw projected numerator (as in the tree propagator): no testing
of its input. -/
def hook (g : KM) (p v : z) (J : KM) : KM :=
  (SW.proj p v)ᵀ * Tree.revLower g J * SW.proj p v

namespace Hook

variable {g J : KM} {p v : z}

lemma cut (hg : g.IsSymm) (hJ : J.IsSymm) :
    hook g p v J = SW.cut p v (Tree.revLower g J) := by
  have symm : (Tree.revLower g J).IsSymm :=
    (EE.raise_isSymm hg hJ).sub (hg.smul _)
  have e : (EE.half : KC) + EE.half = 1 := by rw [← two_mul, EE.two_mul_half]
  rw [SW.cut, SW.symm, symm.eq, smul_add, ← add_smul, e, one_smul]
  rfl

lemma neg (g : KM) (p v : z) (J : KM) :
    hook g p v (-J) = -hook g p v J := by
  unfold hook Tree.revLower
  rw [(SW.lin_pair g).map_neg, mul_neg, neg_mul, mul_neg, neg_smul, ← neg_sub', mul_neg, neg_mul]

variable [SW.Theory]

lemma test (hJ : SW.Slice p J) (v : z) : SW.test p v J = J := by
  have t := SW.Theory.test_decomp p v J hJ.1
  rwa [SW.sq, hJ.2, dotProduct_zero, mul_zero, zero_smul, sub_zero,
    (SW.lin_sym v).map_zero, add_zero] at t

lemma top (hg : g.IsSymm) (hJ : SW.Slice p J) :
    hook g p v J = SW.virtualTop g p v J := by
  rw [cut hg hJ.1, SW.virtualTop, test hJ]
  rfl

lemma invert {y : KM} (hg : EE.IsMetric g) (hv : p ⬝ᵥ v = 1)
    (slice : SW.Slice v y) (nz : Tree.sq g p ≠ 0)
    (eqn : J = -EE.symbol g g⁻¹ p y) :
    y = -(Tree.sq g p)⁻¹ • hook g p v J := by
  have hs : SW.Setup g g⁻¹ p v := ⟨hg.isSymm, hg.mul_inv, hv⟩
  rw [eqn, neg, neg_smul_neg, top hg.isSymm
    (SW.Theory.symbol_slice hg.isSymm hg.mul_inv _ slice.1),
    SW.Theory.virtualTop_symbol hs slice.1, SW.Theory.cut_slice p slice]
  exact (inv_smul_smul₀ nz y).symm

end Hook

lemma Pair.hook {g g' J J' : KM} {p p' v v' : z} (he : 0 ≤ e)
    (hg : Pair d 0 g g') (hp : Pair d (-e) p p')
    (hv : Pair d (-10*e) v v') (hJ : Pair d a J J') :
    Pair d (a - 22*e) (hook g p v J) (hook g' p' v' J') := by
  have cost : Pair d (0+a) (EE.pair g J) (EE.pair g' J') :=
    .sum fun i _ => .sum fun j _ => (hg.entry i j).mul (hJ.entry i j)
  have rev : Pair d a (Tree.revLower g J) (Tree.revLower g' J') :=
    .sub (((hg.mul hJ).mul hg).mono (by price []))
      ((((Pair.refl d half).mul cost).smul hg).mono (by price []))
  have proj : Pair d (-11*e) (SW.proj p v) (SW.proj p' v') :=
    .sub (Pair.one.mono (by price [he])) ((hv.outer hp).mono (by price []))
  exact ((proj.transpose.mul rev).mul proj).mono (by price [])

namespace Bar

lemma assemble (b : Bar σ) (n : K) (I) (x) :
    b.seed n I x + b.T n I x = b.normalization n x • b.F I x := by
  rw [seed, T, pre, Pi.sub_apply, smul_sub, sub_add_cancel]

/-- Inversion budget, allowing a near pole of cost δ. -/
structure Pole (b : Bar σ) (w N e δ : ℝ) (n : K) (I : Finset σ) : Prop where
  room : δ ≤ N-100*w
  low (x) (hx : x ∈ b.S) : Low (e+δ) (Tree.sq (b.g x) (b.k n I x))
  solve : b.Solves I
  gauge (x) (hx : x ∈ b.S) :
    ∃ v, Price (-10*e) v ∧ b.k n I x ⬝ᵥ v = 1 ∧ SW.Slice v (b.y I x)

def rem (b : Bar σ) (n : K) (I : Finset σ) (x : K4) : KM :=
  b.T n I x - EE.symbol (b.g x) (b.g x)⁻¹ (b.k n I x) (b.y I x)

variable {b : Bar σ} {x : K4} {I : Finset σ} {f : σ → ℝ}

def gauge (p v : z) := (p ⬝ᵥ v)⁻¹ • v

lemma gauge_dot {p v : z} (nz : p ⬝ᵥ v ≠ 0) :
    p ⬝ᵥ gauge p v = 1 := by
  rw [gauge, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ nz]

lemma gauge_slice {v : z} {y : KM} (hy : SW.Slice v y) (p : z) :
    SW.Slice (gauge p v) y :=
  ⟨hy.1, by rw [gauge, Matrix.mulVec_smul, hy.2, smul_zero]⟩

lemma Virtual.pole (vir : b.Virtual e n I)
    (hs : HighScale w N n) (he : 0 ≤ e) : b.Pole w N e 0 n I where
  room := sub_nonneg.mpr hs.high
  low x hx := by simpa using vir.low x hx
  solve := vir.solves
  gauge x hx := by
    obtain ⟨v,pv,l,s⟩ := vir.slice x hx
    exact ⟨_, (l.inv.smul pv).mono (by price [he]), gauge_dot l.ne_zero, gauge_slice s _⟩

namespace Pole

variable [SW.Theory]
  (hp : b.Pole w N e δ n I) (h : b.Hot w)
include hp h

lemma invert (hx : x ∈ b.S) {v : z} (hv : b.k n I x ⬝ᵥ v = 1)
    (slice : SW.Slice v (b.y I x)) :
    b.y I x = -(Tree.sq (b.g x) (b.k n I x))⁻¹ •
      hook (b.g x) (b.k n I x) v (b.seed n I x + b.rem n I x) := by
  refine Hook.invert (h.metric x hx) hv slice (hp.low x hx).ne_zero ?_
  rw [rem, ← add_sub_assoc, assemble, hp.solve hx, Pi.zero_apply, smul_zero, zero_sub]

variable [ArcTheory] [FolioTheory] [Tree.Theory]
  (paid : b.Paid w e n f) (hi : I.Nonempty) (hs : HighScale w N n)
include paid hi hs

omit hp [SW.Theory] in
lemma small (hy : PriceOn b.S r (b.y I)) (hx : x ∈ b.S) :
    Price (r+N-2*w) (b.rem n I x) :=
  (symbol h hx hs (by price [hs.high, hs.pos]) le_rfl hi paid.fee.le (paid.slope I) hy
    (h.metric x hx) (.refl _ (h.price x hx)) (.refl _ (paid.slope I x hx))).err.mono
      (by price [paid.fee, paid.le])

lemma price (seed : PriceOn b.S a (b.seed n I)) :
    PriceOn b.S (a-100*e-δ) (b.y I) := by
  refine bootstrap (fun t => PriceOn b.S t (b.y I)) h.pos
    ((h.depth hi).imp fun _ hr => hr.1) fun t hy x hx => ?_
  obtain ⟨v,pv,hv,slice⟩ := hp.gauge x hx
  have base : Price (min a (t+N-2*w)) (b.seed n I x + b.rem n I x) :=
    .add ((seed x hx).mono (min_le_left ..))
      ((small h paid hi hs hy hx).mono (min_le_right ..))
  rw [hp.invert h hx hv slice]
  exact ((hp.low x hx).inv.neg.smul (Pair.hook paid.fee.le
    (.refl 0 (h.price x hx)) (.refl _ (paid.slope I x hx)) (.refl _ pv)
      (.refl _ base)).left).mono (by price [paid.fee, paid.le, hp.room])

lemma transfer (seed : PriceOn b.S a (b.seed n I))
    (hx : x ∈ b.S) (hd : 0 ≤ d) (le : d ≤ w)
    {g J : KM} {q v v' : z} {s : KC}
    (root : Pair d 0 (b.g x) g) (mom : Pair d (-e) (b.k n I x) q)
    (gauge : Pair d (-10*e) v v') (hv : b.k n I x ⬝ᵥ v = 1)
    (slice : SW.Slice v (b.y I x))
    (pole : Pair d (-50*e-δ) (Tree.sq (b.g x) (b.k n I x))⁻¹ s)
    (cmp : Pair d a (b.seed n I x) J) :
    Pair d (a-100*e-δ) (b.y I x) (-s • hook g q v' J) := by
  have rem₀ : Pair d a (b.rem n I x) 0 :=
    .tiny ((small h paid hi hs (hp.price h paid hi hs seed) hx).mono
      (by price [hp.room, paid.le, paid.fee, le])) hd
  have arg := cmp.add rem₀
  rw [add_zero] at arg
  rw [hp.invert h hx hv slice]
  exact (pole.neg.smul (Pair.hook paid.fee.le root mom gauge arg)).mono (by price [paid.fee])

end Pole
end Bar

/-! ## Balanced case -/

lemma symbol_scale (g u : KM) (p : z) (c : KC) (y : KM) :
    EE.symbol g u (c • p) y = c^2 • EE.symbol g u p y := by
  have e : EE.gaugeSymbol u (c • p) y = c • EE.gaugeSymbol u p y := by
    rw [EE.gaugeSymbol, EE.gaugeSymbol, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub]
    rw [smul_comm (EE.half * EE.pair u y) c]
  have flip (r s : z) : EE.sym r s = EE.sym s r :=
    Matrix.ext fun _ _ => add_comm _ _
  have t : EE.ricciSymbol u (c • p) y = c^2 • EE.ricciSymbol u p y := by
    rw [EE.ricciSymbol, EE.ricciSymbol, e, (EE.sym_linear _).map_smul, flip (c • p),
      (EE.sym_linear _).map_smul, flip p, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_sub, smul_smul c c, smul_smul c c, smul_eq_mul, sq, smul_smul]
  rw [EE.symbol, t, EE.rev_smul, EE.raise_smul, EE.symbol]

@[local fprice]
lemma symCost {u v : z} (p : Price a u) (q : Price r v) :
    Price (a+r) (EE.sym u v) := by
  unfold EE.sym
  fprice [p, q]

@[local fprice]
lemma outerCost {u v : z} (p : Price a u) (q : Price r v) :
    Price (a+r) (Matrix.vecMulVec u v) :=
  fun _ _ => (p.apply _).mul (q.apply _)

@[local fprice]
lemma pairCost {u v : KM} (p : Price a u) (q : Price r v) :
    Price (a+r) (EE.pair u v) := by
  unfold EE.pair
  fprice [p, q]

@[local fprice]
lemma symmCost {u : KM} (p : Price a u) : Price a (SW.symm u) := by
  unfold SW.symm
  fprice [half, p]

lemma complementCost {g F : KM} {p : z} (hg : Price 0 g) (hp : Price (-e) p)
    (he : 0 ≤ e) (hF : Price r F) :
    Price (r-20*e) (SW.complement g p axis F) := by
  have proj : Price (-e) (SW.proj p axis) := by
    unfold SW.proj
    fprice [axisPrice, hp] with [he]
  have partner : Price (-e) (SW.partner g p axis) := by
    unfold SW.partner SW.sq
    fprice [axisPrice, half, hg, hp] with [he]
  have screen : Price (-2*e) (SW.screen g p axis) := by
    unfold SW.screen
    fprice [partner, hp, hg] with [he]
  have test : Price (r-2*e) (SW.test p axis F) := by
    unfold SW.test
    fprice [proj, hF]
  simp only [SW.complement, SW.sq, SW.cut]
  fprice [partner, proj, screen, test, half] with [he]

namespace Bar

variable {b : Bar σ} {x : K4} {I : Finset σ} {A : Bench}

namespace BalancedAt

variable (ba : b.BalancedAt w e n I x A)
  (h : b.Hot w) (hx : x ∈ b.S) (hi : I.Nonempty) (he : 0 ≤ e) (le : 1000000*e < w)

include ba

lemma metric : EE.IsMetric A.complexU⁻¹ :=
  ⟨ba.setup.rules.g_symm, Matrix.isUnit_det_of_right_inverse ba.setup.rules.inv⟩

include he in
lemma close {c : KC} (pc : Price (-e) c)
    (err : Price (10*w) (b.k n I x - c • A.complexQ)) (hw : 0 ≤ w) :
    Pair (10*w) (-(2*e)) (b.k n I x) (c • A.complexQ) :=
  (Pair.of ((pc.smul ba.q).mono (by price [])) (err.sub_symm.mono (by price [he]))
    (by price [hw])).symm

include he in
lemma pitch (hw : 0 ≤ w) : Price (-(2*e)) (b.k n I x) := by
  obtain ⟨c,pc,-,err⟩ := ba.scale
  exact (ba.close he pc err hw).left

include h hx

lemma root : Pair (10*w) 0 (b.g x) A.complexU⁻¹ :=
  .of (h.price x hx) (by simpa using ba.inv.sub_symm) (by price [h.pos])

variable [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
  (hs : HighScale w N n) (hk : PriceOn b.S (-(2*e)) (b.k n I))
include hi he le hs hk

omit [SW.Theory] in
lemma sqApprox (hy : PriceOn b.S r (b.y I)) :
    ∃ c : KC, Low (2*e) c ∧
      Price (r+9*w) (b.T n I x -
        c • EE.symbol A.complexU⁻¹ A.complexU A.complexQ (b.y I x)) := by
  obtain ⟨c,pc,l,err⟩ := ba.scale
  have s := (symbol h hx hs (by price [h.pos]) (by price [hs.high, hs.pos]) hi
    (by price [he]) hk hy ba.metric (ba.root h hx) (ba.close he pc err h.pos.le)).err
  rw [Matrix.inv_eq_right_inv ba.setup.rules.inv, symbol_scale] at s
  exact ⟨_, by zprice [l], s.mono (by price [he,le])⟩

lemma push (hy : PriceOn b.S r (b.y I)) (seed : Price a (b.seed n I x)) :
    Price (min (a-100*e) (r+w)) (b.y I x) := by
  obtain ⟨c,l,err⟩ := ba.sqApprox h hx hi he le hs hk hy
  let s := EE.symbol A.complexU⁻¹ A.complexU A.complexQ (b.y I x)
  have eq : A.rest s = b.y I x := by
    have ep : SW.readTT A.complexU A.h (b.y I x) = 0 := ba.read
    unfold s
    rw [Bench.rest, SW.Theory.complement_symbol ba.setup.rules ba.setup.null ba.setup.frame
      ba.slice.1, ep, (SW.lin_writeTT _).map_zero, sub_zero, SW.Theory.cut_slice _ ba.slice]
  have lin : IsLinearMap KC A.rest := SW.lin_complement ..
  have ineq : Price (min a (r+9*w)) ((b.seed n I x + b.T n I x) - c • s) := by
    rw [add_sub_assoc]
    exact (seed.mono (min_le_left ..)).add (err.mono (min_le_right ..))
  have out : Price (min a (r+9*w)-20*e) (A.rest _) :=
    complementCost (ba.root h hx).right ba.q he ineq
  rw [assemble, lin.map_sub, lin.map_smul, lin.map_smul, eq, ba.four, smul_zero, zero_sub] at out
  zprice [l,out,he,le]

lemma test (hy : PriceOn b.S r (b.y I)) :
    Price (r+8*w) (A.test (b.T n I x)) := by
  obtain ⟨c,-,err⟩ := ba.sqApprox h hx hi he le hs hk hy
  intro i
  have out := pairCost (ba.h.apply i) err
  rw [(SW.lin_pair (A.h i)).map_sub, (SW.lin_pair (A.h i)).map_smul,
    SW.Theory.pair_tt_symbol ba.setup.rules ba.setup.null (ba.setup.frame.tt i) ba.slice.1,
    smul_zero, sub_zero] at out
  exact out.mono (by price [le, he])

end BalancedAt

variable [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]

lemma balance
    (h : b.Hot w) (hi : I.Nonempty) (he : 0 ≤ e) (le : 1000000*e < w)
    (hs : HighScale w N n) (bal : ∀ x ∈ b.S, ∃ A, b.BalancedAt w e n I x A)
    (seed : PriceOn b.S a (b.seed n I)) :
    PriceOn b.S (a-100*e) (b.y I) ∧ ∀ x ∈ b.S, ∀ A, b.BalancedAt w e n I x A →
      Price (a+7*w) (A.test (b.T n I x)) := by
  have hk : PriceOn b.S (-(2*e)) (b.k n I) :=
    fun x hx => (bal x hx).elim fun _ ba => ba.pitch he h.pos.le
  have y : PriceOn b.S (a-100*e) (b.y I) :=
    bootstrap (fun t => PriceOn b.S t (b.y I)) h.pos
      ((h.depth hi).imp fun _ hr => hr.1) fun _ hy x hx =>
        (bal x hx).elim fun _ ba => ba.push h hx hi he le hs hk hy (seed x hx)
  exact ⟨y, fun x hx _ ba => (ba.test h hx hi he le hs hk y).mono (by price [le,he])⟩

end Bar

/-! ## Ward recovery -/

namespace Bar

def holRel (U : Set K4) : EE.Rel KC (K4 → KC) where
  r _ _ f := Hol f U
  mono h _ := h
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg
  zero := .const _
  one := .const _
  half := by
    have e : (EE.half : K4 → KC) = fun _ => EE.half :=
      funext fun x => EE.map_half (Pi.evalRingHom (fun _ => KC) x)
    rw [e]
    exact .const _

variable {b : Bar σ} {I : Finset σ} {x : K4} (h : b.Hot w)
include h

open Space

lemma preHol [ArcTheory] [ElemTheory] (hi : I.Nonempty) (hx : x ∈ b.S) :
    Hol (b.pre I) (disc w x) := by
  have U := h.disc x hx
  have g := h.hol x hx
  have u := g.matrix_invZ fun _ ht => h.detExact (U ht)
  have v : Hol (vol b.g) (disc w x) := by
    refine (hol_csqrt (ExactPrice.one (A := KC)).low).comp g.detZ.neg ?_
    intro t ht
    have : High 0 (-(b.g t).det - 1) := by
      rw [sub_eq_add_neg, ← neg_add]
      exact (h.det t (U ht)).neg.high (by price [h.pos])
    exact ⟨this, h.neg (U ht)⟩
  have y := (h.wave hi x hx).1
  have p := Hz_hol h hx I
  have dg := derHol (.disc ..) (Hol.const 0) g
  have dy := derHol (.disc ..) p y
  refine (h.wave hi x hx).2.sub (hol_matrix_iffZ.mpr ?_)
  exact (holRel (disc w x)).linDensity_pi (p := 0)
    (Λ := 0) (μ := 0) (g := 0) (u := 0) (h := 0) (dg := 0) (ddg := 0) (dh := 0) (ddh := 0)
    (Λ' := fun _ => b.Λ) (μ' := vol b.g) (g' := b.g) (u' := fun t => (b.g t)⁻¹)
    (h' := b.y I)
    (dg' := fun t i => der 0 i b.g t)
    (ddg' := fun t i j => der 0 i (der 0 j b.g) t)
    (dh' := fun t i => der (b.Hz I) i (b.y I) t)
    (ddh' := fun t i j => der (b.Hz I) i (der (b.Hz I) j (b.y I)) t)
    (Hol.const _) v g.entryZ u.entryZ (fun i => (dg i).entryZ)
    (fun i j => (derHol (.disc ..) (Hol.const 0) (dg j) i).entryZ)
    y.entryZ (fun i => (dy i).entryZ)
    (fun i j => (derHol (.disc ..) p (dy j) i).entryZ)

lemma transverse [ArcTheory] (hx : x ∈ b.S) {F : MF}
    (hol : Hol F (disc w x)) (symm : (F x).IsSymm) (rate : PriceOn b.S r F)
    (ward : b.div (b.Hz I) F x = 0) (high : Low (-N) n) :
    Price (r+N-w) (F x *ᵥ b.k n I x) := by
  let Γ := EE.christ (b.g x)⁻¹ (fun i => der 0 i b.g x)
  have dg (i) : Price (-w) (der 0 i b.g x) := by
    simpa [der] using dif_price (h.hol x hx) (fun t ht => h.price t (h.disc x hx ht))
      mem_disc_self i
  have conn (i j k) : Price (-w) (Γ i j k) := by
    unfold Γ EE.christ
    fprice [dg, h.cheapInv hx, half]
  let D := fun i => difZ F x (Pi.single i 1)
  have dif (i) : Price (r-w) (D i) :=
    dif_price hol (fun t ht => rate t (h.disc x hx ht)) mem_disc_self i
  have rest : Price (r-w) (EE.divDen Γ (F x) D) := by
    intro i
    rw [EE.divDen]
    fprice [dif, conn, rate x hx]
  have e : b.div (b.Hz I) F x =
      EE.divDen Γ (F x) D + KC.I • (F x *ᵥ cvec (b.Hz I x)) := by
    funext i
    rw [Space.div, EE.divDen, Pi.add_apply, EE.divDen, add_right_comm (∑ a, D a a i)]
    congr 1
    simp only [der, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symm.apply i j, mul_assoc, mul_comm _ (F x i j)]
    rfl
  rw [e] at ward
  rw [k, Matrix.mulVec_smul]
  zprice [ward, rest, high]

omit h in
lemma retest {p q v : z} (hv : p ⬝ᵥ v = 1) {F : KM}
    (hz : SW.test q v F = 0) : SW.test p v F = 0 := by
  have ker : SW.proj p v *ᵥ v = 0 := by
    rw [SW.proj, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hv]
    simp
  have e : SW.proj p v * SW.proj q v = SW.proj p v := by
    rw [show SW.proj q v = 1 - Matrix.vecMulVec v q from rfl, mul_sub, Matrix.mul_vecMulVec, ker]
    simp
  rw [SW.test, ← e, Matrix.transpose_mul, ← mul_assoc, mul_assoc (SW.proj p v),
    mul_assoc (SW.proj p v), ← SW.test, hz, mul_zero, zero_mul]

lemma recover [ArcTheory] [SW.Theory] [Finite σ] (eqs : b.Equations)
    (hi : I.Nonempty) (test : b.HardTest w I)
    (lower : ∀ J, J ⊂ I → J.Nonempty → b.Solves J) : b.Solves I := by
  suffices all : ∀ r, PriceOn b.S r (b.F I) from
    fun x hx => zero_of_price fun r => all r x hx
  intro r
  refine bootstrap (fun t => PriceOn b.S t (b.F I)) h.pos
    ((h.depth hi).imp fun _ hr => hr.2) fun t rate x hx => ?_
  obtain ⟨q,v,n,hz,high,pv,pk,low⟩ := test.hard x hx

  have sym := h.symm hi x hx
  let p := (b.k n I x ⬝ᵥ v)⁻¹ • b.k n I x
  have hv : p ⬝ᵥ v = 1 := by
    unfold p; rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ low.ne_zero]
  have pp : Price (-w+ -w) p := low.inv.smul pk
  have testRay : Price (t+98*w) (b.F I x *ᵥ p) := by
    unfold p
    rw [Matrix.mulVec_smul]
    exact (low.inv.smul (transverse h hx (h.wave hi x hx).2 sym rate (eqs.div hi lower x hx)
      (N := 100*w) (n := n) (by simpa using high))).mono (by price [])
  rw [← SW.Theory.test_decomp p v _ sym, retest hv hz, zero_add, SW.sq]
  fprice [pv, pp, testRay, half] with [h.pos]

end Bar

end

/-!
# Recursion to the hard label; the optic and stress readouts

We use the Taylor-letter normalization above.
`Pole.transfer` already handles a final inversion anywhere
in the range from hard virtual to near-pole. To iterate this,
we allow a general lower set of hard channels and gauge
choices that depend on the observation point.

In the pole argument the singular channels are the complements
of singletons. Their denominators, scaled, are known accurately
thanks to nullity to sufficient order and matching of the total
slow momentum. They combine with the singleton across the cut to
give the opposite-wave stress. Implemented by changing those
inputs to the coffer (plane-wave field on the model side);
the change is *linear* through the full coefficient.
-/

open ZoomCalc Elastic.Taylor Elastic.Taylor.Oven Raw Filter
open scoped Classical Matrix

variable [Zoom] {σ : Type}
open Solo

namespace Bar
variable {w N d e : ℝ} {b : Bar σ} {x : K4} {n : K}
  {I L : Finset σ} {f : σ → ℝ} {P : K4 → Pilot σ}

/-! ## Price recursion -/

section
variable [Finite σ] [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
  (eqs : b.Equations) (h : b.Hot w)
  (paid : b.Paid w e n f)
include eqs h paid

lemma rate_price (I : Finset σ) (hi : I.Nonempty)
    (good : ∀ J, J ⊆ I → 2 ≤ J.card →
      b.Virtual e n J ∨ (∀ x ∈ b.S, ∃ A, b.BalancedAt w e n J x A)) :
    PriceOn b.S (rate e f I) (b.y I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases many : 2 ≤ I.card
    · obtain ⟨N, hs⟩ := HighScale.obtain' h.pos paid.high
      have seed := seed_price eqs h paid hi hs fun J lt hn =>
        ih J lt hn (fun K hk => good K (hk.trans lt.subset))
      intro x hx
      rcases good I (Finset.Subset.refl _) many with vir|bal
      · exact ((vir.pole hs paid.fee.le).price h paid hi hs seed x hx).mono
          (by price [paid.fee])
      · exact ((balance h hi paid.fee.le paid.le hs bal seed).1 x hx).mono
          (by price [paid.fee])
    · have pos := hi.card_pos
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
      rw [rate_singleton]
      exact paid.flare i

end

/-! ## Gauge rays -/

def Match (d e : ℝ) (p v : z) (y : KM) : Prop :=
  ∃ u, Pair d (-10*e) u v ∧ p ⬝ᵥ u = 1 ∧ SW.Slice u y

lemma Virtual.match_any (vir : b.Virtual e n I) (he : 0 ≤ e)
    (hx : x ∈ b.S) (d : ℝ) :
    ∃ v, Match d e (b.k n I x) v (b.y I x) := by
  obtain ⟨u,pu,l,s⟩ := vir.slice x hx
  exact ⟨_, _, Pair.refl d ((l.inv.smul pu).mono (by price [he])),
    gauge_dot l.ne_zero, gauge_slice s _⟩

lemma match_axis (he : 0 ≤ e) (gain : 10*e < d)
    {p q : z} (mom : Pair d (-e) p q) (l : Low e (q 0))
    {y : KM} (s : SW.Slice axis y) : Match d e p (gauge q axis) y := by
  have ql : Low e (q ⬝ᵥ axis) := by rwa [axisDot]
  have prod := mom.dot (.refl d axisPrice)
  have pl := prod.symm.low ql (by price [gain,he])
  have inv := prod.inv pl ql (c := -10*e) (by price [he]) (by price [he])
  exact ⟨_, (inv.smul (.refl d axisPrice)).mono (by price []),
    gauge_dot pl.ne_zero, gauge_slice s _⟩

/-! ## Leading hard channels -/

lemma polar_symbol {g y : KM} {p : z} (h : Tree.Polar g p y) :
    EE.symbol g g⁻¹ p y = 0 := by
  have nul : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0 := h.null
  rw [EE.symbol, EE.ricciSymbol, EE.gaugeSymbol, h.transverse, h.trace, nul,
    mul_zero, zero_smul, zero_smul, sub_zero, (EE.sym_linear _).map_zero, sub_zero,
    EE.rev, (SW.lin_pair _).map_zero, mul_zero, zero_smul, sub_zero, (SW.lin_raise _).map_zero]

namespace Lit
variable (lit : b.Lit w e n f d L P)
include lit

lemma rich : 100*e < d ∧ 0 < d ∧ d ≤ w := by
  price [lit.fee, lit.gain, lit.cheap]

lemma inputs (hx : x ∈ b.S) : Tree.Inputs (P x).g (P x).p (P x).h L :=
  ⟨lit.metric x hx, fun i hi => (lit.polar x hx i hi).symm,
    fun i hi => polar_symbol (lit.polar x hx i hi)⟩

lemma mom (hx : x ∈ b.S) (sub : I ⊆ L) :
    Pair d (-e) (b.k n I x) (Tree.mom (P x).p I) := by
  rw [k_sum, Tree.mom]
  exact .sum fun i hi => .of (lit.slope _ x hx)
    ((lit.notes x hx i (sub hi)).mono (by price [lit.fee])) lit.rich.2.1.le

variable (h : b.Hot w)
include h

lemma root (hx : x ∈ b.S) : Pair d 0 (b.g x) (P x).g :=
  .of (h.price x hx) (by simpa using lit.drift x hx) lit.rich.2.1.le

lemma inv (hx : x ∈ b.S) : Pair d 0 (b.g x)⁻¹ (P x).g⁻¹ :=
  Bar.minv h hx lit.rich.2.1 (lit.root h hx)

lemma sq_inv (hx : x ∈ b.S) (sub : I ⊆ L) (vir : b.Virtual e n I) :
    Tree.sq (P x).g (Tree.mom (P x).p I) ≠ 0 ∧
    Pair d (-50*e-0) (Tree.sq (b.g x) (b.k n I x))⁻¹
      (Tree.sq (P x).g (Tree.mom (P x).p I))⁻¹ := by
  have m := lit.mom hx sub
  have sq := m.dot ((lit.inv h hx).mulVec m)
  have l := sq.low (vir.low x hx) (by price [lit.rich, lit.fee])
  exact ⟨l.ne_zero, sq.inv (vir.low x hx) l (by price [lit.fee]) (by price [lit.fee])⟩

end Lit

/-- Leading result through any lower set of hard channels. -/
structure Hard (b : Bar σ) (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) (D : Set (Finset σ)) : Prop extends b.Lit w e n f d L P where
  lower : IsLowerSet D
  vir (I : Finset σ) : I ⊆ L → I ∈ D → 2 ≤ I.card → b.Virtual e n I

variable {D : Set (Finset σ)}

namespace Hard
variable (t : b.Hard w e n f d L P D)
include t

lemma hard (h : b.Hot w) (hx : x ∈ b.S) : Tree.Hard (P x).g (P x).p L D :=
  fun I sub mem many => (t.sq_inv h hx sub (t.vir I sub mem many)).1

variable [Finite σ] [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
  (eqs : b.Equations) (h : b.Hot w)
include eqs h

lemma bound (hi : I.Nonempty) (sub : I ⊆ L) (mem : I ∈ D) :
    PriceOn b.S (rate e f I) (b.y I) :=
  rate_price eqs h t.toPaid I hi fun J s many =>
    Or.inl (t.vir J (s.trans sub) (t.lower s mem) many)

/-- Relay from lower hard channels to this channel (hard or
complementary pole). -/
lemma relay (hi : I.Nonempty) (sub : I ⊆ L)
    (lower : ∀ J, J ⊂ I → J ∈ D)
    (hs : HighScale w N n) {δ} (hp : b.Pole w N e δ n I)
    (hx : x ∈ b.S)
    {Y : Finset σ → KM} (root : Y ∅ = (P x).g) (zero : Y I = 0)
    (cmp : ∀ J, J ⊂ I → J.Nonempty → Pair d (rate e f J) (b.y J x) (Y J))
    {v : z} (gauge : Match d e (b.k n I x) v (b.y I x))
    {s : KC} (pole : Pair d (-50*e-δ) (Tree.sq (b.g x) (b.k n I x))⁻¹ s) :
    Pair d (rate e f I - δ) (b.y I x)
      (-s • hook (P x).g (Tree.mom (P x).p I) v (Tree.current (P x).p Y I)) := by
  have pay (J) (lt : J ⊂ I) (hn : J.Nonempty) :=
    t.bound eqs h hn (lt.subset.trans sub) (lower J lt)
  have src := seed_price eqs h t.toPaid hi hs pay
  obtain ⟨u,gv,hv,slice⟩ := gauge
  refine (hp.transfer h t.toPaid hi hs src hx t.rich.2.1.le t.rich.2.2
    (t.root h hx) (t.mom hx sub) gv hv slice pole ?_).mono (by price [t.fee])

  rw [← sub_zero (rate e f I)]
  refine seed_compare eqs h t.toPaid hi hs hx t.rich.2.1 (by price [hs.high, hs.pos, t.rich])
    le_rfl zero (by rw [root]; exact t.root h hx) (fun _ s => t.mom hx (s.trans sub)) ?_ ?_
  · simpa only [toll_zero, sub_zero]
  · simpa only [toll_zero, sub_zero]

lemma build (hx : x ∈ b.S)
    {v : Finset σ → z}
    (gauge : ∀ J, J ⊆ L → J ∈ D → 2 ≤ J.card → Match d e (b.k n J x) (v J) (b.y J x))
    (I) (hi : I.Nonempty) (sub : I ⊆ L) (mem : I ∈ D) :
    Pair d (rate e f I) (b.y I x) (Tree.build (P x).g (P x).p (P x).h D v I) := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases one : I.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
      rw [Tree.build_singleton, rate_singleton]
      exact .of (t.flare i x hx) (t.lead x hx i (sub (by simp))) t.rich.2.1.le
    have many : 2 ≤ I.card := by have := hi.card_pos; omega
    obtain ⟨N,hs⟩ := HighScale.obtain' h.pos t.high
    have vir := t.vir I sub mem many
    rw [Tree.build_eq, ite_eq_right hi.ne_empty, ite_eq_right one, ite_eq_left mem,
      ← sub_zero (rate e f I)]
    refine t.relay eqs h hi sub (fun J lt => t.lower lt.subset mem) hs
      (vir.pole hs t.fee.le) hx ?_ ?_ ?_ (gauge I sub mem many)
      (t.sq_inv h hx sub vir).2
    · rw [ite_eq_left (Finset.empty_ssubset.mpr hi), Tree.build_empty]
    · exact ite_eq_right (by simp)
    · intro J lt hn
      rw [ite_eq_left lt]
      exact ih J lt hn (lt.subset.trans sub) (t.lower lt.subset mem)

end Hard

/-! ## Incident channels -/

lemma optic_read [Finite σ] [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
    (eqs : b.Equations) (h : b.Hot w) (inc : b.Incident w e n f d L P)
    (x) (hx : x ∈ b.S) :
    Price ((∑ i ∈ L, f i) + d/2)
      (b.y L x 0 0 + Tree.optic (P x).g (P x).p (P x).h axis L) := by
  have hn := inc.many
  have hl : L.Nonempty := Finset.card_pos.mp (by omega)
  have self := Finset.Subset.refl L
  have t : b.Hard w e n f d L P Set.univ :=
    ⟨inc.toLit, isLowerSet_univ, fun I sub _ => inc.virtual I sub⟩
  obtain ⟨u,m⟩ := (inc.virtual L self hn).match_any t.fee.le hx d
  let q := Tree.mom (P x).p
  let v I := if I = L then u else gauge (q I) axis
  have matchRay (I) (sub : I ⊆ L) (_ : I ∈ (Set.univ : Set (Finset σ))) (many : 2 ≤ I.card) :
      Match d e (b.k n I x) (v I) (b.y I x) := by
    rcases sub.eq_or_ssubset with rfl|lt
    · simpa [v]
    obtain ⟨ker,l⟩ := inc.axial I lt many x hx
    rw [show v I = gauge (q I) axis from ite_eq_right lt.ne]
    refine match_axis t.fee.le (by price [t.fee,t.rich]) (t.mom hx sub) l ⟨?_,ker⟩
    exact h.fields (Finset.card_pos.mp (by omega)) x hx
  have hard := t.hard h hx
  have inputs := inc.inputs hx
  have facts := inputs.inputFacts
  let Y := Tree.build (P x).g (P x).p (P x).h Set.univ v
  have sep (I) (lt : I ⊂ L) (many : 2 ≤ I.card) : q I ⬝ᵥ axis ≠ 0 := by
    rw [axisDot]
    exact (inc.axial I lt many x hx).2.ne_zero
  have slice (I) (lt : I ⊂ L) (many : 2 ≤ I.card) : Y I *ᵥ axis = 0 := by
    have ip : Tree.Inputs (P x).g (P x).p (P x).h I :=
      ⟨inputs.metric, fun i hi => inputs.symm i (lt.subset hi),
        fun i hi => inputs.symbol i (lt.subset hi)⟩
    have ve : v I = gauge (q I) axis := ite_eq_right lt.ne
    have nz := sep I lt many
    have dot : q I ⬝ᵥ v I = 1 := by rw [ve]; exact gauge_dot nz
    have ker : Y I *ᵥ v I = 0 := ip.inputFacts.slice _ _ many dot
    rw [ve, gauge, Matrix.mulVec_smul] at ker
    exact (smul_eq_zero.mp ker).resolve_left (inv_ne_zero nz)
  have e := facts.optic_eq hn hard (facts.field _ v) (Tree.build_empty ..)
    (fun _ _ => Tree.build_singleton ..) (facts.solve t.lower hard v)
    (by rw [axisDot]; exact inc.zero x hx) sep slice
  have uu (g : KM) : axis ⬝ᵥ (g *ᵥ axis) = g 0 0 := by
    rw [dotProduct_comm, axisDot]
    exact axisDot _
  rw [e, uu, ← sub_eq_add_neg]
  exact ((t.build eqs h hx matchRay L hl self (Set.mem_univ _)).err.entry 0 0).mono
    (by price [rate_le (I := L) (f := f) t.fee.le, t.gain, t.rich])

/-! ## Complementary poles -/

abbrev ratio (k n : K) := KC.ofK (k/n)

def suit (P : Pilot σ) (o : z) (r : KC) (I : Finset σ) : KM → KM :=
  let q := Tree.mom P.p I
  let s := r⁻¹ * (2 * Tree.dot P.g o q)⁻¹
  fun J => -s • hook P.g q (gauge q axis) J

lemma open_pole {g : KM} (hg : EE.IsMetric g)
    (p q a : z) (t : KC) (eqn : t • (q + p) = a) :
    t * Tree.sq g q = Tree.dot g a (q - p) + t * Tree.sq g p := by
  have flip : p ⬝ᵥ (g⁻¹ *ᵥ q) = q ⬝ᵥ (g⁻¹ *ᵥ p) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hg.inv_isSymm.eq]
  unfold Tree.sq Tree.dot
  rw [← eqn, smul_dotProduct, smul_eq_mul, add_dotProduct, Matrix.mulVec_sub,
    dotProduct_sub, dotProduct_sub, flip, ← mul_add]
  congr 1
  abel

variable [DecidableEq σ]

lemma ratio_scale (hn : n ≠ 0) (b : Bar σ) (x : K4) (k : K) {i : σ} (hi : i ∈ L) :
    (ratio k n)⁻¹ • (b.k n (L.erase i) x + b.k n {i} x) = b.k k L x := by
  rw [k_sum _ n x (L.erase i), Finset.sum_erase_add _ _ hi, ← k_sum,
    Bar.k, Bar.k, smul_smul, ratio, KC.ofK_div, div_eq_mul_inv, mul_inv,
    inv_inv, mul_assoc, mul_inv_cancel₀, mul_one]
  simpa

variable {κ : K4 → K} {o : K4 → z} {H : ℝ} {i : σ}

structure Blow (b : Bar σ) (w e : ℝ) (n : K) (f : σ → ℝ) (d : ℝ) (L : Finset σ)
    (P : K4 → Pilot σ) (κ : K4 → K) (o : K4 → z) (N H : ℝ) : Prop
    extends b.Strike w e n f d L P κ o where
  hs : HighScale w N n
  highH : 100*w ≤ H
  exactH (x : K4) : x ∈ b.S → ExactPrice (-H) (κ x)

namespace Blow
variable (t : b.Blow w e n f d L P κ o N H)
include t

lemma middle : b.Hard w e n f d L P (Tree.channel L) where
  toLit := t.toLit
  vir I s m n := t.virtual I s n m.2
  lower := fun _ _ h m =>
    ⟨h.trans m.1, (Nat.add_le_add_right (Finset.card_le_card h) _).trans m.2⟩

lemma exactR (hx : x ∈ b.S) : ExactPrice (N-H) (ratio (κ x) n) := by
  zprice [t.hs.exact, t.exactH x hx]

lemma gap (hx : x ∈ b.S) : d ≤ N-H := (t.small x hx).ofK.le (t.exactR hx).low

lemma opp (hx : x ∈ b.S) (hi : i ∈ L) :
    Tree.mom (P x).p (L.erase i) = -(P x).p i := by
  rw [eq_neg_iff_add_eq_zero, Tree.mom, Finset.sum_erase_add _ _ hi]
  exact t.conserve x hx

lemma coaxis (hx : x ∈ b.S) (hi : i ∈ L) :
    Match d e (b.k n (L.erase i) x) (gauge (Tree.mom (P x).p (L.erase i)) axis)
      (b.y (L.erase i) x) := by
  refine match_axis t.fee.le (by price [t.fee,t.rich]) (t.mom hx (Finset.erase_subset ..))
    ?_ (t.slice i hi x hx)
  rw [t.opp hx hi]
  exact (t.long i hi x hx).neg

lemma opening (h : b.Hot w) (hx : x ∈ b.S) (hi : i ∈ L) :
    Pair d (-2*e)
      ((ratio (κ x) n)⁻¹ * Tree.sq (b.g x) (b.k n (L.erase i) x))
      (2 * Tree.dot (P x).g (o x) (Tree.mom (P x).p (L.erase i))) := by
  rw [open_pole (h.metric x hx) _ _ _ _ (ratio_scale t.hs.exact.ne_zero b x (κ x) hi)]
  have m := t.mom hx (Finset.singleton_subset_iff.mpr hi)
  rw [Tree.mom, Finset.sum_singleton] at m
  have soft : Pair d (-e) (b.k (κ x) L x) (o x) :=
    (Pair.of (t.target x hx) ((t.total x hx).sub_symm.mono (by price [t.fee])) t.rich.2.1.le).symm
  have cross := soft.dot ((t.inv h hx).mulVec
    ((t.mom hx (Finset.erase_subset i L)).sub m))
  have small : Pair d (-2*e) ((ratio (κ x) n)⁻¹ * Tree.sq (b.g x) (b.k n {i} x)) 0 := by
    rw [ratio, ← KC.ofK_inv, inv_div]
    exact .tiny ((t.null i hi x hx).mono (by price [t.fee])) t.rich.2.1.le
  have double : Tree.mom (P x).p (L.erase i) - (P x).p i =
      Tree.mom (P x).p (L.erase i) + Tree.mom (P x).p (L.erase i) := by rw [t.opp hx hi]; abel
  rw [double, Matrix.mulVec_add, dotProduct_add] at cross
  rw [two_mul, ← add_zero (Tree.dot (P x).g _ _ + _)]
  exact (cross.mono (by price [])).add small

lemma divisor (h : b.Hot w) (hx : x ∈ b.S) (hi : i ∈ L) :
    Low (e + (N-H)) (Tree.sq (b.g x) (b.k n (L.erase i) x)) ∧
    Pair d (-50*e-(N-H)) (Tree.sq (b.g x) (b.k n (L.erase i) x))⁻¹
      ((ratio (κ x) n)⁻¹ * (2 * Tree.dot (P x).g (o x) (Tree.mom (P x).p (L.erase i)))⁻¹) := by
  have low : Low e (2 * Tree.dot (P x).g (o x) (Tree.mom (P x).p (L.erase i))) := by
    rw [t.opp hx hi, Tree.dot, Matrix.mulVec_neg, dotProduct_neg, ← Tree.dot]
    zprice [t.sep i hi x hx]
  have op := t.opening h hx hi
  have l := op.symm.low low (by price [t.rich,t.fee])
  have r := t.exactR hx
  refine ⟨by zprice [l,r],?_⟩
  have both := (Pair.refl d r.inv.price).mul
    (op.inv l low (c := -4*e) (by price [t.fee]) (by price []))
  rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ r.ne_zero, one_mul] at both
  exact both.mono (by price [t.fee])

lemma pole (h : b.Hot w) (hi : i ∈ L) : b.Pole w N e (N-H) n (L.erase i) where
  room := by price [t.highH]
  low x hx := (t.divisor h hx hi).1
  solve := t.complement i hi
  gauge x hx := by
    obtain ⟨u,pu,r⟩ := t.coaxis hx hi
    exact ⟨u,pu.left,r⟩

end Blow

/-! ## Model field with missing legs and its resonant enhancement -/

variable [Finite σ]

structure Damp (P : Pilot σ) (L : Finset σ) (Y : Finset σ → KM) : Prop where
  many : 4 ≤ L.card
  root : Y ∅ = P.g
  single (i : σ) (hi : i ∈ L) : Y {i} = P.h i
  shell : Tree.Shell P.g P.p P.h L
  polar (i : σ) (hi : i ∈ L) : Tree.Polar P.g (P.p i) (P.h i)
  field : Tree.FieldOK Y L
  solve : Tree.Solved P.p Y L (Tree.channel L)
  tail (I : Finset σ) (hi : I ⊆ L) (large : I.card + 1 ≥ L.card) : Y I = 0

omit [DecidableEq σ] in
def fill (P : Pilot σ) (o : z) (r : KC) (L : Finset σ) (Y : Finset σ → KM) (I : Finset σ) :=
  if I.card + 1 = L.card then suit P o r I (Tree.current P.p Y I) else Y I

namespace Damp
variable {p : Pilot σ} {Y : Finset σ → KM}
  (m : Damp p L Y)
include m

lemma co_zero (hi : i ∈ L) : Y (L.erase i) = 0 :=
  m.tail _ (Finset.erase_subset ..) (by rw [Finset.card_erase_of_mem hi]; omega)

section
omit [DecidableEq σ]
variable (o : z) (r : KC)

lemma full_zero : Y L = 0 :=
  m.tail L Finset.Subset.rfl (by omega)

lemma dc : fill p o r L Y ∅ = p.g := by
  have := m.many
  rw [fill, ite_eq_right (by rw [Finset.card_empty]; omega), m.root]

lemma full : fill p o r L Y L = 0 := by
  rw [fill, ite_eq_right (by omega), m.full_zero]

end

omit m [Zoom] [Finite σ] in
lemma strict_mem {i : σ} (hi : i ∈ L) (lt : I ⊂ L.erase i) : I ∈ Tree.channel L := by
  refine ⟨lt.subset.trans (Finset.erase_subset ..),?_⟩
  have := Finset.card_lt_card lt
  rw [Finset.card_erase_of_mem hi] at this
  omega

lemma leading [Tree.Theory] (o : z) {r : KC} (hr : r ≠ 0) :
    r • (Tree.current p.p (fill p o r L Y) L - Tree.current p.p Y L) =
      stress p L o := by
  have many := m.many
  rw [Tree.Couple.expose (Y := fill p o r L Y) (Z := Y) (L := L) (by omega) p.p
    (by rw [m.dc]; exact m.shell.metric)
    (fun I _ ne => ite_eq_right ne), stress, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have sub := Finset.erase_subset i L
  have field : Tree.FieldOK Y (L.erase i) :=
    ⟨m.field.metric, fun J s => m.field.symm J (s.trans sub)⟩
  have eqs (I) (lt : I ⊂ L.erase i) : Tree.current p.p Y I = 0 :=
    m.solve I (lt.subset.trans sub) (strict_mem hi lt)
  have amp := (m.shell.shellFacts (by omega)).missing hi field m.root
    (fun j hj => ⟨0, by rw [(SW.lin_sym (p.p j)).map_zero, add_zero, m.single j (sub hj)]⟩) eqs
  have opp : Tree.mom p.p (L.erase i) = -p.p i := by
    rw [eq_neg_iff_add_eq_zero, Tree.mom, Finset.sum_erase_add _ _ hi]
    exact m.shell.conserve
  have hit := field.fieldFacts p.p
  rw [m.dc, fill, ite_eq_right (by rw [Finset.card_singleton]; omega), m.single i hi,
    fill, ite_eq_left (by rw [Finset.card_erase_of_mem hi]; omega), m.co_zero hi, sub_zero]
  have d : Tree.dot p.g o (Tree.mom p.p (L.erase i)) = - Tree.dot p.g o (p.p i) := by
    rw [opp, Tree.dot, Matrix.mulVec_neg, dotProduct_neg]
    rfl
  simp only [suit, d, mul_neg, inv_neg, neg_neg]
  rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul, hook, SW.proj,
    Tree.Couple.residue m.shell.metric opp (m.polar i hi) hit.symm (hit.conserved eqs),
    amp, smul_smul, neg_mul, mul_comm _ (Tree.amp ..)]

end Damp

namespace Blow

variable [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
  (t : b.Blow w e n f d L P κ o N H)
  (eqs : b.Equations) (h : b.Hot w) (hx : x ∈ b.S)
include t eqs h hx

lemma model :
    ∃ Y, Damp (P x) L Y ∧
      ∀ I, I ∈ Tree.channel L → I.Nonempty →
        Pair d (rate e f I) (b.y I x) (Y I) := by
  have gauge (I) (sub : I ⊆ L) (mem : I ∈ Tree.channel L) (many : 2 ≤ I.card) :=
    (t.middle.vir I sub mem many).match_any t.fee.le hx d
  choose! v gv using gauge
  have ip := t.inputs hx
  have facts := ip.inputFacts
  have hard := t.middle.hard h hx
  refine ⟨Tree.build _ _ _ (Tree.channel L) v,
    ⟨t.many, Tree.build_empty .., fun _ _ => Tree.build_singleton ..,
      ⟨ip, t.conserve x hx, hard⟩, t.polar x hx, facts.field _ v,
      facts.solve t.middle.lower hard v, ?_⟩,
    fun I mem hi => t.middle.build eqs h hx gv I hi mem.1 mem⟩
  intro I _ large
  have hn := t.many
  have pos : I.Nonempty := Finset.card_pos.mp (by omega)
  have nmem : I ∉ Tree.channel L := fun g => by have := g.2; omega
  rw [Tree.build_eq, ite_eq_right pos.ne_empty, ite_eq_right (by omega), ite_eq_right nmem]

lemma enhanced {Y : Finset σ → KM} (m : Damp (P x) L Y)
    (mid : ∀ I, I ∈ Tree.channel L → I.Nonempty →
      Pair d (rate e f I) (b.y I x) (Y I))
    (I) (lt : I ⊂ L) (hn : I.Nonempty) :
    Pair d (rate e f I - toll (N-H) L I) (b.y I x)
      (fill (P x) (o x) (ratio (κ x) n) L Y I) := by
  have := Finset.card_lt_card lt
  by_cases eq : I.card + 1 = L.card
  · have one : (L \ I).card = 1 := by rw [Finset.card_sdiff_of_subset lt.subset]; omega
    obtain ⟨i,r⟩ := Finset.card_eq_one.mp one
    have hi : i ∈ L := Finset.sdiff_subset (show i ∈ L \ I by rw [r]; simp)
    have many := t.many
    have ie : I = L.erase i := by
      rw [← Finset.sdiff_singleton_eq_erase, ← r, sdiff_sdiff_eq_self lt.subset]
    rw [fill, ite_eq_left eq, toll, ite_eq_left (by omega)]
    subst I
    exact t.middle.relay eqs h hn lt.subset (fun _ => Damp.strict_mem hi) t.hs
      (t.pole h hi) hx m.root (m.co_zero hi)
      (fun J s => mid J (Damp.strict_mem hi s))
      (t.coaxis hx hi) (t.divisor h hx hi).2
  rw [fill, ite_eq_right eq, toll, ite_eq_right (by omega), sub_zero]
  exact mid I ⟨lt.subset, by omega⟩ hn

lemma leading :
    Pair d (rate e f L)
      (KC.ofK (κ x/n^3) • b.pre L x) (stress (P x) L (o x)) := by
  have many := t.many
  have hn : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Y,m,mid⟩ := t.model eqs h hx
  let r := ratio (κ x) n
  let Z := fill (P x) (o x) r L Y
  have rp := t.exactR hx
  have gap := t.gap hx
  have full : Pair d (rate e f L - (N-H) + 5000*e)
      (b.seed n L x) (Tree.current (P x).p Z L) := by
    refine seed_compare eqs h t.toPaid hn t.hs hx t.rich.2.1
      (by price [t.hs.high, t.hs.pos, t.rich]) (by price [gap,t.rich]) (m.full ..)
      (by unfold Z; rw [m.dc]; exact t.root h hx)
      (fun _ => t.mom hx) ?_ (t.enhanced eqs h hx m mid)
    intro I lt ne y hy
    obtain ⟨_,m',mid'⟩ := t.model eqs h hy
    exact (t.enhanced eqs h hy m' mid' I lt ne).left
  have damp : Price (rate e f L + 5000*e) (Tree.current (P x).p Y L) := by
    refine model_price hn t.fee.le m.full_zero (by rw [m.root]; exact (t.root h hx).right)
      (by rw [m.root]; exact low h hx t.rich.2.1 (t.root h hx))
      (fun _ sub => (t.mom hx sub).right) ?_
    intro I lt ne
    by_cases mem : I.card + 2 ≤ L.card
    · exact (mid I ⟨lt.subset,mem⟩ ne).right
    rw [m.tail I lt.subset (by omega)]
    exact .zero
  have cut : Pair d (rate e f L - (N-H) + 5000*e) (Tree.current (P x).p Y L) 0 :=
    .tiny (damp.mono (by price [gap])) t.rich.2.1.le
  have pay := full.sub cut.symm
  rw [sub_zero] at pay
  have volume : Pair d 0 (vol b.g x) 1 :=
    .of (h.absVol hx).price ((h.drift hx).mono (by price [t.cheap, h.pos])) t.rich.2.1.le
  have out := volume.smul ((Pair.refl d rp.price).smul pay)
  have scale : vol b.g x • (ratio (κ x) n • b.seed n L x) =
      KC.ofK (κ x/n^3) • b.pre L x := by
    rw [smul_comm, seed, normalization, mul_smul, smul_inv_smul₀ (h.absVol hx).ne_zero,
      smul_smul, step, ratio, KC.ofK_div, KC.ofK_div, KC.ofK_pow]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, mul_assoc, ← pow_succ']
  rw [scale, one_smul, show Z = fill (P x) (o x) (ratio (κ x) n) L Y from rfl,
    m.leading _ rp.ne_zero] at out
  exact out.mono (by price [t.fee])

omit eqs h [Finite σ] [ArcTheory] [FolioTheory] [SW.Theory] [Tree.Theory] in
lemma coeff : ExactPrice (3*N-H) (KC.ofK (κ x/n^3)) := by
  zprice [t.exactH x hx, t.hs.exact]

omit hx in
lemma preco : PriceOn b.S (rate e f L - (3*N-H)) (b.pre L) := by
  intro x hx
  zprice [(t.leading eqs h hx).left, t.coeff hx]

omit hx in
lemma burst [ElemTheory] :
    b.Burst w e n f d L P κ o := by
  have many := t.many
  have hl : L.Nonempty := Finset.card_pos.mp (by omega)
  have lr := rate_le (I := L) (f := f) t.fee.le
  constructor
  · intro x hx
    exact (t.leading eqs h hx).left.mono lr
  · intro x hx
    exact (t.leading eqs h hx).err.mono (by price [t.gain, t.rich, lr])
  · intro lower x hx M hk
    have s := transverse h hx (preHol h hl hx) (eqs.pre_symm hl x hx) (t.preco eqs h)
      (eqs.div_pre hl lower x hx) (t.exactH x hx).low
    have meq := hk.uniq (t.exactH x hx)
    exact ((t.coeff hx).price.smul s).mono
      (by price [meq,t.highH,t.rich,lr,t.gain])
  · intro a k same ha x hx
    have sk : HighScale w H k :=
      ⟨h.pos, t.highH, same x ▸ t.exactH x hx⟩
    have src : PriceOn b.S (2*H + (rate e f L - (3*N-H))) (b.seed k L) :=
      fun y hy => (normal h hy sk).price.smul (t.preco eqs h y hy)
    have test := (balance h hl t.fee.le t.le sk (fun y hy => ⟨_, ha y hy⟩) src).2 x hx _ (ha x hx)
    have lin (c : KC) :
        (a x).test (c • b.op L x) = c • (a x).test (b.op L x) :=
      funext fun i => (SW.lin_pair ((a x).h i)).map_smul _ _
    rw [T, lin] at test
    have testRaw : Price (rate e f L - (3*N-H) + 7*w) ((a x).test (b.op L x)) := by
      zprice [test, normal h hx sk]
    rw [lin, ← same x]
    exact ((t.coeff hx).price.smul testRaw).mono (by price [t.rich, t.gain, lr])

end Blow

end Bar

lemma estimates [Finite σ] [ArcTheory] [ElemTheory] [FolioTheory] [SW.Theory] [Tree.Theory]
    {b : Bar σ} (eqs : b.Equations) {w} (hot : b.Hot w) :
    b.Estimates w where
  recover := Bar.recover hot eqs
  price paid I hi good x hx :=
    (Bar.rate_price eqs hot paid I hi good x hx).mono (rate_le paid.fee.le)
  optic := Bar.optic_read eqs hot
  burst strike := by
    obtain ⟨N,hs⟩ := HighScale.obtain' hot.pos strike.high
    obtain ⟨H,hH,ex⟩ := strike.scale
    exact Bar.Blow.burst ⟨strike,hs,hH,ex⟩ eqs hot

omit [Zoom] in
public theorem makeSmith [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [EE.Theory]
    [SW.Theory] [Tree.Theory] [FolioTheory] : Smith where
  rules h := h.rules
  peel c := c.peel
  strike h := h.equations
  press h := Space.press h
  impression h := Bar.impression h
  estimates eqs _ hot := estimates eqs hot

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge.makeSmith

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Forge
