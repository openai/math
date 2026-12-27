module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology
attribute [local instance 2000] Preorder.smallCategory

variable {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, Abelian (C i)]
  [∀ i, Length (C i)]
variable {C' : Type*} [Category* C'] [Abelian C'] [Length C']

structure Converges (l : Filter I) (W : (i : I) → PairSheet (C i)) (V : PairSheet C')
    (scale : I → ℝ := 1) where
  nn i : 0 ≤ scale i
  cut D : BoundedLatticeHom (∀ i, Subobject ((W i).obj D)) (Subobject (V.obj D))
  sizes D x : Tendsto (fun i => scale i * size (x i)) l (𝓝 (size (cut D x)))
  push {D E} (h : E ≤ D) x :
    cut D (fun i => (x i).push ((W i).incl h)) = (cut E x).push (V.incl h)

namespace Converges

variable {l : Filter I} {W : (i : I) → PairSheet (C i)} {V : PairSheet C'} {scale : I → ℝ}
  (c : Converges l W V scale)
variable {D E : Pole × Pole}


@[expose] def swap : Converges l (fun i => (W i).swap) V.swap scale where
  nn := c.nn
  cut D := c.cut D.swap
  sizes D := c.sizes D.swap
  push h := c.push ⟨h.2,h.1⟩

lemma cuts (h : E ≤ D) : c.cut D (fun i => (W i).cut h) = V.cut h := by
  simp_rw [Sheet.cut_eq_image, ← Subobject.push_top]
  exact (c.push h ⊤).trans (by rw [TopHomClass.map_top])

lemma pull (h : E ≤ D) x :
    c.cut E (fun i => (x i).pull ((W i).incl h)) = (c.cut D x).pull (V.incl h) := by
  apply Subobject.push_injective (V.incl h)
  rw [← c.push]
  simp_rw [Subobject.push_pull, ← Sheet.cut_eq_image]
  rw [← c.cuts h, ← InfHomClass.map_inf]
  rfl

lemma lowers (D M) : c.cut D (fun i => (W i).lower D M) = V.lower D M :=
  c.cuts (inf_le_right : (D-M) ⊓ D ≤ D)

lemma tests (D x y) : c.cut D (fun i => (W i).test D x y) = V.test D x y := by
  simp only [test, testOn]
  rw [← c.lowers, ← c.lowers, ← SupHomClass.map_sup]
  rfl


lemma eval (D) (t : LatTerm (Pole × Pole)) :
    c.cut D (fun i => t.eval ((W i).lower D)) = t.eval (V.lower D) := by
  induction t with
  | atom => exact c.lowers ..
  | inf _ _ a b =>
    rw [LatTerm.eval, ← a, ← b, ← InfHomClass.map_inf]
    rfl
  | sup _ _ a b =>
    rw [LatTerm.eval, ← a, ← b, ← SupHomClass.map_sup]
    rfl

lemma tables (c : Converges l W V) (D) :
    Tendsto (fun i => (W i).table D) l (𝓝 (V.table D)) := by
  apply tendsto_pi_nhds.mpr
  intro t
  simpa only [table, c.eval, Pi.one_apply, one_mul] using
    c.sizes D (fun i => t.eval ((W i).lower D))

lemma triples (D) x y z :
    Tendsto (fun i => scale i * tripleSize (x i) (y i) (z i)) l
      (𝓝 (tripleSize (c.cut D x) (c.cut D y) (c.cut D z))) := by
  simp only [tripleSize, mul_sub, mul_add, ← SupHomClass.map_sup]
  exact (((c.sizes D x).add (c.sizes D y)).add (c.sizes D z)).sub
    (c.sizes D (x ⊔ y ⊔ z))


variable [l.NeBot] {x y : ∀ i, Subobject ((W i).obj D)}

lemma mono (h : ∀ᶠ i in l, x i ≤ y i) : c.cut D x ≤ c.cut D y := by
  rw [← sup_eq_right, ← SupHomClass.map_sup]
  symm
  refine eq_of_le_of_size_le (OrderHomClass.monotone (c.cut D) le_sup_right)
    (le_of_tendsto_of_tendsto (c.sizes D (x ⊔ y)) (c.sizes D y) ?_)
  filter_upwards [h] with i hi
  rw [Pi.sup_apply, sup_eq_right.mpr hi]

lemma congr (h : ∀ᶠ i in l, x i = y i) : c.cut D x = c.cut D y :=
  le_antisymm (c.mono (h.mono fun _ hi => hi.le)) (c.mono (h.mono fun _ hi => hi.ge))

include c

variable {s : I → ℝ} {r : ℝ}

lemma lengths (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    (h : ∀ D : Pole × Pole, ∀ᶠ i in l,
      len ((W i).obj D) = s i * (D.1.width⁺ * D.2.width⁺)) :
    V.HasLengths r := by
  intro D
  rw [← size_top, ← TopHomClass.map_top (c.cut D)]
  refine tendsto_nhds_unique_of_eventuallyEq (c.sizes D ⊤) (rate.mul_const _) ?_
  filter_upwards [h D] with i hi
  rw [Pi.top_apply, size_top, hi, mul_assoc]


variable [∀ i, Length.Complete (C i)] [Length.Complete C']

lemma le_van {p : Profile} (h : ∀ᶠ i in l, x i ≤ (W i).vanish D p) :
    c.cut D x ≤ V.vanish D p := by
  rw [PairSheet.le_vanish]
  intro a b q
  rw [← c.tests]
  exact c.mono (h.mono fun _ hi => hi.trans (vanish_le_test _ _ q))

lemma kernels (D P) : c.cut D (fun i => (W i).kernel D P) ≤ V.kernel D P := by
  rw [kernel_eq]
  apply le_inf
  · exact c.le_van (.of_forall fun _ => inf_le_left)
  · rw [← c.lowers]
    exact c.mono (.of_forall fun _ => inf_le_right)

/-- Lower bound through triple lengths. -/
lemma lowerTriple (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    {P Q : Rx} {M : Pole × Pole} {B : ℝ}
    (h : ∀ᶠ i in l, s i * B ≤ tripleSize ((W i).lower D M)
      ((W i).kernel D P) ((W i).kernel D Q)) :
    r * B ≤ tripleSize (V.lower D M) (V.kernel D P) (V.kernel D Q) := by
  refine le_trans ?_ (tripleSize_mono (c.lowers D M).le (c.kernels D P) (c.kernels D Q))
  exact le_of_tendsto_of_tendsto (rate.mul_const B) (c.triples D _ _ _)
    (h.mono fun i hi => (mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left hi (c.nn i)))



lemma pocket (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    (h : ∀ᶠ i in l, (W i).IsSharp (s i)) {p : Profile} (hp : 0 ≤ p) (hs : p.Smooth) :
    V.Pocket r p (fun D => c.cut D (fun i => (W i).vanish D p)) where
  le D := c.le_van (.of_forall fun _ => le_rfl)
  pull {D E} g := by
    rw [← c.pull]
    exact c.congr (h.mono fun _ hi => hi.toIsTight.pullback hp hs g)
  size {D} hw := by
    refine le_of_tendsto_of_tendsto (rate.mul_const _) (c.sizes D _) ?_
    filter_upwards [h] with i hi
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hi.toIsTight.pocket hp hs).size hw) (c.nn i)


lemma lowerTriple_of_sharp (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    (h : ∀ᶠ i in l, (W i).IsSharp (s i)) (D) : V.LowerTriple r D := by
  intro _ _ _ _ split lp ls lc pd qd wide
  exact c.lowerTriple rate (h.mono fun _ hi =>
    hi.pCrit.lowerTriple D split lp ls lc pd qd wide)

/-- Sharpness is stable in limits. -/
theorem sharp (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    (h : ∀ᶠ i in l, (W i).IsSharp (s i)) : V.IsSharp r :=
  PCrit.isSharp {
    lengths := c.lengths rate (fun D => h.mono fun _ hi => hi.lengths D)
    lower hp hs _ := ⟨_, c.pocket rate h hp hs⟩
    lowerTriple := c.lowerTriple_of_sharp rate h
    lowerTripleSwap := c.swap.lowerTriple_of_sharp rate (h.mono fun _ hi => hi.swap)
  }

/-- For compact seams the kernels pass at all rectangles. -/
lemma vanishes (rate : Tendsto (fun i => scale i * s i) l (𝓝 r))
    (h : ∀ᶠ i in l, (W i).IsSharp (s i)) {p : Profile}
    (hp : 0 ≤ p) (hs : p.Smooth) (hc : p.Compact) (D) :
    c.cut D (fun i => (W i).vanish D p) = V.vanish D p :=
  (c.sharp rate h).pCrit.pocket_eq hp hs hc (c.pocket rate h hp hs) D

end Converges
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet
