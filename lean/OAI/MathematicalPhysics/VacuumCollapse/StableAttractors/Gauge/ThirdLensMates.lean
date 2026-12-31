module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Value comparisons

Paired estimates and Ray specialization. Use `est [h₁,...]` to derive
a bundled `P.Mates r x y` termwise by syntax, matching operations and
occurrences paired by supplied comparisons. For a standard value compared
with itself, no lemma needed (or explicitly `Mates.std`).

Unlike a raw difference bound, this bundles size bounds as well,
so that e.g. the matrix multiplication rule needs no separate bounds.
Like `Twin` (for symbols) but just values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section
noncomputable section

open scoped Est

open scoped Accelerate FastAdditive

variable {P : Gauge} {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {r : ℋ ℝ}

section
variable {x y z : ℋ E} -- symmetry and chaining of raw difference bounds

lemma Dom.self_pair (x : ℋ E) : P.Dom (x-x) r :=
  Dom.zero.congr (Ev.all (sub_self _).symm)

lemma Dom.switch (d : P.Dom (x-y) r) : P.Dom (y-x) r :=
  d.neg.congr (Ev.all (neg_sub ..))

lemma Dom.via (d : P.Dom (x-y) r) (e : P.Dom (y-z) r) : P.Dom (x-z) r :=
  (d.add e).congr (Ev.all (sub_add_sub_cancel ..))

end

/-- Both sides bounded, difference dominated by r. -/
@[estimate x] structure Mates (P : Gauge) (r : ℋ ℝ) (x y : ℋ E) : Prop where
  left : P.Dom x 1
  right : P.Dom y 1
  diff : P.Dom (x-y) r

namespace Mates
open scoped Dominance

variable {x x' y y' z : ℋ E}

lemma symm (h : P.Mates r x y) : P.Mates r y x :=
  ⟨h.right, h.left, h.diff.switch⟩

lemma trans (h : P.Mates r x y) (g : P.Mates r y z) : P.Mates r x z :=
  ⟨h.left, g.right, h.diff.via g.diff⟩

lemma of_left (b : P.Dom x 1) (d : P.Dom (x-y) r) (dr : P.Dom r 1) : P.Mates r x y :=
  ⟨b, by dominance, d⟩

lemma of_right (b : P.Dom y 1) (d : P.Dom (x-y) r) (dr : P.Dom r 1) : P.Mates r x y :=
  ⟨by dominance, b, d⟩

lemma mono {s} (h : P.Mates r x y) (d : P.Dom r s) : P.Mates s x y :=
  ⟨h.left, h.right, h.diff.trans d⟩

lemma refl (hx : P.Dom x 1) : P.Mates r x x :=
  ⟨hx, hx, .self_pair _⟩

@[est high] lemma std (x : E) : P.Mates r x x := refl (by dominance)

lemma congr (h : P.Mates r x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    P.Mates r x' y' :=
  ⟨h.left.congr hx, h.right.congr hy, h.diff.congr (by evt [hx, hy]; rw [hx, hy])⟩

@[est] lemma add {a b c d : ℋ E} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a+c) (b+d) :=
  ⟨h.left.add g.left, h.right.add g.right, (h.diff.add g.diff).congr (by evt []; abel)⟩

@[est] lemma neg {a b : ℋ E} (h : P.Mates r a b) : P.Mates r (-a) (-b) :=
  ⟨h.left.neg, h.right.neg, h.symm.diff.congr (Ev.all (neg_sub_neg ..).symm)⟩

@[est] lemma sub {a b c d : ℋ E} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

@[est] lemma prod {a b : ℋ E} {c d : ℋ F} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a, c) (b, d) :=
  ⟨h.left.prodMk g.left, h.right.prodMk g.right, h.diff.prodMk g.diff⟩

@[est] lemma fst {a b : ℋ (E × F)} (h : P.Mates r a b) : P.Mates r a.1 b.1 :=
  ⟨h.left.fst, h.right.fst, h.diff.fst⟩

@[est] lemma snd {a b : ℋ (E × F)} (h : P.Mates r a b) : P.Mates r a.2 b.2 :=
  ⟨h.left.snd, h.right.snd, h.diff.snd⟩

@[est] lemma sum {ι : Type} {s : Finset ι} {a b : ℋ (ι → E)}
    (h : ∀ i, P.Mates r (a i) (b i)) :
    P.Mates r (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  ⟨.sum _ (fun i _ => (h i).left), .sum _ (fun i _ => (h i).right),
    (Dom.sum s (fun i _ => (h i).diff)).congr (Ev.all (Finset.sum_sub_distrib ..))⟩

section
variable {ι : Type} [Fintype ι]

@[est 10] lemma coord {a b : ℋ (ι → E)} (h : P.Mates r a b) (i : ℋ ι) :
    P.Mates r (a i) (b i) :=
  ⟨h.left.coord _, h.right.coord _, h.diff.coord _⟩

lemma tuple {a b : ℋ (ι → E)} (h : ∀ i, P.Mates r (a i) (b i)) : P.Mates r a b :=
  ⟨.tuple fun i => (h i).left, .tuple fun i => (h i).right, .tuple fun i => (h i).diff⟩

@[est 20] lemma mkPi {a b : ι → ℋ E} (h : ∀ i, P.Mates r (a i) (b i)) :
    P.Mates r (fun i => a i) (fun i => b i) := tuple h

end

section NormedSpace
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma twin (h : P.Mates r x y) :
    P.Twin 0 (fun _ : ℝ => x) (fun _ => y) 0 (fun _ => 1) r :=
  .pair h.left h.right h.diff

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Twin.mates {ι : Type} [Axes F ι] {m : Mask ι} {k : ℕ∞}
    {w : ℋ F} {c : ℋ (ι → ℝ)} {f g : ℋ (F → E)}
    (h : P.Twin k f g w c r m) : P.Mates r (f w) (g w) :=
  ⟨h.left.val, h.right.val, h.diff⟩

lemma clm {a b : ℋ E} (h : P.Mates r a b) (L : E →L[ℝ] F) : P.Mates r (L a) (L b) :=
  (h.twin.clm L).mates

lemma bilinear {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a b : ℋ E} {c d : ℋ F} (h : P.Mates r a b) (g : P.Mates r c d)
    (L : E →L[ℝ] F →L[ℝ] G) : P.Mates r (L a c) (L b d) :=
  (h.twin.bilinear g.twin L).mates

@[est] lemma apply {a b : ℋ (E →L[ℝ] F)} {c d : ℋ E}
    (h : P.Mates r a b) (g : P.Mates r c d) : P.Mates r (a c) (b d) :=
  h.bilinear g (ContinuousLinearMap.id _ _)

@[est] lemma smul {a b : ℋ ℝ} {c d : ℋ E} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a • c) (b • d) :=
  (h.twin.smul g.twin).mates

end NormedSpace

@[est] lemma mul {a b c d : ℋ ℝ} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a*c) (b*d) :=
  h.smul g

lemma inv {a b : ℋ ℝ} (h : P.Mates r a b)
    (ha : P.Dom (1 : ℋ ℝ) a) (hb : P.Dom (1 : ℋ ℝ) b) : P.Mates r a⁻¹ b⁻¹ :=
  (h.twin.inv ha hb).mates

lemma div {a b c d : ℋ ℝ} (h : P.Mates r a b) (g : P.Mates r c d)
    (hc : P.Dom (1 : ℋ ℝ) c) (hd : P.Dom (1 : ℋ ℝ) d) :
    P.Mates r (a/c) (b/d) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hc hd)

/-! ### Vectors, matrices and ray operations -/

variable {n m o : ℕ}

@[est] lemma tail {a b : ℋ (X (n+1))} (h : P.Mates r a b) :
    P.Mates r (X.tail a) (X.tail b) := by unfold X.tail; est

@[est] lemma cons {a b : ℋ ℝ} {c d : ℋ (X n)} (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (X.cons a c) (X.cons b d) := by
  apply tuple
  intro i
  cases i using Fin.cases
  · exact h
  · exact g.coord _

@[est] lemma dot {ι : Type} [Fintype ι] {a b c d : ℋ (ι → ℝ)}
    (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a ⬝ᵥ c) (b ⬝ᵥ d) := by unfold dotProduct; est

@[est] lemma tp {a b : ℋ (Mat m n)} (h : P.Mates r a b) :
    P.Mates r a.tp b.tp := by unfold Mat.tp; est

@[est] lemma mv {a b : ℋ (Mat m n)} {c d : ℋ (X n)}
    (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a.mv c) (b.mv d) := by unfold Mat.mv; est

@[est] lemma mm {a b : ℋ (Mat m n)} {c d : ℋ (Mat n o)}
    (h : P.Mates r a b) (g : P.Mates r c d) :
    P.Mates r (a.mm c) (b.mm d) := by unfold Mat.mm; est

@[est] lemma col {a b : ℋ (Mat m n)} (h : P.Mates r a b) (i : ℋ (Fin n)) :
    P.Mates r (a.col i) (b.col i) := by unfold Mat.col; est

lemma mat_inv {a b : ℋ (Mat n)} (h : P.Mates r a b)
    (hd : Ev (a.det ≠ 0 ∧ b.det ≠ 0)) (ha : P.Dom a.inv 1) (hb : P.Dom b.inv 1) :
    P.Mates r a.inv b.inv :=
  (h.twin.mat_inv hd ha hb).mates

@[est] lemma bil {a b : ℋ (Mat n)} {v w x y : ℋ (X n)} (h : P.Mates r a b)
    (hv : P.Mates r v w) (hx : P.Mates r x y) :
    P.Mates r (a.bil v x) (b.bil w y) := by unfold Mat.bil; est

variable {a b : ℋ (Mat (n+1))} (h : P.Mates r a b)
  (ha : P.Adm a) (hb : P.Adm b)
include h ha hb

lemma inv_adm : P.Mates r a.inv b.inv := by
  refine h.mat_inv ?_ ha.inv hb.inv
  evt [ha.temporal, hb.temporal] with l r
  exact ⟨l.lorentz.det, r.lorentz.det⟩

variable {p q : ℋ (X n)} (hp : P.Mates r p q)
  (hl : P.Dom (1 : ℋ ℝ) ‖p‖) (hr : P.Dom (1 : ℋ ℝ) ‖q‖)
include hp hl hr

lemma ham : P.Mates r (Ray.ham a 0 p) (Ray.ham b 0 q) :=
  (h.twin.ham ha hb hp.twin hl hr).mates

lemma clock : P.Mates r (Ray.clock a 0 p) (Ray.clock b 0 q) :=
  (h.twin.clock ha hb hp.twin hl hr).mates

lemma cov : P.Mates r (Ray.cov a 0 p) (Ray.cov b 0 q) :=
  (h.twin.cov ha hb hp.twin hl hr).mates

lemma vel : P.Mates r (Ray.vel a 0 p) (Ray.vel b 0 q) :=
  (h.twin.vel ha hb hp.twin hl hr).mates

lemma speed : P.Mates r (Ray.speed a 0 p) (Ray.speed b 0 q) :=
  (h.twin.speed ha hb hp.twin hl hr).mates

lemma rhsJet {A B : ℋ (X (n+1) →L[ℝ] Mat (n+1))} (hA : P.Mates r A B) :
    P.Mates r (Ray.rhsJet a 0 p A 0) (Ray.rhsJet b 0 q B 0) :=
  (h.twin.rhsJet ha hb hp.twin hl hr hA.twin).mates

end Mates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
