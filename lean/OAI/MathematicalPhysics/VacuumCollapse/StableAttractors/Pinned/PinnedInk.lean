module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

-- internal

/-!
# Raw two-scale split bounds for WKB

In [V] M3 we need to do arithmetic with both carrier and conormal
orders. Here we set up the vector-valued calculus (`Ink`), in actual
functions of launch time, spacetime and circle. The functions are
families along the ultrafilter, while derivative orders here are fixed.

Regions: see `Band`. We refer to a `Book` of estimates: write a
`Line` on a `page` and it has a split into a regular entry on the
`back` plus a `Wisp` confined to the `tail` region.
The statements are insensitive to values of the line (total field)
off the page; the regular part must satisfy bounds on a larger
region and be circle-independent there.

Indices `p` and `m`: larger is better.

* Carrier order `p` for a size bound `ε = K⁻ᵖ`, both parts.
* Splitting order `m`: additional conormal weight `rad ^ m` on the
  tail for the wisp, where `rad` tends to zero at the singularity
  in the application across the source. (The `Flat` case ignores
  the second order entirely by setting `rad = 1`.) Individual
  derivatives cost specified amounts of that order, `charge`; none
  for circle or launch time.

These are symbol estimates up to every fixed order. The gauge specifies
the allowed growth factor: defaults to ordinary (constants).

The downstream `Entries` adds nonlinear composition; `Bill` works
with germs on the page.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Germ Set

namespace Book
variable (B : Book)

def page : Patch := ⟨B.core, B.still, B.valid.core, B.open_still⟩
def back : Patch := ⟨B.ext, univ, B.valid.ext, Ev.all isOpen_univ⟩

/-- Profile ring. -/
abbrev R := Germ B.page

def charge : Ix → ℝ
| .inl (.inr j) => B.wt j
| .inl (.inl _) | .inr _ => 0

def cost [Cur] (y : Point) (i : Ix) : ℝ := B.rad y.1 ^ (- B.charge i)

end Book

open Filter Topology

section
variable {B : Book} {G : Gauge} {p q : ℝ}
variable {y : ℋ Point}

theorem Book.extends (hy : Ev (y ∈ B.page.area)) : Ev (y ∈ B.back.area) := /-impl-/ by
  evt [hy, B.valid.sub] with k sub
  exact sub k

theorem Book.on (hy : Ev (y.1 ∈ B.tail)) : Ev (y ∈ B.page.area) := /-impl-/
  hy.mono fun a => a.1

theorem Book.scale (hy : Ev (y.1 ∈ B.tail)) : Ev (B.rad y.1 ∈ Ioc 0 1) := /-impl-/ by
  evt [hy, B.valid.rad] with h k
  exact k _ h

theorem Book.charge_mem (i : Ix) : B.charge i ∈ Icc 0 1 := /-impl-/ by
  unfold charge
  split
  · exact B.valid.wt _
  all_goals constructor <;> norm_num

theorem Book.cost_dom (hy : Ev (y.1 ∈ B.tail)) (i : Ix) : G.Dom (1 : ℋ ℝ) (B.cost y i) := /-impl-/ by
  apply Gauge.Dom.of_le
  evt [Book.scale hy] with h
  rw [norm_one]
  exact le_trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.1 h.2
    (neg_nonpos.mpr (Book.charge_mem i).1)) (le_abs_self _)

theorem Book.ε_dom (le : q ≤ p) : G.Dom (B.ε p) (B.ε q) := /-impl-/ by
  apply Gauge.Dom.of_le
  apply Ev.all
  intro
  rw [ε, Real.norm_of_nonneg (Real.rpow_nonneg B.K.pos.le _)]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le B.K.one_lt.le (neg_le_neg le)) (le_abs_self _)

@[simp] theorem Book.ε_add [Cur] : B.ε (p+q) = B.ε p * B.ε q := /-impl-/ by
  unfold ε
  rw [neg_add, Real.rpow_add B.K.pos]

@[simp] theorem Book.ε_zero [Cur] : B.ε 0 = 1 := /-impl-/ by simp [ε]
end

namespace Ink

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

section
variable (B : Book)

def size (p m : ℝ) [Cur] (y : Point) := B.ε p * B.rad y.1 ^ m

/-- Total conormal bound on the tail. -/
def Edge (f : ℋ (Point → E)) (p m : ℝ) (G : Gauge := ordinary) : Prop :=
  ∀ y : ℋ Point, Ev (y.1 ∈ B.tail) →
    G.Sym ⊤ f y (B.cost y) (size B p m y)

/-- Regular extension across the singular edge. -/
structure Back (f : ℋ (Point → E)) (p : ℝ) (G : Gauge := ordinary) : Prop where
  sym : ∀ y : ℋ Point, Ev (y ∈ B.back.area) →
    G.Sym ⊤ f y 1 (B.ε p)
  fixed : Firm B.back f

def Same (f g : ℋ (Point → E)) : Prop := Ev (EqOn f g B.page.area)

/-- Pure singular part. -/
structure Wisp (f : ℋ (Point → E)) (p m : ℝ) (G : Gauge := ordinary) : Prop where
  edge : Edge B f p m G
  low : Ev (∀ y ∈ B.page.area, y.1 ∈ B.low → f y = 0)
  fixed : Firm B.page f

/-- A split field. -/
def Line (f : ℋ (Point → E)) (p m : ℝ) (G : Gauge := ordinary) : Prop :=
  ∃ g : ℋ (Point → E), Back B g p G ∧ Wisp B (f - g) p m G

end

variable {G : Gauge}
variable {B : Book} {p q m n : ℝ} {f g : ℋ (Point → E)} {r : ℋ (Point → F)}
variable {y : ℋ Point}

/-! ## Sizes, weakening, congruence -/

@[simp] lemma size₀ [Cur] (B : Book) (p : ℝ) (y : Point) :
    size B p 0 y = B.ε p := /-impl-/ by simp [size]

lemma size_mono (hy : Ev (y.1 ∈ B.tail)) (le : q ≤ p) (hm : ¬ B.Flat → n ≤ m) :
    G.Dom (size B p m y) (size B q n y) := /-impl-/ by
  apply (Book.ε_dom le).mul
  apply Gauge.Dom.of_le
  by_cases d : B.Flat
  · evt [hy, d]
    simp [d _ hy]
  · evt [Book.scale hy] with h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)]
    exact le_trans (Real.rpow_le_rpow_of_exponent_ge h.1 h.2 (hm d)) (le_abs_self _)

lemma size_mul (hy : Ev (y.1 ∈ B.tail)) :
    G.Dom (size B p m y * size B q n y) (size B (p+q) (m+n) y) := /-impl-/ by
  apply Gauge.Dom.of_le
  evt [Book.scale hy] with h
  rw [size, size, size, Book.ε_add, Real.rpow_add h.1, Real.norm_eq_abs]
  exact le_of_eq (congrArg abs (by ring))

lemma Edge.relax (h : Edge B f p m G) (le : q ≤ p) (hm : ¬ B.Flat → n ≤ m) : Edge B f q n G := /-impl-/
  fun y hy => (h y hy).mono (size_mono hy le hm)

lemma Wisp.relax (h : Wisp B f p m G) (le : q ≤ p) (hm : ¬ B.Flat → n ≤ m) : Wisp B f q n G := /-impl-/
  ⟨h.edge.relax le hm, h.low, h.fixed⟩

lemma Line.relax (h : Line B f p m G) (le : q ≤ p) (hm : ¬ B.Flat → n ≤ m) : Line B f q n G := /-impl-/
  let ⟨g, b, w⟩ := h
  ⟨g, ⟨fun _ hy => (b.sym _ hy).mono (Book.ε_dom le), b.fixed⟩, w.relax le hm⟩

lemma Edge.weaken (h : Edge B f p m G) (le : q ≤ p) (hm : n ≤ m) : Edge B f q n G := /-impl-/
  h.relax le (fun _ => hm)

lemma Wisp.weaken (h : Wisp B f p m G) (le : q ≤ p) (hm : n ≤ m) : Wisp B f q n G := /-impl-/
  h.relax le (fun _ => hm)

lemma Line.weaken (h : Line B f p m G) (le : q ≤ p) (hm : n ≤ m) : Line B f q n G := /-impl-/
  h.relax le (fun _ => hm)

lemma Edge.of_ordinary (h : Edge B f p m) : Edge B f p m G := /-impl-/
  fun _ hy => (h _ hy).of_ordinary

lemma Line.of_ordinary (h : Line B f p m) : Line B f p m G := /-impl-/
  let ⟨g, b, w⟩ := h
  ⟨g, ⟨fun _ hy => (b.sym _ hy).of_ordinary, b.fixed⟩, w.edge.of_ordinary, w.low, w.fixed⟩

omit [NormedSpace ℝ E] in
lemma Same.sub {i j : ℋ (Point → E)} (hf : Same B f i) (hg : Same B g j) :
    Same B (f-g) (i-j) := /-impl-/ by
  evt [hf, hg]
  exact fun _ hx => congrArg₂ (·-·) (hf hx) (hg hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Same.near (h : Same B f g) (hy : Ev (y ∈ B.page.area)) :
    Ev (f =ᶠ[𝓝 y] g) := /-impl-/ by
  evt [h, hy, B.page.area_open] with h hy o
  exact h.eventuallyEq_of_mem (o.mem_nhds hy)

lemma Edge.congr (h : Edge B f p m G) (e : Same B g f) : Edge B g p m G := /-impl-/
  fun _ hy => (h _ hy).congr (e.near (Book.on hy))

lemma Wisp.congr (h : Wisp B f p m G) (e : Same B g f) : Wisp B g p m G := /-impl-/ by
  refine ⟨h.edge.congr e, ?_, h.fixed.congr e⟩
  evt [h.low, e] with h e
  exact fun y hy l => (e hy).trans (h y hy l)

lemma Line.congr (h : Line B f p m G) (e : Same B g f) : Line B g p m G := /-impl-/ by
  obtain ⟨a, b, w⟩ := h
  exact ⟨_, b, w.congr (e.sub (Ev.all fun _ => rfl))⟩

/-! ## Basic linear properties -/

lemma Back.const {a : ℋ E} (ha : G.Dom a (B.ε p)) :
    Back B (fun _ => a) p G := /-impl-/ ⟨fun _ _ => .const ha, .const _⟩

lemma Back.zero : Back B (0 : ℋ (Point → E)) p G := /-impl-/ Back.const .zero

lemma Back.edge (b : Back B f p G) : Edge B f p 0 G := /-impl-/ by
  intro y hy
  simp only [size₀]
  exact (b.sym _ (Book.extends (Book.on hy))).cost (Book.cost_dom hy)

lemma Back.firm (b : Back B f p G) : Firm B.page f := /-impl-/ by
  evt [b.fixed, B.valid.sub] with h s
  exact fun _ hx _ _ _ => h _ (s hx) _ _ (.inr trivial)

lemma Wisp.zero : Wisp B (0 : ℋ (Point → E)) p m G := /-impl-/
  ⟨fun _ _ => .zero, Ev.all fun _ _ _ => rfl, .const _⟩

lemma Back.line (b : Back B f p G) : Line B f p m G := /-impl-/ by
  exact ⟨f, b, by simp only [sub_self]; exact .zero⟩

lemma Wisp.line (w : Wisp B f p m G) : Line B f p m G := /-impl-/ by
  exact ⟨0, .zero, by simpa only [sub_zero]⟩

lemma Back.add (b : Back B f p G) (c : Back B g p G) : Back B (f+g) p G := /-impl-/
  ⟨fun y hy => (b.sym y hy).add (c.sym y hy), b.fixed.op c.fixed (·+·)⟩

lemma Edge.add (h : Edge B f p m G) (k : Edge B g p m G) : Edge B (f+g) p m G := /-impl-/
  fun y hy => (h y hy).add (k y hy)

lemma Edge.sub (h : Edge B f p m G) (k : Edge B g p m G) : Edge B (f-g) p m G := /-impl-/
  fun y hy => (h y hy).sub (k y hy)

lemma Wisp.add (u : Wisp B f p m G) (v : Wisp B g p m G) : Wisp B (f+g) p m G := /-impl-/ by
  refine ⟨u.edge.add v.edge, ?_, u.fixed.op v.fixed (·+·)⟩
  evt [u.low, v.low] with h k
  exact fun y hy l => by simp [h y hy l, k y hy l]

lemma Line.add (u : Line B f p m G) (v : Line B g p m G) : Line B (f+g) p m G := /-impl-/ by
  obtain ⟨a, b, w⟩ := u
  obtain ⟨c, d, x⟩ := v
  exact ⟨_, b.add d, (w.add x).congr (Ev.all fun _ => by simp [add_sub_add_comm])⟩

lemma Line.firm (u : Line B f p m G) : Firm B.page f := /-impl-/ by
  obtain ⟨_, b, w⟩ := u
  exact (w.fixed.op b.firm (·+·)).congr (Ev.all fun _ => by simp)

lemma Line.edge_floor (u : Line B f p m G) : Edge B f p (min m 0) G := /-impl-/ by
  obtain ⟨a, b, w⟩ := u
  simpa only [sub_add_cancel] using
    (w.edge.weaken le_rfl (min_le_left ..)).add (b.edge.weaken le_rfl (min_le_right ..))

lemma Line.edge (u : Line B f p m G) (hm : 0 ≤ m) : Edge B f p 0 G := /-impl-/
  min_eq_right hm ▸ u.edge_floor

lemma page_split (hy : Ev (y ∈ B.page.area)) : Ev (y.1 ∈ B.tail) ∨ Ev (y.1 ∈ B.low) := /-impl-/ by
  rw [← Ev.or_iff]; exact hy.mono fun h => or_iff_not_imp_right.mpr fun l => ⟨h, l⟩

lemma Wisp.low_near (u : Wisp B f p m G) (hy : Ev (y ∈ B.page.area)) (l : Ev (y.1 ∈ B.low)) :
    Ev (f =ᶠ[𝓝 y] 0) := /-impl-/ by
  evt [u.low, hy, l, B.page.area_open, B.valid.low] with h hy l o w
  filter_upwards [o.mem_nhds hy, continuousAt_fst (w.mem_nhds l)] using h

lemma Line.low (u : Line B f p m G) (hy : Ev (y ∈ B.page.area)) (l : Ev (y.1 ∈ B.low)) :
    G.Sym ⊤ f y 1 (B.ε p) := /-impl-/ by
  obtain ⟨_, b, w⟩ := u
  exact (b.sym _ (Book.extends hy)).congr
    ((w.low_near hy l).mono fun e => e.mono fun _ => sub_eq_zero.mp)

lemma Line.uc (u : Line B f p m G) (hy : Ev (y ∈ B.page.area)) : UCAt ⊤ f y := /-impl-/ by
  rcases page_split hy with t|l
  · exact (u.edge_floor y t).uc
  · exact (u.low hy l).uc

/-- A page-wide value estimate on a bounded split field. -/
lemma Line.val (u : Line B f p m G) (hm : 0 ≤ m) (hy : Ev (y ∈ B.page.area)) :
    G.Dom (f y) (B.ε p) := /-impl-/ by
  rcases page_split hy with t|l
  · simpa only [size₀] using (u.edge hm _ t).val
  · exact (u.low hy l).val

lemma Line.fine {f : ℋ (Point → ℂ)} (h : Line B f p m G) : Fine B.page f := /-impl-/
  ⟨fun n => Ev.forall_imp.mpr fun _ hy => (h.uc hy) n le_top, h.firm⟩

/-! ## Differentiation -/

lemma Back.pd (b : Back B f p G) (i : Ix) : Back B (pd i f) p G := /-impl-/ by
  refine ⟨fun y hy => ?_, b.fixed.pd i⟩
  simpa only [Pi.one_apply, mul_one] using (b.sym y hy).pd (l := ⊤) i le_top

lemma Edge.pd (h : Edge B f p m G) (i : Ix) : Edge B (pd i f) p (m-B.charge i) G := /-impl-/ by
  intro y hy
  refine ((h y hy).pd i le_top).mono (Gauge.Dom.of_le ?_)
  evt [Book.scale hy] with s
  rw [size, size, Book.cost, sub_eq_add_neg, Real.rpow_add s.1, mul_assoc, Real.norm_eq_abs]

lemma Wisp.pd (h : Wisp B f p m G) (i : Ix) : Wisp B (pd i f) p (m-B.charge i) G := /-impl-/ by
  refine ⟨h.edge.pd i, Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun l => ?_, h.fixed.pd i⟩
  evt [h.low_near hy l] with e
  simp [StableAttractors.pd, e.fderiv_eq]

lemma Wisp.pd_diff (w : Wisp B (f-g) p m G) {l k}
    (h : Line B f q n G) (j : Line B g k l G) (i : Ix) :
    Wisp B (StableAttractors.pd i f - StableAttractors.pd i g) p (m-B.charge i) G := /-impl-/ by
  refine (w.pd i).congr ?_
  change Ev (∀ y ∈ B.page.area, StableAttractors.pd i f y - StableAttractors.pd i g y = StableAttractors.pd i (f-g) y)
  refine Ev.forall_imp.mpr fun y hy => ?_
  evt [(h.uc hy).diff le_top, (j.uc hy).diff le_top] with x z
  exact (pd_sub i x z).symm

lemma Line.pd (h : Line B f p m G) (i : Ix) : Line B (pd i f) p (m-B.charge i) G := /-impl-/ by
  obtain ⟨a, b, w⟩ := id h
  exact ⟨_, b.pd i, w.pd_diff h (b.line (m := m)) i⟩

/-- Circle derivative removes the regular part. -/
lemma Line.circle (h : Line B f p m G) : Wisp B (StableAttractors.pd (.inr ()) f) p m G := /-impl-/ by
  obtain ⟨a, b, w⟩ := id h
  have d := w.pd_diff h (b.line (m := m)) (.inr ())
  simp only [Book.charge, sub_zero] at d
  refine d.congr ?_
  evt [b.fixed.frozen, B.valid.sub] with t s
  intro y hy
  rw [Pi.sub_apply, t _ (s hy) trivial, sub_zero]

/-! ## Linear operations -/

section Linear
variable (M : E →L[ℝ] F)

lemma Back.clm (b : Back B f p G) : Back B (fun y => M (f y)) p G := /-impl-/
  ⟨fun _ hy => (b.sym _ hy).clm M, b.fixed.map _⟩

lemma Edge.clm (h : Edge B f p m G) : Edge B (fun y => M (f y)) p m G := /-impl-/
  fun _ hy => (h _ hy).clm M

lemma Wisp.clm (h : Wisp B f p m G) : Wisp B (fun y => M (f y)) p m G := /-impl-/
  ⟨h.edge.clm M, h.low.mono fun k y hy l => by simp [k y hy l], h.fixed.map _⟩

lemma Line.clm (h : Line B f p m G) : Line B (fun y => M (f y)) p m G := /-impl-/
  let ⟨_, b, w⟩ := h
  ⟨_, b.clm M, (w.clm M).congr (Ev.all fun _ => by simp)⟩

lemma Wisp.prodMk (h : Wisp B f p m G) (k : Wisp B r p m G) :
    Wisp B (fun y => (f y, r y)) p m G := /-impl-/
  ((h.clm (.inl ℝ E F)).add (k.clm (.inr ℝ E F))).congr (Ev.all fun _ => by ext <;> simp)

lemma Line.prodMk (h : Line B f p m G) (k : Line B r p m G) :
    Line B (fun y => (f y, r y)) p m G := /-impl-/
  ((h.clm (.inl ℝ E F)).add (k.clm (.inr ℝ E F))).congr (Ev.all fun _ => by ext <;> simp)

lemma Line.sub (h : Line B f p m G) (k : Line B g p m G) : Line B (f-g) p m G := /-impl-/
  (h.add (k.clm (-ContinuousLinearMap.id ℝ E))).congr
    (Ev.all fun _ => by simp [sub_eq_add_neg])

variable {ι : Type}

lemma Line.sum {a : ℋ (Point → ι → E)} (s : Finset ι)
    (h : ∀ i, Line B (fun y => a y i) p m G) :
    Line B (fun y => ∑ i ∈ s, a y i) p m G := /-impl-/ by
  rw [← sum_fn₂]
  exact s.sum_induction _ (Line B · p m G) (fun _ _ => Line.add) Back.zero.line (fun i _ => h i)

lemma Wisp.sum {a : ℋ (Point → ι → E)} (s : Finset ι)
    (h : ∀ i, Wisp B (fun y => a y i) p m G) :
    Wisp B (fun y => ∑ i ∈ s, a y i) p m G := /-impl-/ by
  rw [← sum_fn₂]
  exact s.sum_induction _ (Wisp B · p m G) (fun _ _ => Wisp.add) .zero (fun i _ => h i)

variable [Fintype ι] {a : ℋ (Point → ι → E)}

lemma Wisp.pi (h : ∀ i, Wisp B (fun y => a y i) p m G) : Wisp B a p m G := /-impl-/ by
  classical
  refine (Wisp.sum Finset.univ (a := fun y i => Pi.single i (a y i)) ?_).congr ?_
  · exact fun i => (h i).clm (ContinuousLinearMap.single ℝ (fun _ => E) i)
  · exact Ev.all fun _ => (Finset.univ_sum_single _).symm

lemma Line.pi (h : ∀ i, Line B (fun y => a y i) p m G) : Line B a p m G := /-impl-/ by
  classical
  refine (Line.sum Finset.univ (a := fun y i => Pi.single i (a y i)) ?_).congr ?_
  · exact fun i => (h i).clm (ContinuousLinearMap.single ℝ (fun _ => E) i)
  · exact Ev.all fun _ => (Finset.univ_sum_single _).symm

lemma Line.apply (h : Line B a p m G) (i : ι) : Line B (fun y => a y i) p m G := /-impl-/
  h.clm (.proj i)

lemma Wisp.apply (h : Wisp B a p m G) (i : ι) : Wisp B (fun y => a y i) p m G := /-impl-/
  h.clm (.proj i)

end Linear

/-! ## Bilinear operations -/

section Bilinear
variable (M : E →L[ℝ] F →L[ℝ] H)

lemma Back.op (b : Back B f p G) (c : Back B r q G) :
    Back B (fun y => M (f y) (r y)) (p+q) G := /-impl-/ by
  refine ⟨fun y hy => ?_, b.fixed.op c.fixed (fun x y => M x y)⟩
  simp only [Book.ε_add]
  exact (b.sym y hy).bilinear (c.sym y hy) M

lemma Edge.op (h : Edge B f p m G) (k : Edge B r q n G) :
    Edge B (fun y => M (f y) (r y)) (p+q) (m+n) G := /-impl-/
  fun _ hy => ((h _ hy).bilinear (k _ hy) M).mono (size_mul hy)

lemma Wisp.cross (h : Wisp B f p m G) (k : Edge B r q n G) (a : Firm B.page r) :
    Wisp B (fun y => M (f y) (r y)) (p+q) (m+n) G := /-impl-/
  ⟨h.edge.op M k, h.low.mono fun l y hy t => by simp [l y hy t],
    h.fixed.op a (fun x y => M x y)⟩

lemma Wisp.op (h : Wisp B f p m G) (k : Wisp B r q n G) :
    Wisp B (fun y => M (f y) (r y)) (p+q) (m+n) G := /-impl-/ h.cross M k.edge k.fixed

lemma Wisp.pair (h : Wisp B f p m G) (k : Line B r q n G) (hn : 0 ≤ n) :
    Wisp B (fun y => M (f y) (r y)) (p+q) m G := /-impl-/ by
  simpa only [add_zero] using h.cross M (k.edge hn) k.firm

/-- Combines split with total tail estimates. With regular parts
`a` and `c`, estimate the wisp in two pieces:
`(f - a) * r` and `a * (r - c)`, writing the operation as multiplication.
For the latter we first deduce an additional estimate on `a` on the tail. -/
lemma Line.product {u v w : ℝ} (h : Line B f p m G) (k : Line B r q n G)
    (he : Edge B f p u G) (ke : Edge B r q v G)
    (hw : w ≤ m+v) (hl : w ≤ u+n) (ht : w ≤ m+n) :
    Line B (fun y => M (f y) (r y)) (p+q) w G := /-impl-/ by
  obtain ⟨a, b, d⟩ := h
  have x := (d.cross M ke k.firm).weaken le_rfl hw
  obtain ⟨c, g, e⟩ := k
  have ba : Edge B a p (w-n) G := by
    simpa only [sub_sub_cancel] using
      (he.weaken le_rfl (sub_le_iff_le_add.mpr hl)).sub
        (d.edge.weaken le_rfl (sub_le_iff_le_add.mpr ht))
  have y := e.cross M.flip ba b.firm
  rw [add_comm q p, add_sub_cancel] at y
  refine ⟨_, b.op M g, (x.add y).congr (Ev.all fun _ => ?_)⟩
  simp [← add_sub_assoc]

lemma Line.op (h : Line B f p m G) (k : Line B r q m G) (hm : 0 ≤ m) :
    Line B (fun y => M (f y) (r y)) (p+q) m G := /-impl-/ by
  exact h.product M k (h.edge hm) (k.edge hm) (by simp) (by simp) (le_add_of_nonneg_right hm)
end Bilinear

/-! ## Adding the circle to a split field, and specializing back -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma firm_fst {P : Patch} (f : ℋ (Base → E)) : Firm P (f ∘ Prod.fst) := /-impl-/
  Ev.all fun _ _ _ _ _ => rfl

lemma cost_eq [Cur] (y : Point) :
    B.cost y = Sum.elim (B.costs y.1) 1 := /-impl-/ by
  funext i
  rcases i with ((i | i) | i) <;> simp [Book.cost, Book.charge, Band.costs]

lemma of_split {f : ℋ (Base → E)} (h : B.Split G (B.ε p) m f) :
    Line B (f ∘ Prod.fst) p m G := /-impl-/ by
  obtain ⟨a, b, l, t⟩ := h
  refine ⟨a ∘ Prod.fst, ⟨fun y hy => ?_, firm_fst a⟩,
    ⟨fun y hy => ?_, ?_, firm_fst (f-a)⟩⟩
  · rw [← Sum.elim_one_one]
    exact (b y.1 hy).comp .fst_proj
  · simp only [cost_eq]
    exact (t y.1 hy).comp .fst_proj
  · evt [l]
    intro y hy w
    exact sub_eq_zero.mpr (l ⟨hy, w⟩)

open Gauge in
lemma Line.restrict (h : Line B f p m G) :
    B.Split G (B.ε p) m (fun y => f (y, 0)) := /-impl-/ by
  obtain ⟨a, b, w⟩ := h
  refine ⟨fun y => a (y, 0), fun y hy => ?_, ?_, fun y hy => ?_⟩
  · have t := b.sym (y, 0) hy
    rw [← Sum.elim_one_one] at t
    exact t.comp (f := fun y => (y, 0)) (Fits.id.prodMk (Fits.const _))
  · exact w.low.mono fun l y hy => sub_eq_zero.mp (l (y, 0) hy.1 hy.2)
  · have t := w.edge (y, 0) hy
    simp only [cost_eq] at t
    exact t.comp (f := fun y => (y, 0)) (Fits.id.prodMk (Fits.const _))

end Ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
