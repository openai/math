module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Tile calculus for the stationary reduction

Along the stationary orbits we use analytic tiles to control the
chart at a fixed scale. Typically a tile is a disc around some point
on the axis. We require joint lifting even for a whole family of
stations (an index is passed along separately; it needn't be a space
with an analyst's structure).

Also some bookkeeping for constructing fixed points on such tiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Set

variable [Zoom]

variable {I X Y Z : Type} {α β : I → Type}
variable {RI RX RY RZ : Type} [Reps I RI] [Reps X RX] [Reps Y RY] [Reps Z RZ]
variable [Arcs X] [Arcs Y] [Arcs Z]

abbrev Tiles {I : Type} (α : I → Type) (X : Type) := ∀ i, α i → Set X

def Tiles.region (U : Tiles α X) : Set (I × X) := {x | ∃ a, x.2 ∈ U x.1 a}

def Tiles.Open [Sub X] [Prices X] (U : Tiles α X) : Prop :=
  ∃ p, ∀ i a, ∀ x ∈ U i a, disc p x ⊆ U i a

/-- Regularity on the tiles. Their regularity data fit together, in
the sense of a common lift, on the entire union. -/
structure Good (U : Tiles α X) (f : I → X → Y) : Prop where
  lifts : LiftsOn (Function.uncurry f) U.region
  hol : ∀ i a, Hol (f i) (U i a)

namespace Good

variable {U : Tiles α X} {f f' : I → X → Y}

/-- Use regularity of the outer function `g` across a map out of the tiles. -/
theorem comp {V : Tiles β Y} {g : I → Y → Z}
    (hg : Good V g) (hf : Good U f)
    (h : ∀ i a, ∃ b, MapsTo (f i) (U i a) (V i b)) :
    Good U (fun i x => g i (f i x)) := by
  refine ⟨hg.lifts.comp (f := fun x : I × X => (x.1, f x.1 x.2)) (LiftsOn.id.fst.pair hf.lifts) ?_, ?_⟩
  · rintro x ⟨a, ha⟩
    obtain ⟨b, hb⟩ := h x.1 a
    exact ⟨b, hb ha⟩
  · intro i a
    obtain ⟨b, hb⟩ := h i a
    exact (hg.hol i b).comp (hf.hol i a) hb

theorem bind {V : Tiles α Y} {g : I → Y → Z}
    (hg : Good V g) (hf : Good U f)
    (h : ∀ i a, MapsTo (f i) (U i a) (V i a)) :
    Good U (fun i x => g i (f i x)) := hg.comp hf (fun i a => ⟨_, h i a⟩)

theorem congr (hf : Good U f) (h : ∀ i a, EqOn (f i) (f' i) (U i a)) :
    Good U f' :=
  ⟨hf.lifts.congr (fun _ ⟨a, ha⟩ => h _ a ha), fun i a => (hf.hol i a).congr (h i a)⟩

theorem id : Good U (fun _ x => x) := ⟨LiftsOn.id.snd, fun _ _ => .id⟩

theorem mono {V : Tiles α X} (hf : Good U f) (h : ∀ i a, V i a ⊆ U i a) :
    Good V f := hf.bind id h

theorem val {v : I → Y} (hv : Lifts v) : Good U (fun i _ => v i) :=
  ⟨hv.comp (f := Prod.fst) LiftsOn.id.fst (fun _ _ => trivial), fun _ _ => .const _⟩

theorem const (y : Y) : Good U (fun _ _ => y) := val (.const _)

theorem pair {g : I → X → Z} (hf : Good U f) (hg : Good U g) :
    Good U (fun i x => (f i x,g i x)) :=
  ⟨hf.lifts.pair hg.lifts, fun i a => (hf.hol i a).pair (hg.hol i a)⟩

theorem fst {g : I → X → Y × Z} (h : Good U g) : Good U (fun i x => (g i x).1) :=
  ⟨h.lifts.fst, fun i a => (h.hol i a).fst⟩

theorem snd {g : I → X → Y × Z} (h : Good U g) : Good U (fun i x => (g i x).2) :=
  ⟨h.lifts.snd, fun i a => (h.hol i a).snd⟩

theorem apply {ι : Type} {g : I → X → ι → Y} (h : Good U g) (j : ι) :
    Good U (fun i x => g i x j) :=
  ⟨h.lifts.apply _, fun i a => (h.hol i a).apply _⟩

theorem pi {ι : Type} {g : I → X → ι → Y}
    (h : ∀ j, Good U (fun i x => g i x j)) : Good U g :=
  ⟨.pi (fun j => (h j).lifts), fun i a => hol_pi_iff.mpr fun j => (h j).hol i a⟩

section

variable [AddCommGroup Y] [Module K Y] [Prices Y] [Cart Y]
variable [AddCommGroup RY] [Module ℝ RY] [RepsCart Y RY]

theorem neg (hf : Good U f) : Good U (fun i x => -f i x) :=
  ⟨hf.lifts.neg, fun i a => (hf.hol i a).neg⟩

theorem add (hf : Good U f) (hf' : Good U f') :
    Good U (fun i x => f i x + f' i x) :=
  ⟨hf.lifts.add hf'.lifts, fun i a => (hf.hol i a).add (hf'.hol i a)⟩

theorem sub (hf : Good U f) (hf' : Good U f') :
    Good U (fun i x => f i x - f' i x) :=
  ⟨hf.lifts.sub hf'.lifts, fun i a => (hf.hol i a).sub (hf'.hol i a)⟩

theorem smul {g : I → X → K} (hg : Good U g) (hf : Good U f) :
    Good U (fun i x => g i x • f i x) :=
  ⟨hg.lifts.smul hf.lifts, fun i a => (hg.hol i a).smul (hf.hol i a)⟩

end

section
variable {g k : I → X → K}

theorem mul (hg : Good U g) (hk : Good U k) : Good U (fun i x => g i x * k i x) :=
  hg.smul hk

theorem const_mul (hg : Good U g) (b : K) : Good U (fun i x => b * g i x) :=
  (const _).mul hg

theorem mul_const (hg : Good U g) (b : K) : Good U (fun i x => g i x * b) :=
  hg.mul (const _)

theorem div_const (hg : Good U g) (b : K) : Good U (fun i x => g i x / b) := by
  simp only [div_eq_mul_inv]; exact hg.mul_const _

theorem pow (hg : Good U g) (n : ℕ) : Good U (fun i x => g i x ^ n) :=
  ⟨hg.lifts.pow _, fun i a => (hg.hol i a).pow _⟩

theorem inv [ArcTheory] (hg : Good U g)
    (h : ∀ i a, ∃ p, ∀ x ∈ U i a, ExactPrice p (g i x)) : Good U (fun i x => (g i x)⁻¹) := by
  refine ⟨hg.lifts.inv ?_, fun i a => ?_⟩
  · rintro x ⟨a, ha⟩; obtain ⟨_, h⟩ := h _ a; exact (h _ ha).ne_zero
  · obtain ⟨_, h⟩ := h i a; exact (hg.hol i a).inv h

theorem div [ArcTheory] (hg : Good U g) (hk : Good U k)
    (h : ∀ i a, ∃ p, ∀ x ∈ U i a, ExactPrice p (k i x)) :
    Good U (fun i x => g i x / k i x) := by
  simp only [div_eq_mul_inv]; exact hg.mul (hk.inv h)

end

section

variable [AddCommGroup X] [Module K X] [Prices X] [Cart X]
variable [AddCommGroup Y] [Module K Y] [Prices Y] [Cart Y]
variable [AddCommGroup RX] [Module ℝ RX] [RepsCart X RX]
variable [AddCommGroup RY] [Module ℝ RY] [RepsCart Y RY]

theorem dif [ArcTheory] [TransferTheory] [FilterTheory]
    (hf : Good U f) (ho : U.Open) (v : X) :
    Good U (fun i x => difZ (f i) x v) := by
  obtain ⟨p, ho⟩ := ho
  refine ⟨?_, fun i a => (hf.hol i a).hol_difZ_const ⟨_,ho i a⟩ _⟩
  refine LiftsOn.difZ_family (r := p) (f := fun z : I × X => f z.1)
    ?_ ?_ LiftsOn.id.snd (.const _)
  · refine hf.lifts.comp (f := fun z : (I × X) × X => (z.1.1,z.2))
      (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) ?_
    rintro z ⟨⟨a,ha⟩,hz⟩; exact ⟨a, ho _ _ _ ha hz⟩
  · rintro z ⟨a,ha⟩; exact (hf.hol _ _).mono (ho _ _ _ ha)

end

end Good

section

open Filter

def Over (U : Tiles α X) (p : ℝ) (f g : I → X → K) : Prop :=
  ∀ i a, ∀ x ∈ U i a, Price p (f i x - g i x)

/-- Solve by a uniform contraction of the space of fields on the
tiles, potentially under additional closed conditions `P`. -/
theorem fixed [ArcTheory] {U : Tiles α X}
    {P : (I → X → K) → Prop} {F : (I → X → K) → (I → X → K)}
    {d r : ℝ} (hr : 0 < r)
    (hzero : P 0) (hd : Over U d (F 0) 0)
    (hclose : ∀ {f : ℕ → I → X → K} {g : I → X → K},
      (∀ n, P (f n)) → (∀ i a, ∀ x ∈ U i a, Convs (fun n => f n i x) (g i x)) → P g)
    (hstep : ∀ {f}, Good U f → P f → Good U (F f) ∧ P (F f))
    (himprove : ∀ {f g}, Good U f → P f → Good U g → P g →
      ∀ {p}, d ≤ p → Over U p f g → Over U (p+r) (F f) (F g)) :
    ∃ f, Good U f ∧ P f ∧ ∀ i a, ∀ x ∈ U i a, f i x = F f i x := by
  let f (n : ℕ) := F^[n] 0
  have succ (n) : f (n+1) = F (f n) := Function.iterate_succ_apply' ..
  have good (n) : Good U (f n) ∧ P (f n) := by
    induction n with
    | zero => exact ⟨Good.const 0, hzero⟩
    | succ n ih => rw [succ]; exact hstep ih.1 ih.2
  have ub (p : ℝ) : ∃ n : ℕ, p ≤ d + n*r := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((p-d)/r)
    exact ⟨n,(sub_le_iff_le_add'.mp ((div_lt_iff₀ hr).mp hn).le)⟩
  have lb (n : ℕ) : d ≤ d + n*r := le_add_of_nonneg_right (by positivity)
  have change (n : ℕ) : Over U (d+n*r) (f (n+1)) (f n) := by
    induction n with
    | zero => simpa [f] using hd
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, succ (n+1)]
      conv_rhs => rw [succ n]
      exact himprove (good _).1 (good _).2 (good _).1 (good _).2 (lb n) ih
  have far (n m : ℕ) (hn : n ≤ m) : Over U (d+n*r) (f m) (f n) := by
    intro i a x hx
    induction m, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih => exact ((change m _ _ _ hx).mono (by gcongr)).sub_trans ih
  have lim (i a x) (hx : x ∈ U i a) : ∃ y, Convs (fun n => f n i x) y := by
    apply PriceCauchy.complete
    intro p
    obtain ⟨n,hn⟩ := ub p
    exact ⟨n, fun _ hj _ hk =>
      ((far _ _ hj _ _ _ hx).sub_trans (far _ _ hk _ _ _ hx).sub_symm).mono hn⟩
  let g i x := Classical.epsilon fun y => Convs (fun n => f n i x) y
  have hg i a x (hx : x ∈ U i a) : Convs (fun n => f n i x) (g i x) :=
    Classical.epsilon_spec (lim _ _ _ hx)
  have near (n : ℕ) : Over U (d+n*r) g (f n) :=
    fun i a x hx => (hg i a x hx).sub_price <|
      eventually_atTop.mpr ⟨n, fun m hm => far _ _ hm _ _ _ hx⟩
  have gg : Good U g := by
    refine ⟨.limit (fun p => ?_), ?_⟩
    · obtain ⟨n,hn⟩ := ub p
      exact ⟨_,(good n).1.lifts, fun _ ⟨_,hx⟩ => (near n _ _ _ hx).sub_symm.mono hn⟩
    · intro i a c hc hm
      exact arc_of_convs (fun n => (good n).1.hol i a hc hm) (fun t ht => hg _ _ _ (hm ht))
  have pg := hclose (fun n => (good n).2) hg
  refine ⟨g, gg, pg, fun i a x hx => eq_of_price fun p => ?_⟩
  obtain ⟨n,hn⟩ := ub p
  have h := himprove gg pg (good n).1 (good n).2 (lb n) (near n) _ _ _ hx
  rw [← succ] at h
  have k := near (n+1) _ _ _ hx
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at k
  exact (k.sub_trans h.sub_symm).mono (hn.trans (le_add_of_nonneg_right hr.le))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Lens
