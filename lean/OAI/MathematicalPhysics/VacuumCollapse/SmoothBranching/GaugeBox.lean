module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeFaces
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Cube gauge

`p.box b` is a gauge on cubes, when `p` is a gauge on the value space.
It's the max over faces (all faces, including vertices) of `p` applied to
the mixed difference normalized by the product of lengths (`Box.coeff`).
When `p` is the norm on a normed space, it's comparable to the cube norm
`Box.N` (with dimension-dependent factors).

Basic API in `Gauge`, `Gauge.Valid` (look for `box`).
Asymptotic bounds in `Ultra`:
`h : GBound R (p.box b) x r` (including `x ≲g[B, p.box b] r`).
Then `h.vertex`, `h.coeff`, `h.cdif`, `h.box_congr`, ...
Iffs in `EvValid`, e.g. `hp.box_iff` to prove `GBound` by faces.
`hp.box_faces_iff` to use the `Faces` library, with `hp.boxFaceLevels`.
Peeling lemmas (`box_peel_iff` etc.) at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

/-! ## Basic API -/

section
namespace Gauge

open Ultra Finset

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Max over faces (including vertices) of gauge of normalized mixed difference. -/
def box (p : Gauge E) (b : Box) : Gauge (Cu E) :=
  ⟨fun x r => ∀ f : Face, f.In b.axes → p (b.coeff f.axes (f.pull x)) r⟩

variable {p : Gauge E} {q : Gauge F} {b c : Box} {x y : Cu E} {r : ℝ} {f : Face}
variable {s t : Finset ℕ}

theorem box_at (hx : p.box b x r) : b.At (p x r) := by
  intro i hi
  have h := hx ⟨∅, i.bits⟩ ⟨empty_subset _, hi, disjoint_empty_left _⟩
  simpa only [Box.coeff_empty, Face.vertex_pull, Face.map_empty, vertex_bits] using h

theorem box_vertex (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p (vertex s x) r :=
  (box_at hx).vertex hs

theorem box_coeff (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p (b.coeff s x) r := by
  rw [← b.coeff_congr (fun _ ht => Face.pull_full x ht)]
  exact hx (Face.full s) (Face.full_in hs)

theorem of_const_box {x : E} (hx : p.box b x r) : p x r :=
  box_vertex hx (empty_subset _)

theorem box_congr (hx : p.box b x r) (he : b.At (x = y)) :
    p.box b y r := by
  intro f hf
  rw [← b.coeff_congr (x := f.pull x) (y := f.pull y) (fun _ _ => hf.pull he)]
  exact hx f hf

theorem box_map (hx : p.box b x r) (L : E →ₗ[ℝ] F) {s : ℝ}
    (h : ∀ z, p z r → q (L z) s) :
    q.box b (L x) s := by
  intro f hf
  have := h _ (hx f hf)
  rw [Box.coeff, map_smul, map_cdif] at this
  exact this

theorem Valid.box (hp : p.Valid) (b : Box) : (p.box b).Valid where
  nonneg _ _ hx := hp.nonneg (box_vertex hx (empty_subset _))
  mono _ _ _ hx h _f hf := hp.mono (hx _ hf) h
  closed _ _ h _f hf := hp.closed (fun r hr => h r hr _ hf)
  zero _f _ := by
    change p (b.coeff _ 0) 0
    rw [Box.coeff, cdif_zero, smul_zero]
    exact hp.zero
  add x y _ _ hx hy f hf := by
    change p (b.coeff f.axes (f.pull x + f.pull y)) _
    rw [Box.coeff, cdif_add, smul_add]
    exact hp.add (hx f hf) (hy f hf)
  smul a x _ hx f hf := by
    change p (b.coeff f.axes (a • f.pull x)) _
    rw [Box.coeff, cdif_const_smul, smul_comm]
    exact hp.smul a (hx f hf)

namespace Valid
variable (hp : p.Valid)
include hp

theorem box_const {x : E} (hx : p x r) (b : Box) :
    p.box b x r := by
  intro f _
  change p (b.coeff f.axes x) _
  rcases f.axes.eq_empty_or_nonempty with h | h
  · rwa [h, Box.coeff_empty]
  · rw [Box.coeff, cdif_const h, smul_zero]
    exact hp.zero_of_nonneg (hp.nonneg hx)

theorem box_empty (hb : b.axes = ∅) :
    p.box b x r ↔ p (vertex ∅ x) r := by
  refine ⟨fun hx => box_vertex hx (empty_subset _), fun hx => box_congr (hp.box_const hx b) ?_⟩
  intro _ hs
  have : bits = ∅ := subset_empty.mp (hs.trans hb.subset)
  exact this ▸ vertex_bits x

theorem box_cdif (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p (cdif s x) (r * b.step s) :=
  hp.coeff_iff.mp (box_coeff hx hs)

theorem box_cdif_iff :
    p.box b x r ↔ ∀ f : Face, f.In b.axes →
      p (cdif f.axes (f.pull x)) (r * b.step f.axes) :=
  forall_congr' fun _ => forall_congr' fun _ => hp.coeff_iff

/-! ### Restriction and length change -/

theorem box_pull (hx : p.box b x r) (hf : f.Fits c b) :
    p.box c (f.pull x) r := by
  have hr := (hp.box b).nonneg hx
  refine hp.box_cdif_iff.mpr fun g hg => ?_
  simp only [← Face.pull_comp]
  by_cases h : g.axes ⊆ f.axes
  · have hcdif := hp.box_cdif_iff.mp hx (f.comp g) (hf.toIn.comp hg)
    rw [Face.axes_comp, inter_eq_left.mpr h] at hcdif
    exact hp.mono hcdif (mul_le_mul_of_nonneg_left (b.step_mono c (fun i hi => hf.len i (h hi))) hr)
  · rw [Face.cdif_pull_zero (fun he => h (he.trans inter_subset_right))]
    exact hp.zero_of_nonneg (mul_nonneg hr (c.step_nonneg _))

theorem box_restrict (hx : p.box b x r) (hf : f.In b.axes) :
    p.box (f.box b) (f.pull x) r :=
  hp.box_pull hx hf.fits

theorem box_shift (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p.box b (cshift s x) r := by
  let f : Face := ⟨b.axes \ s, s⟩
  have hf : f.Fits b b :=
    ⟨⟨sdiff_subset, hs, disjoint_sdiff.symm⟩, sdiff_subset, fun _ _ => le_rfl⟩
  refine box_congr (hp.box_pull hx hf) (fun _ ht => ?_)
  have he : bits ∩ (b.axes \ s) = bits \ s := by
    rw [← inter_sdiff_assoc, inter_eq_left.mpr ht]
  change vertex ((bits ∩ (b.axes \ s)) ∪ s) x = _
  rw [he, sdiff_union_self_eq_union]
  rfl

theorem box_change (hx : p.box b x r) (hc : c.axes ⊆ b.axes) {R : ℝ}
    (h : ∀ f : Face, f.In c.axes → r * b.step f.axes ≤ R * c.step f.axes) :
    p.box c x R :=
  hp.box_cdif_iff.mpr fun f hf => hp.mono
    (hp.box_cdif_iff.mp hx f ⟨hf.axes.trans hc, hf.anchor.trans hc, hf.disjoint⟩) (h f hf)

theorem box_grow (hx : p.box b x r) (hc : c.axes ⊆ b.axes)
    (hlen : ∀ i ∈ c.axes, b.len i ≤ c.len i) :
    p.box c x r :=
  hp.box_change hx hc fun _ hf => mul_le_mul_of_nonneg_left
    (b.step_mono c (fun i hi => hlen i (hf.axes hi))) ((hp.box b).nonneg hx)

theorem box_subset (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p.box (b.withAxes s) x r :=
  hp.box_grow hx hs fun _ _ => le_rfl

theorem box_shrink (hx : p.box b x r) (hc : c.axes ⊆ b.axes) {L : ℝ} (hL : 1 ≤ L)
    (hlen : ∀ i ∈ c.axes, b.len i ≤ L * c.len i) :
    p.box c x (L ^ c.dim * r) := by
  apply hp.box_change hx hc
  intro f hf
  rw [mul_comm _ r, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((hp.box b).nonneg hx)
  exact (b.step_le_mul c (fun i hi => hlen i (hf.axes hi))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (card_le_card hf.axes)) (c.step_nonneg _))

/-! ### Oscillation -/

theorem box_edge (hx : p.box b x r) {i : ℕ} (hi : i ∈ b.axes) (hs : s ⊆ b.axes) :
    p (vertex (insert i s) x - vertex s x) (r * b.len i) := by
  have h := hp.box_cdif (hp.box_shift hx hs) (singleton_subset_iff.mpr hi)
  rwa [cdif_singleton, vertex_cshift, vertex_cshift, singleton_union, empty_union,
    Box.step_singleton] at h

theorem box_vertex_sub (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p (vertex s x - vertex ∅ x) (r * ∑ i ∈ s, b.len i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.zero
  | @insert i s hi ih =>
    obtain ⟨hi', hs⟩ := insert_subset_iff.mp hs
    rw [sum_insert hi, mul_add]
    simpa only [sub_add_sub_cancel] using hp.add (hp.box_edge hx hi' hs) (ih hs)

theorem box_vertex_sub_mesh (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p (vertex s x - vertex ∅ x) (b.dim * r * b.mesh) := by
  apply hp.mono (hp.box_vertex_sub hx hs)
  rw [mul_comm _ r, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((hp.box b).nonneg hx)
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (b.pos i).le)).trans
    (sum_le_sum fun _ hi => b.len_le_mesh hi)

/-! ### From vertex bounds -/

theorem box_cdif_of_at (hx : OnCube s (p x r)) :
    p (cdif s x) (2 ^ s.card * r) := by
  induction s using Finset.induction_on generalizing x with
  | empty => rw [cdif_empty, card_empty, pow_zero, one_mul]; exact hx.vertex Subset.rfl
  | @insert i s hi ih =>
    rw [cdif_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc, two_mul]
    have hs : s ⊆ insert i s := subset_insert _ _
    exact hp.sub (ih ((hx.shift (by simp)).subset hs)) (ih (hx.subset hs))

theorem box_of_at (hx : b.At (p x r)) {R : ℝ}
    (hR : 2 ^ b.dim * r ≤ R * b.step b.axes) :
    p.box b x R := by
  refine hp.box_cdif_iff.mpr fun f hf =>
    hp.mono (hp.box_cdif_of_at (fun _ _ => hf.pull hx)) ?_
  have hr := hp.nonneg (hx.vertex (empty_subset _))
  have hR0 := nonneg_of_mul_nonneg_left ((mul_nonneg (by positivity) hr).trans hR) (b.step_pos _)
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card hf.axes)) hr)
    (hR.trans (mul_le_mul_of_nonneg_left (b.step_anti hf.axes) hR0))

/-- Testing just faces through the origin, at cost `2^dim`. -/
theorem box_of_coeff (h : ∀ s ⊆ b.axes, p (b.coeff s x) r) :
    p.box b x (2 ^ b.dim * r) := by
  have hr := hp.nonneg (h _ Subset.rfl)
  refine hp.box_cdif_iff.mpr fun f hf => ?_
  rw [Face.cdif_pull Subset.rfl, cdif_cshift hf.disjoint]
  have hx (t) (ht : t ∈ f.anchor.powerset) :
      p (cdif (f.axes ∪ t) x) (r * b.step f.axes) :=
    hp.mono (hp.coeff_iff.mp (h _
      (union_subset hf.axes ((mem_powerset.mp ht).trans hf.anchor))))
      (mul_le_mul_of_nonneg_left (b.step_anti subset_union_left) hr)
  apply hp.mono (hp.sum (b := fun _ => r * b.step f.axes) hx)
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card hf.anchor))
    (mul_nonneg hr (b.step_nonneg _))

theorem box_zero_iff : p.box b x 0 ↔ b.At (p x 0) :=
  ⟨box_at, fun h => hp.box_of_at h (by simp)⟩

/-! ### Topology -/

theorem box_mem_iff : (p.box b).mem x ↔ b.At (p.mem x) := by
  refine ⟨fun ⟨r, hx⟩ _ hs => ⟨r, box_at hx hs⟩, fun hx => ?_⟩
  let r := ∑ s ∈ b.axes.powerset, p.norm (vertex s x)
  have h : b.At (p x r) := fun _ hs =>
    hp.ball_iff.mpr ⟨hx hs,
      single_le_sum (fun s _ => hp.norm_nonneg (vertex s x)) (mem_powerset.mpr hs)⟩
  exact ⟨_, hp.box_of_at h ((div_le_iff₀ (b.step_pos _)).mp le_rfl)⟩

open Filter

theorem box_tendsto_iff {ι : Type*} {y : ι → Cu E} {l : Filter ι} :
    (p.box b).Tendsto y l x ↔ b.At (p.Tendsto (fun i => y i) l x) := by
  refine ⟨fun h _ hs ε hε => (h _ hε).mono fun _ hi => box_at hi hs, fun h ε hε => ?_⟩
  have he : (0 : ℝ) < 2 ^ b.dim := by positivity
  let r := ε * b.step b.axes / 2 ^ b.dim
  have hr : 0 < r := div_pos (mul_pos hε (b.step_pos _)) he
  have : ∀ᶠ i in l, ∀ s ∈ b.axes.powerset, p (vertex s (y i) - vertex s x) r :=
    (eventually_all_finset _).mpr fun s hs => (h.vertex (mem_powerset.mp hs)) _ hr
  exact this.mono fun _ hi => hp.box_of_at (fun _ hs => hi _ (mem_powerset.mpr hs))
    ((le_div_iff₀' he).mp le_rfl)

theorem box_complete (hc : p.Complete) (b : Box) :
    (p.box b).Complete := by
  intro y hym hy
  have h (s : Finset ℕ) :
      ∃ x, s ⊆ b.axes → p.mem x ∧ p.Tendsto (fun i => vertex s (y i)) atTop x := by
    by_cases hs : s ⊆ b.axes
    · obtain ⟨x, hx⟩ := hc (fun i => vertex s (y i))
        (fun i => (hp.box_mem_iff.mp (hym i)).vertex hs) fun ε hε =>
          (hy ε hε).imp fun _ h _ hi _ hj => box_vertex (h _ hi _ hj) hs
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  choose x hx using h
  exact ⟨x bits, hp.box_mem_iff.mpr (fun _ hs => (hx _ hs).1),
    hp.box_tendsto_iff.mpr (fun _ hs => (hx _ hs).2)⟩

end Valid

/-! ### Commutation -/

theorem box_pull_iff (L : E →ₗ[ℝ] F) :
    (q.pull L).box b x r ↔ q.box b (L x) r := by
  apply forall_congr' (fun f => forall_congr' fun _ => ?_)
  change q (L (b.coeff _ _)) _ ↔ q (b.coeff _ _) _
  rw [Box.coeff, map_smul, map_cdif]
  rfl

theorem box_both (p q : Gauge E) (b : Box) :
    (p.both q).box b = (p.box b).both (q.box b) :=
  ext fun _ _ => ⟨fun h => ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2⟩,
    fun h f hf => ⟨h.1 f hf, h.2 f hf⟩⟩

theorem box_prod_iff {x : Cu (E × F)} :
    (p.prod q).box b x r ↔ p.box b x.1 r ∧ q.box b x.2 r := by
  rw [prod, box_both]
  exact and_congr (box_pull_iff (LinearMap.fst ℝ E F)) (box_pull_iff (LinearMap.snd ℝ E F))

theorem box_all {ι : Sort*} (p : ι → Gauge E) (b : Box) :
    (all p).box b = all (fun i => (p i).box b) :=
  ext fun _ _ => ⟨fun h => ⟨(box_vertex h (empty_subset _)).1,
    fun i f hf => (h f hf).2 i⟩, fun h f hf => ⟨h.1, fun i => h.2 i f hf⟩⟩

theorem box_pi_iff {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] {p : ∀ i, Gauge (V i)} {x : Cu (∀ i, V i)} :
    (pi p).box b x r ↔ 0 ≤ r ∧ ∀ i, (p i).box b (x i) r := by
  rw [pi, box_all]
  exact and_congr_right' (forall_congr' fun i => box_pull_iff (x := x) (LinearMap.proj i))

omit [AddCommGroup E] [Module ℝ E] in
theorem box_op_iff {x : Cu (E → F)} :
    (p.op q).box b x r ↔ p.op (q.box b) (fun z => x z) r := by
  constructor
  · intro h
    refine ⟨(box_vertex h (empty_subset _)).1, fun z _ hz f hf => ?_⟩
    have := (h f hf).2 hz
    rw [Box.coeff, Pi.smul_apply, cdif_apply] at this
    exact this
  · intro h f hf
    refine ⟨h.1, fun z _ hz => ?_⟩
    rw [Box.coeff, Pi.smul_apply, cdif_apply]
    exact h.2 hz f hf

end

/-! ## Norm comparison -/

section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : Box} {x : Cu E} {r : ℝ}

theorem box_of_N (h : b.N x ≤ r) : ofNorm.box b x r :=
  fun f hf => ((f.box b).coeff_le Subset.rfl _).trans ((hf.N_le x).trans h)

theorem N_of_box (h : ofNorm.box b x r) : b.N x ≤ 2 ^ b.dim * r :=
  b.N_le fun _ => ofNorm_valid.box_cdif h

end

namespace Valid

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} (hp : p.Valid) {b : Box} {x : Cu E} {y : Cu hp.Space} {r : ℝ}

theorem box_space_iff (h : b.At (y.val = x)) :
    p.box b x r ↔ ofNorm.box b y r := by
  let L : hp.Space →ₗ[ℝ] E :=
    { toFun := Space.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have e : p.pull L = ofNorm := Gauge.ext fun _ _ => Space.ball_iff
  rw [← e, box_pull_iff L]
  exact ⟨fun hx => box_congr hx (fun _ hs => (h hs).symm), fun hy => box_congr hy h⟩

theorem box_of_N_space (h : b.At (y.val = x)) (hy : b.N y ≤ r) :
    p.box b x r :=
  (hp.box_space_iff h).mpr (box_of_N hy)

theorem N_of_box_space (hx : p.box b x r) (h : b.At (y.val = x)) :
    b.N y ≤ 2 ^ b.dim * r :=
  N_of_box ((hp.box_space_iff h).mp hx)

theorem exists_box_space (hx : p.box b x r) :
    ∃ y : Cu hp.Space, b.At (y.val = x) ∧ ofNorm.box b y r := by
  let y : Cu hp.Space :=
    if h : bits ⊆ b.axes then ⟨x, r, box_at hx h⟩ else 0
  have he : b.At (y.val = x) := by
    intro _ hs
    dsimp only [y]
    erw [dite_eq_left hs]
    rfl
  exact ⟨y, he, (hp.box_space_iff he).mp hx⟩

end Valid

end Gauge
end

/-! ## Dilation -/

section
namespace Ultra.Box

open Finset

/-- Scale all lengths by `L`, capping at one (identity if nonpositive). -/
def dilate (b : Box) (L : ℝ) : Box where
  axes := b.axes
  len i := if 0 < L then min 1 (L * b.len i) else b.len i
  pos i := by
    split
    · exact lt_min one_pos (mul_pos ‹_› (b.pos _))
    · exact b.pos i
  le_one i := by split; exact min_le_left ..; exact b.le_one i

variable (b : Box) {L : ℝ}

@[simp] theorem axes_dilate : (b.dilate L).axes = b.axes := rfl

theorem len_dilate (hL : 0 < L) (i : ℕ) :
    (b.dilate L).len i = min 1 (L * b.len i) :=
  ite_eq_left hL

theorem len_dilate_ge (hL : 1 ≤ L) (i : ℕ) :
    b.len i ≤ (b.dilate L).len i := by
  rw [len_dilate _ (one_pos.trans_le hL)]
  exact le_min (b.le_one i) (le_mul_of_one_le_left (b.pos i).le hL)

theorem len_dilate_le (hL : 0 < L) (i : ℕ) :
    (b.dilate L).len i ≤ L * b.len i := by
  rw [len_dilate _ hL]
  exact min_le_right ..

theorem step_dilate (hL : 1 ≤ L) (s : Finset ℕ) :
    (b.dilate L).step s = 1 ∨ L * b.step s ≤ (b.dilate L).step s := by
  by_cases h : ∀ i ∈ s, (b.dilate L).len i = 1
  · exact .inl (prod_eq_one h)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    right
    have he : (b.dilate L).len i = L * b.len i := by
      rw [len_dilate _ (one_pos.trans_le hL)] at h ⊢
      exact min_eq_right (le_of_not_ge (mt min_eq_left h))
    rw [← insert_erase hi, step_insert _ (notMem_erase _ _),
      step_insert _ (notMem_erase _ _), ← mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left (b.step_mono _ (fun i _ => b.len_dilate_ge hL i))
      ((b.dilate L).pos i).le

end Ultra.Box
end

section
namespace Gauge.Valid

open Ultra Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} (hp : p.Valid) {b : Box} {x : Cu E} {L r A R : ℝ}

include hp

theorem box_dilate (hx : p.box b x r) (ha : b.At (p x A))
    (hL : 1 ≤ L) (hA : 2 ^ b.dim * A ≤ R) (hR : r ≤ R * L) :
    p.box (b.dilate L) x R := by
  have ha0 := hp.nonneg (ha.vertex (empty_subset _))
  refine hp.box_cdif_iff.mpr fun f hf => ?_
  rcases b.step_dilate hL f.axes with h | h
  · rw [h, mul_one]
    exact hp.mono (hp.box_cdif_of_at (fun _ _ => hf.pull ha))
      ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (card_le_card hf.axes)) ha0).trans hA)
  · apply hp.mono (hp.box_cdif_iff.mp hx f hf)
    apply (mul_le_mul_of_nonneg_right hR (b.step_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h ((mul_nonneg (by positivity) ha0).trans hA)

theorem box_undilate (hx : p.box (b.dilate L) x r) (hL : 1 ≤ L) :
    p.box b x (L ^ b.dim * r) :=
  hp.box_shrink (c := b) hx Subset.rfl hL fun i _ => b.len_dilate_le (one_pos.trans_le hL) i

end Gauge.Valid
end

/-! ## Affine cubes -/

section
namespace Ultra.Box

open Finset

variable {E : Type*} [SeminormedAddCommGroup E]
variable {b : Box} {x : Cu E} {r : ℝ} {f : Face}

theorem Aff.face_box (hx : b.Aff r x) (hf : f.In b.axes) :
    (f.box b).Aff r (f.pull x) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  refine ⟨z + ∑ i ∈ f.anchor, v i, v, fun i hi => hv i (hf.axes hi), ?_⟩
  intro _ hs
  beta_reduce
  rw [Face.pull, hx.vertex_eq (hf.map _), vertex_affCu, f.map_eq hs,
    union_comm, sum_union (hf.disjoint.mono_left hs).symm, ← add_assoc]
  rfl

private theorem Aff.cdif_id_le (hx : b.Aff r x) (ha : b.At (‖x‖ ≤ r)) :
    ‖cdif b.axes x‖ ≤ r * b.step b.axes := by
  rcases b.axes.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, cdif_empty, step_empty, mul_one]
    exact ha.vertex (empty_subset _)
  obtain ⟨a, h, h'⟩ := hx.edge hi
  rw [← insert_erase hi, cdif_insert' (notMem_erase _ _)]
  have he : OnCube (b.axes.erase i) (cshift {i} x - x = a) :=
    fun _ hs => by beta_reduce; rw [h' hs, add_sub_cancel_left]
  rw [cdif_congr he]
  rcases (b.axes.erase i).eq_empty_or_nonempty with he | hne
  · rwa [he, cdif_empty, insert_empty_eq, step_singleton]
  · rw [cdif_const hne, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (ha.vertex (empty_subset _))) (b.step_nonneg _)

theorem Aff.box [NormedSpace ℝ E] (hx : b.Aff r x) (ha : b.At (‖x‖ ≤ r)) :
    Gauge.ofNorm.box b x r :=
  Gauge.ofNorm_valid.box_cdif_iff.mpr fun _ hf =>
    (hx.face_box hf).cdif_id_le (fun _ _ => hf.pull ha)

end Ultra.Box
end

section
namespace Gauge.Valid

open Ultra

variable {E F : Type*} [SeminormedAddCommGroup E] [AddCommGroup F] [Module ℝ F]

theorem cube_box_iff {p : Gauge F} (hp : p.Valid) {n : ℕ} {s : Set E} {g : E → F} {r : ℝ} :
    p.cube n s g r ↔ 0 ≤ r ∧ ∀ b : Box, b.dim ≤ n → ∀ x : Cu E,
      b.Aff 1 x → b.At (x ∈ s) → p.box b (g x) r :=
  ⟨fun h => ⟨h.1, fun b hd _ ha hx => hp.box_cdif_iff.mpr fun f hf =>
    h.2 (f.box b) ((Finset.card_le_card hf.axes).trans hd) _
      (ha.face_box hf) (fun _ _ => hf.pull hx)⟩,
   fun h => ⟨h.1, fun b hd x ha hx => hp.box_cdif (h.2 b hd x ha hx) (fun _ h => h)⟩⟩

end Gauge.Valid
end

/-! ## Asymptotic bounds -/

section
namespace Ultra
open scoped LocalTactic

open Finset

variable {B : Budget} {k : ℕ} {R : Hy ℝ → Hy ℝ → Prop}

/-! ### Local budgets -/

theorem Local.powClosed {n : Hy ℕ} (h : Local k B.ok) (hn : Std k n) :
    B.PowClosed n := by
  intro x hx
  have hl : Local k (fun m : Hy ℕ => B.ok (x ^ m)) := by show_local [h]
  apply B.bound_one.mpr
  refine hl.induction ?_ (fun _ _ ih => ?_) n hn
  · simpa only [pow_zero] using B.const 1
  · simpa only [pow_succ] using B.mul ih (B.bound_one.mp hx)

theorem Local.level_le_budget (h : Local k B.ok) : Budget.level k ≤ B := by
  rintro x ⟨C, hC, hx⟩
  have : ↑⌈C⌉₊ ≲[B] 1 := (h.powClosed (hC.map Nat.ceil)).cast
  exact B.down (hx.mono fun hx => hx.trans ((Nat.le_ceil _).trans (le_abs_self _)))
    (B.bound_one.mp this)

theorem Local.grel [hr : GRel R B] (h : Local k B.ok) :
    Local₂ k R := by
  rcases hr.either with rfl | rfl <;> show_local [h]

/-! ### Basic API -/

variable {E F : Hy (Type*)} {p : Family (Gauge E)} {q : Family (Gauge F)}
variable {b c : Hy Box} {s t : Hy (Finset ℕ)} {f : Hy Face}
variable {x y : Family (Cu E)} {r : Hy ℝ}

section
variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

theorem EvValid.box (hp : EvValid p) (b : Hy Box) : EvValid (p.box b) :=
  hp.ev.mono fun hp => hp.box b

namespace GBound
variable (hx : GBound R (p.box b) x r)
include hx

theorem vertex (hs : Ev (s ⊆ b.axes)) :
    GBound R p (vertex s x) r :=
  hx.map (filter_all _i => fun _ h => Gauge.box_vertex h ¡hs)

theorem face_coeff (hf : Ev (f.In b.axes)) :
    GBound R p (b.coeff f.axes (f.pull x)) r :=
  hx.map (filter_all _i => fun _ h => h f ¡hf)

theorem coeff (hs : Ev (s ⊆ b.axes)) :
    GBound R p (b.coeff s x) r :=
  hx.map (filter_all _i => fun _ h => Gauge.box_coeff h ¡hs)

theorem box_congr (he : Ev (b.At (x = y))) :
    GBound R (p.box b) y r :=
  hx.map (filter_all _i => fun _ h => Gauge.box_congr h ¡he)

theorem box_pull (hp : EvValid p) (hf : Ev (f.Fits c b)) :
    GBound R (p.box c) (f.pull x) r :=
  hx.map (filter_all _i => fun _ h => (¡hp).box_pull h ¡hf)

theorem box_restrict (hp : EvValid p) (hf : Ev (f.In b.axes)) :
    GBound R (p.box (f.box b)) (f.pull x) r :=
  hx.map (filter_all _i => fun _ h => (¡hp).box_restrict h ¡hf)

theorem box_shift (hp : EvValid p) (hs : Ev (s ⊆ b.axes)) :
    GBound R (p.box b) (cshift s x) r :=
  hx.map (filter_all _i => fun _ h => (¡hp).box_shift h ¡hs)

theorem box_grow (hp : EvValid p) (hc : Ev (c.axes ⊆ b.axes))
    (hlen : Ev (∀ i ∈ c.axes, b.len i ≤ c.len i)) :
    GBound R (p.box c) x r :=
  hx.map (filter_all _i => fun _ h => (¡hp).box_grow h ¡hc ¡hlen)

theorem box_subset (hp : EvValid p) (hs : Ev (s ⊆ b.axes)) :
    GBound R (p.box (b.withAxes s)) x r :=
  hx.map (filter_all _i => fun _ h => (¡hp).box_subset h ¡hs)

variable [hr : GRel R B]
include hr

theorem face_cdif (hp : EvValid p) (hf : Ev (f.In b.axes)) :
    GBound R p (cdif f.axes (f.pull x)) (r * b.step f.axes) :=
  hp.coeff_iff.mp (hx.face_coeff hf)

theorem cdif (hp : EvValid p) (hs : Ev (s ⊆ b.axes)) :
    GBound R p (cdif s x) (r * b.step s) :=
  hp.coeff_iff.mp (hx.coeff hs)

theorem vertex_sub (hp : EvValid p) (hd : B.PowClosed b.dim) (hs : Ev (s ⊆ b.axes)) :
    GBound R p (Ultra.vertex s x - Ultra.vertex ∅ x) (r * b.mesh) :=
  let ⟨_, hx, h⟩ := hx
  ⟨_, filter_all _i => (¡hp).box_vertex_sub_mesh ¡hx ¡hs,
    GRel.mul_left (GRel.pre (hd.cast.mul_left .rfl) h) (.refl _)⟩

/-- Lengths may shrink by a budget factor per axis. -/
theorem box_shrink (hp : EvValid p) (hd : B.PowClosed c.dim)
    (hc : Ev (c.axes ⊆ b.axes))
    (hlen : ∀ i : Hy ℕ, Ev (i ∈ c.axes) → b.len i ≲[B] c.len i) :
    GBound R (p.box c) x r := by
  obtain ⟨L, hL, _, h⟩ := B.uniform (fun i => i ∈ c.axes) b.len c.len hlen
  obtain ⟨t, hx, ht⟩ := hx
  refine ⟨max 1 L ^ c.dim * t, ?_,
    GRel.pre ((hd (.max .rfl (B.bound_one.mpr hL))).mul_left .rfl) ht⟩
  filter_upwards [hx, hp, hc, h] with _ hx hp hc h
  apply hp.box_shrink hx hc (le_max_left ..)
  intro i hi
  specialize h i hi
  rw [abs_of_pos (b.pos i), abs_of_pos (c.pos i)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.pos i).le)

end GBound

theorem GBound.const_box {z : Family E} (hz : GBound R p z r)
    (hp : EvValid p) (b : Hy Box) :
    GBound R (p.box b) z r :=
  hz.map (filter_all _i => fun _ h => (¡hp).box_const h b)

theorem GBound.of_const_box {z : Family E} (hz : GBound R (p.box b) z r) :
    GBound R p z r :=
  hz.map (.of_forall (fun _ => Gauge.of_const_box))

namespace EvValid

variable (hp : EvValid p)
include hp

theorem box_empty (he : Ev (b.axes = ∅)) :
    GBound R (p.box b) x r ↔ GBound R p (vertex ∅ x) r :=
  ⟨fun h => h.vertex (.of_forall (by intro _; exact empty_subset _)),
   fun h => h.map (filter_all _i => fun _ => ((¡hp).box_empty ¡he).mpr)⟩

variable [hr : GRel R B]
include hr

theorem box_iff :
    GBound R (p.box b) x r ↔
      ∀ f : Hy Face, Ev (f.In b.axes) → GBound R p (b.coeff f.axes (f.pull x)) r := by
  refine ⟨fun h _ => h.face_coeff, fun h => ?_⟩
  obtain ⟨t, ht, _, h⟩ := hp.uniform_const (fun f : Face => f.In b.axes)
    (fun f => b.coeff f.axes (f.pull x)) r h
  exact ⟨t, h, ht⟩

theorem box_cdif_iff :
    GBound R (p.box b) x r ↔
      ∀ f : Hy Face, Ev (f.In b.axes) →
        GBound R p (cdif f.axes (f.pull x)) (r * b.step f.axes) := by
  simp only [hp.box_iff, hp.coeff_iff]

theorem box_of_coeff (hd : B.PowClosed b.dim)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → GBound R p (b.coeff s x) r) :
    GBound R (p.box b) x r := by
  obtain ⟨t, ht, _, h⟩ := hp.uniform_const (fun s => s ⊆ b.axes)
    (fun s => b.coeff s x) r h
  exact ⟨_, filter_all _i => (¡hp).box_of_coeff ¡h, GRel.pre (hd.two_pow.mul_left .rfl) ht⟩

theorem box_of_cdif (hd : B.PowClosed b.dim)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → GBound R p (cdif s x) (r * b.step s)) :
    GBound R (p.box b) x r :=
  hp.box_of_coeff hd fun s hs => hp.coeff_iff.mpr (h s hs)

end EvValid

theorem GBound.box_dilate [hr : GRel R B] {L : Hy ℝ} (hx : GBound R (p.box b) x (r * L))
    (hp : EvValid p) (hd : B.PowClosed b.dim) (hL : Ev (1 ≤ L))
    (ha : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) → GBound R p (Ultra.vertex s x) r) :
    GBound R (p.box (b.dilate L)) x r := by
  obtain ⟨A, hA, hA0, ha⟩ := hp.uniform_const (fun s => s ⊆ b.axes)
    (fun s => Ultra.vertex s x) r ha
  obtain ⟨C, hC, hC0, hx⟩ := (hp.box b).out hx
  refine ⟨2 ^ b.dim * A + C * |r|, ?_,
    GRel.add (GRel.pre (hd.two_pow.mul_left .rfl) hA) (GRel.scale hC r)⟩
  filter_upwards [ha, hx, hp, hL, hC0, hA0] with _ ha hx hp hL hC0 hA0
  refine hp.box_dilate hx (A := A) (fun _ hs => ha _ hs) hL
    (le_add_of_nonneg_right (by positivity)) ?_
  have hL0 := (zero_le_one.trans hL)
  rw [abs_mul, abs_of_nonneg hL0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL0

/-! ### Commutation -/

variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]

theorem gbound_box_pull_iff (L : Family (E →ₗ[ℝ] F)) :
    GBound R ((q.pull L).box b) x r ↔ GBound R (q.box b) (L x) r := by
  simp only [GBound, Gauge.box_pull_iff]

theorem GBound.box_map (hx : GBound R (p.box b) x r)
    (hq : EvValid q) (L : Family (E →ₗ[ℝ] F))
    {S : Hy ℝ → Hy ℝ → Prop} [GRel S B] {s : Hy ℝ}
    (h : ∀ z : Family E, GBound R p z r → GBound S q (L z) s) :
    GBound S (q.box b) (L x) s := by
  refine hq.box_iff.mpr fun f hf => (h _ (hx.face_coeff hf)).congr ?_
  apply Ev.of_forall
  intro _
  rw [Box.coeff, map_smul, map_cdif]
  rfl

theorem EvValid.box_both_iff [GRel R B] (hp : EvValid p) {q : Family (Gauge E)}
    (hq : EvValid q) :
    GBound R ((p.both q).box b) x r ↔ GBound R (p.box b) x r ∧ GBound R (q.box b) x r := by
  simp only [Gauge.box_both]
  exact (hp.box b).both_iff (hq.box b)

theorem EvValid.box_prod_iff [GRel R B] (hp : EvValid p) (hq : EvValid q)
    {x : Family (Cu (E × F))} :
    GBound R ((p.prod q).box b) x r ↔
      GBound R (p.box b) x.1 r ∧ GBound R (q.box b) x.2 r := by
  rw [← (hp.box b).prod_iff (hq.box b) (z := (fun [CIdx] => x.1, fun [CIdx] => x.2))]
  simp only [GBound, Gauge.box_prod_iff]
  rfl

omit [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E] in
theorem gbound_box_op_iff {x : Family (Cu (E → F))} :
    GBound R ((p.op q).box b) x r ↔ GBound R (p.op (q.box b)) (fun z => x z) r := by
  simp only [GBound, Gauge.box_op_iff]

end

theorem gbound_box_pi_iff [GRel R B] {ι : Hy (Type*)} [∀ [UIdx], Nonempty ι]
    {V : ∀ [UIdx], ι → Type*} [∀ [UIdx] i, AddCommGroup (V i)] [∀ [UIdx] i, Module ℝ (V i)]
    {p : ∀ [UIdx] i, Gauge (V i)} {x : Family (Cu (∀ i, V i))}
    (hp : Ev (∀ i, (p i).Valid)) :
    GBound R ((Gauge.pi p).box b) x r ↔
      ∀ i : Family ι, GBound R ((p i).box b) (x i) r := by
  refine Iff.trans ?_ (gbound_pi_iff (p := fun i => (p i).box b)
    (x := fun i => x i) (hp.mono fun hp i => (hp i).box b))
  simp only [GBound, Gauge.box_pi_iff]
  rfl

/-! ### Norm comparison -/

section
variable [∀ [UIdx], SeminormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]

theorem gbound_box_of_N (h : R (b.N x) r) :
    GBound R (Gauge.ofNorm.box b) x r :=
  ⟨_, .of_forall (Gauge.box_of_N le_rfl), h⟩

theorem GBound.box_N [GRel R B] (hx : GBound R (Gauge.ofNorm.box b) x r)
    (hd : B.PowClosed b.dim) :
    R (b.N x) r :=
  let ⟨_, hx, h⟩ := hx
  GRel.pre ((Budget.Bound.of_le (.of_forall (b.N_nonneg x))
    (hx.mono fun hx => Gauge.N_of_box hx)).trans (hd.two_pow.mul_left .rfl)) h

theorem gbound_box_ofNorm_iff [GRel R B] (hd : B.PowClosed b.dim) :
    GBound R (Gauge.ofNorm.box b) x r ↔ R (b.N x) r :=
  ⟨fun h => h.box_N hd, gbound_box_of_N⟩

end

section
variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {hp : ∀ [UIdx], p.Valid} {z : Family (Cu hp.Space)}

theorem gbound_box_space_iff (h : Ev (b.At (z.val = x))) :
    GBound R (p.box b) x r ↔ GBound R (Gauge.ofNorm.box b) z r :=
  ⟨fun hx => hx.map (filter_all _i => fun _ => (hp.box_space_iff ¡h).mp),
   fun hz => hz.map (filter_all _i => fun _ => (hp.box_space_iff ¡h).mpr)⟩

theorem GBound.exists_box_space (hx : GBound R (p.box b) x r) (hp : ∀ [UIdx], p.Valid) :
    ∃ z : Family (Cu hp.Space), Ev (b.At (z.val = x)) ∧ GBound R (Gauge.ofNorm.box b) z r := by
  obtain ⟨_, hx, h⟩ := hx
  obtain ⟨z, hz⟩ := ev_exists'.mp (hx.mono fun hx => hp.exists_box_space hx)
  exact ⟨z, (ev_and.mp hz).1, _, (ev_and.mp hz).2, h⟩

end

/-! ### Affine testing -/

section

variable [∀ [UIdx], SeminormedAddCommGroup E]
variable [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
variable {s : Family (Set E)} {n : Hy ℕ} {g : Family (E → F)}

theorem GBound.cube_box (hg : GBound R (q.cube n s) g r) (hq : EvValid q)
    (hd : Ev (b.dim ≤ n)) (ha : Ev (b.Aff 1 x)) (hx : Ev (b.At (x ∈ s))) :
    GBound R (q.box b) (g x) r :=
  hg.map (filter_all _i => fun _ h => ((¡hq).cube_box_iff.mp h).2 b ¡hd x ¡ha ¡hx)

theorem EvValid.cube_box_iff [GRel R B] (hq : EvValid q) :
    GBound R (q.cube n s) g r ↔
      ∀ b : Hy Box, Ev (b.dim ≤ n) → ∀ x : Family (Cu E),
        Ev (b.Aff 1 x) → Ev (b.At (x ∈ s)) → GBound R (q.box b) (g x) r :=
  ⟨fun h _ hd _ => h.cube_box hq hd, fun h => hq.cube_coeff_iff.mpr fun b hd x ha hx =>
    (h b hd x ha hx).coeff (.of_forall (by intro _; exact Subset.rfl))⟩

end

/-! ## Graded bounds -/

variable [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

theorem gboundFaceLevels [GRel R B] {p : Family (Finset ℕ → Gauge E)}
    (hp : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → EvValid (p t))
    (hB : Local k B.ok) (r : Hy (Finset ℕ → ℝ)) :
    FaceLevels k s (fun t z => GBound R (p t) z (r t)) where
  loc := by show_local [hB.grel (R := R)]
  zero ht := (hp _ ht).zero
  sub ht := (hp _ ht).sub

theorem EvValid.addDisk [GRel R B] (hp : EvValid p) (hB : Local k B.ok) (r : Hy ℝ) :
    AddDisk k (fun z => GBound R p z r) where
  loc := by show_local [hB.grel (R := R)]
  zero := hp.zero
  sub := hp.sub

/-- The face levels for `GBound R (p.box b) _ r`. -/
abbrev BoxLevels (R : Hy ℝ → Hy ℝ → Prop) (p : Family (Gauge E)) (b : Hy Box) (r : Hy ℝ) :
    LevelFamily E :=
  fun t z => GBound R p z (r * b.step t)

variable [hr : GRel R B]
include hr

theorem EvValid.boxFaceLevels (hp : EvValid p) (hB : Local k B.ok)
    (b : Hy Box) (r : Hy ℝ) :
    FaceLevels k b.axes (BoxLevels R p b r) :=
  gboundFaceLevels (p := fun _ => p) (fun _ _ => hp) hB (fun t => r * b.step t)

theorem EvValid.box_faces_iff (hp : EvValid p) :
    GBound R (p.box b) x r ↔ Faces (BoxLevels R p b r) b.axes x :=
  hp.box_cdif_iff

/-! ### Filling -/

theorem EvValid.box_of_fill (hp : EvValid p) (hB : Local k B.ok) (hd : Std k b.dim)
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ b.axes) → GBound R p (vertex t x) r)
    (htest : ∀ f : Hy Face, Ev (f.In b.axes) → Ev (f.axes.Nonempty) →
      ∀ y : Family (Cu E), GBound R (p.box (f.box b)) y r →
        Fills (BoxLevels R p b r) f.axes (f.pull x) y →
        GBound R p (vertex (f.map f.axes) x - vertex f.axes y) (r * b.step f.axes)) :
    GBound R (p.box b) x r :=
  hp.box_faces_iff.mpr (Faces.of_fill (hp.boxFaceLevels hB b r) hd
    (fun t ht => by simpa only [BoxLevels, Box.step_empty, mul_one] using hv t ht)
    (fun f hf h y hy => htest f hf h y (hp.box_faces_iff.mpr hy.faces) hy))

omit hr [∀ [UIdx], Module ℝ E] in
/-- If vertices lie in an external additive subgroup (e.g. tiny), so do
the filled vertices. -/
theorem Fills.addDisk {P : LevelFamily E} (hy : Fills P s x y) (hs : Std k s.card)
    {D : Family E → Prop} (hD : AddDisk k D)
    (hx : ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → D (vertex t x)) :
    ∀ t : Hy (Finset ℕ), Ev (t ⊆ s) → D (vertex t y) := by
  intro t ht
  by_cases he : Ev (t = s)
  · apply hD.congr (hD.sub (hx s .subset_fin_rfl) (hD.cdif hs hx))
    filter_upwards [hy.cdif, he] with _ h he
    rw [h, he, sub_sub_cancel]
  · apply hD.congr (hx t ht)
    filter_upwards [hy.agree, ht, ev_not.mpr he] with _ h ht he
    exact h.vertex_eq (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)

/-- **Implicit estimate via filling.** A cube `x` solves `g x = 0` pointwise,
and its vertices are bounded and lie in some disk `D` (e.g. tiny).
Assume:

* an estimate for evaluating `g` on bounded cubes in that disk, on any
  positive-dimensional face;
* stability to errors, individually at each vertex (for scales `h` up to 1).

Then `x` is a bounded cube. -/
theorem EvValid.box_of_residual
    [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
    (hp : EvValid p) (hq : EvValid q) (hB : Local k B.ok) (hd : Std k b.dim)
    {D : Family E → Prop} (hD : AddDisk k D) {g : Family (Cu (E → F))}
    (hg : Ev (b.At (g x = 0)))
    (hv : ∀ t : Hy (Finset ℕ), Ev (t ⊆ b.axes) →
      D (vertex t x) ∧ GBound R p (vertex t x) r)
    (A : Hy ℝ)
    (hres : ∀ f : Hy Face, Ev (f.In b.axes) → Ev (f.axes.Nonempty) →
      ∀ y : Family (Cu E),
        (∀ t : Hy (Finset ℕ), Ev (t ⊆ f.axes) → D (vertex t y)) →
        GBound R (p.box (f.box b)) y r →
        GBound R (q.box (f.box b)) (f.pull g y) A)
    (hstab : ∀ t : Hy (Finset ℕ), Ev (t ⊆ b.axes) →
      ∀ z : Family E, D z → GBound R p z r →
        ∀ h : Hy ℝ, Ev (0 < h ∧ h ≤ 1) →
          GBound R q (vertex t g z) (A * h) →
          GBound R p (vertex t x - z) (r * h)) :
    GBound R (p.box b) x r := by
  apply hp.box_of_fill hB hd fun t ht => (hv t ht).2
  intro f hf hne y hy hfill
  have hm (t : Hy (Finset ℕ)) : Ev (f.map t ⊆ b.axes) := by
    filter_upwards [hf] with _ hf using hf.map t
  have hdy := hfill.addDisk (hd.subset_card hf.axes) hD (fun t _ => (hv _ (hm t)).1)
  apply hstab _ (hm _) _ (hdy _ .subset_fin_rfl) (hy.vertex .subset_fin_rfl)
    _ (.of_forall ⟨b.step_pos _, b.step_le_one _⟩)
  exact ((hres f hf hne y hdy hy).cdif hq .subset_fin_rfl).congr (hfill.residual hf hg)

end Ultra
end

/-! ## Peeling -/

section
namespace Gauge.Valid

open Ultra Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {p : Gauge E} (hp : p.Valid) {b : Box} {x y : Cu E} {r : ℝ}
variable {s t : Finset ℕ} {i : ℕ}

include hp

theorem box_cder_vertex (hx : p.box b x r) (ht : t ⊆ b.axes) (hs : s ⊆ b.axes) :
    p (vertex t (cder s x)) (r * b.step s) :=
  hp.box_cdif (hp.box_shift hx ht) hs

theorem box_cder (hx : p.box b x r) (hs : s ⊆ b.axes) :
    p.box (b.withAxes (b.axes \ s)) (cder s x) (r * b.step s) := by
  refine hp.box_cdif_iff.mpr fun f hf => ?_
  have hd : Disjoint f.axes s := disjoint_sdiff.symm.mono_left hf.axes
  rw [Face.cdif_pull Subset.rfl, ← vertex_cder, Box.step_withAxes,
    mul_assoc, mul_comm (b.step s), ← b.step_union hd]
  simp only [cder_cder hd]
  exact hp.box_cder_vertex hx (hf.anchor.trans sdiff_subset)
    (union_subset (hf.axes.trans sdiff_subset) hs)

theorem box_peel (hx : p.box b x r) (hi : i ∈ b.axes) :
    p.box (b.erase i) (cshift {i} x - x) (r * b.len i) := by
  have h := hp.box_cder hx (singleton_subset_iff.mpr hi)
  rw [sdiff_singleton_eq_erase, Box.step_singleton] at h
  refine box_congr h ?_
  intro _ _
  beta_reduce
  rw [cder, cdif_singleton, vertex_cshift, union_comm, vertex_cshift, empty_union]
  rfl

theorem box_peel_iff (hi : i ∈ b.axes) :
    p.box b x r ↔ p.box (b.erase i) x r ∧ p.box (b.erase i) (cshift {i} x) r ∧
      p.box (b.erase i) (cshift {i} x - x) (r * b.len i) := by
  refine ⟨fun hx => ⟨hp.box_subset hx (erase_subset ..),
    hp.box_subset (hp.box_shift hx (singleton_subset_iff.mpr hi)) (erase_subset ..),
    hp.box_peel hx hi⟩, ?_⟩
  rintro ⟨hx, hx', hy⟩
  refine hp.box_cdif_iff.mpr fun f hf => ?_
  rw [Face.cdif_pull Subset.rfl]
  by_cases h : i ∈ f.axes
  · rw [← insert_erase h, b.step_insert (notMem_erase _ _), ← mul_assoc,
      cdif_insert' (notMem_erase _ _)]
    have ha := subset_erase.mpr ⟨hf.anchor, disjoint_left.mp hf.disjoint h⟩
    refine hp.box_cdif (b := b.erase i) ?_ (erase_subset_erase i hf.axes)
    refine box_congr (hp.box_shift hy ha) ?_
    intro _ _
    beta_reduce
    change cshift f.anchor (cshift {i} x) - cshift f.anchor x = _
    rw [cshift_cshift, union_comm, cshift_cshift]
  · have hb := subset_erase.mpr ⟨hf.axes, h⟩
    by_cases h' : i ∈ f.anchor
    · have ha := erase_subset_erase i hf.anchor
      have h := hp.box_cdif (hp.box_shift hx' ha) hb
      simpa only [cshift_cshift, union_comm _ ({i} : Finset ℕ), singleton_union,
        insert_erase h', Box.step_erase] using h
    · exact hp.box_cdif (b := b.erase i)
        (hp.box_shift hx (subset_erase.mpr ⟨hf.anchor, h'⟩)) hb

theorem box_of_peel {t : ℝ} (hi : i ∈ b.axes)
    (hx : p.box (b.erase i) x r)
    (hy : p.box (b.erase i) (cshift {i} x - x) (t * b.len i)) :
    p.box b x (r + t) := by
  have hr := (hp.box _).nonneg hx
  have ht := nonneg_of_mul_nonneg_left ((hp.box _).nonneg hy) (b.pos i)
  refine (hp.box_peel_iff hi).mpr ⟨(hp.box _).mono hx (le_add_of_nonneg_right ht),
    box_congr ((hp.box _).add hx ((hp.box _).mono hy
      (mul_le_of_le_one_right ht (b.le_one _)))) (fun _ _ => add_sub_cancel ..),
    (hp.box _).mono hy (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr) (b.pos _).le)⟩

theorem box_eq {c : Box} (he : b.axes = c.axes)
    (h : ∀ i ∈ b.axes, b.len i = c.len i) :
    p.box b = p.box c :=
  Gauge.ext fun _ _ => ⟨fun hx => hp.box_grow hx he.symm.subset fun i hi =>
      (h i (he.symm.subset hi)).le,
    fun hx => hp.box_grow hx he.subset fun i hi => (h i hi).ge⟩

variable {h : ℝ} {h0 : 0 < h} {h1 : h ≤ 1}

theorem box_erase_extend (hi : i ∉ b.axes) :
    p.box ((b.extend i h h0 h1).erase i) = p.box b := by
  refine hp.box_eq (erase_insert hi) ?_
  intro j hj
  exact Box.len_extend_of_ne (hp := h0) (h1 := h1) (mem_erase.mp hj).1

theorem box_extend_iff (hi : i ∉ b.axes) :
    p.box (b.extend i h h0 h1) x r ↔
      p.box b x r ∧ p.box b (cshift {i} x) r ∧ p.box b (cshift {i} x - x) (r * h) := by
  rw [hp.box_peel_iff (i := i) (mem_insert_self ..), hp.box_erase_extend hi, Box.len_extend]

theorem box_extend_faces_iff (hi : i ∉ b.axes) {z : Cu E}
    (hx : b.At (z = x)) (hy : b.At (cshift {i} z = y)) :
    p.box (b.extend i h h0 h1) z r ↔
      p.box b x r ∧ p.box b y r ∧ p.box b (y - x) (r * h) := by
  have aux {u v : Cu E} {r : ℝ} (h : b.At (u = v)) :
      p.box b u r ↔ p.box b v r :=
    ⟨fun hu => box_congr hu h, fun hv => box_congr hv (fun _ hs => (h hs).symm)⟩
  rw [hp.box_extend_iff hi]
  exact and_congr (aux hx) (and_congr (aux hy)
    (aux (fun _ hs => congrArg₂ (· - ·) (hy hs) (hx hs))))

theorem box_cjoin_iff (hi : i ∉ b.axes) :
    p.box (b.extend i h h0 h1) (cjoin i x y) r ↔
      p.box b x r ∧ p.box b y r ∧ p.box b (y - x) (r * h) :=
  hp.box_extend_faces_iff hi (cjoin_zero hi x y) (cjoin_one hi x y)

end Gauge.Valid
end

namespace Ultra

variable {E : Hy (Type*)} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
variable {p : Family (Gauge E)} {x y : Family (Cu E)} {b : Hy Box}
variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R B]
variable {s : Hy (Finset ℕ)} {i : Hy ℕ} {r : Hy ℝ}

include hr

theorem GBound.box_cder (hx : GBound R (p.box b) x r)
    (hp : EvValid p) (hs : Ev (s ⊆ b.axes)) :
    GBound R (p.box (b.withAxes (b.axes \ s))) (cder s x) (r * b.step s) :=
  let ⟨_, hx, h⟩ := hx
  ⟨_, filter_all _j => (¡hp).box_cder ¡hx ¡hs, GRel.mul_left h .rfl⟩

theorem GBound.box_peel (hx : GBound R (p.box b) x r)
    (hp : EvValid p) (hi : Ev (i ∈ b.axes)) :
    GBound R (p.box (b.erase i)) (cshift {i} x - x) (r * b.len i) :=
  let ⟨_, hx, h⟩ := hx
  ⟨_, filter_all _j => (¡hp).box_peel ¡hx ¡hi, GRel.mul_left h .rfl⟩

namespace EvValid

variable (hp : EvValid p)
include hp

theorem box_peel_iff (hi : Ev (i ∈ b.axes)) :
    GBound R (p.box b) x r ↔
      GBound R (p.box (b.erase i)) x r ∧
      GBound R (p.box (b.erase i)) (cshift {i} x - x) (r * b.len i) := by
  refine ⟨fun hx => ⟨hx.box_subset hp (.of_forall (by intro _; exact Finset.erase_subset ..)),
    hx.box_peel hp hi⟩, ?_⟩
  rintro ⟨⟨u, hx, hu⟩, hy⟩
  obtain ⟨C, hC, _, hy⟩ := (hp.box (b.erase i)).out hy
  refine ⟨_, ?_, GRel.add hu (GRel.scale hC r)⟩
  filter_upwards [hp, hi, hx, hy] with _ hp hi hx hy
  apply hp.box_of_peel hi hx
  rwa [abs_mul, abs_of_pos (b.pos _), ← mul_assoc] at hy

variable {h : Hy ℝ} {h0 : ∀ [UIdx], 0 < h} {h1 : ∀ [UIdx], h ≤ 1}

omit hr in
theorem box_erase_extend_iff (hi : Ev (i ∉ b.axes)) :
    GBound R (p.box ((b.extend i h h0 h1).erase i)) x r ↔ GBound R (p.box b) x r := by
  constructor <;> intro hx <;> apply hx.map <;>
    filter_upwards [hp, hi] with _ hp hi <;>
    rw [hp.box_erase_extend hi] <;> exact fun _ => id

theorem box_extend_iff (hi : Ev (i ∉ b.axes)) :
    GBound R (p.box (b.extend i h h0 h1)) x r ↔
      GBound R (p.box b) x r ∧ GBound R (p.box b) (cshift {i} x - x) (r * h) := by
  rw [hp.box_peel_iff (i := i) (.of_forall (Finset.mem_insert_self ..)),
    hp.box_erase_extend_iff hi, hp.box_erase_extend_iff hi]
  simp only [Box.len_extend]

theorem box_extend_faces_iff (hi : Ev (i ∉ b.axes)) {z : Family (Cu E)}
    (hx : Ev (b.At (z = x))) (hy : Ev (b.At (cshift {i} z = y))) :
    GBound R (p.box (b.extend i h h0 h1)) z r ↔
      GBound R (p.box b) x r ∧ GBound R (p.box b) (y - x) (r * h) := by
  have aux {u v : Family (Cu E)} {r : Hy ℝ} (h : Ev (b.At (u = v))) :
      GBound R (p.box b) u r ↔ GBound R (p.box b) v r :=
    ⟨fun g => g.box_congr h, fun g => g.box_congr (h.mono fun h _ hs => (h hs).symm)⟩
  rw [hp.box_extend_iff hi]
  refine and_congr (aux hx) (aux ?_)
  filter_upwards [hx, hy] with _ hx hy _ hs
  exact congrArg₂ (· - ·) (hy hs) (hx hs)

theorem box_cjoin_iff (hi : Ev (i ∉ b.axes)) :
    GBound R (p.box (b.extend i h h0 h1)) (cjoin i x y) r ↔
      GBound R (p.box b) x r ∧ GBound R (p.box b) (y - x) (r * h) :=
  hp.box_extend_faces_iff hi
    (hi.mono (by intro _ hi; exact cjoin_zero hi x y))
    (hi.mono (by intro _ hi; exact cjoin_one hi x y))

end EvValid
end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
