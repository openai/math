module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Wheel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Labels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Exceptional.Exceptional

/-!
# Pivot theorem: independence of averaged densities

The classical pivot via labeled spokes, then interpolation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}
variable {y z v : V} {s : ℝ}
open Filter Topology
open scoped Real

namespace Wheel

variable (w : Wheel R) {i j : w.spokes}

lemma density_tips (h : Full R S) (x : V) :
    density (w.tips S) x =
      ∏ i : w.spokes, if w.color S i = 0 then 1 else chord ⟪w.tip S i, x⟫ ^ 2 := by
  let I := Finset.univ.filter (fun i => w.color S i ≠ 0)
  let f : w.spokes × Bool → V := fun p => if p.2 then w.tip S p.1 else -w.tip S p.1
  have inj : Set.InjOn f ↑(I ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨i, b⟩ hi ⟨j, c⟩ _ e
    have nz : w.color S i ≠ 0 := by simpa [I] using hi
    have dot := congrArg (fun y => ⟪y, w.vector (fun j => if j = i then 1 else 0)⟫) e
    have eq : j = i := by
      by_contra ne
      cases b <;> cases c <;> simp [f, w.inner_tip, ne, nz] at dot
    subst j
    cases b <;> cases c <;> first | rfl | simp [f, w.inner_tip, nz] at dot
  have image : w.tips S = (I ×ˢ Finset.univ).image f := by
    ext α
    simp [f, I, w.mem_tips h]
    simp only [eq_comm, or_comm]
  rw [density, image, Finset.prod_image inj, Finset.prod_product]
  simp [f, I, Finset.prod_filter, chord_neg, pow_two]

def curve (m : w.spokes → ℕ) (k : ℕ) (t : ℝ) : V :=
  w.vector fun i => k * π + t ^ fee w.spokes (m i)

lemma curve_tip (h : Full R S) (m : w.spokes → ℕ) {k : ℕ} (hk : k ≤ 1) :
    Van (fun t => density (w.tips S) (w.curve m k t)) (2 * rate m (w.color S) k) := by
  simp only [w.density_tips h, curve, w.inner_tip, mul_add, pow_two]
  rw [rate, Finset.mul_sum]
  apply van_prod
  intro i _
  let c := w.color S i
  by_cases z : c = 0
  · simp [show w.color S i = 0 from z]
    exact van_zero continuousAt_const zero_lt_one
  have e : chord (c * (k * π)) = 0 ↔ k < c := by
    have l := w.color_le S i
    have πone : chord π ≠ 0 := chord_close (by positivity)
      (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
    have both : chord (2 * π) = 0 := (chord_zero _).mpr ⟨1, by simp⟩
    have le : c ≤ 2 := l
    interval_cases k <;> rcases show c = 1 ∨ c = 2 from by omega with a | a <;>
      simp [a, πone, both]
  have q := chord_van (a := c * (k * π)) (fee_pos (I := w.spokes) (m i)).ne'
    (by exact_mod_cast z : (c : ℝ) ≠ 0)
  simp only [_root_.ite_eq_right (show w.color S i ≠ 0 from z), two_mul]
  simp only [e] at q
  exact q.mul q

lemma curve_bad (h : Full R S) {m : w.spokes → ℕ} (bad : ¬ Valid (w.blocks S) m)
    (k : ℕ) (t : ℝ) : density S (w.curve m k t) = 0 := by
  unfold Valid at bad
  push Not at bad
  obtain ⟨i, j, r, e, ne⟩ := bad
  apply Finset.prod_eq_zero ((w.edge_iff h ne).mp r)
  rw [curve, inner_sub_left, w.inner_vector, w.inner_vector, e, sub_self, chord_zero_zero]

lemma curve_good (h : Full R S) {m : w.spokes → ℕ} (good : Valid (w.blocks S) m)
    (k : ℕ) {t : ℝ} (p : 0 < t) (q : t < 1) : density (w.body S) (w.curve m k t) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro α hα
  obtain ⟨i, j, ne, r, x, y, a, b, rfl⟩ := (w.mem_body h).mp hα
  let u (i : w.spokes) := t ^ fee w.spokes (m i)
  have nu : u i ≠ u j := fun e =>
    ne (good r (fee_mono.injective ((pow_right_strictAnti₀ p q).injective e)))
  have lo (i) : 0 < u i := pow_pos p _
  have hi (i) : u i ≤ 1 := pow_le_one₀ p.le q.le
  set z := w.curve m k t
  have ip (i : w.spokes) : ⟪i.val, z⟫ = k * π + u i := w.inner_vector _ _
  have sub : chord (⟪i.val, z⟫ - ⟪j.val, z⟫) ≠ 0 := by
    rw [ip, ip, add_sub_add_left_eq_sub]
    apply chord_close (sub_ne_zero.mpr nu)
    rw [abs_lt]
    constructor <;> linarith [lo i, lo j, hi i, hi j, Real.two_le_pi]
  have add : chord (⟪i.val, z⟫ + ⟪j.val, z⟫) ≠ 0 := by
    have per : chord (k * (2 * π)) = 0 := (chord_zero _).mpr ⟨k, by simp⟩
    rw [ip, ip, show _ + _ = k * (2 * π) + (u i + u j) from by ring, chord_add per]
    have pos := add_pos (lo i) (lo j)
    exact chord_close pos.ne' (by rw [abs_of_pos pos]; linarith [hi i, hi j, Real.two_le_pi])
  rw [inner_sub_left]
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · exact sub
  · rwa [inner_neg_left, sub_neg_eq_add]
  · rwa [inner_neg_left, ← neg_add', chord_neg]
  · rwa [inner_neg_left, inner_neg_left, ← neg_sub', chord_neg]

lemma curve_body (a : Full R S) (b : Full R T) {m : w.spokes → ℕ}
    (h : FullLabels (w.blocks S) m) (l : FullLabels (w.blocks T) m) (k : ℕ) (t : ℝ) :
    density (w.body S) (w.curve m k t) = density (w.body T) (w.curve m k t) := by
  obtain ⟨σ, block, lab⟩ := h.plain l
  obtain ⟨f, _, e⟩ := w.realize σ
  have fc : f (w.curve m k t) = w.curve m k t := by
    rw [curve, vector, map_sum]
    exact Fintype.sum_equiv σ _ _ (fun i => by rw [map_smul, e, lab])
  rw [← w.map_body a b σ e block, density_act, ← fc]
  simp
  rw [fc]

lemma density_split (S : Finset V) (x : V) :
    density (w.body S) x * density (w.tips S) x = density S x :=
  Finset.prod_filter_mul_prod_filter_not _ _ _

end Wheel

/-- On reduced systems we impose no additional restriction; on nonreduced
ones consider at most two orbits. -/
def Few (R : Finset V) (A : Set (Finset V)) : Prop :=
  ¬ Reduced R → ∀ S ∈ A, ∀ T ∈ A, ∀ U ∈ A, Conj R S T ∨ Conj R S U ∨ Conj R T U

lemma Few.sub (f : Few R A) {B : Set (Finset V)} (s : B ⊆ A) : Few R B :=
  fun bc _ b₁ _ b₂ _ b₃ => f bc _ (s b₁) _ (s b₂) _ (s b₃)

namespace Wheel

variable (w : Wheel R) {m : w.spokes → ℕ}

lemma solid (s : Full R S) : Solid (w.blocks S) (w.color S) :=
  fun _ _ h => w.color_block s.roots h

lemma code (a : Full R S) (b : Full R T)
    (h : FullLabels (w.blocks S) m) (l : FullLabels (w.blocks T) m) :
    Conj R S T ↔ rate m (w.color S) = rate m (w.color T) := by
  rw [← tally_iff]
  constructor
  · intro c
    obtain ⟨σ, adj, col⟩ := w.matching a b c
    exact h.tally_invariant l (w.solid a) (w.solid b) σ adj col
  · intro e
    obtain ⟨σ, adj, col, _⟩ := h.matching l (w.solid a) (w.solid b) e
    exact w.matched a b σ adj col

lemma threshold {A : Set (Finset V)} (a : ∀ S ∈ A, Full R S) (f : Few R A)
    (h : ∀ S ∈ A, FullLabels (w.blocks S) m) :
    ∃ k ≤ 1, ∀ S ∈ A, ∀ T ∈ A, rate m (w.color S) k = rate m (w.color T) k → Conj R S T := by
  have c {S T} (s : S ∈ A) (t : T ∈ A) := w.code (a _ s) (a _ t) (h _ s) (h _ t)
  by_cases ok : ∀ S ∈ A, ∀ T ∈ A,
      rate m (w.color S) 0 = rate m (w.color T) 0 → Conj R S T
  · exact ⟨0, by decide, ok⟩
  push Not at ok
  obtain ⟨S, s, T, t, tie, n⟩ := ok
  have bc : ¬ Reduced R := by
    intro red
    obtain ⟨i, _⟩ := w.cover (link_refl w.v)
    have binary (U) (u : U ∈ A) := rate_binary m (fun j nz =>
      (w.color_sub (a _ u) red nz).trans (w.ambient_color j i))
    apply n
    rw [c s t]
    funext k
    rw [binary _ s k, binary _ t k, tie]
  have e (U) (u : U ∈ A) : rate m (w.color S) 0 = rate m (w.color U) 0 := by
    rcases (f bc _ s _ t _ u).resolve_left n with l | l
    · rw [(c s u).mp l]
    · rw [tie, (c t u).mp l]
  refine ⟨1, le_rfl, fun _ u _ z eq => (c u z).mpr ?_⟩
  exact tally_iff.mp (tally_recover (w.color_le _) (w.color_le _) ((e _ u).symm.trans (e _ z)) eq)

include w in
theorem pick (a : Collection R A) (ne : A.Nonempty) (f : Few R A) : Pick R A := by
  obtain ⟨m, ⟨S, s, vs⟩, label⟩ := choose_labels A ne w.blocks
  let B := {T ∈ A | Valid (w.blocks T) m}
  obtain ⟨k, hk, separate⟩ := w.threshold (A := B) (fun _ t => a.full t.1)
    (f.sub (fun _ t => t.1)) (fun _ t => label _ t.1 t.2)
  let cost (T) := 2 * rate m (w.color T) k
  apply pick_curve a.finite (w.curve m k)
    (fun t => (density (w.body S) (w.curve m k t))⁻¹) cost (fun T => Valid (w.blocks T) m)
  · intro T h v
    apply (w.curve_tip (a.full h) m hk).congr
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    rw [w.curve_body (a.full s) (a.full h) (label _ s vs) (label _ h v) k t,
      ← w.density_split T, inv_mul_cancel_left₀ (w.curve_good (a.full h) v k ht.1 ht.2)]
  · exact fun _ t bad => w.curve_bad (a.full t) bad k
  obtain ⟨U, u, min⟩ := (measure cost).wf.has_min B ⟨S, s, vs⟩
  refine ⟨U, u.1, u.2, fun T h v low => separate U u T ⟨h, v⟩ ?_⟩
  have e := le_antisymm (not_lt.mp (min T ⟨h, v⟩)) low
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e

end Wheel

/-- Unnormalized averaging. -/
def pool (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ] : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f := fun x => ∑ g : Γ, f (g.val⁻¹ x)
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum]

lemma pool_density (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ] (S : Finset V) :
    pool Γ (density S) = ∑ g : Γ, density (act g.val S) := by
  ext
  simp [pool, Finset.sum_apply, density_act]

lemma pool_act [Fintype Γ] (hg : g ∈ Γ) (S : Finset V) :
    pool Γ (density (act g S)) = pool Γ (density S) := by
  rw [pool_density, pool_density]
  simp only [← mul_act]
  exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : Γ)) (fun i => density (act i.val S))

variable [FiniteDimensional ℝ V]

lemma Collection.pick (r : Roots R) (ir : Irreducible R)
    (a : Collection R A) (f : Few R A) (ne : A.Nonempty) : Pick R A := by
  by_cases red : Reduced R
  swap
  · obtain ⟨w, _⟩ := bc_wheel r ir red
    exact w.pick a ne f
  rcases classify r ir red with ⟨v, s, p⟩ | ⟨_, _, e⟩
  · rcases p.le.eq_or_lt with eq | lt
    · obtain ⟨w, _⟩ := wheel r ir p eq
      exact w.pick a ne f
    obtain ⟨S, hs⟩ := ne
    obtain ⟨x, hx⟩ := (a.full hs).roots.positive
    refine ⟨S, hs, LinearMap.proj x, hx, fun T ht => ⟨density_nonneg _ _, fun _ => ?_⟩⟩
    rw [p.unique r ir lt (a.full hs), p.unique r ir lt (a.full ht)]
    exact conj_refl
  · exact (e.contact_test r).pick r a ne

/-- Independence, expressed dually as interpolation by linear functionals
on the averaged densities. For reduced irreducible systems this applies to
the whole collection. For non-reduced irreducible systems it gives pairwise
independence. -/
theorem interpolate (r : Roots R) (ir : Irreducible R) [Fintype (W R)]
    (a : Collection R A) (f : Few R A)
    (d : Finset V → ℝ) (e : ∀ S T, Conj R S T → d T = d S) :
    ∃ l : Module.Dual ℝ (V → ℝ), ∀ S ∈ A, l (pool (W R) (density S)) = d S := by
  induction A using (measure Set.ncard).wf.induction with
  | h A ih =>
    rcases Set.eq_empty_or_nonempty A with rfl | ne
    · exact ⟨0, by simp⟩
    obtain ⟨S, hs, l, pos, lim⟩ := a.pick r ir f ne
    let B := {T ∈ A | ¬ Conj R S T}
    have lt : B ⊂ A := ⟨fun _ b => b.1, fun h => (h hs).2 conj_refl⟩
    have b : Collection R B :=
      ⟨fun _ h => a.full h.1, fun _ _ hg h =>
        ⟨a.stable hg h.1, fun c => h.2 (c.trans (Conj.symm ⟨_, hg, rfl⟩))⟩⟩
    obtain ⟨m, hm⟩ := ih B (Set.ncard_lt_ncard lt a.finite) b (f.sub lt.1)
    let x := pool (W R) (density S)
    refine ⟨m + ((d S - m x) / l x) • l, fun T ht => ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases c : Conj R S T
    · rw [e _ _ c]
      obtain ⟨g, hg, rfl⟩ := c
      have p : 0 < l x := by
        rw [show x = _ from pool_density _ _, map_sum]
        exact Finset.sum_pos' (fun i _ => (lim _ (a.stable i.property hs)).1)
          ⟨1, Finset.mem_univ _, by simpa⟩
      rw [pool_act hg, div_mul_cancel₀ _ p.ne']
      exact add_sub_cancel _ _
    · have z : l (pool (W R) (density T)) = 0 := by
        rw [pool_density, map_sum]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_contra n
        exact c (((lim _ (a.stable i.property ht)).2 n).trans
          (Conj.symm ⟨_, i.property, rfl⟩))
      rw [z, mul_zero, add_zero]
      exact hm _ ⟨ht, c⟩

/-- The separator used on individual components. In the two-orbit version
`S` and `T` are the two representatives. -/
lemma separator (r : Roots R) (ir : Irreducible R) (S T : Finset V) :
    ∃ l : Module.Dual ℝ (V → ℝ), ∀ U, Full R U →
      (Reduced R ∨ Conj R S U ∨ Conj R T U) →
      l (density U) = if Conj R S U then 1 else 0 := by
  have := r.finite
  let := Fintype.ofFinite (W R)
  let A := {U | Full R U ∧ (Reduced R ∨ Conj R S U ∨ Conj R T U)}
  have a : Collection R A := by
    refine ⟨fun _ h => h.1, fun g U hg h => ?_⟩
    have c : Conj R U (act g U) := ⟨_, hg, rfl⟩
    exact ⟨h.1.conj r c, h.2.imp id (Or.imp (·.trans c) (·.trans c))⟩
  have f : Few R A := by
    intro n _ hx _ hy _ hz
    rcases hx.2.resolve_left n with x | x <;> rcases hy.2.resolve_left n with y | y
    · exact .inl (x.symm.trans y)
    · exact .inr ((hz.2.resolve_left n).imp x.symm.trans y.symm.trans)
    · exact .inr ((hz.2.resolve_left n).symm.imp x.symm.trans y.symm.trans)
    · exact .inl (x.symm.trans y)
  let d (U) : ℝ := if Conj R S U then 1 else 0
  have e U U' (c : Conj R U U') : d U' = d U :=
    if_congr ⟨(·.trans c.symm), (·.trans c)⟩ rfl rfl
  obtain ⟨l, hl⟩ := interpolate r ir a f d e
  exact ⟨l.comp (pool (W R)), fun _ h c => hl _ ⟨h, c⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
