module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Chamber
public import OAI.NumberTheory.Langlands.BlochKato.HS.Face
import Mathlib.Topology.LocallyFinite

/-!
# Taking squared simplex estimates to box images

Toward SW:X7 and SR:19. Uses the *sum* of squared edge secants on a
lattice simplex; the direction of a box edge need not be a coordinate
direction in a chamber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS.Chamber

open Set Function Filter
open scoped Topology

variable {X : Type} [MetricSpace X] {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : ℝ} {round : ℝ → ℝ → X → X} {A : Set (Chamber R round)}

/-- Covered by finitely many bounded chamber pieces. -/
def Covered (A : Set (Chamber R round)) (s : Set X) : Prop :=
  ∃ K : Set (Chamber R round × ℝ), K.Finite ∧ (∀ c ∈ K, c.1 ∈ A) ∧
    (∀ x ∈ s, ∃ c ∈ K, x ∈ c.1.ball c.2)

private lemma refine_cover {s : Set X} (hc : Covered A s) {δ} (hδ : 0 < δ) :
    ∃ P : Set (Set X), P.Finite ∧ (∀ x ∈ s, ∃ p ∈ P, x ∈ p) ∧
      ∀ p ∈ P, (s ∩ p).Nonempty ∧ ∃ C ∈ A, ∃ k, p = C.simplex δ k ∧ k.Good := by
  obtain ⟨K, kfin, kA, kc⟩ := hc
  choose codes fin good cover using
    fun c : Chamber R round × ℝ => Tri.Code.finite_codes hδ c.1.m c.2
  let S := ⋃ c ∈ K, c.1.simplex δ '' (codes c)
  have sf : S.Finite := kfin.biUnion (fun c _ => (fin c).image _)
  refine ⟨{p ∈ S | (s ∩ p).Nonempty}, sf.sep _, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, y, ⟨hy, h⟩, rfl⟩ := kc x hx
    obtain ⟨k, hk, q, hq, rfl⟩ := cover c y hy h
    have u : c.1.simplex δ k ∈ S := mem_iUnion₂.mpr ⟨c, hc, _, hk, rfl⟩
    exact ⟨_, ⟨u, _, hx, _, hq, rfl⟩, _, hq, rfl⟩
  · rintro p ⟨u, non⟩
    obtain ⟨c, hc, k, hk, rfl⟩ := mem_iUnion₂.mp u
    exact ⟨non, _, kA c hc, k, rfl, good c k hk⟩

omit [NormedSpace ℝ H] in
private lemma tube {s : Set X} (hc : IsCompact s)
    {W : X → H} (hW : Continuous W)
    {B : ℝ → X → ℝ} (hB : Continuous (uncurry B)) {E R ε : ℝ} (hε : 0 < ε)
    (hE : ∀ x ∈ s, B 0 x ≤ E) :
    ∃ δ > 0, √(E+ε) * (√R * δ) ≤ ε ∧
      ∀ x ∈ s, ∀ y, dist x y ≤ √R * δ →
        dist (W x) (W y) ≤ ε ∧ B δ y ≤ E + ε := by
  have h := (isCompact_singleton (x := (0 : ℝ))).prod hc
  let F (z : ℝ × X) := (W z.2, B z.1 z.2)
  have hF : Continuous F := (hW.comp continuous_snd).prodMk hB
  obtain ⟨τ, hτ, hut⟩ := Metric.mem_uniformity_dist.mp
    (h.uniformContinuousAt_of_continuousAt F (fun _ _ => hF.continuousAt)
      (Metric.dist_mem_uniformity hε))
  have idt : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t : Tendsto (fun δ => √R * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := √R)).mul idt
  obtain ⟨δ, hδ, hδ', hδ'', hδ'''⟩ : ∃ δ > 0, δ < τ ∧ √R * δ < τ ∧
      √(E + ε) * (√R * δ) < ε := by
    have u := (tendsto_const_nhds (x := √(E + ε))).mul t
    rw [mul_zero] at u
    have p : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (p.and ((idt.eventually (gt_mem_nhds hτ)).and
      ((t.eventually (gt_mem_nhds hτ)).and (u.eventually (gt_mem_nhds hε))))).exists
  refine ⟨δ, hδ, hδ'''.le, ?_⟩
  intro x hx y hxy
  have d : dist ((0:ℝ), x) (δ, y) < τ := by
    simpa [Prod.dist_eq, abs_of_pos hδ] using And.intro hδ' (hxy.trans_lt hδ'')
  have g : dist (F (0,x)) (F (δ,y)) < ε := hut d ⟨rfl, hx⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at g
  exact ⟨g.1.le, by linarith only [show -ε < B 0 x - B δ y from g.2.1, hE x hx]⟩

private lemma approximants {s : Set X} (hc : IsCompact s) (cv : Covered A s)
    {W : X → H} (hW : Continuous W)
    {B : ℝ → X → ℝ} (hB : Continuous (uncurry B))
    (hs : ∀ C ∈ A, C.Secant W B)
    {E ε : ℝ} (hε : 0 < ε) (hE : ∀ x ∈ s, B 0 x ≤ E)
    {n} (L : H →ₗ[ℝ] Fin n → ℝ) (hL : ∀ z, ∑ i, L z i ^ 2 ≤ ‖z‖ ^ 2) :
    ∃ P : Set (Set X), P.Finite ∧ (∀ x ∈ s, ∃ p ∈ P, x ∈ p) ∧
      ∃ g : Fin n → X → ℝ, ∀ p ∈ P, IsClosed p ∧
        (∀ x ∈ p, x ∈ s → ∀ i, dist (L (W x) i) (g i x) ≤ 2*ε) ∧
        ∃ K : Fin n → ℝ, (∀ i, 0 ≤ K i) ∧ ∑ i, K i ^ 2 ≤ E+ε ∧
          ∀ i, ∀ x ∈ p, ∀ y ∈ p, dist (g i x) (g i y) ≤ K i * dist x y := by
  obtain ⟨δ, hδ, sm, close⟩ := tube (R := R) hc hW hB hε hE
  obtain ⟨P, pf, pc, prop⟩ := refine_cover cv hδ
  let w i x := L (W x) i
  refine ⟨P, pf, pc, fun i => pl round δ (w i), ?_⟩

  intro p hp
  obtain ⟨⟨z, zs, zp⟩, C, hC, k, rfl, hk⟩ := prop p hp
  let K i := √(C.energy δ k (w i))
  have n0 := C.node_mem δ k 0
  have e : ∑ i, K i ^ 2 ≤ E + ε := by
    simp only [K, Real.sq_sqrt (C.energy_nonneg ..)]
    exact (sum_row_le W L hL).trans ((hs C hC δ hδ k hk).trans
      (close z zs _ (dist_le hδ hk zp n0)).2)
  refine ⟨(compact hδ hk).isClosed, ?_, K, fun i => Real.sqrt_nonneg _, e,
    fun i x hx y hy => lipschitz_pl hδ hk _ hx hy⟩
  intro x xp xs i
  let y := C.node δ k 0
  have d := dist_le hδ hk xp n0
  calc
    _ ≤ dist (w i x) (w i y) + dist (pl round δ (w i) x) (pl round δ (w i) y) := by
        rw [show y = C.node δ k 0 from rfl, pl_node hδ hk]
        exact dist_triangle_right _ _ _
    _ ≤ ε + ε := add_le_add ?_ ?_
    _ = _ := by ring
  · refine le_trans ?_ (close x xs _ d).1
    apply le_of_sq_le_sq _ dist_nonneg
    rw [Real.dist_eq, sq_abs, dist_eq_norm]
    have a := (Finset.single_le_sum (f := fun j => L (W x - W y) j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hL _)
    simpa [w] using a
  · have ki : K i ≤ √(E+ε) := Real.le_sqrt_of_sq_le
      ((Finset.single_le_sum (f := fun j => K j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans e)
    exact (lipschitz_pl hδ hk _ xp n0).trans
      ((mul_le_mul ki d dist_nonneg (Real.sqrt_nonneg _)).trans sm)

/-- The passage to box estimates. -/
lemma width_bound {W : X → H} (hW : Continuous W)
    {B : ℝ → X → ℝ} (hB : Continuous (uncurry B))
    (hs : ∀ C ∈ A, C.Secant W B)
    {n} (u : (Fin n → ℝ) → X) (hu : Continuous u)
    (cv : Covered A (u '' cube n))
    {E} (hE : ∀ p, InCube p → B 0 (u p) ≤ E)
    {s : ℝ} (s0 : 0 ≤ s)
    (lip : ∀ i p t t', InCube (update p i t) → InCube (update p i t') →
      dist (u (update p i t)) (u (update p i t')) ≤ s * dist t t')
    (L : H →ₗ[ℝ] Fin n → ℝ) (hL : ∀ z, ∑ i, L z i ^ 2 ≤ ‖z‖ ^ 2)
    (c : Fin n → ℝ) (c0 : ∀ i, 0 ≤ c i)
    (hf : ∀ i, c i ≠ 0 → ∀ p, InCube p →
      c i ≤ L (W (u (update p i 1)) - W (u (update p i 0))) i) :
    ∑ i, c i ^ 2 ≤ s ^ 2 * E := by
  suffices a : ∀ ε > 0,
      ∑ i, (max (c i - 4*ε) 0) ^ 2 ≤ s ^ 2 * (E + ε) by
    have l : Continuous fun ε => ∑ i, (max (c i - 4*ε) 0) ^ 2 := by fun_prop
    have r : Continuous fun ε => s ^ 2 * (E + ε) := by fun_prop
    have t := le_of_tendsto_of_tendsto
      (l.continuousWithinAt (x := 0) (s := Ioi 0)) r.continuousWithinAt
      (eventually_nhdsWithin_of_forall a)
    simpa [max_eq_left (c0 _)] using t
  intro ε hε
  obtain ⟨P, pf, pc, g, props⟩ := approximants ((compact_cube n).image hu) cv hW hB hs hε
    (E := E) (by rintro _ ⟨p,hp,rfl⟩; exact hE p hp) L hL
  let := pf.fintype
  let Q (p : P) := cube n ∩ u ⁻¹' p.1
  have cov : ⋃ p, Q p = cube n := by
    refine le_antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro x hx
    obtain ⟨p, hp, hxp⟩ := pc (u x) ⟨_,hx,rfl⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx, hxp⟩
  have cl (p : P) : IsClosed (Q p) :=
    (compact_cube n).isClosed.inter ((props p p.2).1.preimage hu)
  refine face_bound Q cl cov (fun i => g i ∘ u) ?_ _ (fun _ => le_max_right ..) ?_ _ ?_
  · intro i
    rw [← cov]
    apply (locallyFinite_of_finite Q).continuousOn_iUnion cl
    intro p
    obtain ⟨K, k0, _, lk⟩ := (props p p.2).2.2
    have c : LipschitzOnWith ⟨K i, k0 i⟩ (g i) p :=
      lipschitzOnWith_iff_dist_le_mul.mpr (lk i)
    exact c.continuousOn.comp hu.continuousOn (fun _ hx => hx.2)
  · intro i hi x hx
    have ci : c i ≠ 0 := by
      intro e
      apply hi
      rw [e, max_eq_right (by linarith)]
    rw [max_eq_left (le_of_not_gt fun h => hi (max_eq_right h.le))]
    have err y (hy : InCube y) :
        |L (W (u y)) i - g i (u y)| ≤ 2*ε := by
      obtain ⟨p, hp, hyp⟩ := pc (u y) ⟨_,hy,rfl⟩
      simpa only [Real.dist_eq] using (props p hp).2.1 _ hyp ⟨_,hy,rfl⟩ i
    have hi' := hf i ci x hx
    rw [map_sub, Pi.sub_apply] at hi'
    simp only [Function.comp_apply]
    linarith only [hi',
      (abs_le.mp (err (update x i 0) (hx.update i ⟨le_rfl,zero_le_one⟩))).1,
      (abs_le.mp (err (update x i 1) (hx.update i ⟨zero_le_one,le_rfl⟩))).2]
  · intro p
    obtain ⟨K,k0,e,lk⟩ := (props p p.2).2.2
    refine ⟨fun i => K i * s, fun i => mul_nonneg (k0 i) s0, ?_, ?_⟩
    · simp_rw [mul_pow, ← Finset.sum_mul]
      rw [mul_comm _ (s ^ 2)]
      exact mul_le_mul_of_nonneg_left e (sq_nonneg _)
    · intro i y t t' ht ht'
      rw [mul_assoc]
      exact (lk i _ ht.2 _ ht'.2).trans
        (mul_le_mul_of_nonneg_left (lip i y t t' ht.1 ht'.1) (k0 i))

end OAI.NumberTheory.Langlands.BlochKato.HS.Chamber
