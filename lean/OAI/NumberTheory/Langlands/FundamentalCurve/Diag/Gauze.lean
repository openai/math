module

public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Triple
public import Mathlib.MeasureTheory.Function.SimpleFunc
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Spectral averaging in wire systems (for P4 Twilight): finite masks

Given a compact group action and projection-valued spectator, we can
average points of the lattice into invariant points with one more register
*as a rank-scaled lattice homomorphism*. Intuition: if the spectator has
a basis permuted regularly by the group, take direct sum of the translates,
placing each translate at the corresponding basis point in the spectator.
Here the 'basis' can be a continuous spectrum instead of discrete. We don't
need to assume measure properties, just finite additivity on Borel sets:
we approximate the desired average by finite direct sums corresponding to
finer and finer Borel partitions. Equivalent pictures agree in the limit as
a consequence of a simple rank bound for overlap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diag

open scoped Ac
open Set MeasureTheory WireSys

variable {N : Ac} [Tensor N] {S : WireSys N} {X Y V : N}
  {G : Type} [Group G] [MeasurableSpace G]

/-- A finitely additive equivariant projection-valued spectator over G. -/
structure Gauze (a : S.RightAct G) (V : N) where
  positive : 0 < S.mass V
  cell : Set G → S.pred V
  empty : cell ∅ = ⊥
  full : cell univ = ⊤
  join {s t} : MeasurableSet s → MeasurableSet t → cell (s ∪ t) = cell s ⊔ cell t
  meet {s t} : MeasurableSet s → MeasurableSet t → cell (s ∩ t) = cell s ⊓ cell t
  shift {s} (g) : MeasurableSet s → a.act g (cell ((· * g) ⁻¹' s)) = cell s

namespace Gauze

variable {a : S.RightAct G} (P : Gauze a V)


theorem mono {s t} (ms : MeasurableSet s) (mt : MeasurableSet t) (h : s ⊆ t) :
    P.cell s ≤ P.cell t :=
  inf_eq_left.mp (by rw [← P.meet ms mt, inter_eq_self_of_subset_left h])

variable {I : Type}

/-- Simultaneously certifies bounds with a constant scale target,
by rank summation; combine weights and piece ranks. -/
theorem add {f : SimpleFunc G I} (q : I → S.pred (X ⊗ₒ V))
    (h : ∀ i, q i ≤ S.ten.lcyl X (P.cell (f ⁻¹' {i}))) :
    (∑ i ∈ f.range, rk (P.cell (f ⁻¹' {i}))) = S.mass V ∧
    rk (f.range.sup q) = ∑ i ∈ f.range, rk (q i) := by
  classical
  suffices ∀ s : Finset I, (∑ i ∈ s, rk (P.cell (f ⁻¹' {i}))) = rk (P.cell (f ⁻¹' ↑s)) ∧
      rk (s.sup q) = ∑ i ∈ s, rk (q i) by
    simpa [P.full, S.rk_top] using this f.range
  intro s
  induction s using Finset.induction_on with
  | empty => simp [P.empty]
  | @insert i s hi ih =>
    have dis : P.cell (f ⁻¹' {i}) ⊓ P.cell (f ⁻¹' ↑s) = ⊥ := by
      rw [← P.meet (f.measurableSet_fiber _) (f.measurableSet_preimage _), ← preimage_inter]
      simp [hi, P.empty]

    constructor
    · rw [Finset.sum_insert hi, ih.1, ← rk_sup_add_rk_inf, dis, RankPP.rk_bot, add_zero,
        Finset.coe_insert, ← singleton_union, preimage_union,
        P.join (f.measurableSet_fiber _) (f.measurableSet_preimage _)]
    · have le : s.sup q ≤ S.ten.lcyl X (P.cell (f ⁻¹' ↑s)) := by
        refine Finset.sup_le fun j hj => (h j).trans (S.ten.lcyl_mono _ ?_)
        exact P.mono (f.measurableSet_fiber _) (f.measurableSet_preimage _)
          (preimage_mono (singleton_subset_iff.mpr hj))
      have dis' : q i ⊓ s.sup q = ⊥ := bot_unique <| (inf_le_inf (h i) le).trans
        (by rw [← S.ten.lcyl_inf, dis, S.ten.lcyl_bot])
      rw [Finset.sup_insert, Finset.sum_insert hi, ← ih.2,
        ← rk_sup_add_rk_inf, dis', RankPP.rk_bot, add_zero]

/-- The finite approximation to the average. -/
def mix (f : SimpleFunc G G) (p : S.pred X) :=
  f.range.sup fun g => S.ten.rect (a.act g p) (P.cell (f ⁻¹' {g}))

theorem piece {f : SimpleFunc G G} (p : S.pred X)
    (x : G) {s} (ms : MeasurableSet s) (h : s ⊆ f ⁻¹' {f x}) :
    S.ten.rect (a.act (f x) p) (P.cell s) ≤ P.mix f p :=
  (S.ten.rect_mono le_rfl (P.mono ms (f.measurableSet_fiber _) h)).trans
    (Finset.le_sup (f := fun g => S.ten.rect (a.act g p) (P.cell (f ⁻¹' {g}))) (by simp))


variable [S.Independent] (f : SimpleFunc G G)

theorem mix_rank (p : S.pred X) :
    rk (P.mix f p) = S.mass V * rk p := by
  obtain ⟨w,r⟩ := P.add (fun g => S.ten.rect (a.act g p) (P.cell (f ⁻¹' {g})))
    (fun _ => S.ten.rect_le_lcyl ..)
  rw [mix, r, mul_comm, ← w, Finset.mul_sum]
  simp only [S.rk_rect, Emb.rk_app]

private theorem sup_rect (p q : S.pred X) (c : S.pred Y) :
    S.ten.rect (p ⊔ q) c = S.ten.rect p c ⊔ S.ten.rect q c := by
  symm
  refine eq_of_le_of_rk_ge
    (sup_le (S.ten.rect_mono le_sup_left le_rfl) (S.ten.rect_mono le_sup_right le_rfl)) ?_
  have e := rk_sup_add_rk_inf (S.ten.rect p c) (S.ten.rect q c)
  rw [← S.ten.inf_rect] at e
  simp only [S.rk_rect] at e ⊢
  rw [← add_mul, ← rk_sup_add_rk_inf _ _, add_mul] at e
  exact (add_right_cancel e).symm.le

theorem mix_sup (p q : S.pred X) :
    P.mix f (p ⊔ q) = P.mix f p ⊔ P.mix f q := by
  simp only [mix, RawPP.Hom.app_sup, sup_rect]
  refine eq_of_forall_ge_iff (fun u => ?_)
  simp only [Finset.sup_le_iff, sup_le_iff, forall_and]

theorem mix_fixed {p : S.pred X} (hp : ∀ g, a.act g p = p) :
    P.mix f p = S.ten.cyl V p := by
  refine eq_of_le_of_rk_ge (Finset.sup_le ?_) ?_
  · intro g _
    rw [hp]; exact S.ten.rect_le_cyl ..
  · rw [P.mix_rank, S.rk_cyl, mul_comm]


omit [S.Independent] in
theorem mix_lcyl (X : N) (p : S.pred Y) :
    S.rankIso (tAssoc ..) (P.mix f (S.ten.lcyl X p)) = S.ten.lcyl X (P.mix f p) := by
  change _ = S.rankLCyl X (P.mix f p)
  rw [mix, mix, map_finset_sup, map_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Emb.app_lcyl, TensorPP.rect, map_inf]
  simp only [rankLCyl_apply, RankPP.rankIso_apply]
  rw [TensorPP.assoc_lcyl, TensorPP.lcyl_cyl_eq]; rfl

theorem overlap {f : SimpleFunc G I} (p : I → S.pred X) {c : ℝ}
    {u : S.pred (X ⊗ₒ V)}
    (r : ∀ x, c ≤ rk (p (f x)))
    (h : ∀ x, S.ten.rect (p (f x)) (P.cell (f ⁻¹' {f x})) ≤ u) :
    S.mass V * c ≤ rk u := by
  obtain ⟨w,v⟩ := P.add (fun i => S.ten.rect (p i) (P.cell (f ⁻¹' {i})))
    (fun _ => S.ten.rect_le_lcyl ..)
  refine le_trans ?_ (rk_mono <| show f.range.sup (fun i =>
      S.ten.rect (p i) (P.cell (f ⁻¹' {i}))) ≤ u from Finset.sup_le fun i hi => by
    obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp hi
    exact h x)
  rw [← w, mul_comm, Finset.mul_sum,v]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨x,rfl⟩ := SimpleFunc.mem_range.mp hi
  rw [S.rk_rect]
  exact mul_le_mul_of_nonneg_right (r x) (S.rk_nonneg _)

/-- Compare approximations on a common refinement of the two finite
partitions (one approximation optionally shifted). -/
theorem mix_dist [MeasurableMul G] (g : SimpleFunc G G)
    (h : G) (p : S.pred X) {ε : ℝ}
    (near : ∀ x, dist (a.act (f x) p) (a.act (g (x * h⁻¹) * h) p) ≤ ε) :
    dist (P.mix f p) (a.act h (P.mix g p)) ≤ S.mass V * ε := by
  let k := f.pair (g.comp (· * h⁻¹) (measurable_mul_const _))
  let w (i : G × G) := a.act i.1 p ⊓ a.act (i.2 * h) p
  suffices S.mass V * (rk p - ε / 2) ≤ rk (P.mix f p ⊓ a.act h (P.mix g p)) by
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm (a.act h _), Emb.rk_app, mix_rank, mix_rank]
    linarith
  refine P.overlap (f := k) w (fun x => ?_) (fun x => ?_)
  · have b := near x
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm (a.act (g _ * h) _), Emb.rk_app,
      Emb.rk_app] at b
    change _ ≤ rk (a.act (f x) p ⊓ a.act (g (x * h⁻¹) * h) p)
    linarith
  have m := k.measurableSet_fiber (k x)
  unfold w; rw [S.ten.inf_rect]
  apply inf_le_inf
  · exact P.piece p x m fun y hy => congrArg Prod.fst (show k y = k x from hy)
  rw [a.act_mul_app, ← P.shift h m, ← Emb.app_rect]
  rw [← inf_eq_left, ← RawPP.Hom.app_inf]
  congr 1; rw [inf_eq_left]
  refine P.piece p (x * h⁻¹) ((measurable_mul_const h) m) ?_
  intro y hy
  have b : g (y * h * h⁻¹) = g (x * h⁻¹) :=
    congrArg Prod.snd (show k (y * h) = k x from hy)
  rw [mul_inv_cancel_right] at b
  exact b

end Gauze
end OAI.NumberTheory.Langlands.FundamentalCurve.Diag
