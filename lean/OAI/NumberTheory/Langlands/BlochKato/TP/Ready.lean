module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

section Decay
/-! Iterating decline and reflecting horizontality. -/

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {x y : ℕ} {e : C.Edge x y}
  {u : C.Stream x} {v : C.Stream y} {r : ℝ≥0}

theorem costGear_back (hu : u ∈ (C.tune x).ball r) (hv : v ∈ (C.tune y).ball r)
    {j k : ℕ} (le : k ≤ j) (h : ∀ i ≥ k, C.DeclineAt e r i) :
    C.costGear e u v k ≤ C.costGear e u v j + debit k * 2 := by
  induction le using Nat.decreasingInduction with
  | self => exact le_self_add
  | of_succ k _ ih =>
    specialize ih (fun i hi => h i ((Nat.le_succ _).trans hi))
    rw [debit_succ] at ih
    rw [mul_two,← add_assoc]
    refine E.payBind ih fun m hm => ?_
    simp only [mul_smul]
    exact h k le_rfl _ ((C.tune x).stable _ m hu) _ ((C.tune y).stable _ m hv) hm

theorem costGear_decay {k} (h : ∀ j ≥ k, C.DeclineAt e r j)
    (hu : u ∈ (C.tune x).ball r) (hv : v ∈ (C.tune y).ball r)
    (a : C.Horizontal e u v) :
    C.costGear e u v k ≤ debit k * 2 := by
  rw [← zero_add (debit k * 2)]
  refine ge_of_tendsto (Tendsto.add a tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop k] with j hj using C.costGear_back hu hv hj h

theorem horizontal_reflect (h : C.Decline e)
    (hu : u ∈ (C.tune x).tame) (hv : v ∈ (C.tune y).tame)
    (a : E.cost {m | C.Horizontal e (m • u) (m • v)} = 0) :
    C.Horizontal e u v := by
  refine ENNReal.tendsto_nhds_zero.mpr fun c hc => ?_
  have cp := ENNReal.half_pos hc.ne'
  have cpp := ENNReal.half_pos cp.ne'
  obtain ⟨p,hp⟩ := hu _ cpp
  obtain ⟨q,hq⟩ := hv _ cpp
  let r := p ⊔ q
  have b : E.cost {m | m • u ∈ (C.tune x).ball r ∧ m • v ∈ (C.tune y).ball r} ≤ c/2 := by
    rw [← ENNReal.add_halves (c/2)]
    exact E.payBoth hp hq fun _ l t =>
      ⟨(C.tune x).mono le_sup_left l, (C.tune y).mono le_sup_right t⟩
  have d : E.cost {m | C.Horizontal e (m • u) (m • v) ∧
      m • u ∈ (C.tune x).ball r ∧ m • v ∈ (C.tune y).ball r} ≤ c/2 := by
    rw [← zero_add (c/2)]
    exact E.payBoth a.le b fun _ => And.intro
  filter_upwards [eventually_forall_ge_atTop.mpr (h r),
    ENNReal.tendsto_nhds_zero.mp debit_double _ cp] with k hk hd
  rw [← ENNReal.add_halves c]
  refine E.payBind d fun m hm => ?_
  simp only [mul_smul]
  exact (C.costGear_decay hk hm.2.1 hm.2.2 hm.1).trans hd

end Concerto

end Decay

section Header
/-! Countable hulls recover compactness of horizontal tests. -/

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

/-- If a sequence of compact tests is Cauchy in cost
in one direction, its limsup is compact at the level
of cost convergence. -/
theorem Point.Stone.compact_limsup {E : Point} {X : Type} [MulAction E.M X]
    (xs : E.Stone X) (U : ℕ → Set X)
    (c : ℕ → ℝ≥0∞) (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, E.Compact (U i) ∧ ∀ j ≥ i, E.h (U j) (U i) ≤ c i) :
    E.Compact {x : X | Tendsto (fun i => E.cost {m | m • x ∈ U i}) atTop (𝓝 0)} := by
  let V (i : ℕ) := E.hull (⋃ j : Ici i, U j)
  have cp (i) : E.Compact (V i) := xs.compact_hull _
  suffices {x : X | Tendsto (fun i => E.cost {m | m • x ∈ U i}) atTop (𝓝 0)} =
      ⋂ i, V i by
    rw [this]
    exact xs.iInter cp
  ext x
  simp only [mem_ofPred,mem_iInter]
  constructor
  · intro t i
    refine E.valid.reflect xs (cp i) (le_zero_iff.mp ?_)
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop i] with j hj
    exact E.valid.anti fun _ hm => E.subset_hull _ <| mem_iUnion.mpr ⟨⟨j,hj⟩,hm⟩
  · intro hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_forall_ge_atTop.mpr h] with i hi
    have ci : E.h (V i) (U i) ≤ c i := by
      unfold V
      rw [xs.h_hull_iUnion (fun j : Ici i => (hi j j.2).1) (hi i le_rfl).1]
      exact iSup_le fun j => (hi i le_rfl).2 _ j.2
    exact E.h_le.mp ci _ (hx i)

namespace Concerto

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {x y : ℕ} {e : C.Edge x y}

/-- Any bounded domain in a Stone set with compact membership
and equivariant stream coordinates. -/
theorem horizontal_compact (fr : C.Framed e) (dec : C.Decline e)
    {Z : Type} [MulAction E.M Z] (zs : E.Stone Z)
    {p : Z → C.Stream x} {q : Z → C.Stream y}
    (pe : E.Equivar p) (qe : E.Equivar q)
    {D : Set Z} (dc : E.Compact D) (r : ℝ≥0)
    (pb : MapsTo p D ((C.tune x).ball r))
    (qb : MapsTo q D ((C.tune y).ball r)) :
    E.Compact (D ∩ {z | C.Horizontal e (p z) (q z)}) := by
  let pair (i) (z) := (p z i, q z (C.lag e i))
  let U (i) := D ∩ (pair i ⁻¹' C.gear e i)
  have cost (i) {z} (hz : z ∈ D) :
      E.cost {m | m • z ∈ U i} = C.costGear e (p z) (q z) i := by
    unfold costGear
    congr 1
    ext m
    simp only [mem_ofPred, U, mem_inter_iff, dc.stable m hz, true_and, mem_preimage, pair, pe m, qe m]
    rfl
  have uc : ∀ᶠ i in atTop, E.Compact (U i) := by
    filter_upwards [fr] with i hi
    let B := (C.voice x i).ball (w i * r) ×ˢ
             (C.voice y (C.lag e i)).ball (w (C.lag e i) * r)
    have eq : U i = D ∩ (pair i ⁻¹' (C.gear e i ∩ B)) := by
      exact Subset.antisymm
        (fun z hz => ⟨hz.1,hz.2,(pb hz.1).1 i,(qb hz.1).1 _⟩)
        (fun z hz => ⟨hz.1,hz.2.1⟩)
    rw [eq]
    have ee : E.Equivar (pair i) := by
      intro m z
      simp only [pair,pe m,qe m]
      rfl
    exact zs.inter dc <| zs.preimage
      ((C.voice x i).stone.prod (C.voice y _).stone) ee (hi _ _)
  have eq : D ∩ {z | C.Horizontal e (p z) (q z)} =
      D ∩ {z | Tendsto (fun i => E.cost {m | m • z ∈ U i}) atTop (𝓝 0)} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred]
    apply and_congr_right
    intro hz
    simp_rw [cost _ hz]
    rfl
  rw [eq]
  apply zs.inter dc
  refine zs.compact_limsup U _ debit_double ?_
  filter_upwards [eventually_forall_ge_atTop.mpr uc,
                  eventually_forall_ge_atTop.mpr (dec r)] with i hi hd
  refine ⟨hi i le_rfl,fun j hj => ?_⟩
  refine E.h_le.mpr fun z hz => ?_
  rw [cost _ hz.1]
  refine (C.costGear_back (pb hz.1) (qb hz.1) hj hd).trans ?_
  nth_rw 2 [← zero_add (debit i * 2)]
  apply add_le_add_left
  rw [← cost _ hz.1]
  exact E.payFree fun m => (hi j hj).stable m hz

end Concerto

end Header

section Ready
/-! Admissible & Regular imply Ready. -/

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

theorem Point.Stone.inter_all {E : Point} {X : Type} [MulAction E.M X]
    (xs : E.Stone X) {D : Set X} (dc : E.Compact D)
    {ι : Sort*} {p : ι → X → Prop}
    (h : ∀ i, E.Compact (D ∩ {x | p i x})) :
    E.Compact (D ∩ {x | ∀ i, p i x}) := by
  convert xs.inter dc (xs.iInter h) using 1
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred]
  exact and_congr_right fun hx => forall_congr' fun _ => (and_iff_right hx).symm

namespace Concerto

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)
variable {S : Finset ℕ} {t : C.Test}

theorem ball_compact (h : C.Admissible S t) (r) :
    E.Compact (C.Ball S t r) := by
  have zs := C.stage.stone
  have dc := C.stage.compact r
  rw [Ball, show {z | C.Plays S t z} =
      {z : C.Score | ∀ x ∉ S, z x = 0} ∩
      {z | ∀ x ∈ S, ∀ y ∈ S, ∀ e ∈ t x y, C.Horizontal e (z x) (z y)} from rfl]
  rw [inter_left_comm]
  apply zs.inter
  · simp only [ofPred_forall]
    refine zs.iInter fun x => zs.iInter fun _ => ?_
    exact zs.preimage (C.tune x).stone (f := fun z => z x) (fun _ _ => rfl) E.compact_zero
  refine zs.inter_all dc fun x => zs.inter_all dc fun hx =>
    zs.inter_all dc fun y => zs.inter_all dc fun hy =>
    zs.inter_all dc fun e => zs.inter_all dc fun he => ?_
  obtain ⟨fr,dec⟩ := h x hx y hy e he
  exact C.horizontal_compact fr dec zs (fun _ _ => rfl) (fun _ _ => rfl) dc r
    (fun _ hz => hz x) (fun _ hz => hz y)

theorem ready_of (h : C.Admissible S t) (g : C.Regular S t) : C.Ready S t where
  zero := g.zero
  sub hu hv pu pv := g.sub ⟨hu,pu⟩ ⟨hv,pv⟩
  desmul hn := g.desmul hn
  compact := C.ball_compact h
  move _ := C.plays_move
  reflect {z} zt hz := by
    constructor
    · intro x hx
      change z x ∈ ({0} : Set _)
      refine E.valid.reflect (C.tune x).stone E.compact_zero (le_zero_iff.mp ?_)
      exact E.payMono hz.le fun _ q => q.1 x hx
    · intro x hx y hy e he
      apply C.horizontal_reflect (h x hx y hy e he).2
        (C.stage_eval zt x) (C.stage_eval zt y)
      exact le_zero_iff.mp (E.payMono hz.le fun _ q => q.2 x hx y hy e he)

end Concerto

end Ready

end OAI.NumberTheory.Langlands.BlochKato.TP
