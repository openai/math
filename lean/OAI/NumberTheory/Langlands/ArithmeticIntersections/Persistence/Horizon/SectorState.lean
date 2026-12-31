module

public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.Sector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Export
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.LMS.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorResMetric
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.EntropySplit

/-! # Sector decomposition of integrated state spaces

Interpret a sector's states as restrictions, a subset in that
sector's arithmetic spaces. Distances use the component arithmetic
metric; on the grouped spaces the metric is the weighted product
by `GroupSystemLaw.dist_sq`. Here we make explicit **onto**
(both integrated and regular) and locality of operations. Also
split projection truly projects after restriction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
open Arith EN _root_.Filter _root_.Topology _root_.MeasureTheory

section
variable {K : LabelKit} {R : Arith} [HaveSys] {u v : R.Place}
    {F : Regs K.groupoid R} (D : Horizon u F) {A B : Lab K}

def part (v : R.Place) (x : State D.loc A) : v.system (F.row A) :=
  u.res v (D.rep x)

namespace Valid
variable [GroupingEval R] [SystemGrouping R]
    {D} (h : D.Valid) (g : v.SectorOf u)
include h g

lemma sector_layers (x : State D.loc A) :
    ∀ᵐ e ∂v.law, v.sections.rep (D.part v x) e =
      g.port e (D.image (e.expand u) (D.layer (e.expand u) x)) := by
  filter_upwards [g.port_rep_ae (D.rep x),g.ae_expand (h.layer_rep x)] with e a b
  exact a.symm.trans (congrArg _ b)

lemma eq_sector_iff (x y : State D.loc A) :
    D.part v x = D.part v y ↔
      ∀ᵐ e ∂v.law, D.layer (e.expand u) x = D.layer (e.expand u) y := by
  rw [v.sections.eq_iff_rep]
  apply eventually_congr
  filter_upwards [h.sector_layers g x, h.sector_layers g y] with e a b
  rw [a,b, ← dist_eq_zero, LMS.Embedding.dist_map, dist_eq_zero, Print.inj]

lemma dist_sector (x y : State D.loc A) :
    LMS.Average v.law (dist (D.part v x) (D.part v y) ^ 2)
      (fun e => dist (D.layer (e.expand u) x) (D.layer (e.expand u) y) ^ 2) := by
  have a : (fun e => dist (v.sections.rep (D.part v x) e)
      (v.sections.rep (D.part v y) e) ^ 2) =ᵐ[v.law]
      (fun e => dist (D.layer (e.expand u) x) (D.layer (e.expand u) y) ^ 2) := by
    filter_upwards [h.sector_layers g x, h.sector_layers g y] with e a b
    simp [a,b, LMS.Embedding.dist_map, Print.dist_eq]
  exact ⟨(v.sections.integrable_dist_sq ..).congr a,
    (integral_congr_ae a).symm.trans (v.sections.integral_dist_sq ..)⟩

lemma split_sector (x : State D.loc (A.prod B)) (y : State D.loc A) (z : State D.loc B) :
    dist (D.part v x) (D.part v (splitProj x)) ^ 2 +
        dist (D.part v (splitProj x)) (D.part v (y ⊗ₑ z)) ^ 2 ≤
      dist (D.part v x) (D.part v (y ⊗ₑ z)) ^ 2 := by
  have b := (h.dist_sector g x (splitProj x)).add (h.dist_sector g (splitProj x) (y ⊗ₑ z))
  apply b.le (h.dist_sector g ..)
  filter_upwards [g.ae_expand (h.layer_tens (split x).1 (split x).2),
      g.ae_expand (h.layer_split x), g.ae_expand (h.layer_tens y z)] with e a b c
  have a₁ := congrArg Prod.fst b
  have a₂ := congrArg Prod.snd b
  dsimp only at a₁ a₂
  unfold splitProj
  rw [a, ← a₁, ← a₂, c]
  exact splitProj_obtuse _ (isSplit_tens ..)

end Valid
end

namespace Valid
variable {K : LabelKit} {B : Base} [B.Regular] [HaveSys]
    [Grouping B.R] [GroupingEval B.R] [SystemGrouping B.R]
    {F : Regs K.groupoid B.R} {p : Nat.Primes}
    {D : Horizon (B.prime p) F} (h : D.Valid) (paste : D.Paste)
    (L : LField) {A : Lab K}

abbrev piece (B : Base) (p : Nat.Primes) (L : LField) (i : AbovePrime L p) :=
  B.place L (.finite i.val)

include h paste

lemma onto_regular (x : AbovePrime L p → State D.loc A)
    (hx : ∀ i, D.reg (x i)) :
    ∃ y, D.reg y ∧ ∀ i,
      D.part (piece B p L i) y = D.part (piece B p L i) (x i) := by
  classical
  obtain ⟨y,hy,hy'⟩ := paste L (fun v =>
      if hv : v.p = p then x ⟨v,hv⟩ else (0 : State D.loc A)) (by
        intro v; split; exact hx _; exact h.good.reg_zero A)
  refine ⟨y,hy,?_⟩
  intro i
  have g := (B.groups_prime L p).sector i
  apply (h.eq_sector_iff g ..).mpr
  exact Eventually.of_forall fun e => by
    rw [h.layer hy, h.layer (hx i), hy',
      B.sector_eq_iff.mpr (g.eval.picks_expand e), dite_eq_left i.2]

lemma onto (x : AbovePrime L p → State D.loc A) :
    ∃ y, ∀ i, D.part (piece B p L i) y = D.part (piece B p L i) (x i) := by
  have g := B.groups_prime L p
  let : Finite (AbovePrime L p) := g.finite
  let := Fintype.ofFinite (AbovePrime L p)
  choose z hz zlim using fun i => mem_closure_iff_seq_limit.mp (h.good.dense_reg A (x i))
  choose y _ hy using fun n => h.onto_regular paste L (fun i => z i n) (fun i => hz i n)
  obtain ⟨f,hf⟩ := g.system.onto (F.row A) (fun i => D.part _ (x i))
  have t : Tendsto (fun n => D.rep (y n)) atTop (𝓝 f) := by
    have t₁ i : Tendsto (fun n => (piece B p L i).weight *
        dist (D.part (piece B p L i) (y n)) ((B.prime p).res (piece B p L i) f) ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hy, hf]
      have := ((g.sector i).continuous_res.tendsto (D.rep (x i))).comp
        (((D.rep.continuous A).tendsto _).comp (zlim i))
      apply ((this.dist tendsto_const_nhds).pow 2).const_mul _ |>.mono_right
      simp [part]
    have t₂ : Tendsto (fun n => dist (D.rep (y n)) f ^ 2) atTop (𝓝 0) := by
      have tg := tendsto_finsetSum Finset.univ (fun i _ => t₁ i)
      rw [Finset.sum_const_zero] at tg
      refine tg.congr (fun n => (g.system.dist_sq (D.rep (y n)) f).symm.trans ?_)
      simp
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.sqrt_sq dist_nonneg] using t₂.sqrt
  obtain ⟨y,rfl⟩ := (D.rep.closed A).mem_of_tendsto t (Eventually.of_forall fun n => ⟨y n,rfl⟩)
  exact ⟨y,hf⟩

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon
