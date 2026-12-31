module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Paint
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tiles

A stock of integral endomorphisms can approximate identity by sums.
This permits testing ceilings on blocks and treating reassembly without L¹ losses.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile

open CategoryTheory.Langlands

open Filter Place
open scoped Ac _root_.Topology
variable {R : Arith} {X Y Z W : R.Bundle} {v : R.Place} [v.Central]

abbrev Endo (X : R.Bundle) := Mor X.inB X.inB

inductive Pile (P : Endo X → Prop) : Endo X → Prop
| zero : Pile P 0
| single {p} : P p → Pile P p
| add {p q} : Pile P p → Pile P q → Pile P (p+q)

def Stock (X : R.Bundle) (P : Endo X → Prop) : Prop :=
  ∀ ε > 0, ∃ p, Pile P p ∧ dist (aid _) (R.gen.map p) ≤ ε

variable {P : Endo X → Prop} {Q : Endo Y → Prop}

lemma Stock.of_one (h : P (aid _)) : Stock X P := by
  exact fun ε he => ⟨_, .single h, by simpa using he.le⟩

lemma Stock.mono {P' : Endo X → Prop} (h : Stock X P) (e : ∀ p, P p → P' p) :
    Stock X P' := by
  have k {p} (hp : Pile P p) : Pile P' p := by
    induction hp with
    | zero => exact .zero
    | single h => exact .single (e _ h)
    | add _ _ a b => exact .add a b
  exact fun ε he => (h ε he).imp (fun _ hp => ⟨k hp.1,hp.2⟩)

lemma Pile.tensor {S : Endo (X.tensor Y) → Prop} {p q}
    (a : Pile P p) (b : Pile Q q)
    (h : ∀ p q, P p → Q q → S (p ⊗ₐ q)) : Pile S (p ⊗ₐ q) := by
  induction a with
  | zero => erw [zero_tMap]; exact .zero
  | add _ _ a b => erw [add_tMap]; exact .add a b
  | single hp =>
    induction b with
    | zero => erw [tMap_zero]; exact .zero
    | add _ _ a b => erw [tMap_add]; exact .add a b
    | single hq => exact .single (h _ _ hp hq)

lemma map_tensor (p : Endo X) (q : Endo Y) :
    R.gen.map (p ⊗ₐ q) = R.gen.map p ⊗ₐ R.gen.map q :=
  X.map_tensor Y X Y p q

lemma Stock.tensor {S : Endo (X.tensor Y) → Prop}
    (hp : Stock X P) (hq : Stock Y Q)
    (h : ∀ p q, P p → Q q → S (p ⊗ₐ q)) : Stock (X.tensor Y) S := by
  intro ε he
  obtain ⟨δ,hd,k⟩ := Paint.small Y.rank X.rank _ he
  obtain ⟨p,pa,pd⟩ := hp _ hd
  obtain ⟨q,qa,qd⟩ := hq _ hd
  refine ⟨_, pa.tensor qa h, ?_⟩
  let f := R.gen.map p
  let g := R.gen.map q
  suffices dist (aid _ ⊗ₐ aid _) (f ⊗ₐ g) ≤ ε by
    change dist _ (R.gen.map (p ⊗ₐ q)) ≤ _
    rw [map_tensor]
    rw [tMap_aid] at this
    exact this
  refine (dist_triangle _ (f ⊗ₐ aid _) _).trans ((add_le_add ?_ ?_).trans k)
  · rw [Mor.dist_eq, ← sub_tMap, rk_tensor_map, Length.rk_aid, mul_comm _ δ]
    exact mul_le_mul_of_nonneg_right pd (R.rank_nonneg _)
  · rw [Mor.dist_eq, ← tMap_sub, rk_tensor_map]
    exact mul_le_mul ((len R.G).rk_le_src f) qd ((len R.G).rk_nonneg _) (R.rank_nonneg _)

section
variable [Coherent R] {F : Score X.Cut} {G : Score Y.Cut} {f : Mor X.gen Y.gen} {t : ℝ}

private lemma generic_of_approx
    (h : ∀ ε > 0, ∃ g : Mor X.gen Y.gen, g.ScoreCost F G t ∧ dist f g ≤ ε) :
    f.ScoreCost F G t := by
  intro s
  refine gap_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add ?_) (gap_nonneg ..))
  intro ε he
  obtain ⟨g,a,b⟩ := h ε he
  rw [zero_add]
  exact ((gap_anti_right (a s) _).trans (Mor.gap_push_le_dist ..)).trans b

lemma Stock.generic_source (h : Stock _ P)
    (k : ∀ p, P p → (R.gen.map p ≫ₐ f).ScoreCost F G t) : f.ScoreCost F G t := by
  have e p (hp : Pile P p) : (R.gen.map p ≫ₐ f).ScoreCost F G t := by
    induction hp with
    | zero => simpa using Mor.zero_scoreCost F G t
    | single hp => exact k _ hp
    | add _ _ a b => rw [AF.map_add, Mor.add_seq]; exact a.add b
  refine generic_of_approx fun ε he => ?_
  obtain ⟨p,hp,hd⟩ := h _ he
  refine ⟨_,e p hp,?_⟩
  simpa using (Mor.dist_seq_left (aid _) (R.gen.map p) f).trans hd

set_option backward.isDefEq.respectTransparency.types false in
lemma Stock.generic_target (h : Stock _ Q)
    (k : ∀ p, Q p → (f ≫ₐ R.gen.map p).ScoreCost F G t) : f.ScoreCost F G t := by
  have e p (hp : Pile Q p) : (f ≫ₐ R.gen.map p).ScoreCost F G t := by
    induction hp with
    | zero => simpa using Mor.zero_scoreCost F G t
    | single hp => exact k _ hp
    | add _ _ a b => rw [AF.map_add, Mor.seq_add]; exact a.add b
  refine generic_of_approx fun ε he => ?_
  obtain ⟨p,hp,hd⟩ := h _ he
  refine ⟨_,e p hp,?_⟩
  simpa using (Mor.dist_seq_right f (aid _) (R.gen.map p)).trans hd

end

private lemma factor (p : Endo X) :
    ∃ (D : v.L) (f : Mor (v.atL X.inB) D) (g : Mor D (v.atL X.inB)),
      f ≫ₐ g = v.atL.map p ∧ Bundle.rank (v.ofL D) = ‖R.gen.map p‖ := by
  let r : Mor X.obj X.obj := p
  let D : R.Bundle := X.sub r.range (R.gen.map p).range.incl (Sb.incl_monic _)
    ((X.fiber_range X r).trans (Sb.range_incl _).symm)
  let a : Mor X.inB D.inB := r.factor
  let b : Mor D.inB X.inB := r.range.incl
  exact ⟨_, v.atL.map a, v.atL.map b, (AF.map_seq ..).symm.trans
    (congrArg _ (show a ≫ₐ b = p from r.factor_incl)), rfl⟩

section
variable [LocalSingAPI R] {A : v.Paint X} {B : v.Paint Y} {e : v.Eval} {c t : ℝ}

omit [LocalSingAPI R] in
private lemma reassemble
    (h : Stock X P)
    (g : Endo X → ℝ → ℝ)
    (nul : ∀ t, g 0 t ≤ 0)
    (add : ∀ p q t, g (p+q) t ≤ g p t + g q t)
    (k : ∀ p, P p → g p t ≤ 0)
    (lip : ∀ p s, t ≤ s → g p t - g p s ≤ ‖R.gen.map p‖ * (s-t))
    (van : Tendsto (g (aid _)) atTop (𝓝 0))
    (dom : ∀ p, Pile P p → ∀ s, g (aid _ - p) (s+c) ≤ g (aid _) s) :
    g (aid _) t ≤ 0 := by
  have kp p (hp : Pile P p) : g p t ≤ 0 := by
    induction hp with
    | zero => exact nul _
    | single hp => exact k _ hp
    | add _ _ a b => exact (add ..).trans (add_nonpos a b)
  refine ge_of_tendsto van ?_
  filter_upwards [eventually_ge_atTop (t-c)] with s hs
  have hs' : t ≤ s+c := by linarith
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,hd,m⟩ := Paint.small (s+c-t) 0 ε he
  obtain ⟨p,hp,d⟩ := h _ hd
  let q := aid _ - p
  have de : ‖R.gen.map q‖ * (s+c-t) ≤ ε := by
    rw [zero_mul, add_zero, mul_comm] at m
    refine (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs')).trans m
    rw [show q = aid _ - p from rfl, AF.map_sub, AF.map_aid, ← dist_eq_norm]
    exact d
  have a := add q p t
  rw [show q+p = aid _ from sub_add_cancel ..] at a
  linarith only [kp p hp,a,lip q _ hs',dom p hp s,de]

private lemma residual (hA : A.Valid) (hc : 0 ≤ c)
    (pres : ∀ p, P p → A.call A e (v.atL.map p) c ≤ 0)
    (p : Endo X) (hp : Pile P p) :
    A.call A e (v.atL.map (aid _ - p)) c ≤ 0 := by
  rw [sub_eq_add_neg, AF.map_add, AF.map_neg, AF.map_aid]
  refine (hA.add hA ..).trans (add_nonpos ?_ ?_)
  · rw [hA.aid_call, max_eq_right (neg_nonpos.mpr hc), mul_zero]
  · rw [hA.neg hA]
    induction hp with
    | zero => rw [AF.map_zero, hA.zero hA]
    | single hp => exact pres _ hp
    | add _ _ a b => rw [AF.map_add]; exact (hA.add hA ..).trans (add_nonpos a b)

lemma Stock.local_source {f : Paint.Hom v X Y} (h : Stock _ P)
    (hA : A.Valid) (hB : B.Valid) (hc : 0 ≤ c)
    (pres : ∀ p, P p → A.call A e (v.atL.map p) c ≤ 0)
    (k : ∀ p, P p → A.call B e (v.atL.map p ≫ₐ f) t ≤ 0) :
    A.call B e f t ≤ 0 := by
  let g p := A.call B e (v.atL.map p ≫ₐ f)
  have one : g (aid _) = A.call B e f := by simp [g]
  rw [← one]
  refine reassemble (c := c) h g (fun t => ?_) (fun p q t => ?_) k
    (fun p s le => ?_) (one.symm ▸ (hA.shape hB e f).tendsto) (fun p hp s => ?_)
  · simp [g,hA.zero hB]
  · dsimp only [g]
    rw [AF.map_add, Mor.add_seq]
    exact hA.add hB ..
  · dsimp only [g]
    obtain ⟨D,a,b,ab,r⟩ := factor (v := v) p
    rw [← r, ← ab, Mor.seq_assoc]
    exact hA.interval hB e _ _ le
  · rw [one, add_comm]
    exact (hA.seq hA hB ..).trans (add_le_of_nonpos_left (residual hA hc pres p hp))

lemma Stock.local_target {f : Paint.Hom v X Y} (h : Stock _ Q)
    (hA : A.Valid) (hB : B.Valid) (hc : 0 ≤ c)
    (pres : ∀ p, Q p → B.call B e (v.atL.map p) c ≤ 0)
    (k : ∀ p, Q p → A.call B e (f ≫ₐ v.atL.map p) t ≤ 0) :
    A.call B e f t ≤ 0 := by
  let g p := A.call B e (f ≫ₐ v.atL.map p)
  have one : g (aid _) = A.call B e f := by simp [g]
  rw [← one]
  refine reassemble (c := c) h g (fun t => ?_) (fun p q t => ?_) k
    (fun p s le => ?_) (one.symm ▸ (hA.shape hB e f).tendsto) (fun p hp s => ?_)
  · simp [g,hA.zero hB]
  · dsimp only [g]
    rw [AF.map_add, Mor.seq_add]
    exact hA.add hB ..
  · dsimp only [g]
    obtain ⟨D,a,b,ab,r⟩ := factor (v := v) p
    rw [← r, ← ab, ← Mor.seq_assoc]
    exact hA.interval hB e _ _ le
  · rw [one]
    exact (hA.seq hB hB ..).trans (add_le_of_nonpos_right (residual hB hc pres p hp))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
