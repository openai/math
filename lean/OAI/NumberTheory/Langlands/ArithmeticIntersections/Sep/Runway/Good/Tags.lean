module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Runway.Bounds
public import OAI.NumberTheory.Langlands.Tensor.Average
import OAI.NumberTheory.Langlands.Tensor.Price.Branch

/-!
# Prices with tagged legs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor
open scoped Classical

namespace Runway

variable {F S : Type} [Field F] [PseudoMetricSpace S]

namespace Good

variable [ScoreAPI]
  {r : Runway S} {g : Price S F} {τ : Tariff F}
  (h : r.Good g τ) {J : ℝ}
  {R T C R' T' C' α β : Type}
  [Fintype R] [Fintype T] [Fintype C]
  [Fintype R'] [Fintype T'] [Fintype C']
  {x : Tri F R T C}

include h


open Filter
open scoped Topology

variable (D : Format S T) {I : Type} [Fintype I] [Nonempty I]

def span (r : Runway S) (g : Price S F) (τ : Tariff F) (J : ℝ) (D : Format S T) : ℝ :=
  g.width τ (insert (r.far J) (insert r.center D.support))

omit [ScoreAPI] in
lemma gap : g.gap τ (r.far J) r.center = |J| := by
  rw [h.law.gap_eq, center, h.iso.dist_eq, Real.dist_eq, sub_zero]

lemma branch (hx : x.Sound)
    (i : R → I) (j : C → I) (f : I → ℝ)
    (tag : ∀ r t c, x.mat (r,t) c ≠ 0 → i r = j c)
    (cost : ∀ k, g.score (r.fmt J D) ({z | i z.1 = k}.indicator x.entries)
      x.scores = ↑(f k)) :
    r.priced g D x J ≤ softReal (span r g τ J D) f ∧
    softReal (span r g τ J D) f ≤ r.priced g D x J +
      (span r g τ J D - |J|) * Real.log (Fintype.card I) := by
  have v := h.law.toLaw.score_branch h.na
    (s := {r.far J,r.center}) (t := insert (r.far J) (insert r.center D.support))
    (by simp) (by intro; simp; tauto) ?_
    x.entries (r.scores_local J D x) (fun z => i z.1) ?_
  · simpa [-WithBot.coe_mul,h.priced D hx,cost,← coe_softReal,← Price.gap_def,h.gap,← WithBot.coe_add,
      span] using v
  · intro z hz a b
    simp at hz
    simpa [fmt,hz.1,hz.2.1] using D.on_support hz.2.2 a.2.1 b.2.1
  · intro z hz a b ha hb hab
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · rw [hab.1 (by simp)]
    rw [tag _ _ _ ha, tag _ _ _ hb,hab.2.2 (by simp)]

set_option backward.isDefEq.respectTransparency.types false in
lemma priced_copies (hx : x.Sound) (e : I → T ≃ T') (E : Format S T')
    (he : ∀ i, FitTape D E (e i)) :
    r.priced g D x J + |J| * Real.log (Fintype.card I) ≤
      r.priced g E (x.copies e) J := by
  have v := (h.branch E (hx.copies e) Prod.fst Prod.fst
    (fun _ => r.priced g D x J) (J:=J) (by simp [Tri.copies] ; grind) ?_).2
  · have nn : 0 ≤ span r g τ J E := h.law.width_nonneg _
    have eq : softReal (span r g τ J E) (fun _ : I => r.priced g D x J) =
        r.priced g D x J + span r g τ J E * Real.log (Fintype.card I) := by
      apply WithBot.coe_eq_coe.mp
      simp [coe_softReal,soft_const nn]
    rw [eq] at v
    linarith
  intro i
  rw [← h.priced D hx]
  symm
  refine h.score.pad (fun z => ((i,z.1), e i z.2.1, i, z.2.2)) ?_
    (r.scores_local ..) (r.scores_local ..) (fun _ _ => rfl)
  constructor
  · intro; simp [fmt,he i _ _ _]
  · simp [Tri.entries,Tri.copies]
  rintro ⟨⟨k,r⟩,t,l,c⟩ n
  simp [Set.indicator,Tri.entries,Tri.copies]
  rintro rfl rfl
  exact (n ⟨(r,(e k).symm t,c),by simp⟩).elim

set_option backward.isDefEq.respectTransparency.types false in
lemma priced_reps (hx : x.Sound) :
    r.priced g D (x.reps I) J =
      |J| * Real.log (Fintype.card I) + r.priced g D x J := by
  have e : |J| = dist (r.far J) r.center := (h.law.gap_eq _ _).symm.trans h.gap |>.symm
  apply WithBot.coe_eq_coe.mp
  rw [e,← h.priced D (hx.reps I),WithBot.coe_add,← h.priced D hx,
    ← h.cord_zero, ← h.score.prod _ _ (.const _) (r.scores_local ..)]
  let b : (I × I) × (R × T × C) ≃ (I × R) × T × (I × C) :=
    ⟨fun ((i,j),r,t,c) => ((i,r),t,j,c), fun ((i,r),t,j,c) => ((i,j),r,t,c),
     fun _ => rfl, fun _ => rfl⟩
  refine h.equiv b (.prod (.const _) (r.scores_local ..)) (r.scores_local ..) ?_ ?_ ?_
  · intro z i j
    simp [fmt,b,imp_and]
    tauto
  · simp [b,Tri.entries,Tri.reps,Tri.copies,ite_mul]
  · simp [b,Tri.scores,Tri.reps,Tri.copies]

variable {y : Tri F R' T C'}

set_option backward.isDefEq.respectTransparency.types false in
lemma priced_pair (hx : x.Sound) (hy : y.Sound) :
    let q := softReal (span r g τ J D)
      (fun b : Bool => if b then r.priced g D x J else r.priced g D y J)
    r.priced g D (x.pair y) J ≤ q ∧
    q ≤ r.priced g D (x.pair y) J + (span r g τ J D - |J|) * Real.log 2 := by
  have e : (2 : ℝ) = Fintype.card Bool := by simp
  dsimp only
  rw [e]
  refine h.branch D (hx.pair hy) Sum.isLeft Sum.isLeft _ ?_ ?_
  · rintro (_|_) _ (_|_) <;> simp [Tri.pair]
  intro b
  symm
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← h.priced D hy]
    refine h.score.pad (fun z => (.inr z.1,z.2.1,.inr z.2.2)) ?_
      (r.scores_local ..) (r.scores_local ..) (fun _ _ => rfl)
    constructor
    · intro; simp [fmt]
    · simp [Tri.entries,Tri.pair]
    · rintro ⟨(_|_),t,(_|_)⟩ <;> simp [Set.indicator,Tri.entries,Tri.pair]
  · rw [← h.priced D hx]
    refine h.score.pad (fun z => (.inl z.1,z.2.1,.inl z.2.2)) ?_
      (r.scores_local ..) (r.scores_local ..) (fun _ _ => rfl)
    constructor
    · intro; simp [fmt]
    · simp [Tri.entries,Tri.pair]
    · rintro ⟨(_|_),t,(_|_)⟩ <;> simp [Set.indicator,Tri.entries,Tri.pair]

theorem reserve {pool k} (cov : r.Covered g τ pool k) :
    (r.ofPrice g).Reserve pool k where
  nonneg := (h.law.width_nonneg _).trans (cov ∅ (by simp))
  base R T _ _ _ _ D hD := by
    constructor
    · apply WithBot.coe_le_coe.mp
      rw [h.vol_base,WithBot.coe_zero]
      exact h.shelf_nonneg D
    · apply WithBot.coe_le_coe.mp
      rw [h.vol_base]
      exact (h.shelf_le D).trans (WithBot.coe_le_coe.mpr
        (mul_le_mul_of_nonneg_right (cov _ hD)
          (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))))
  pair {R T C R' C'} _ _ _ _ _ D x y hx hy hD := by
    intro p
    have := hx.1
    have := hy.1
    let d : Bool → ℝ := fun b => if b then Fintype.card R else Fintype.card R'
    let f J (b : Bool) := if b then r.priced g D x J else r.priced g D y J
    let v (b : Bool) := if b then (r.ofPrice g).val D x else (r.ofPrice g).val D y
    let N : ℝ := Fintype.card (R ⊕ R')
    have t (c) : Tendsto (fun J => softReal (J+c) (f J) - J * Real.log N) atTop
        (𝓝 (p * (r.ofPrice g).val D x + (1-p) * (r.ofPrice g).val D y + c * Real.binEntropy p)) := by
      have eq : d true / N = p := by simp [d,N,p]
      have eq' : d false / N = 1 - p := by
        rw [← eq]
        simp [d,N]
        field_simp
        ring
      have hd : ∀ i, 0 < d i := by intro; unfold d; split <;> positivity
      have hv : ∀ i, Tendsto (fun J => f J i - J * Real.log (d i)) atTop (𝓝 (v i)) := by
        rintro (_|_)
        · exact h.tendsto D hy
        · exact h.tendsto D hx
      convert tendsto_softReal_center (w := fun x => x) tendsto_id hd (D := N)
        (by simp [d,N]) hv c using 2
      rw [Fintype.sum_bool,eq,eq',Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [v,Real.negMulLog]; ring
    have w (J) : span r g τ J D ≤ |J| + k := by
      apply (h.law.width_insert_le _ r.center _).trans
      rw [Finset.insert_idem, h.law.gap_eq, dist_comm, ← h.law.gap_eq, h.gap,add_comm]
      gcongr
      exact cov _ hD
    have pl := h.tendsto D (hx.pair hy)
    constructor
    · have : _ ≤ _ := le_of_tendsto_of_tendsto (t 0) (pl.add_const (k * Real.log 2)) ?_
      · linarith
      filter_upwards [eventually_ge_atTop 0] with J hj
      have lo : J + 0 ≤ span r g τ J D := by
        conv_lhs => rw [add_zero,← abs_of_nonneg hj, ← h.gap, Price.gap_def]
        exact h.law.width_mono h.na (by intro; simp; tauto)
      have b := (softReal_parameter lo (f J)).trans (h.priced_pair D hx hy).2
      have b' : (span r g τ J D - |J|) * Real.log 2 ≤ k * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith [w J]) (by positivity)
      unfold N net
      linarith
    · have : _ ≤ _ := le_of_tendsto_of_tendsto pl (t k) ?_
      · linarith
      filter_upwards [eventually_ge_atTop 0] with J hj
      exact sub_le_sub_right ((h.priced_pair D hx hy).1.trans
        (softReal_parameter (by simpa [abs_of_nonneg hj] using w J) (f J))) _

omit [ScoreAPI] h in
lemma cardprod [Nonempty R] [Nonempty R'] :
    Real.log (Fintype.card (R × R')) =
      Real.log (Fintype.card R) + Real.log (Fintype.card R') := by
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul] <;> positivity

theorem rules : (r.ofPrice g).Law τ where
  reindex D x hx i e j E he := by
    refine tendsto_nhds_unique (h.tendsto E (hx.reindex ..)) ((h.tendsto D hx).congr ?_)
    intro J
    rw [net,net,h.priced_reindex D hx i e j E he,Fintype.card_congr i]
  shift D x hx d := by
    refine tendsto_nhds_unique (h.tendsto D (hx.shift _)) (((h.tendsto D hx).add_const d).congr ?_)
    intro J
    rw [net,net,h.priced_shift D hx]
    ring
  row_le D x hx M hy a bd := by
    refine le_of_tendsto_of_tendsto' (h.tendsto D hy) ((h.tendsto D hx).add_const a) ?_
    intro J
    unfold net
    linarith [h.priced_row_le D (J:=J) hx M hy a bd]
  col_le D x y hx hy M eq a bd := by
    refine le_of_tendsto_of_tendsto' (h.tendsto D hy) ((h.tendsto D hx).add_const a) ?_
    intro J
    unfold net
    linarith [h.priced_col_le D (J:=J) hx hy M eq a bd]
  face_le D x y hx hy i j pos eq sc :=
    le_of_tendsto_of_tendsto' (h.tendsto D hy) (h.tendsto D hx)
      (fun _ => sub_le_sub_right (h.priced_face_le D hx hy i j pos eq sc) _)
  prod D x y hx hy E := by
    refine tendsto_nhds_unique (h.tendsto _ (hx.prod hy))
      (((h.tendsto D hx).add (h.tendsto E hy)).congr ?_)
    have := hx.1
    have := hy.1
    intro J
    rw [net,net,net,h.priced_prod D hx hy,cardprod]
    ring
  pow D x hx I _ _ := by
    refine tendsto_nhds_unique (h.tendsto _ (hx.pow I))
      (((h.tendsto D hx).const_mul _).congr ?_)
    intro J
    rw [net,net,h.priced_pow D hx,Fintype.card_fun,Nat.cast_pow,Real.log_pow]
    ring
  reps D x hx I _ _ := by
    refine tendsto_nhds_unique (h.tendsto _ (hx.reps I)) ((h.tendsto D hx).congr' ?_)
    have := hx.1
    filter_upwards [eventually_ge_atTop 0] with J hj
    rw [net,net,h.priced_reps D hx,cardprod,abs_of_nonneg hj]
    ring
  copies D x hx e E he := by
    refine le_of_tendsto_of_tendsto (h.tendsto D hx) (h.tendsto _ (hx.copies _)) ?_
    have := hx.1
    filter_upwards [eventually_ge_atTop 0] with J hj
    rw [net,net,cardprod]
    have v := h.priced_copies (J:=J) D hx e E he
    rw [abs_of_nonneg hj] at v
    linarith

theorem volLaw : r.VolLaw g τ where
  law := h.rules
  score D _ hx _ := h.priced D hx
  tendsto D _ hx := h.tendsto D hx
  priced_pow D _ hx _ := h.priced_pow D hx
  base R T _ _ _ _ b := by
    apply WithBot.coe_eq_coe.mp
    rw [h.vol_base,h.shelf_single]
  reserve _ _ := h.reserve

end Good
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
