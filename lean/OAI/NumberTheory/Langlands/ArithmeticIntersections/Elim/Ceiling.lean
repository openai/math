module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book
import OAI.Optimization.Langlands.Lex
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lexicographic optimization

There is a ceiling that is attained. We optimize over the feasible
vectors in an EReal product: nonnegative targets that a single book
meets coordinatewise. Meeting nonnegative targets forces a uniform
(lower) degree estimate per query; compactness follows.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Optimization.Langlands

noncomputable section

open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable (T : ∀ t, Trial S I (W t))

private def feasible : Set (Query S I → EReal) :=
  {x | (∀ q, 0 ≤ x q) ∧ ∃ (t : Ω) (B : Book (T t)), ∀ q, x q ≤ ↑(B.score q)}

variable {T}

private theorem bonus_bound {A : C} (h : Optimizable T)
    (J : CutTilt (Ref S I A)) :
    ∃ c : ℝ, ∀ (t : Ω) (B : Book (T t)) p,
      (J.refMap B.read).bonus p ≤ c := by
  induction J with
  | nil => exact ⟨0, by simp⟩
  | cons x J ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨t₀⟩ := h.exists_trial
    refine ⟨x.1 * (W t₀).mass A + c, fun t B p => ?_⟩
    rw [CutTilt.refMap_cons, CutTilt.bonus_cons, h.mass_eq t₀ t A]
    exact add_le_add (mul_le_mul_of_nonneg_left (rk_mono le_top) x.1.2) (hc t B p)

private theorem uniform_lower (h : Optimizable T) (q : Query S I) :
    ∃ c : ℝ, ∀ (t : Ω) (B : Book (T t)), 0 ≤ B.score q →
      ↑c ≤ (T t).price.degree q.ask.bid.label (B.pick q) := by
  obtain ⟨k, hk⟩ := bonus_bound h q.ask.refs
  obtain ⟨t₀⟩ := h.exists_trial
  have hcont : Continuous q.ask.bid.rent :=
    (continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := 0) (b := (W t₀).mass q.wire)).bddAbove_image
    hcont.continuousOn
  refine ⟨-(k + m), fun t B hb => ?_⟩
  have hr : rk (B.pick q) ∈ Set.Icc 0 ((W t₀).mass q.wire) := by
    rw [h.mass_eq t₀ t]; exact ⟨rk_nonneg _, rk_mono le_top⟩
  rw [← ((T t).rational (B.mem_pick q)).coe_pay, EReal.coe_le_coe_iff,
    neg_le_iff_add_nonneg]
  exact hb.trans (add_le_add le_rfl (add_le_add (hk t B _) (hm ⟨_, hr, rfl⟩)))

private theorem plus_limit {ι : Type} (U : UFrame ι)
    (x d : ι → EReal) (b : ι → ℝ) (X D : EReal) (B : ℝ)
    (hx : Tendsto x U.f (𝓝 X)) (hd : limUnder U.f d ≤ D)
    (hb : Tendsto b U.f (𝓝 B))
    (hle : ∀ i, x i ≤ d i + ↑(b i)) : X ≤ D + ↑B := by
  have hdc : Tendsto d U.f (𝓝 (U.ultra.map d).lim) := (U.ultra.map d).le_nhds_lim
  rw [hdc.limUnder_eq] at hd
  refine le_trans ?_ (add_le_add hd le_rfl)
  have hb' : Tendsto (fun i => (b i : EReal)) U.f (𝓝 (B : EReal)) :=
    (continuous_coe_real_ereal.tendsto B).comp hb
  have hadd : Tendsto (fun i => d i + ↑(b i)) U.f (𝓝 ((U.ultra.map d).lim + ↑B)) :=
    Tendsto.comp (EReal.continuousAt_add (.inr (EReal.coe_ne_bot B))
      (.inr (EReal.coe_ne_top B))) (hdc.prodMk_nhds hb')
  exact le_of_tendsto_of_tendsto' hx hadd hle

private theorem feasible_limit {ι : Type} (U : UFrame ι) [U.CI]
    (h : Optimizable T) {x : ι → Query S I → EReal} (hx : ∀ i, x i ∈ feasible T)
    {y} (hy : Tendsto x U.f (𝓝 y)) : y ∈ feasible T := by
  rw [tendsto_pi_nhds] at hy
  have h0 i q := (hx i).1 q
  choose t b hb using fun i => (hx i).2
  obtain ⟨s, ⟨l⟩⟩ := h.compact U t
  choose p hp rel hd using fun q =>
    l.obtain_limit q.ask.bid.label (fun i => (b i).pick q) (fun i => (b i).mem_pick q)
      (by
        obtain ⟨c, hc⟩ := uniform_lower h q
        exact ⟨c, fun i => hc _ _ (EReal.coe_nonneg.mp ((h0 i q).trans (hb i q)))⟩)
  let B : Book (T s) := ⟨p, hp⟩
  have href {A} (r : Ref S I A) :
      l.rel (fun i => (b i).read r) (B.read r) := by
    cases r with
    | seed j => exact l.seed j
    | direct q => exact rel q.query
    | pre f q => exact l.pre f (rel q.query)
    | cyl q A' => exact l.cyl A' (rel q.query)
  refine ⟨fun q => ge_of_tendsto' (hy q) (fun i => h0 i q), s, B, fun q => ?_⟩
  have tilt (J : CutTilt (Ref S I q.wire)) :
      Tendsto (fun i => (J.refMap (b i).read).bonus ((b i).pick q)) U.f
        (𝓝 ((J.refMap B.read).bonus (B.pick q))) := by
    induction J with
    | nil =>
      simp only [CutTilt.refMap_nil, CutTilt.bonus_nil]
      exact tendsto_const_nhds
    | cons r J ih =>
      simp only [CutTilt.refMap_cons, CutTilt.bonus_cons]
      exact ((l.rank (l.inf (rel q) (href r.2))).const_mul _).add ih
  rw [Book.score, Pricing.offer, EReal.coe_add,
    ((T s).rational (B.mem_pick q)).coe_pay]
  have rent : Tendsto (fun i => q.ask.bid.rent (rk ((b i).pick q))) U.f
      (𝓝 (q.ask.bid.rent (rk (B.pick q)))) :=
    (((l.rank (rel q)).pow 2).const_mul _).sub ((l.rank (rel q)).const_mul _)
  refine plus_limit U _ _ _ _ _ _ (hy q) (hd q) ((tilt q.ask.refs).add rent) (fun i => ?_)
  rw [← ((T (t i)).rational ((b i).mem_pick q)).coe_pay, ← EReal.coe_add]
  exact hb i q

private theorem compact_of_limits {X : Type} [TopologicalSpace X] [CompactSpace X]
    (s : Set X)
    (h : ∀ {ι : Type} (U : UFrame ι) [U.CI] {x : ι → X}, (∀ i, x i ∈ s) →
      ∀ {y}, Tendsto x U.f (𝓝 y) → y ∈ s) :
    IsCompact s := by
  rw [isCompact_iff_compactSpace]
  constructor
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro l _
  let x := (l.map Subtype.val).lim
  have hx : Tendsto Subtype.val (l : Filter s) (𝓝 x) :=
    (l.map Subtype.val).le_nhds_lim
  let U : UFrame s := ⟨l⟩
  have hm : x ∈ s := h (U.prod UFrame.omega)
    (x := fun p => p.1.val) (fun p => p.1.property)
    (hx.comp (U.prodFst _).tendsto)
  exact ⟨⟨x, hm⟩, Set.mem_univ _, tendsto_id'.1 (tendsto_subtype_rng.2 hx)⟩

/-- Simultaneous lexicographic optimization of book scores. -/
public theorem Optimizable.exists_ceiling (h : Optimizable T) :
    ∃ (t : Ω) (B : Book (T t)), Ceiling T B.score := by
  have ne : (feasible T).Nonempty := by
    obtain ⟨t⟩ := h.exists_trial
    exact ⟨fun _ => 0, fun _ => le_rfl, t, Book.zero _, by simp⟩
  have comp := compact_of_limits (feasible T) fun U _ _ hx _ hy =>
    feasible_limit U h hx hy
  obtain ⟨x, ⟨hx, t, B, hb⟩, best⟩ :=
    exists_lex_max comp ne (β := fun _ : Query S I => EReal)
      (fun q y => y q) (fun q => (continuous_apply q).continuousOn.upperSemicontinuousOn)
  have eq (q) : x q = ↑(B.score q) := by
    induction q using WellFoundedLT.induction with
    | ind q ih =>
      have ok : (fun r => (B.score r : EReal)) ∈ feasible T :=
        ⟨fun r => (hx r).trans (hb r), t, B, fun _ => le_rfl⟩
      exact (hb q).antisymm (best _ ok q ih)
  refine ⟨t, B, ?_⟩
  intro t' B' q prev
  by_contra! gt
  obtain ⟨b, before, now, after⟩ := B'.shorten q _ (B'.mem_pick q)
  change b.score q = B'.score q at now
  have pre (r) (hr : r < q) : x r = ↑(b.score r) := by
    rw [before r hr, prev r hr, eq]
  have lt : x q < ↑(b.score q) := by rwa [eq, now, EReal.coe_lt_coe_iff]
  have ok : (fun r => (b.score r : EReal)) ∈ feasible T := by
    refine ⟨fun r => ?_, t', b, fun _ => le_rfl⟩
    rcases lt_trichotomy r q with hr | rfl | hr
    · exact (hx _).trans_eq (pre _ hr)
    · exact (hx _).trans lt.le
    · simp [after _ hr]
  exact lt.not_ge (best _ ok q pre)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
