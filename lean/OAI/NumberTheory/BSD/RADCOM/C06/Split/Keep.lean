module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Stages
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.View
import OAI.NumberTheory.BSD.RADCOM.C06.Split.DuelOps
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import Mathlib.MeasureTheory.Measure.Support

/-!
# Keeping label events by concentration

Shrink conditioning sets to a point of the support. Forgetting the edge step,
measures of either marginal just scale by the conditioning probabilities. Compact
regularity couples events on the two sides.

Also, use trivial labels to retain a descending cut.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Keep
open Coh Sheet OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory TopologicalSpace Set Label
open scoped Topology

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]
  [MeasurableSpace G] [BorelSpace G]

private structure Focus (F : ℕ → Set G) (s : G) : Prop where
  meas (n) : MeasurableSet (F n)
  small (O) : O ∈ 𝓝 s → ∀ᶠ n in atTop, F n ⊆ O

private lemma focus (μ : ProbabilityMeasure G) :
    ∃ F s, Focus F s ∧ ∃ p : Scale, ∀ n, p.mass n = μ (F n) := by
  obtain ⟨s, hs⟩ := μ.toMeasure.nonempty_support (NeZero.ne _)
  obtain ⟨F, h, b⟩ := (nhds_basis_opens s).exists_antitone_subbasis
  refine ⟨F, s, ⟨fun n ↦ (h n).2.measurableSet, ?_⟩, ⟨fun n ↦ μ (F n), ?_⟩, fun n ↦ rfl⟩
  · intro O ho
    obtain ⟨i, hi⟩ := b.mem_iff.mp ho
    filter_upwards [eventually_ge_atTop i] with n e using (b.antitone e).trans hi
  · intro n
    have k := (Measure.mem_support_iff_forall s).mp hs _ ((h n).2.mem_nhds (h n).1)
    exact ENNReal.toNNReal_pos k.ne' (measure_ne_top _ _)

private lemma inner (μ : Measure G) [IsFiniteMeasure μ] {E : Set G} (he : MeasurableSet E)
    {ε : ℝ} (h : 0 < ε) :
    ∃ K ⊆ E, IsClosed K ∧ μ.real (E \ K) ≤ ε := by
  obtain ⟨K, s, k, e⟩ := he.exists_isClosed_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr h).ne'
  exact ⟨K, s, k, (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr e.le
    |>.trans_eq (ENNReal.toReal_ofReal h.le)⟩

private def region (f : G × G → G) (F E : Set G) :=
  (f ⁻¹' E) ∩ (Prod.snd ⁻¹' F)

variable {F : ℕ → Set G} {s : G} {p : Scale}

section

variable {C : Sheet} [C.Length] [C.Ranked] {A : C.Ob}

private structure Readout (J : Label A.End (G × G)) (F : ℕ → Set G) (p : Scale)
    (f : G × G → G) (X : Set G → ℕ → C.Cut) : Prop where
  cont : Continuous f
  cut (E) : MeasurableSet E → ∀ n, X E n = J.cut (region f (F n) E)
  scale : ∃ μ : Measure G, IsFiniteMeasure μ ∧
    ∀ E, MeasurableSet E → ∀ n, len (X E n) = μ.real E * p.mass n

variable {J : Label A.End (G × G)} {f g : G × G → G}
  {X Y : Set G → ℕ → C.Cut} {E : Set G}

private lemma Readout.meas (a : Readout J F p f X) (h : Focus F s)
    (he : MeasurableSet E) (n) : MeasurableSet (region f (F n) E) :=
  (a.cont.measurable he).inter (measurable_snd (h.meas n))

private lemma Readout.inner_bound (a : Readout J F p f X) (h : Focus F s)
    (he : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ E, IsClosed K ∧ ∀ n, J.law.real (region f (F n) (E \ K)) ≤ ε * p.mass n := by
  obtain ⟨μ, _, e⟩ := a.scale
  obtain ⟨K, sub, k, le⟩ := inner μ he hε
  refine ⟨K, sub, k, fun n ↦ ?_⟩
  have m := he.diff k.measurableSet
  rw [← J.len_proj (a.meas h m n), ← J.len_cut, ← a.cut _ m, e _ m]
  exact mul_le_mul_of_nonneg_right le (p.mass_pos n).le

private lemma below (a : Readout J F p f X) (b : Readout J F p g Y) (h : Focus F s)
    (eq : ∀ x, f (x,s) = g (x,s)) (he : MeasurableSet E) :
    p.Below (X E) (Y E) := by
  intro ε hε
  obtain ⟨K, k, ck, lk⟩ := a.inner_bound h he (half_pos hε)
  obtain ⟨N, t, ct, lt⟩ := b.inner_bound h he.compl (half_pos hε)
  have closed := (((ck.preimage a.cont).inter (ct.preimage b.cont)).isCompact.image
    continuous_snd).isClosed
  have mem : s ∈ (Prod.snd '' ((f ⁻¹' K) ∩ (g ⁻¹' N)))ᶜ := by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
    change y = s at e
    subst y
    exact (t hy) (eq x ▸ k hx)
  filter_upwards [h.small _ (closed.isOpen_compl.mem_nhds mem)] with n hn
  rw [zero_add, a.cut _ he, b.cut _ he, J.gap_cut (a.meas h he n) (b.meas h he n)]
  have sub : region f (F n) E \ region g (F n) E ⊆
      region f (F n) (E \ K) ∪ region g (F n) (Eᶜ \ N) := by
    rintro x ⟨⟨hf, u⟩, ng⟩
    by_cases fk : f x ∈ K
    · exact .inr ⟨⟨fun i ↦ ng ⟨i, u⟩, fun i ↦ hn u ⟨x, ⟨fk, i⟩, rfl⟩⟩, u⟩
    · exact .inl ⟨⟨hf, fk⟩, u⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans ?_)
  linarith only [lk n, lt n]

end

variable {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]

section

variable [Group G] [IsTopologicalGroup G] {o : Root W G} {d : Duel o}

private lemma events [ViewTheory] [SightTheory] (hd : d.Base) : d.l.Kept := by
  obtain ⟨F, s, h, p, hp⟩ := focus (o.game.prob d)
  have g := ViewTheory.coupled hd h.meas hp
  obtain ⟨l, r, good⟩ := SightTheory.apply g
  have L (E) : (d.leftSight F).Sees o.A (d.l.U.cut E) :=
    ⟨hd.root.bundle, hd.left.inv_cut E⟩
  have R (E) : (d.rightSight F).Sees o.A (d.r.U.cut E) :=
    ⟨hd.root.bundle, hd.right.inv_cut E⟩
  obtain ⟨J, jl, jv, jr⟩ := hd.triangle
  have cap (n) : J.cut (Prod.snd ⁻¹' F n) = (gen o.A).full * d.V.cut (F n) := by
    rw [← J.cut_snd (h.meas n), jv, (rehost_same _ (by wt)).cut_eq, cut_tensorLeft]
  have a : Readout J F p Prod.fst (fun E ↦ (d.leftSight F).view o.A (d.l.U.cut E)) := by
    refine ⟨continuous_fst, fun E he n ↦ ?_, d.l.U.law, inferInstance, fun E he n ↦ ?_⟩
    · rw [region, cut_inter _ (measurable_fst he) (measurable_snd (h.meas n)), cap,
        ← J.cut_fst he, jl, cut_tensorRight]
      rfl
    · rw [l (L E), len_cut, len_proj _ he]
  let t (x) := x * s⁻¹
  have c : Continuous t := continuous_id.mul continuous_const
  have b : Readout J F p (fun x ↦ t (x.1*x.2))
      (fun E ↦ (d.rightSight F).view o.A (d.r.U.cut (t ⁻¹' E))) := by
    refine ⟨c.comp continuous_mul, fun E he n ↦ ?_, (d.r.U.map t).law, inferInstance,
      fun E he n ↦ ?_⟩
    · change _ = J.cut ((fun x ↦ x.1*x.2) ⁻¹' (t ⁻¹' E) ∩ _)
      rw [cut_inter _ (measurable_mul (c.measurable he)) (measurable_snd (h.meas n)), cap,
        ← J.cut_map measurable_mul (c.measurable he), jr, cut_insertFactor,
        ← cyl_eq (d.r.U.cut_le_full _)]
      rfl
    · rw [r (R _), ← cut_map _ c.measurable he, len_cut, len_proj _ he]
  refine ⟨_, good, fun E ↦ ?_⟩
  by_cases he : MeasurableSet E
  · have i := below a b h (by simp [t]) he
    have j := below b a h (by simp [t]) he
    exact ⟨_, L E, R (t ⁻¹' E), i, j⟩
  · rw [cut_nonmeas _ he]
    simpa using good.old hd.root.bundle.reg_bot

end

/-! ## Trivial labels -/

private lemma unique_sets (E : Set Unit) : E = ∅ ∨ E = univ := by
  rcases eq_empty_or_nonempty E with e | ⟨⟨⟩, e⟩
  · exact .inl e
  · exact .inr (eq_univ_of_forall fun _ ↦ e)

private lemma prob_eq (μ ν : ProbabilityMeasure Unit) : μ = ν := by
  apply Subtype.ext
  exact Measure.ext fun E _ ↦ by rcases unique_sets E with rfl|rfl <;> simp

private lemma label_eq {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L M : Label X.End Unit) : L = M := by
  exact ext_cut fun E _ ↦ by rcases unique_sets E with rfl|rfl <;> simp

private lemma stable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    (L : Label X.End Unit) {y} (le : y ≤ X.full) : L.Stable y := by
  refine ⟨le, fun E ↦ ?_⟩
  rcases unique_sets E with rfl|rfl <;> simp
  rw [Ob.map_id]
  exact inf_le_left

private lemma copy [ViewTheory] [SightTheory] : CopyRetained W := by
  intro P B y hp hb hy eq
  let o : Root W Unit := ⟨B, const _ ()⟩
  have v : o.Valid := by
    refine ⟨hb.neutral, ?_, ?_, ?_⟩
    · change 0 < W.r B
      rw [hb.rank]; exact one_pos
    · exact IntegralOn.const (hb.neutral.bundle.mul hb.neutral.bundle) (gen_mul _ _).symm _
    · exact ⟨const _ ((), ()), label_eq .., label_eq .., label_eq ..⟩
  let d := o.initial
  have e : W.slope B = 1 := by
    rw [hb.neutral.semi.slope_eq, hb.rank]
    simp [SLaw.scale]; rfl
  have base : d.Base := ⟨v.initial, e, e, fun w _ ↦ by rw [prob_eq (o.game.prob w) (o.game.prob d)]⟩
  let F : ℕ → Set Unit := fun _ ↦ univ
  let p : Scale := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
  have h := ViewTheory.coupled base (F := F) (p := p)
    (fun _ ↦ .univ) (fun _ ↦ (ProbabilityMeasure.coeFn_univ _).symm)
  have s : (d.leftSight F).Sees P y := ⟨hp.bundle, hy.reg, stable _ (Cut.mul_le_full le_rfl hy.le)⟩
  refine ⟨_, (SightTheory.apply h).2.2, y, s, s, ?_⟩
  have agree : (d.leftSight F).view P y = (d.rightSight F).view P y :=
    funext fun _ ↦ congrArg (· ⊓ _) eq
  rw [agree]

end OAI.NumberTheory.BSD.RADCOM.Split.Keep

namespace OAI.NumberTheory.BSD.RADCOM.Split

public theorem keepTheory [ViewTheory] [SightTheory] : KeepTheory where
  copy := Keep.copy
  events h := Keep.events h

end OAI.NumberTheory.BSD.RADCOM.Split
