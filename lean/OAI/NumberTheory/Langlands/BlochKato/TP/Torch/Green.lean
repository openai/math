module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Project
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Blends

public import OAI.NumberTheory.Langlands.Score.ScoreDual
import OAI.NumberTheory.Langlands.Score.ScoreDualAdd
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pencils through width change

A projection from the parent pencil to a child need not commute with score
addition. We use a lift at increasing *priority*: on the projection kernel,
boost some green score to tend to `+∞`, without changing the limit score
on the projection. Then sum, sup etc. of lifts work well: strict levels
increase to the **full preimage** of the desired strict level.

All lifted scores must be buildable in the green class at the root, to ensure
them paired via blending. The child cuts are thus paired, up to
increasing limits.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Filter Topology
open scoped RankMetric

variable {μ L M L' M' : Type}
 [CompleteLattice L] [Ranked L] [CutOK L]
 [CompleteLattice M] [Ranked M] [CutOK M]
 [CompleteLattice L'] [Ranked L'] [CutOK L']
 [CompleteLattice M'] [Ranked M'] [CutOK M']

@[expose] public noncomputable section


namespace Cartridge

variable (c : Cartridge μ Lᵒᵈ) (d e : Dial μ)

/-- Emitter view: increasing priorities on blocks of tests. -/
def emit (d : Dial μ) : Score L := (c.eval d).dual

theorem gt_emit (t : ℝ) :
    (c.emit d).gt t = OrderDual.ofDual ((c.eval d).ge (-t)) :=
  Score.gt_dual _ _

theorem emit_const (a : ℝ) : c.emit (.const a) = .constant (-a) :=
  Score.dual_constant _

theorem emit_shift (a : ℝ) : c.emit (.shift a d) = (c.emit d).addConst (-a) := by
  apply Score.ext_gt; intro t
  rw [Score.gt_addConst, gt_emit, gt_emit, eval, Score.ge_addConst]
  congr 2; ring

theorem emit_scale (a : ℝ) : c.emit (.scale a d) = (c.emit d).scale a := by
  rcases lt_or_ge 0 a with p|h
  · apply Score.ext_gt; intro t
    rw [Score.gt_scale _ p, gt_emit, gt_emit, eval, Score.ge_scale _ p, neg_div]
  · unfold emit
    erw [eval, Score.scale_neg_or_zero _ h, Score.scale_neg_or_zero _ h]
    simp [Score.zero_def]
    rfl

theorem emit_min : c.emit (.min d e) = c.emit d ⊔ c.emit e := by
  apply Score.ext_gt; intro t
  rw [Score.gt_sup, gt_emit, gt_emit, gt_emit, eval, Score.ge_inf]
  rfl

theorem emit_plus : c.emit (.plus d e) = c.emit d + c.emit e :=
  Score.dual_add _ _

end Cartridge

theorem strict_add (x y : Score L) (t : ℝ) :
    (x + y).gt t = ⨆ p : {p : ℝ × ℝ // t < p.1 + p.2}, x.gt p.val.1 ⊓ y.gt p.val.2 := by
  rw [Score.gt_add]
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup_le fun p =>
    le_iSup₂_of_le p.val p.prop (inf_le_inf (x.gt_le_ge _) (y.gt_le_ge _)))
  let ε := (p.1 + p.2 - t) / 3
  have : 0 < ε := by unfold ε; linarith
  let q := (p.1-ε,p.2-ε)
  have hq : t < q.1 + q.2 := by simp only [q, ε]; linarith
  exact le_iSup_of_le ⟨q,hq⟩ (inf_le_inf (x.ge_le_gt (sub_lt_self _ this))
    (y.ge_le_gt (sub_lt_self _ this)))

theorem split_strict {x : Score L} (h : ∀ t, IsComplemented (x.gt t)) :
    Search.Split x := by
  let := Ranked.metricSpace L
  intro t ε hε
  have tend := continuous_rk.continuousAt.tendsto.comp (x.tendsto_gt_left t)
  obtain ⟨s,hs,small⟩ := ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
    (tend.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  obtain ⟨u,hu⟩ := h s
  refine ⟨u, ?_⟩
  dsimp at small
  rw [gap_eq, top_sup_eq]
  have dis : x.ge t ⊓ u = ⊥ := bot_unique
    (le_trans (inf_le_inf_right _ (x.ge_le_gt hs)) hu.inf_eq_bot.le)
  have e := rk_sup_add_rk_inf (x.ge t) u
  have e' := rk_sup_add_rk_inf (x.gt s) u
  rw [hu.sup_eq_top, hu.inf_eq_bot] at e'
  rw [dis] at e ⊢
  rw [rk_bot] at e e' ⊢
  linarith

/-- Strict lifts. -/
structure Rise (q : RankProjection L M) (x : Score M) (u : ℕ → Score L) : Prop where
  mono : Monotone u
  limit (t) : (⨆ n, (u n).gt t) = q.comap (x.gt t)

namespace Rise

variable {q : RankProjection L M} {x y : Score M} {u v : ℕ → Score L}

omit [CutOK L] [CutOK M] in
theorem mono_gt (h : Rise q x u) (t) : Monotone (fun n => (u n).gt t) :=
  fun _ _ hn => Score.le_iff_gt.mp (h.mono hn) t

omit [CutOK M] in
theorem shift (h : Rise q x u) (a) :
    Rise q (x.addConst a) (fun n => (u n).addConst a) where
  mono _ _ hn := by
    simp only [Score.addConst_eq_add]
    exact add_le_add (h.mono hn) le_rfl
  limit _ := by simp only [Score.gt_addConst, h.limit]

omit [CutOK M] in
theorem scale (h : Rise q x u) {a} (ha : 0 < a) :
    Rise q (x.scale a) (fun n => (u n).scale a) where
  mono _ _ hn := Score.scale_mono (h.mono hn) _
  limit _ := by simp only [Score.gt_scale _ ha, h.limit]

theorem sup (h : Rise q x u) (k : Rise q y v) :
    Rise q (x ⊔ y) (fun n => u n ⊔ v n) where
  mono _ _ hn := sup_le_sup (h.mono hn) (k.mono hn)
  limit t := by
    simp only [Score.gt_sup, iSup_sup_eq, h.limit, k.limit]
    let z := q.comap (x.gt t) ⊔ q.comap (y.gt t)
    have ker : q.comap ⊥ ≤ z := le_trans (q.gc.monotone_u bot_le) le_sup_left
    simpa only [z, q.sup, q.mc, sup_eq_left.mpr ker] using (q.cm z).symm

omit [CutOK L] [CutOK M] in
private theorem comap_sup {I : Type} [Nonempty I] (z : I → M) :
    q.comap (⨆ i, z i) = ⨆ i, q.comap (z i) := by
  have ker : q.comap ⊥ ≤ ⨆ i, q.comap (z i) :=
    le_iSup_of_le (Classical.ofNonempty : I) (q.gc.monotone_u bot_le)
  simpa only [q.gc.l_iSup, q.mc, sup_eq_left.mpr ker] using q.cm (⨆ i, q.comap (z i))

private theorem meets {f g : ℕ → L} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n ⊓ g n) = (⨆ n, f n) ⊓ (⨆ n, g n) := by
  let := Ranked.metricSpace L
  apply tendsto_nhds_unique (tendsto_atTop_iSup (hf.inf hg))
  exact (tendsto_atTop_iSup hf).inf_nhds (tendsto_atTop_iSup hg)

theorem add (h : Rise q x u) (k : Rise q y v) :
    Rise q (x+y) (fun n => u n + v n) where
  mono _ _ hn := add_le_add (h.mono hn) (k.mono hn)
  limit t := by
    have : Nonempty {p : ℝ × ℝ // t < p.1 + p.2} := ⟨(t,1), by simp⟩
    simp only [strict_add]
    rw [comap_sup, iSup_comm]
    refine iSup_congr fun p => ?_
    rw [meets (h.mono_gt _) (k.mono_gt _), h.limit, k.limit, q.gc.u_inf]

theorem project {f g : Score L} {a} (hf : Score.constant a ≤ f)
    (hk : g.gt 0 = q.comap ⊥) :
    Rise q (q.score f) (fun n => f ⊔ (g.scale (n+1)).addConst a) := by
  have p (n : ℕ) : (0 : ℝ)<n+1 := by positivity
  have full {t} (h : t<a) : f.gt t = ⊤ := by
    exact top_unique (le_trans (by simpa using hf a) (f.ge_le_gt h))
  refine ⟨fun m n hn => Score.le_iff_gt.mpr fun t => ?_, fun t => ?_⟩
  · rw [Score.gt_sup, Score.gt_sup]
    rcases lt_or_ge t a with h|h
    · simp [full h]
    apply sup_le_sup le_rfl
    simp only [Score.gt_addConst, Score.gt_scale _ (p _)]
    exact g.gt_antitone (div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr))
  · rw [q.score_gt, q.cm, ← hk]
    simp only [Score.gt_sup, Score.gt_addConst,
      Score.gt_scale _ (p _), iSup_sup_eq, iSup_const]
    rcases lt_or_ge t a with h|h
    · simp [full h]
    congr 1
    refine le_antisymm (iSup_le fun _ => g.gt_antitone
      (div_nonneg (by linarith) (by positivity))) ?_
    rw [g.gt_eq 0]
    refine iSup₂_le fun s hs => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt ((t-a)/s)
    exact le_iSup_of_le n (g.gt_antitone ((div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hs).mp hn])))

end Rise

/-- Increasing limit of paired strict cuts. -/
def Marked (P : ScorePair L L') (u : L) (v : L') : Prop :=
  ∃ a : ℕ → L, ∃ b : ℕ → L', Monotone a ∧ Monotone b ∧
    (∀ n, P.cut (a n) (b n)) ∧ ⨆ n, a n = u ∧ ⨆ n, b n = v

namespace Marked

variable {P : ScorePair L L'} {u u' : L} {v v' : L'}

lemma strict (h : P.cut u v) : Marked P u v :=
  ⟨fun _ => u, fun _ => v, monotone_const, monotone_const, fun _ => h,
   iSup_const, iSup_const⟩

lemma rank (h : Marked P u v) : rk v = P.ratio * rk u := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace L'
  obtain ⟨a,b,ha,hb,h,rfl,rfl⟩ := h
  refine tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp (tendsto_atTop_iSup hb))
    (Tendsto.congr (fun i => (h i).rk.symm) ?_)
  exact Tendsto.const_mul _ (continuous_rk.continuousAt.tendsto.comp (tendsto_atTop_iSup ha))

lemma sup (h : Marked P u v) (k : Marked P u' v') : Marked P (u ⊔ u') (v ⊔ v') := by
  obtain ⟨_,_,ha,hb,h,rfl,rfl⟩ := h
  obtain ⟨_,_,ha',hb',k,rfl,rfl⟩ := k
  exact ⟨_,_,ha.sup ha',hb.sup hb',fun i => (h i).sup (k i), iSup_sup_eq, iSup_sup_eq⟩

lemma gap (h : Marked P u v) (k : Marked P u' v') :
    gap v v' = P.ratio * gap u u' := by
  rw [gap_eq, gap_eq, (h.sup k).rank, k.rank, mul_sub]

lemma le (h : Marked P u v) (k : Marked P u' v') : u ≤ u' ↔ v ≤ v' := by
  rw [← gap_eq_zero, ← gap_eq_zero, h.gap k, mul_eq_zero, or_iff_right P.pos.ne']

lemma rank_dual (h : Marked P u v) :
    rk (OrderDual.toDual v) = P.ratio * rk (OrderDual.toDual u) := by
  rw [rk_toDual, rk_toDual, Ranked.dualOffset_eq, Ranked.dualOffset_eq,
    h.rank, P.top.rk, P.bot.rk, mul_sub, mul_add]

end Marked

/-- A root pairing using an expression over the available field. -/
structure Green (P : ScorePair L L') (C : Cartridge μ Lᵒᵈ) (F : GField)
    (x : Score L) (x' : Score L') : Prop where
  pair : P.rel x x'
  expr : ∃ d, d.Over F ∧ C.emit d = x

/-- Stability of greens. -/
def Blazing (P : ScorePair L L') (C : Cartridge μ Lᵒᵈ) (F : GField) : Prop :=
  ∀ ⦃x x' y y'⦄, Green P C F x x' → Green P C F y y' →
    Green P C F (x+y) (x'+y')

variable {P : ScorePair L L'} {C : Cartridge μ Lᵒᵈ} {F : GField}
 {q : RankProjection L M} {q' : RankProjection L' M'}


lemma blazing {D} (h : P.Blends D)
    (compl : ∀ d : Dial μ, d.Over F → ∀ t, IsComplemented ((C.emit d).gt t))
    (cost : ∀ d : Dial μ, d.Over F → ∀ t, D ((C.emit d).gt t) ≠ ⊥) :
    Blazing P C F := by
  rintro _ _ _ _ ⟨hx,d,hd,rfl⟩ ⟨hy,e,he,rfl⟩
  refine ⟨h hx hy ?_ ?_, .plus d e, ⟨hd,he⟩, C.emit_plus d e⟩
  · rw [← C.emit_plus]
    exact split_strict (compl _ ⟨hd,he⟩)
  · rw [← C.emit_plus]
    exact cost _ ⟨hd,he⟩

namespace Green

variable {x y : Score L} {x' y' : Score L'}

lemma const (a) : Green P C F (.constant a) (.constant a) :=
  ⟨P.const a, .const (-a), trivial, by rw [C.emit_const, neg_neg]⟩

lemma shift (h : Green P C F x x') (a) :
    Green P C F (x.addConst a) (x'.addConst a) := by
  obtain ⟨d,hd,rfl⟩ := h.expr
  exact ⟨h.pair.shift _, .shift (-a) d, hd, by rw [C.emit_shift, neg_neg]⟩

lemma scale (h : Green P C F x x') (a) :
    Green P C F (x.scale a) (x'.scale a) := by
  obtain ⟨d,hd,rfl⟩ := h.expr
  exact ⟨h.pair.scale _, .scale a d, hd, C.emit_scale ..⟩

lemma sup (h : Green P C F x x') (k : Green P C F y y') :
    Green P C F (x ⊔ y) (x' ⊔ y') := by
  obtain ⟨d,hd,rfl⟩ := h.expr
  obtain ⟨e,he,rfl⟩ := k.expr
  exact ⟨h.pair.sup k.pair, .min d e, ⟨hd,he⟩, C.emit_min ..⟩

end Green

/-- Priority seed with prescribed positive support (typically a kernel). -/
def Fuel (P : ScorePair L L') (C : Cartridge μ Lᵒᵈ) (F : GField) (k : L) : Prop :=
  ∃ x x', Green P C F x x' ∧ x.gt 0 = k

lemma Fuel.bot : Fuel P C F ⊥ :=
  ⟨_,_,Green.const (-1),bot_unique (le_trans (Score.gt_le_ge _ _) (by simp))⟩

lemma Fuel.sup {a b} (h : Fuel P C F a) (k : Fuel P C F b) :
    Fuel P C F (a ⊔ b) := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,k,rfl⟩ := k
  exact ⟨_,_,h.sup k, Score.gt_sup ..⟩

/-- Boostable score pairs (on a child). -/
def Boost (P : ScorePair L L') (C : Cartridge μ Lᵒᵈ) (F : GField)
    (q : RankProjection L M) (q' : RankProjection L' M')
    (x : Score M) (x' : Score M') : Prop :=
  ∃ u v, Rise q x u ∧ Rise q' x' v ∧ ∀ n, Green P C F (u n) (v n)

namespace Boost

lemma proj (ker : P.cut (q.comap ⊥) (q'.comap ⊥))
    (fuel : Fuel P C F (q.comap ⊥)) {u v} (h : Green P C F u v) :
    Boost P C F q q' (q.score u) (q'.score v) := by
  obtain ⟨f,g,p,e⟩ := fuel
  have e' := ((p.pair.gt 0).eq ker).mp e
  obtain ⟨a,_,low,_⟩ := h.pair.bounded.1
  exact ⟨_, _, Rise.project low e, Rise.project (((P.const a).le h.pair).mp low) e',
    fun _ => h.sup ((p.scale _).shift _)⟩

lemma const (ker : P.cut (q.comap ⊥) (q'.comap ⊥))
    (fuel : Fuel P C F (q.comap ⊥)) (a) :
    Boost P C F q q' (.constant a) (.constant a) := by
  simpa only [q.score_const, q'.score_const] using proj ker fuel (Green.const a)

variable {x y : Score M} {x' y' : Score M'}

lemma gt (ker : P.cut (q.comap ⊥) (q'.comap ⊥))
    (h : Boost P C F q q' x x') (t) :
    Marked (P.project q q' ker) (x.gt t) (x'.gt t) := by
  obtain ⟨_,_,hx,hx',h⟩ := h
  refine ⟨_, _, q.gc.monotone_l.comp (hx.mono_gt t),
    q'.gc.monotone_l.comp (hx'.mono_gt t), fun n => ((h n).pair.gt t).project ker,
    ?_, ?_⟩ <;> simp only [Function.comp_apply]
  · rw [← q.gc.l_iSup, hx.limit, q.mc]
  · rw [← q'.gc.l_iSup, hx'.limit, q'.mc]

omit [CutOK M] [CutOK M'] in
lemma shift (h : Boost P C F q q' x x') (a) :
    Boost P C F q q' (x.addConst a) (x'.addConst a) := by
  obtain ⟨_,_,hx,hx',h⟩ := h
  exact ⟨_,_,hx.shift _,hx'.shift _,fun n => (h n).shift _⟩

lemma scale (ker : P.cut (q.comap ⊥) (q'.comap ⊥))
    (fuel : Fuel P C F (q.comap ⊥))
    (h : Boost P C F q q' x x') (a) :
    Boost P C F q q' (x.scale a) (x'.scale a) := by
  rcases lt_or_ge 0 a with ha|ha
  · obtain ⟨_,_,hx,hx',h⟩ := h
    exact ⟨_,_,hx.scale ha,hx'.scale ha,fun n => (h n).scale _⟩
  · rw [Score.scale_neg_or_zero _ ha, Score.scale_neg_or_zero _ ha]
    exact const ker fuel 0

lemma sup (h : Boost P C F q q' x x') (k : Boost P C F q q' y y') :
    Boost P C F q q' (x ⊔ y) (x' ⊔ y') := by
  obtain ⟨_,_,hx,hx',h⟩ := h
  obtain ⟨_,_,hy,hy',k⟩ := k
  exact ⟨_,_,hx.sup hy,hx'.sup hy',fun n => (h n).sup (k n)⟩

lemma add (blaze : Blazing P C F)
    (h : Boost P C F q q' x x') (k : Boost P C F q q' y y') :
    Boost P C F q q' (x+y) (x'+y') := by
  obtain ⟨_,_,hx,hx',h⟩ := h
  obtain ⟨_,_,hy,hy',k⟩ := k
  exact ⟨_,_,hx.add hy,hx'.add hy',fun n => blaze (h n) (k n)⟩

end Boost

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
