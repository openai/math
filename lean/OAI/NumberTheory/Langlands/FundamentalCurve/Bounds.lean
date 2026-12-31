module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Selection
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context.ContextPair

/-!
# Closure and bounds on contexts

Lemma `fc:topos:bounds`, exact identification of arity-two operators
and division on two-leg backgrounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Function _root_.CategoryTheory Context TimeGroup
open scoped Ac

variable {G : Ground} {A : Arena G} {c d : Context G.Z}

namespace Scores

variable {M N P : Type} {s : Scores A M} {t : Scores A N} {u : Scores A P}

namespace Growth

theorem of_le {f g} (hf : s.Growth c f) (h : ∀ x, t.height (g x) ≤ s.height (f x)) :
    t.Growth c g :=
  fun y => let ⟨_, p, e⟩ := hf y; ⟨_, p, fun x a => (h x).trans (e x a)⟩

theorem clear {m} (h : s.Clear m) : s.Growth c (fun _ => m) :=
  fun _ => ⟨0, le_rfl, fun _ _ => by rw [h.ht, zero_mul]⟩

theorem le_add {f g h} (hf : s.Growth c f) (hg : t.Growth c g)
    (le : ∀ x, u.height (h x) ≤ s.height (f x) + t.height (g x)) :
    u.Growth c h :=
  fun y => let ⟨_, p, a⟩ := hf y; let ⟨_, q, b⟩ := hg y
           ⟨_, add_nonneg p q, fun x e => by
             rw [add_mul]; exact (le x).trans (add_le_add (a x e) (b x e))⟩

private theorem le_sum (x : Fin c.n → G.Z) (i) : scale (x i) ≤ ∑ j, scale (x j) :=
  Finset.single_le_sum (fun _ _ => (scale_pos _).le) (Finset.mem_univ i)

theorem subst {f} (hf : s.Growth d f) (v : c ⟶ d) : s.Growth c (fun x => f (v.act x)) := by
  intro y
  obtain ⟨C, p, e⟩ := hf (v.act y)
  refine ⟨C * ∑ i, scale (v.label i).z,
    mul_nonneg p (Finset.sum_nonneg (fun _ _ => (scale_pos _).le)), ?_⟩
  intro x h
  apply (e _ ?_).trans
  · rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) p
    rw [Subst.act, Label.eval, smul_eq_mul, scale_mul]
    exact mul_le_mul_of_nonneg_left (le_sum ..) (scale_pos _).le
  · intro i j r
    simp only [Subst.act, Label.eval, smul_eq_mul]
    have k := h _ _ (v.good r)
    simp only [div_eq_mul_inv] at k
    simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc]
    rw [mul_assoc (v.label i).z, k, ← mul_assoc (v.label i).z]

variable [AddCommGroup M] [s.Laws]

theorem unary {m} (h : s.rat m) (i : c.Label) :
    s.Growth c (fun x => s.tr (i.eval x) m) := by
  have p := mul_nonneg (scale_pos i.z).le (s.height_nonneg h)
  refine fun _ => ⟨_, p, fun x _ => ?_⟩
  rw [s.height_tr _ h, Label.eval, smul_eq_mul, scale_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (le_sum ..) p

theorem cluster {f : (Fin c.n → G.Z) → M}
    (k : Fin c.n) (hc : ∀ i, c.part.r i k) (hf : s.Covariant f) : s.Growth c f := by
  intro y
  have r := (hf.strict y).rat
  have p := mul_nonneg (scale_pos (y k)⁻¹).le (s.height_nonneg r)
  refine ⟨_, p, fun x e => ?_⟩
  have a : f x = s.tr ((y k)⁻¹ * x k) (f y) := by
    rw [← hf.equivariant]
    exact congrArg f (funext (fun i => by
      rw [← mul_assoc, ← div_eq_mul_inv, ← e i k (hc i), div_mul_cancel]))
  rw [a, s.height_tr _ r, scale_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (le_sum ..) p

end Growth

theorem Pres.growth {i r} (e : s.Pres t r i) {f} (h : ∀ x, s.rat (f x)) :
    t.Growth c (fun x => i (f x)) ↔ s.Growth c f := by
  constructor
  · intro a y
    obtain ⟨C, p, k⟩ := a y
    refine ⟨C / r, div_nonneg p e.pos.le, fun x b => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ e.pos, ← e.height (h x)]
    exact k x b
  · intro a y
    obtain ⟨C, p, k⟩ := a y
    refine ⟨C * r, mul_nonneg p e.pos.le, fun x b => ?_⟩
    rw [e.height (h x), mul_right_comm C]
    exact mul_le_mul_of_nonneg_right (k x b) e.pos.le

end Scores

namespace Wires.Denoms

variable {k : Type} [Field k] {W : Wires A k} {X Y Z X' Y' : W.C}
  {D : W.Denoms} {f g : (Fin c.n → G.Z) → Mor X Y}

namespace Generated

theorem congr (hf : D.Generated c f) (e : ∀ x, f x = g x) :
    D.Generated c g := funext e ▸ hf

theorem pos (hf : D.Generated c f) : 0 < c.n := by
  induction hf with
  | binary _ i => exact Fin.pos i.leg
  | limit _ _ _ _ a => exact a 0
  | _ => assumption

theorem substLabels (hf : D.Generated c f) (l : Fin c.n → d.Label) :
    D.Generated d (fun p => f (fun i => (l i).eval p)) := by
  induction hf with
  | binary h i j =>
    exact (binary h (i.z • l i.leg) (j.z • l j.leg)).congr (fun _ => by
      rw [eval_smul, eval_smul]; rfl)
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V p a => exact a.amp V p
  | inverse _ a b h k => exact k.inverse (fun _ => a _) (fun _ => b _) (fun _ => h _)
  | limit _ _ h s a => exact .limit _ a (h.pull _) (fun _ => s _)

variable [W.Laws]

theorem unary (i : c.Label) {m : Mor X Y} (h : W.score.Strict m) :
    D.Generated c (fun x => W.score.tr (i.eval x) m) :=
  binary (Selected.left h) i i

theorem clear (p : 0 < c.n) {m : Mor X Y} (h : W.score.Clear m) :
    D.Generated c (fun _ => m) :=
  binary (Selected.clear h) (c.coord ⟨_, p⟩) (c.coord ⟨_, p⟩)

theorem wr (hf : D.Generated c f) (V) : D.Generated c (fun x => f x ▷ₐ V) := by
  rcases (W.size_nonneg V).eq_or_lt with p|p
  · exact (clear hf.pos W.score.clear_zero).congr (fun _ =>
      (W.eq_zero_src (by rw [W.size_tensor, ← p, mul_zero]) _).symm)
  · exact hf.amp V p

theorem wl (hf : D.Generated c f) (V) : D.Generated c (fun x => V ◁ₐ f x) :=
  ((clear hf.pos (W.clear_inv (W.clear_tBraid X V))).seq
    ((hf.wr V).seq (clear hf.pos (W.clear_tBraid ..)))).congr
    (fun _ => by rw [tBraid_nat, IsoA.inv_hom_seq])

theorem tensor {g : (Fin c.n → G.Z) → Mor X' Y'} (hf : D.Generated c f) (hg : D.Generated c g) :
    D.Generated c (fun x => f x ⊗ₐ g x) :=
  ((hf.wr _).seq (hg.wl _)).congr (fun _ => wr_seq_wl ..)

end Generated

namespace Background

theorem congr (hf : D.Background c f) (e : ∀ x, f x = g x) :
    D.Background c g := funext e ▸ hf

theorem subst (hf : D.Background c f) (u : d ⟶ c) :
    D.Background d (fun x => f (u.act x)) :=
  ⟨hf.generated.substLabels u.label, hf.growth.subst u⟩

variable [W.Laws]

theorem clear (p : 0 < c.n) {m : Mor X Y} (h : W.score.Clear m) :
    D.Background c (fun _ => m) :=
  ⟨.clear p h, .clear h⟩

theorem unary (i : c.Label) {m : Mor X Y} (h : W.score.Strict m) :
    D.Background c (fun x => W.score.tr (i.eval x) m) :=
  ⟨.unary i h, .unary h.rat i⟩

variable [D.Laws] [G.LambdaRules] [A.Top]

theorem rat (hf : D.Background c f) (x) : W.score.rat (f x) :=
  (hf.covariant.strict x).rat

theorem add (hf : D.Background c f) (hg : D.Background c g) :
    D.Background c (f + g) :=
  ⟨hf.generated.add hg.generated, hf.growth.le_add hg.growth
    (fun x => W.score.height_add (hf.rat x) (hg.rat x))⟩

theorem seq {g : (Fin c.n → G.Z) → Mor Y Z} (hf : D.Background c f) (hg : D.Background c g) :
    D.Background c (fun x => f x ≫ₐ g x) :=
  ⟨hf.generated.seq hg.generated, hf.growth.le_add hg.growth
    (fun x => W.seq.height (hf.rat x) (hg.rat x))⟩

theorem neg (hf : D.Background c f) : D.Background c (-f) :=
  (hf.seq (clear hf.generated.pos (W.clear_aid _).neg)).congr (fun _ => by simp)

theorem transport (hf : D.Background c f)
    (i : IsoA X X') (j : IsoA Y Y') (hi : W.score.Clear i.hom) (hj : W.score.Clear j.hom) :
    D.Background c (fun x => i.inv ≫ₐ f x ≫ₐ j.hom) :=
  (clear hf.generated.pos (W.clear_inv hi)).seq (hf.seq (clear hf.generated.pos hj))

theorem wr (hf : D.Background c f) (V) : D.Background c (fun x => f x ▷ₐ V) := by
  rcases (W.size_nonneg V).eq_or_lt with p|p
  · exact (clear hf.generated.pos W.score.clear_zero).congr (fun _ =>
      (W.eq_zero_src (by rw [W.size_tensor, ← p, mul_zero]) _).symm)
  · exact ⟨hf.generated.wr V, ((W.whisker _ p).growth hf.rat).mpr hf.growth⟩

theorem wl (hf : D.Background c f) (V) : D.Background c (fun x => V ◁ₐ f x) :=
  ((hf.wr V).transport _ _ (W.clear_tBraid ..) (W.clear_tBraid ..)).congr
    (fun _ => by rw [tBraid_nat, IsoA.inv_hom_seq])

theorem tensor {g : (Fin c.n → G.Z) → Mor X' Y'} (hf : D.Background c f) (hg : D.Background c g) :
    D.Background c (fun x => f x ⊗ₐ g x) :=
  ((hf.wr _).seq (hg.wl _)).congr (fun _ => wr_seq_wl ..)

theorem inverse {g} (hf : D.Background c f)
    (hl : ∀ x, f x ≫ₐ g x = aid _) (hr : ∀ x, g x ≫ₐ f x = aid _)
    (hg : ∀ x, W.score.Strict (g x)) : D.Background c g :=
  ⟨hf.generated.inverse hl hr hg, hf.growth.of_le
    (fun x => ((W.inverse ⟨_, _, hl x, hr x⟩).height (hf.rat x)).le)⟩

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] in
theorem limit (f : ℕ → (Fin c.n → G.Z) → Mor X Y) (hf : ∀ n, D.Background c (f n))
    (h : W.score.UnifRank f g) (s : ∀ x, W.score.Strict (g x))
    (b : W.score.Growth c g) : D.Background c g :=
  ⟨.limit f (fun n => (hf n).generated) h s, b⟩

open Filter Topology

theorem limit_bounded (f : ℕ → (Fin c.n → G.Z) → Mor X Y) (hf : ∀ n, D.Background c (f n))
    (h : W.score.UnifRank f g)
    (b : ∀ y : Fin c.n → G.Z, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Fin c.n → G.Z, (∀ i j, c.part.r i j → x i / x j = y i / y j) →
        ∀ n, W.score.height (f n x) ≤ C * ∑ i, scale (x i)) :
    D.Background c g := by
  have cap (x : Fin c.n → G.Z) (a : ℝ) (ha : ∀ n, W.score.height (f n x) ≤ a) :
      W.score.rat (g x) ∧ W.score.height (g x) ≤ a := by
    let : MetricSpace (Mor X Y) := W.score.rankMetric
    have lim : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
      tendsto_iff_dist_tendsto_zero.mpr (h.at_rank x)
    obtain ⟨z, r, k, e⟩ := W.complete_height a (fun n => f n x)
      (fun n => ⟨(hf n).rat x, ha n⟩)
      (fun ε he => let ⟨N, p⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq ε he
                   ⟨N, fun _ hm _ hn => (p _ hm _ hn).le⟩)
    rw [tendsto_nhds_unique lim (tendsto_iff_dist_tendsto_zero.mpr e)]
    exact ⟨r, k⟩
  refine limit f hf h ?_ ?_
  · intro x
    obtain ⟨_, _, a⟩ := b x
    have r := (cap x _ (a x (fun _ _ _ => rfl))).1
    exact ⟨r, fun p => (W.closed_strictAt p (fun n => f n x) _
      (fun n => ((hf n).covariant.strict x).strictAt p) r (h.at_rank x)).ok⟩
  · intro y
    obtain ⟨_, p, a⟩ := b y
    exact ⟨_, p, fun x e => (cap x _ (a x e)).2⟩

end Background

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem Generated.cluster (hf : D.Generated c f) (h : ∀ i j, c.part.r i j) :
    D.Background c f := ⟨hf, .cluster ⟨_, hf.pos⟩ (fun _ => h ..) hf.covariant⟩

variable {p : Setoid (Fin 2)}

theorem Selected.labels₂ {f : G.Z → G.Z → Mor X Y} (hf : D.Selected f)
    (i j : (two G.Z p).Label) :
    D.Selected (fun x y => f (i.eval ![x, y]) (j.eval ![x, y])) := by
  rcases i with ⟨i, u⟩
  rcases j with ⟨j, v⟩
  have h := hf.shift u v
  have s := hf.eligible.strict u v
  have e := hf.eligible.equivariant u v
  change Fin 2 at i j
  revert i j
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, h⟩, Fin.forall_fin_two.mpr ⟨h.flip, ?_⟩⟩
  · exact (left s).congr (fun _ _ => (e _).symm)
  · exact (right s).congr (fun _ _ => (e _).symm)

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] in
theorem Selected.two {f : G.Z → G.Z → Mor X Y} (hf : D.Selected f) (p) :
    D.Generated (Context.two G.Z p) (fun x => f (x 0) (x 1)) :=
  (Generated.binary hf (coord _ 0) (coord _ 1)).congr (fun _ => by rw [eval_coord, eval_coord])

theorem Generated.selected [W.AmpPack] {f : (Fin (two G.Z p).n → G.Z) → Mor X Y}
    (hf : D.Generated (two G.Z p) f) :
    D.Selected (fun x y => f ![x, y]) := by
  induction hf with
  | binary h i j => exact h.labels₂ i j
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V _ a => exact a.amp V
  | inverse _ l r h a => exact a.inverse (fun _ _ => l _) (fun _ _ => r _) (fun _ _ => h _)
  | limit _ _ h s a =>
    exact .limit _ a (h.pull (fun p : G.Z × G.Z => ![p.1, p.2])) (fun _ _ => s _)

variable (D) in
/-- Background in binary function notation. -/
abbrev Binary (p : Setoid (Fin 2)) (a : G.Z → G.Z → Mor X Y) : Prop :=
  D.Background (two G.Z p) (fun x => a (x 0) (x 1))

theorem Binary.selected [W.AmpPack] {f : G.Z → G.Z → Mor X Y} (hf : D.Binary p f) :
    D.Selected f := hf.generated.selected

theorem Selected.binary {f : G.Z → G.Z → Mor X Y} (hf : D.Selected f) :
    D.Binary ⊤ f :=
  (hf.two _).cluster (fun _ _ => trivial)

theorem Has.binary {U} {d : G.Z → G.Z → Mor X Y} (h : D.Has U d) (p) :
    D.Binary p d := by
  let S := two G.Z p
  obtain ⟨_, _, _, ha, hb, e|e⟩ := D.factor h
  · exact ((Background.unary (S.coord 1) ha).seq (Background.unary (S.coord 0) hb)).congr
      (fun _ => by rw [eval_coord, eval_coord, e])
  · exact ((Background.unary (S.coord 0) ha).seq (Background.unary (S.coord 1) hb)).congr
      (fun _ => by rw [eval_coord, eval_coord, e])

theorem Binary.division [W.AmpPack]
    {f : G.Z → G.Z → Mor X Y} {d : G.Z → G.Z → Mor Z Y} {U F}
    (hf : D.Binary p f) (hd : D.Has U d)
    (h : U.Envelope F) (ht : G.Tests W.score.nu F f) :
    ∃ q, D.Binary p q ∧ Quotient U d f q := by
  obtain ⟨q, hq, a⟩ := hf.selected.exists_division hd h ht
  refine ⟨_, ⟨hq.two _, ?_⟩, a⟩
  have bg := hd.binary p
  apply hf.growth.le_add bg.growth
  intro v
  let x := v 0
  let y := v 1
  rcases (U.nonneg (x / y)).eq_or_lt with k|k
  · obtain ⟨e, he, _⟩ := D.pole hd x y k.symm
    have eq := e.seq_hom_eq_iff.mp (he ▸ a.seq x y)
    have r : W.score.rat e.hom := he ▸ bg.rat v
    change W.score.height (q x y) ≤ _ + W.score.height (d x y)
    rw [eq, ← he, ← (W.inverse e).height r]
    exact W.seq.height (hf.rat v) ((W.inverse e).rat r)
  · change W.score.height (q x y) ≤ _
    rw [a.zero x y k, W.score.height_zero]
    exact add_nonneg (W.score.height_nonneg (hf.rat v)) (W.score.height_nonneg (bg.rat v))

end Wires.Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve
