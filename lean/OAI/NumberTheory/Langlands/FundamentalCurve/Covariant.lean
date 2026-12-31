module

public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Criteria
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology

/-! Closure of eligibility in general arity. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology Function
open scoped Ac

variable {G : Ground} {A : Arena G} {S M N : Type}
  [AddCommGroup M] [AddCommGroup N] {s : Scores A M} {t : Scores A N}

namespace Scores

namespace UnifRank

variable {f : ℕ → S → M} {g : S → M}

theorem pull (h : s.UnifRank f g) {S' : Type} (u : S' → S) :
    s.UnifRank (fun n x => f n (u x)) (fun x => g (u x)) := by
  intro ε he
  filter_upwards [h ε he] with n hn x using hn _

theorem approx (h : s.UnifRank f g) (ε : ℝ) (he : 0 < ε) :
    ∃ n, ∀ x, s.rank (f n x - g x) < ε := (h ε he).exists

theorem at_rank [s.Laws] (h : s.UnifRank f g) (x : S) :
    Tendsto (fun n => s.rank (f n x - g x)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => .of_forall (fun _ => ha.trans_le (s.rank_nonneg _)), ?_⟩
  intro ε he
  filter_upwards [h ε he] with n hn using hn _

theorem exists_approx {p : (S → M) → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ a, p a ∧ ∀ x, s.rank (a x - g x) < ε) :
    ∃ f, (∀ n, p (f n)) ∧ s.UnifRank f g := by
  obtain ⟨u, _, hu, htu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f hf ha using fun n => h _ (hu n)
  refine ⟨_, hf, ?_⟩
  intro ε he
  filter_upwards [htu.eventually (gt_mem_nhds he)] with n hn x
  exact (ha n x).trans hn

end UnifRank

/-- Joint eligibility on a group with a right action (no laws needed) and
residue equivalence relations (no laws needed). -/
structure Position (G : Ground) (S : Type) where
  shift : S → G.Z → S
  rel : G.Pt → S → S → Prop

def Position.pair (G : Ground) : Position G (G.Z × G.Z) where
  shift x z := (x.1 * z, x.2 * z)
  rel χ x y := x.1 • χ = y.1 • χ ∧ x.2 • χ = y.2 • χ

def Position.pi (G : Ground) (ι : Type) : Position G (ι → G.Z) where
  shift x z i := x i * z
  rel χ x y := ∀ i, x i • χ = y i • χ

structure Compatible [Group S] [TopologicalSpace S]
    (s : Scores A M) (r : Position G S) (f : S → M) : Prop where
  strict (x) : s.Strict (f x)
  shift (x z) : f (r.shift x z) = s.tr z (f x)
  uc : s.RightUC f
  residue (χ) {x y} : r.rel χ x y → s.tan (A.inc χ) (f x) = s.tan (A.inc χ) (f y)

theorem compatible_pair {f} :
    s.Compatible (.pair G) (uncurry f) ↔ s.Eligible f :=
  ⟨fun h => ⟨fun x y => h.strict (x, y), fun x y => h.shift (x, y), h.uc,
    fun χ x y z w h₁ h₂ => h.residue χ (x := (x, z)) (y := (y, w)) ⟨h₁, h₂⟩⟩,
   fun h => ⟨fun _ => h.strict _ _, fun _ => h.equivariant _ _, h.uc,
    fun χ _ _ h₁ => h.residue χ h₁.1 h₁.2⟩⟩

theorem compatible_pi {ι} {f} :
    s.Compatible (.pi G ι) f ↔ s.Covariant f :=
  ⟨fun h => ⟨h.strict, h.shift, h.uc, h.residue⟩,
   fun h => ⟨h.strict, h.equivariant, h.uc, h.residue⟩⟩

/-- Score-preserving additive map. We bundle the hypotheses to
facilitate moving between word and pool. -/
structure Embeds (s : Scores A M) (t : Scores A N) (b : ℝ) (i : M → N) : Prop
    extends Pres s t b i where
  sub (x y) : i (x - y) = i x - i y

namespace Embeds

variable {i : M → N} {b : ℝ} (e : s.Embeds t b i)
include e

theorem zero : i 0 = 0 := by simpa using e.sub 0 0

theorem injective [s.Laws] [t.Laws] : Injective i := by
  intro x y h
  have := e.rank (x - y)
  rw [e.sub, h, sub_self, t.rank_zero] at this
  exact sub_eq_zero.mp (s.rank_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_right e.pos.ne'))

private theorem all_iff {B : Type} {l : Filter B} {f g : B → S → M} :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x, t.rank (i (f n x) - i (g n x)) < ε) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ x, s.rank (f n x - g n x) < ε := by
  simp_rw [← e.sub, e.rank]
  constructor <;> intro h ε he
  · filter_upwards [h _ (mul_pos he e.pos)] with n hn x using
      (mul_lt_mul_iff_left₀ e.pos).mp (hn x)
  · filter_upwards [h _ (div_pos he e.pos)] with n hn x using
      (lt_div_iff₀ e.pos).mp (hn x)

theorem unifRank {f : ℕ → S → M} {g : S → M} :
    t.UnifRank (fun n x => i (f n x)) (fun x => i (g x)) ↔ s.UnifRank f g :=
  e.all_iff

variable [Group S] [TopologicalSpace S]

theorem rightUC {f : S → M} : t.RightUC (fun x => i (f x)) ↔ s.RightUC f := e.all_iff

variable [s.Laws] [t.Laws]

theorem compatible {r : Position G S} {f} :
    t.Compatible r (fun x => i (f x)) ↔ s.Compatible r f := by
  constructor
  · intro h
    have hs x := e.strict_iff.mp (h.strict x)
    refine ⟨hs, fun x z => e.injective ?_, e.rightUC.mp h.uc, ?_⟩
    · rw [← e.tr z (hs x).rat, h.shift]
    · intro χ x y hy
      apply e.injective
      rw [← e.tan ((hs x).strictAt _), ← e.tan ((hs y).strictAt _)]
      exact h.residue χ hy
  · intro h
    refine ⟨fun x => e.strict (h.strict x), fun x z => ?_, e.rightUC.mpr h.uc, ?_⟩
    · rw [h.shift, e.tr z (h.strict x).rat]
    · intro χ x y hy
      rw [e.tan ((h.strict x).strictAt _), e.tan ((h.strict y).strictAt _), h.residue χ hy]

end Embeds

variable (s) [s.Laws]

theorem rk_symm (x y) : s.rank (x - y) = s.rank (y - x) := by rw [← s.rank_neg, neg_sub]

theorem rk_triangle (x y z) : s.rank (x - z) ≤ s.rank (x - y) + s.rank (y - z) := by
  simpa using s.rank_add (x - y) (y - z)

theorem eq_of_rk {x y} (h : ∀ ε : ℝ, 0 < ε → s.rank (x - y) < ε) : x = y := by
  by_contra hn
  exact lt_irrefl _ (h _ (s.rank_pos.mpr (sub_ne_zero.mpr hn)))

variable {s} [Group S] [TopologicalSpace S] {r : Position G S}

omit [s.Laws] in
theorem RightUC.of_add {P : Type} [AddCommGroup P] {p : Scores A P} {f g h}
    (hf : s.RightUC f) (hg : t.RightUC g)
    (le : ∀ x y : S, p.rank (h x - h y) ≤ s.rank (f x - f y) + t.rank (g x - g y)) :
    p.RightUC h := by
  intro ε he
  filter_upwards [hf _ (half_pos he), hg _ (half_pos he)] with z h₁ h₂ x
  exact ((le _ _).trans_lt (add_lt_add (h₁ _) (h₂ _))).trans_eq (add_halves ε)

namespace Compatible

theorem add {f g} (hf : s.Compatible r f) (hg : s.Compatible r g) :
    s.Compatible r (f + g) where
  strict x := (hf.strict x).add (hg.strict x)
  shift x z := by
    simp only [Pi.add_apply, hf.shift, hg.shift, s.tr_add z (hf.strict x).rat (hg.strict x).rat]
  uc := hf.uc.of_add hg.uc fun x y => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact s.rank_add ..
  residue χ x y e := by
    have h a := s.tan_add ((hf.strict a).strictAt (A.inc χ)) ((hg.strict a).strictAt _)
    rw [Pi.add_apply, Pi.add_apply, h, h, hf.residue χ e, hg.residue χ e]

theorem limit (f : ℕ → S → M) (hf : ∀ n, s.Compatible r (f n))
    {g} (h : s.UnifRank f g) (hg : ∀ x, s.Strict (g x)) : s.Compatible r g where
  strict := hg
  shift x z := by
    refine s.eq_of_rk (fun ε he => ?_)
    obtain ⟨n, hn⟩ := h.approx _ (half_pos he)
    refine (s.rk_triangle _ (f n (r.shift x z)) _).trans_lt
      ((add_lt_add ((s.rk_symm _ _).trans_lt (hn _)) ?_).trans_eq (add_halves ε))
    have a := ((hf n).strict x).rat
    have b := (hg x).rat
    rw [(hf n).shift, ← s.tr_sub z a b, s.rank_tr z (s.rat_sub a b)]
    exact hn _
  uc := by
    intro ε he
    obtain ⟨n, hn⟩ := h.approx _ (show 0 < ε / 3 by positivity)
    filter_upwards [(hf n).uc _ (show 0 < ε / 3 by positivity)] with z hz x
    refine (s.rk_triangle _ (f n (z * x)) _).trans_lt ?_
    have h₂ := (s.rk_triangle _ (f n x) _).trans_lt (add_lt_add (hz x) (hn x))
    refine (add_lt_add ((s.rk_symm _ _).trans_lt (hn _)) h₂).trans_eq ?_
    ring
  residue χ x y e := by
    refine s.eq_of_rk (fun ε he => ?_)
    obtain ⟨n, hn⟩ := h.approx _ (half_pos he)
    let p := A.inc χ
    have a x : s.rank (s.tan p (f n x) - s.tan p (g x)) < ε / 2 := by
      have a := ((hf n).strict x).strictAt p
      have b := (hg x).strictAt p
      rw [← s.tan_sub a b]
      exact (s.rank_tan_le (a.sub b)).trans_lt (hn x)
    refine (s.rk_triangle _ (s.tan (A.inc χ) (f n x)) _).trans_lt
      ((add_lt_add ((s.rk_symm _ _).trans_lt (a x)) ?_).trans_eq (add_halves ε))
    rw [(hf n).residue χ e]
    exact a y

omit [s.Laws] in
theorem pull {T : Type} [Group T] [TopologicalSpace T] {t : Position G T} {f}
    (hf : s.Compatible r f)
    (a v : T → S) (hv : Tendsto v (𝓝 1) (𝓝 1)) (act : ∀ x y, a (x * y) = v x * a y)
    (sh : ∀ x z, a (t.shift x z) = r.shift (a x) z)
    (res : ∀ χ x y, t.rel χ x y → r.rel χ (a x) (a y)) :
    s.Compatible t (fun x => f (a x)) where
  strict _ := hf.strict _
  shift x z := by rw [sh, hf.shift]
  uc := by
    intro ε he
    filter_upwards [hv.eventually (hf.uc ε he)] with z hz x
    rw [act]
    exact hz _
  residue χ x y e := hf.residue χ (res χ x y e)

theorem clear {m} (h : s.Clear m) : s.Compatible r (fun _ => m) where
  strict _ := h.strict
  shift _ z := (s.tr_clear z h).symm
  uc := fun _ he => .of_forall fun _ _ => by simpa
  residue _ _ _ _ := rfl

theorem unary [A.Top] {m} (h : s.Strict m) (a : S → G.Z) (ha : Tendsto a (𝓝 1) (𝓝 1))
    (mul : ∀ x y, a (x * y) = a x * a y)
    (sh : ∀ x z, a (r.shift x z) = a x * z)
    (res : ∀ χ x y, r.rel χ x y → a x • χ = a y • χ) :
    s.Compatible r (fun x => s.tr (a x) m) where
  strict _ := h.tr _
  shift x z := by rw [sh, s.tr_mul _ _ h.rat]
  uc := by
    intro ε he
    filter_upwards [ha.eventually ((s.tendsto_tr h.rat).eventually (gt_mem_nhds he))] with z hz x
    have r := s.rat_tr (a z) h.rat
    rw [mul, s.tr_mul _ _ h.rat, ← s.tr_sub _ r h.rat, s.rank_tr _ (s.rat_sub r h.rat)]
    exact hz
  residue χ x y e := by
    rw [s.tan_tr _ _ (h.strictAt _), s.tan_tr _ _ (h.strictAt _),
      ← A.inc_smul, ← A.inc_smul, res χ x y e]

end Compatible

omit [s.Laws] in
theorem Eligible.eval {c : Context G.Z} (i j : c.Label) {f} (hf : s.Eligible f) :
    s.Covariant (fun p => f (i.eval p) (j.eval p)) := by
  apply compatible_pi.mp
  let v (k : c.Label) (p : Fin c.n → G.Z) := k.eval p * k.z⁻¹
  have hv k : Tendsto (v k) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (v k) := by unfold v Context.Label.eval; fun_prop
    simpa [v, Context.Label.eval] using hc.tendsto 1
  refine (compatible_pair.mpr hf).pull (fun p => (i.eval p, j.eval p))
    (fun p => (v i p, v j p)) ((hv i).prodMk_nhds (hv j)) ?_ ?_ ?_
  · simp [v, Context.Label.eval, mul_assoc]
  · simp [Position.pi, Position.pair, Context.Label.eval, mul_assoc]
  · intro χ x y e
    have e : ∀ k, x k • χ = y k • χ := e
    simp [Position.pair, Context.Label.eval, mul_smul, e]

end Scores

variable {k : Type} [Field k] (W : Wires A k) [W.Laws] {X Y Z : W.C}

namespace Wires

open CategoryTheory.Langlands

theorem embeds_wr (V) (h : 0 < W.size V) :
    W.score.Embeds W.score (W.size V) (fun f : Mor X Y => f ▷ₐ V) :=
  ⟨W.whisker V h, fun _ _ => sub_tMap ..⟩

/-- `q` divides `f` by `d`, is zero unless `d` is rationally split. -/
structure Dividing (f : Mor X Z) (d : Mor Y Z) (q : Mor X Y) : Prop where
  seq : q ≫ₐ d = f
  condition : q = 0 ∨ ∃ e, W.score.rat e ∧ d ≫ₐ e = aid _

namespace Dividing

variable {W} {f f' : Mor X Z} {d d' : Mor Y Z} {q q' : Mor X Y}

private theorem bound_aux (h : W.Dividing f d q) (h' : W.Dividing f' d' q') (hne : q ≠ 0) :
    W.score.rank (q - q') ≤ W.score.rank (f - f') + W.score.rank (d - d') := by
  obtain ⟨e, _, he⟩ := h.condition.resolve_left hne
  calc
    _ = W.score.rank (((q - q') ≫ₐ d) ≫ₐ e) := by rw [Mor.seq_assoc, he, Mor.seq_aid]
    _ ≤ W.score.rank ((q - q') ≫ₐ d) := W.seq.rank_left ..
    _ = W.score.rank (f - (q' ≫ₐ d)) := by rw [Mor.sub_seq, h.seq]
    _ ≤ _ := (W.score.rk_triangle _ _ _).trans (add_le_add_right (by
      rw [W.score.rk_symm, ← h'.seq, ← Mor.seq_sub]; exact W.seq.rank_right ..) _)

theorem bound (h : W.Dividing f d q) (h' : W.Dividing f' d' q') :
    W.score.rank (q - q') ≤ W.score.rank (f - f') + W.score.rank (d - d') := by
  by_cases a : q ≠ 0
  · exact h.bound_aux h' a
  by_cases b : q' ≠ 0
  · rw [W.score.rk_symm q, W.score.rk_symm f, W.score.rk_symm d]
    exact h'.bound_aux h b
  rw [not_ne_iff.mp a, not_ne_iff.mp b, sub_self, W.score.rank_zero]
  exact add_nonneg (W.score.rank_nonneg _) (W.score.rank_nonneg _)

theorem unique (h : W.Dividing f d q) (h' : W.Dividing f d q') : q = q' :=
  sub_eq_zero.mp (W.score.rank_eq_zero.mp (le_antisymm (by simpa using h.bound h')
    (W.score.rank_nonneg _)))

theorem tr (h : W.Dividing f d q) (hd : W.score.rat d) (hq : W.score.rat q) (z) :
    W.Dividing (W.score.tr z f) (W.score.tr z d) (W.score.tr z q) where
  seq := by rw [← W.seq.tr z hq hd, h.seq]
  condition := by
    rcases h.condition with e | ⟨e, he, a⟩
    · left; rw [e, W.score.tr_zero]
    · exact .inr ⟨_, W.score.rat_tr z he,
        by rw [← W.seq.tr z hd he, a, W.score.tr_clear z (W.clear_aid _)]⟩

end Dividing

structure DivisionOK (f : Mor X Z) (d : Mor Y Z) (q : Mor X Y) : Prop where
  strict : W.score.Strict q
  gen : W.Dividing f d q
  tan (p) : W.Dividing (W.score.tan p f) (W.score.tan p d) (W.score.tan p q)

theorem divisionOK {f : Mor X Z} {d : Mor Y Z} {q : Mor X Y}
    (hd : W.score.Strict d) (hq : W.score.Strict q) (g : W.Dividing f d q)
    (h : ∀ p, W.score.tan p q ≠ 0 → ∃ e, W.score.StrictAt p e ∧ d ≫ₐ e = aid _) :
    W.DivisionOK f d q where
  strict := hq
  gen := g
  tan p := by
    have a := hd.strictAt p
    refine ⟨by rw [← W.seq.tan (hq.strictAt p) a, g.seq], ?_⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    obtain ⟨e, he, b⟩ := h p hn
    exact ⟨_, (W.score.clear_tan he).rat,
      by rw [← W.seq.tan a he, b, W.score.tan_clear p (W.clear_aid _)]⟩

end Wires

namespace Scores.Compatible

variable {W} [Group S] [TopologicalSpace S] {r : Position G S}

theorem seq {f : S → Mor X Y} {g : S → Mor Y Z}
    (hf : W.score.Compatible r f) (hg : W.score.Compatible r g) :
    W.score.Compatible r (fun x => f x ≫ₐ g x) where
  strict x := (hf.strict x).seq (hg.strict x)
  shift x z := by rw [hf.shift, hg.shift, W.seq.tr z (hf.strict x).rat (hg.strict x).rat]
  uc := hf.uc.of_add hg.uc fun x y => (W.score.rk_triangle _ (f y ≫ₐ g x) _).trans (by
    rw [← Mor.sub_seq, ← Mor.seq_sub]
    exact add_le_add (W.seq.rank_left ..) (W.seq.rank_right ..))
  residue χ x y e := by
    have h x := W.seq.tan ((hf.strict x).strictAt (A.inc χ)) ((hg.strict x).strictAt _)
    rw [h, h, hf.residue χ e, hg.residue χ e]

theorem division {f : S → Mor X Z} {d : S → Mor Y Z} {q}
    (hf : W.score.Compatible r f) (hd : W.score.Compatible r d)
    (h : ∀ x, W.DivisionOK (f x) (d x) (q x)) :
    W.score.Compatible r q where
  strict x := (h x).strict
  shift x z := (h _).gen.unique (by
    rw [hf.shift, hd.shift]
    exact (h x).gen.tr (hd.strict x).rat (h x).strict.rat z)
  uc := hf.uc.of_add hd.uc fun x y => (h x).gen.bound (h y).gen
  residue χ x y e := ((h x).tan _).unique (by
    rw [hf.residue χ e, hd.residue χ e]
    exact (h y).tan _)

theorem inverse {f : S → Mor X Y} {g}
    (hf : W.score.Compatible r f)
    (hl : ∀ x, f x ≫ₐ g x = aid _) (hr : ∀ x, g x ≫ₐ f x = aid _)
    (hg : ∀ x, W.score.Strict (g x)) :
    W.score.Compatible r g :=
  division (clear (W.clear_aid _)) hf fun x => W.divisionOK (hf.strict x) (hg x)
    ⟨hr x, .inr ⟨_, (hg x).rat, hl x⟩⟩ (fun _ _ => ⟨_, (hg x).strictAt _, hl x⟩)

end Scores.Compatible
end OAI.NumberTheory.Langlands.FundamentalCurve
