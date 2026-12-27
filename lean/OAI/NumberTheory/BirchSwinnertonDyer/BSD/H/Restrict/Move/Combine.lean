module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Move.Aggregate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Excess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Theorem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Search
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Ok.Moves

@[expose] public noncomputable section

/-!
# Pricing by cost in the secondary body

We use submodularity of cost, with a rebate from comparisons at
many places. Scores in the rebate are in zoomed units. For the cost
there is additional normalization by the step currency.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary

variable {ι : Type} [Fintype ι] {r : Round ι}
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V : Type} {wt : V → ℝ} {A : Body X wt} {B : Body Y wt}

namespace Mint

def Fin (B : Body Y wt) (x : Y) := B.cost x ≠ ⊤

def cost (B : Body Y wt) (d : ℝ) (x : Y) := (B.cost x).untopD 0 / d

variable {x y : Y} {d : ℝ}

lemma eqn (hd : 0 < d) (hx : Fin B x) : B.cost x = ((cost B d x * d : ℝ) : WithTop ℝ) := by
  rw [cost,div_mul_cancel₀ _ hd.ne']
  generalize h : B.cost x = u
  cases u
  · exact (hx h).elim
  · rfl

lemma bounds (hd : 0 < d) {b : ℝ} (h : B.cost x ≤ ((b*d : ℝ) : WithTop ℝ)) :
    Fin B x ∧ cost B d x ≤ b := by
  have hx : Fin B x := (h.trans_lt (WithTop.coe_lt_top _)).ne
  rw [eqn hd hx,WithTop.coe_le_coe] at h
  exact ⟨hx, le_of_mul_le_mul_right h hd⟩

lemma bot : Fin B ⊥ := by simp [Fin]
lemma zero : cost B d ⊥ = 0 := by simp [cost]

lemma nonneg (hd : 0 < d) (hx : Fin B x) : 0 ≤ cost B d x := by
  have h := B.cost_nonneg x
  rw [eqn hd hx,← WithTop.coe_zero,WithTop.coe_le_coe] at h
  exact nonneg_of_mul_nonneg_left h hd

lemma closed (hx : Fin B x) (hy : Fin B y) : Fin B (x ⊓ y) ∧ Fin B (x ⊔ y) :=
  WithTop.add_ne_top.mp ((B.cost_submod x y).trans_lt
    (lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨hx,hy⟩))).ne

lemma cutback (hd : 0 < d) (hx : Fin B x) (hy : Fin B y) {b : ℝ}
    (h : B.cost (x ⊓ y) + B.cost (x ⊔ y) + ↑(b*d) ≤ B.cost x + B.cost y) :
    cost B d (x ⊔ y) + cost B d (x ⊓ y) ≤ cost B d x + cost B d y - b := by
  obtain ⟨hi,hs⟩ := closed hx hy
  rw [eqn hd hx,eqn hd hy,eqn hd hi,eqn hd hs,← WithTop.coe_add,← WithTop.coe_add,
    ← WithTop.coe_add,WithTop.coe_le_coe] at h
  apply le_of_mul_le_mul_right _ hd
  linear_combination h

lemma submod (hd : 0 < d) (hx : Fin B x) (hy : Fin B y) :
    cost B d (x ⊔ y) + cost B d (x ⊓ y) ≤ cost B d x + cost B d y := by
  rw [← sub_zero (cost B d x + _)]
  apply cutback hd hx hy
  simpa using B.cost_submod x y

variable {l h : ℝ}

lemma gap (g : Score Y) (y : Y) (l : ℝ) (hh : 0 < h) :
    (∫ t in l..l+h, size (g.level t ⊓ y)) =
      h * (size y - ∫ t in (0:ℝ)..1, dirDist y (g.level (l + h*t))) := by
  have e := intervalIntegral.integral_comp_add_mul (a:=0) (b:=1)
    (fun t => size (g.level t ⊓ y)) hh.ne' l
  rw [smul_eq_mul,mul_zero,add_zero,mul_one,eq_inv_mul_iff_mul_eq₀ hh.ne'] at e
  rw [← e]
  have sp (t : ℝ) : size (g.level t ⊓ y) = size y - dirDist y (g.level t) := by
    rw [inf_comm,eq_sub_iff_add_eq,size_inf_add_dirDist]
  simp_rw [sp]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (gap_integrable y g (fun _ _ e => add_le_add le_rfl (mul_le_mul_of_nonneg_left e hh.le)))]
  simp

variable [CompleteSpace Y] (T : Twin A B)
    (hr : r.Ready) (hm : size (⊤:X) = r.W) {s : Stage r}

include hr

lemma zoom_large (s : Stage r) : √r.W ≤ s.Δ := by
  rw [Stage.Δ]
  apply le_mul_of_one_le_right (sqrt_nonneg _)
  exact (one_le_pow₀ hr.one_le_N).trans (hr.Λ_ten s)

include hm

lemma one {f g : Score X} {α b : ℝ} {v : V}
    (ha : 0 < α) (hs : A.Similar f g v α r.tiny) (hh : 0 < h)
    (hb : dirDist ((s.zoom T.G f).level l) x +
      (∫ t in (0:ℝ)..1, dirDist y ((s.zoom T.G g).level (l + h*t))) ≤ b) :
    ∃ d : ℝ, 0 ≤ d ∧
      α * (s.Δ * (h * (dirDist y x - b) - r.tiny)) ≤ B.bonus v d x y := by
  have t := T.bonus_similar (hr.Δ_pos s) ha (le_add_of_nonneg_right (a:=l) hh.le) hs x y
  rw [add_sub_cancel_left, gap _ _ _ hh, inf_comm x, hm] at t
  refine ⟨_,mul_nonneg (mul_nonneg ha.le (hr.Δ_pos s).le) hh.le,le_trans ?_ t⟩
  have e := mul_le_mul_of_nonneg_left (zoom_large hr s) (mul_nonneg ha.le r.tiny_pos.le)
  rw [← size_inf_add_dirDist y x]
  unfold Stage.zoom at hb
  have dh := hr.Δ_pos s
  linear_combination e + α*s.Δ*h*hb

lemma rebate {jump : V → ℝ} {M : ℝ} (p : 0 < M) (hx : Fin B x) (hy : Fin B y)
    {q R} (offer : Offer r (A.effects jump) (M*q) R) (hq : 0 ≤ q)
    (l : ℝ) {h} (hh : 0 < h) (b)
    (hb : ∀ f g, R f g →
      dirDist ((s.zoom T.G f).level l) x +
      (∫ t in (0:ℝ)..1, dirDist y ((s.zoom T.G g).level (l + h*t))) ≤ b) :
    cost B (M*s.Δ) (x ⊔ y) + cost B (M*s.Δ) (x ⊓ y) ≤
      cost B (M*s.Δ) x + cost B (M*s.Δ) y - q * (h * (dirDist y x - b) - r.tiny) := by
  set z := h * (dirDist y x - b) - r.tiny
  have pd := mul_pos p (hr.Δ_pos s)
  rcases le_total z 0 with hz | hz
  · rw [le_sub_iff_add_le]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq hz)).trans (submod pd hx hy)
  obtain ⟨S,α,hα,use⟩ := offer
  simp only [Body.effects_weight] at hα
  simp only [Body.effects_similar] at use
  apply cutback pd hx hy
  refine le_trans ?_ (B.excess_of S (fun v => α v * (s.Δ*z)) x y ?_)
  · refine add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)
    simp_rw [← mul_assoc (wt _) _ (s.Δ*z)]
    rw [← Finset.sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right hα (mul_nonneg (hr.Δ_pos s).le hz))
    exact le_of_eq (by ring)
  · intro v hv
    obtain ⟨ha,f,g,hfg,hs⟩ := use v hv
    exact one T hr hm ha (hs.elim id Body.Similar.symm) hh (hb f g hfg)

variable [CompleteSpace X]

omit [CompleteSpace Y] in
lemma cheap {M : ℝ} (p : 0 < M) {f : Score X} (hf : f.Bounded)
    (hc : A.Cheap f (M*r.tiny)) (l : ℝ) :
    Fin B ((s.zoom T.G f).level l) ∧
      cost B (M*s.Δ) ((s.zoom T.G f).level l) ≤ r.tiny := by
  rw [Stage.zoom,Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s))]
  apply bounds (mul_pos p (hr.Δ_pos s))
  have nn := mul_nonneg p.le r.tiny_pos.le
  refine (T.cost_high_crude hf hc nn _).trans (WithTop.coe_le_coe.mpr ?_)
  rw [hm]
  apply (mul_le_mul_of_nonneg_right (zoom_large hr s) nn).trans
  exact le_of_eq (by ring)

omit hm in
lemma fee_product : (1 + 1 / r.N) * (1 + r.fee) ≤ 1 + 2*r.fee := by
  have q : 2 / (r.N : ℝ) ≤ r.fee :=
    (div_le_div_of_nonneg_right (by linarith only [hr.one_le_L]) hr.N_pos.le).trans hr.fee_n
  have h : 1 + r.fee ≤ 2 := by linarith only [hr.less_fee]
  have := hr.N_pos
  have t := div_le_div_of_nonneg_right h this.le
  linear_combination q+t

omit hm in
lemma high {M : ℝ} (p : 0 < M) (ht : s.Tails T.G)
    {F : Score X} (hF : s.Standard F) (hc : A.Cheap F (M*(1+r.fee))) {j} (hj : |j| ≤ log r.L) :
    Fin B (s.hi T.G F j) ∧
    cost B (M*s.Δ) (s.hi T.G F j) ≤ (1 + 2*r.fee)*size (s.hi T.G F j) + 2*s.τ := by
  apply bounds (mul_pos p (hr.Δ_pos s))
  set y := s.hi T.G F j
  have e : y = (T.G F).level (s.threshold j / s.Δ⁻¹) :=
    Score.level_scale _ (inv_pos.mpr (hr.Δ_pos s)) _
  have hp : 0 < F.inner F := by rw [hF.inner]; exact mul_pos hr.W_pos (pow_pos (hr.σ_pos _) _)
  have c := T.cost_high hF.bounded hc hp (s.threshold j / s.Δ⁻¹)
  rw [← e] at c
  refine c.trans (WithTop.coe_le_coe.mpr ?_)
  calc
    _ = ((T.G F).deg y / (√r.W * s.σ * s.T) * (1+r.fee)) * (M*s.Δ) := by
      stage_pos hr.toOk s
      rw [hF.inner,hF.trace,Stage.T,Stage.Δ]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg p.le (hr.Δ_pos s).le)
      apply (mul_le_mul_of_nonneg_right (ht.degree hF hj)
        (add_nonneg zero_le_one hr.fee_pos.le)).trans
      rw [add_mul,mul_right_comm _ (size _),mul_comm (s.τ)]
      exact add_le_add (mul_le_mul_of_nonneg_right (fee_product hr) (size_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith only [hr.less_fee]) (hr.τ_pos _).le)

variable {jump : V → ℝ}

def ledger (ht : s.Tails T.G) {M : ℝ} (p : 0 < M) :
    Ledger s (A.effects jump) T.G M where
  finite := Fin B
  cost := cost B (M*s.Δ)
  bot := bot
  sup hx hy := (closed hx hy).2
  inf hx hy := (closed hx hy).1
  nonneg := nonneg (mul_pos p (hr.Δ_pos s))
  zero := zero
  submod := submod (mul_pos p (hr.Δ_pos s))
  rebate hx hy _ _ offer := rebate T hr hm p hx hy offer
  cheap lo hi := cheap T hr hm p ⟨_,_,lo,hi⟩
  high := high T hr p ht

lemma trusted (ht : s.Tails T.G) :
    Trusted s (A.effects jump) T.G := by
  refine ⟨ht,?_,fun _ p => ⟨ledger T hr hm ht p⟩⟩
  intro f g hf hg
  rw [Stage.zoom, T.G_add hf.l2 hg.l2, Score.scale_add]
  rfl

end Mint
end BSD.H.Restrict.Move

/-!
# Assembling for twin bodies
-/

namespace BSD.H.Restrict.Move

open Real SharedCat P2 Primary _root_.Filter Filter

section

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {V : Type} {wt : V → ℝ} {A : Body X wt} {B : Body Y wt}
variable {ι : Type} [Fintype ι] [LinearOrder ι] {r : Round ι}
variable {I : Ink ι} {g : Layout I X} {w : Showcase I}
variable {jump : V → ℝ} {η : ℝ}

namespace Court

variable (hp : Court r g w (A.effects jump) η) (T : Twin A B)

omit [CompleteSpace Y] in
lemma permit {s : Stage r} {f : Score X} (hf : f ∈ (hp.bank s Finset.univ).set) :
    r.Permit T.G (fun s => hp.cut s T.G) s (f.scale s.σ⁻¹) := by
  have hf' := ((hp.bank_good s _).std hf).bounded
  refine ⟨hf'.scale _, fun j => ?_⟩
  change _ ≤ hp.cut s T.G j
  rw [cut,Bank.join]
  apply le_iSup₂_of_le f hf
  rw [T.G_scale hf'.l2,Score.level_scale _ (inv_pos.mpr (sqrt_pos_of_pos hp.W_pos)),
    Score.level_scale _ (inv_pos.mpr (hp.σ_pos s)),
    Stage.hi,Stage.zoom,Score.level_scale _ (inv_pos.mpr (hp.Δ_pos s))]
  apply le_of_eq; congr 1
  have := hp.Λ_pos s
  rw [Stage.threshold,Stage.Δ]
  simp only [div_inv_eq_mul]; field_simp

lemma search (hs : r.slack ≤ 1/2) : r.Search T.G (fun s => hp.cut s T.G) := by
  apply Round.search_of_cert hp.toOk hs hp.mass T.size_target T.broad
  apply Round.certificate hp.toOk (hs.trans (by norm_num)) hp.layout hp.tint.symm
    hp.good.qty_lo hp.good.inj_low hp.good.high_low
  intro s e b c a h hx hl hh hk
  exact hp.permit T (hp.start s e b c ⟨hh,hl,h.tint.symm ▸ hp.tint,hk⟩ h hx)

include hp

lemma tails (s : Stage r) : s.Tails T.G := by
  exact hp.toOk.tails s hp.mass T.broad

lemma endgame (s : Stage r) : hp.Endgame s T.G := by
  intro b z hz
  refine hp.toOk.bin_mass s hp.mass T.broad hp.layout b (w.zone - s.ℓ/2) (hp.finish s b)
    (fun _ => hp.seed_shape ..) (fun _ _ => rfl) (fun _ _ => rfl)
    ?_ hz
  intro c
  change w.zone + (r.center b c - 1/2) * s.ℓ = _
  ring

lemma row (hs : r.slack ≤ 1/2) :
    Focus r g w T.G B.cost (fun s => hp.cut s T.G) (fun s => hp.path s T.G) := by
  apply hp.focus (fun s => Mint.trusted T hp.toReady hp.mass (hp.tails T s)) (hp.endgame T)
    (hp.search T hs) (fun _ f => (T.G_l2 f).scale _)
    (fun s => Mint.ledger T hp.toReady hp.mass (hp.tails T s) zero_lt_one)
  intro s x hx
  change B.cost x ≤ ↑(Mint.cost B (1*s.Δ) x * s.Δ)
  rw [one_mul]
  exact (Mint.eqn (hp.Δ_pos s) hx).le

end Court
end

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {V : ℕ → Type} {wt : ∀ n, V n → ℝ}
  {A : ∀ n, Body (X n) (wt n)} {B : ∀ n, Body (Y n) (wt n)}
variable {ι : Type} [Fintype ι] [LinearOrder ι] {I : ℕ → Ink ι}
  {g : ∀ n, Layout (I n) (X n)} {s : ∀ n, Showcase (I n)}
  {jump : ∀ n, V n → ℝ}

theorem assemble (T : ∀ n, Twin (A n) (B n))
    {W δ : ℝ} (hδ : 0 < δ) (hm : ∀ n, size (⊤ : X n) = W)
    (h : ∀ᶠ n in atTop, (g n).Good W ∧
      (s n).Good (g n) ((A n).effects (jump n)) W n δ)
    {u : Ultrafilter ℕ} (hu : ↑u ≤ (atTop : Filter ℕ)) :
    Nonempty (Scope W (fun n => Round.sample ι n W ((I n).frac (s n).star))
      s g (fun n => (T n).G) (fun n => (B n).cost) u) := by
  let r n := Round.sample ι n W ((I n).frac (s n).star)
  have hr : Pace r W := ⟨fun _ => rfl,fun _ => rfl,Round.sample_k ..⟩
  refine Scope.make hr hu ?_ (fun n => (B n).cost_nonneg)
  obtain ⟨_,h0⟩ := h.exists
  filter_upwards [h,Round.sample_ok ι h0.1.pos,hr.ready,hr.rel hδ,
    (Round.tendsto_slack hr.k).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn ok ready rel slack
  have hp : Court (r n) (g n) (s n) ((A n).effects (jump n)) δ :=
    ⟨ready (ok _ hn.2.star ((I n).frac_le_one _)),hn.1,hm n,rfl,hn.2,rel⟩
  exact ⟨_,_, hp.row (T n) slack⟩

end BSD.H.Restrict.Move

end OAI.NumberTheory.BirchSwinnertonDyer
