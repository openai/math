module

public import OAI.NumberTheory.BSD.C10.Variation.Dual
public import OAI.NumberTheory.BSD.C10.Variation.Flux
public import OAI.NumberTheory.BSD.C11.B.Box
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Var

open DualVariation Penalty

variable {ι : Type} [Fintype ι] {L : Type*}

abbrev Pad (L : Type*) := WithTop (WithBot L)

def tuck (x : L) : Pad L := WithTop.some (WithBot.some x)

def Pad.wrap {M : Type*} (k t : M) (f : L → M) (A : Pad L) : M :=
  WithTop.recTopCoe t (WithBot.recBotCoe k f) A

theorem monotone_tuck [Preorder L] : Monotone (tuck (L := L)) :=
  fun _ _ h => WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr h)

@[elab_as_elim]
theorem Pad.cases {motive : Pad L → Prop}
    (bot : motive ⊥) (top : motive ⊤) (tuck : ∀ x, motive (tuck x)) (A : Pad L) :
    motive A := WithTop.recTopCoe top (WithBot.recBotCoe bot tuck) A

theorem Pad.monotone_wrap [Preorder L] {M : Type*} [Preorder M]
    {k t : M} {f : L → M} (h : k ≤ t) (hk : ∀ x, k ≤ f x)
    (ht : ∀ x, f x ≤ t) (hf : Monotone f) :
    Monotone (wrap k t f) := by
  intro A B hab
  cases A using Pad.cases <;> cases B using Pad.cases
  · exact le_rfl
  · exact h
  · exact hk _
  · exact (WithTop.coe_lt_top _ |>.not_ge hab).elim
  · exact le_rfl
  · simp [Var.tuck] at hab
  · exact (WithBot.bot_lt_coe _ |>.not_ge (WithTop.coe_le_coe.mp hab)).elim
  · exact ht _
  · exact hf (WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hab))

variable [RankLat L]

def melt : Pad L → L := Pad.wrap ⊥ ⊤ id

@[simp] theorem melt_tuck (x : L) : melt (tuck x) = x := rfl
@[simp] theorem melt_bot : melt (⊥ : Pad L) = ⊥ := rfl
@[simp] theorem melt_top : melt (⊤ : Pad L) = ⊤ := rfl

theorem monotone_melt : Monotone (melt (L := L)) :=
  Pad.monotone_wrap bot_le (fun _ => bot_le) (fun _ => le_top) monotone_id

variable (a : ℝ) (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (Y : QHerm ι) (μ : Sampler (Probe ι)) (b : ℝ)

def Reg (p : Penalty (Pad L)) : Prop :=
  ∀ x ∈ p, D.reg (melt x)

@[simp] theorem reg_one (x y) : Reg D (one x y) ↔ D.reg (melt y) := by simp [Reg]
@[simp] theorem reg_add (p q) : Reg D (p + q) ↔ Reg D p ∧ Reg D q := by
  simp [Reg, or_imp, forall_and]

def desk (p : Penalty (Pad L)) (w : Probe ι) : ℝ :=
  W w.1 (b + w.2) (p.push melt)

/-- Step data, internally using rewards already clamped to the step interval. -/
structure Ticket (ι : Type) (L : Type*) where
  A : Pad L
  B : Pad L
  ℓ : ℝ
  p : Penalty (Pad L)
  v : QCol ι
  f : ℝ
  r : Penalty (Pad L)
  k : ℝ

variable (d : Ticket ι L)

structure Ticket.Ok : Prop where
  left : D.reg (melt d.A)
  right : D.reg (melt d.B)
  le : d.A ≤ d.B
  pos : 0 < d.ℓ
  fixed : Reg D d.p
  reward : Reg D d.r
  range : ∀ C ∈ d.r, C ∈ Icc d.A d.B
  bid : ∀ U ∈ Icc (melt d.A) (melt d.B), D.reg U →
    ⟪D.d U - D.d (melt d.A), Y⟫ + d.f * (len U - len (melt d.A)) +
      d.r.sum (fun C => len (U ⊓ melt C) - len (melt d.A)) ≤ d.k
  der : μ.Derivable (drift a Y d.v)

namespace Ticket

def atLabel (C : Pad L) := one d.ℓ C + d.p

def change {α : Type*} (V : Penalty (Pad L) → α → ℝ) (C : Pad L) (w : α) : ℝ :=
  V (d.atLabel C) w - V (d.atLabel d.A) w

def price (V : Penalty (Pad L) → Probe ι → ℝ) : ℝ :=
  d.f * μ.mean (d.change V d.B) + d.r.sum (fun C => μ.mean (d.change V C)) +
    μ.D (drift a Y d.v) (d.change V d.B) - d.ℓ * d.k

end Ticket

variable {J : Type*} (l : Filter J) (Ψ : Penalty (Pad L) → J → ℝ)

def Say {P : Type*} (Ψ : P → J → ℝ) (p q : P) (r : ℝ) : Prop :=
  AtMost (fun j => Ψ q j - Ψ p j) l (-r)

/-- Hypotheses: potential, asymptotic bound by step prices, terminal limit. -/
structure Ledger (e : Biform ι) : Prop where
  ne : NeBot l
  eqv (p q) : (∀ g, p.sum g = q.sum g) → Ψ p =ᶠ[l] Ψ q
  step (d : Ticket ι L) : d.Ok a D Y μ →
    Say l Ψ (d.atLabel d.A) (d.atLabel d.B) (d.price a Y μ (desk W b))
  terminal : Tendsto (fun j => Ψ (one (2*b) ⊤) j - Ψ (one (2*b) ⊥) j)
    l (𝓝 (μ.mean (fun w => e (QHerm.rankOne w.1) Y)))

variable {a D W Y μ b l Ψ} {e : Biform ι}

private theorem Say.trans {P : Type*} {F : P → J → ℝ} {p q r : P} {s t : ℝ}
    (h : Say l F p q s) (k : Say l F q r t) :
    Say l F p r (s + t) := by
  unfold Say
  rw [neg_add_rev]
  exact (AtMost.add k h).congr (Eventually.of_forall fun _ => sub_add_sub_cancel ..)

private theorem say_sum {P U I : Type*} [Fintype I] {F : P → J → ℝ}
    (Q : U → P) {x y : I → U} {u v : U}
    (tele : ∀ f : U → ℝ, ∑ i, (f (y i) - f (x i)) = f v - f u)
    {s : I → ℝ} (h : ∀ i, Say l F (Q (x i)) (Q (y i)) (s i)) :
    Say l F (Q u) (Q v) (∑ i, s i) := by
  unfold Say
  rw [← Finset.sum_neg_distrib]
  exact (AtMost.sum (fun i _ => h i)).congr (Eventually.of_forall fun j =>
    tele (fun w => F (Q w) j))

private theorem Ledger.rewire (h : Ledger a D W Y μ b l Ψ e)
    {p q p' q' : Penalty (Pad L)} {s : ℝ} (k : Say l Ψ p q s)
    (hp : ∀ g, p.sum g = p'.sum g) (hq : ∀ g, q.sum g = q'.sum g) :
    Say l Ψ p' q' s :=
  AtMost.congr k ((h.eqv q q' hq).sub (h.eqv p p' hp))

private theorem desk_eq (hb : BoxField a D W) (w : Probe ι)
    {p : Penalty (Pad L)} (hp : Reg D p) {t : ℝ} {q : Penalty L}
    (hq : ∀ x ∈ q, D.reg x)
    (he : ∀ g : L → ℝ, g ⊤ = 0 →
      p.sum (fun x => g (melt x)) = q.sum g + (b + w.2 - t) * g ⊥) :
    desk W b p w = W w.1 t q := by
  obtain ⟨M,_,i,r,hr⟩ := hb.horizontal w.1
  have he' (x : M) : ((p.push melt).push i).cost x =
      (q.push i).cost x + (b + w.2 - t) * len x := by
    rw [push_cost, push_cost, push_sum, he (fun y => gap x (i y)),
      len_eq_zero.mp ((hr.len_eq ⊥).trans len_bot)]
    · simp only [gap_of_ge bot_le, len_bot, sub_zero]
    · rw [hr.embed.top, gap_of_le le_top]
  have hp' : ∀ x ∈ p.push melt, D.reg x := fun _ hx => by
    obtain ⟨_,hy,rfl⟩ := (mem_push ..).mp hx
    exact hp _ hy
  rw [desk, ← hr.pressure _ _ hp', ← hr.pressure _ _ hq]
  apply le_antisymm
  · exact r.pressure_le fun x hx => by
      cash only [he' x, r.le_pressure hx t (q.push i)]
  · exact r.pressure_le fun x hx => by
      cash only [he' x, r.le_pressure hx (b + w.2) ((p.push melt).push i)]

private theorem len_clamp {A B U : L} (ha : A ≤ U) (hb : U ≤ B) (S : L) :
    len (U ⊓ clamp A B S) - len A = len (U ⊓ S) - len (A ⊓ S) := by
  have h := gap_sub_clamp ha hb S
  rw [sup_comm S A, sup_inf_assoc_of_le S (ha.trans hb), gap_eq, gap_eq, gap_eq] at h
  unfold clamp
  cash only [h]

namespace Ledger

/-! ### Interior grid -/

variable {N M : ℝ}

private def ballast (M : ℝ) : Penalty (Pad L) := one M ⊥ + one M ⊤
private def side (N M : ℝ) (A : Pad L) := one (2*N) A + ballast M
private def roll (N M : ℝ) (A B : L) (z : ℝ) :=
  charge N (tuck A) (tuck B) z + ballast M

private theorem cell (h : Ledger a D W Y μ (N+M) l Ψ e)
    (box : BoxField a D W) (hm : 0 ≤ M)
    {A B : L} (ha : D.reg A) (hb : D.reg B) (hab : A ≤ B)
    {x y : ℝ} (hx : -N ≤ x) (hy : y ≤ N) (hxy : x < y)
    {c : Bid ι L} (hc : Valid a D Y μ A c) :
    Say l Ψ (roll N M A B y) (roll N M A B x) (term W a Y μ N A B x y c) := by
  let d : Ticket ι L := ⟨tuck A, tuck B, y-x,
    one (N+x) (tuck A) + one (N-y) (tuck B) + ballast M,
    c.v, c.f, c.reward.push (fun S => tuck (clamp A B S)), c.cost⟩
  have reg S (hs : S ∈ c.reward) : D.reg (clamp A B S) :=
    D.reg_sup ha (D.reg_inf (hc.reg _ hs) hb)
  have ok : d.Ok a D Y μ := by
    refine ⟨ha,hb,monotone_tuck hab,sub_pos.mpr hxy,?_,?_,?_,?_,hc.der⟩
    · simp [d, ballast, ha, hb]
    · intro t ht
      obtain ⟨S,hs,rfl⟩ := (mem_push ..).mp ht
      exact reg S hs
    · intro t ht
      obtain ⟨S,_,rfl⟩ := (mem_push ..).mp ht
      exact ⟨monotone_tuck le_sup_left, monotone_tuck (sup_le hab inf_le_right)⟩
    · intro U hu ru
      change U ∈ Icc A B at hu
      simp only [d, push_sum, melt_tuck, len_clamp hu.1 hu.2]
      exact hc.bound U ru
  have left : ∀ g, (d.atLabel d.A).sum g = (roll N M A B y).sum g := by
    intro g
    simp only [d, Ticket.atLabel, roll, charge, add_sum, one_sum,
      max_eq_left (sub_nonneg.mpr hxy.le), max_eq_left (neg_le_iff_add_nonneg'.mp hx),
      max_eq_left (neg_le_iff_add_nonneg'.mp (hx.trans hxy.le))]
    ring
  have right : ∀ g, (d.atLabel d.B).sum g = (roll N M A B x).sum g := by
    intro g
    simp only [d, Ticket.atLabel, roll, charge, add_sum, one_sum,
      max_eq_left (sub_nonneg.mpr hxy.le), max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (sub_nonneg.mpr (hxy.le.trans hy))]
    ring
  have atEnd (C : Pad L) (z : ℝ) (r : D.reg (melt C))
      (hr : ∀ g, (d.atLabel C).sum g = (roll N M A B z).sum g) w :
      desk W (N+M) (d.atLabel C) w = W w.1 (N+w.2) (charge N A B z) := by
    refine desk_eq box w (by simp [Ticket.atLabel, ok.fixed, r]) (by simp [charge, ha, hb]) ?_
    intro g hg
    rw [hr]
    simp [roll, ballast, charge, hg, max_eq_left hm]
  have hδ : d.change (desk W (N+M)) d.B = delta W N A B x y := by
    funext w
    rw [Ticket.change, atEnd _ _ ok.left left, atEnd _ _ ok.right right, delta]
  suffices term W a Y μ N A B x y c = d.price a Y μ (desk W (N+M)) by
    rw [this]
    exact h.rewire (h.step d ok) left right
  rw [Ticket.price, hδ, term]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl ?_) rfl) rfl
  rw [show d.r = c.reward.push (fun S => tuck (clamp A B S)) from rfl, push_sum]
  refine c.reward.sum_congr fun S hs => SFunc.congr _ fun w => ?_
  rw [Ticket.change, atEnd _ _ ok.left left, viaDelta]
  refine congrArg₂ _ (desk_eq box w
    (by simp [Ticket.atLabel, ok.fixed, reg S hs]) (by simp [viaCharge, ha, hb, reg S hs]) ?_).symm rfl
  intro g hg
  simp [d, viaCharge, Ticket.atLabel, ballast, hg, max_eq_left hm]
  ring

private theorem interior (h : Ledger a D W Y μ (N+M) l Ψ e)
    (box : BoxField a D W) (hm : 0 ≤ M)
    {I K : Type} [Fintype I] [Fintype K] {A B : I → L} (hp : CutPath D A B)
    {x y : K → ℝ} (hg : Grid N x y) (c : I → K → Bid ι L)
    (hc : ∀ i j, Valid a D Y μ (A i) (c i j)) :
    Say l Ψ (side N M (tuck ⊥)) (side N M (tuck ⊤))
      (∑ i, ∑ j, term W a Y μ N (A i) (B i) (x j) (y j) (c i j)) := by
  apply say_sum (fun u => side N M (tuck u)) hp.tele
  intro i
  refine h.rewire (say_sum _ hg.tele fun j => h.cell box hm
    (hp.regA i) (hp.regB i) (hp.le i) (hg.left j) (hg.right j) (hg.lt j) (hc i j)) ?_ ?_
  · simp [roll, charge, side, two_mul]
  · simp [roll, charge, side, two_mul]

/-! ### Extra steps -/

set_option backward.isDefEq.respectTransparency false in
private theorem simple (h : Ledger a D W Y μ b l Ψ e)
    {A B : Pad L} {ℓ : ℝ} {p : Penalty (Pad L)}
    (ha : D.reg (melt A)) (hb : D.reg (melt B)) (hab : A ≤ B)
    (hl : 0 < ℓ) (hp : Reg D p) (f k : ℝ) (P : Probe ι → ℝ)
    (bid : ∀ U ∈ Icc (melt A) (melt B), D.reg U →
      ⟪D.d U - D.d (melt A), Y⟫ + f * (len U - len (melt A)) ≤ k)
    (price : ∀ w ∈ μ.supp, P w =
      f * (desk W b (one ℓ B + p) w - desk W b (one ℓ A + p) w) - ℓ * k) :
    Say l Ψ (one ℓ A + p) (one ℓ B + p) (μ.mean P) := by
  let d : Ticket ι L := ⟨A,B,ℓ,p,0,f,0,k⟩
  have h0 : drift a Y d.v = 0 := by simp [d, drift]
  have eq : μ.mean P = d.price a Y μ (desk W b) := by
    rw [Ticket.price, h0, μ.congr price, SFunc.sub, SFunc.const_mul, Sampler.mean_const]
    simp only [d, Sampler.D_zero, LinearMap.zero_apply, zero_sum, add_zero]
    rfl
  rw [eq]
  refine h.step d ⟨ha,hb,hab,hl,hp,by simp [d, Reg],by simp [d],?_,?_⟩
  · simpa only [d, zero_sum, add_zero] using bid
  · rw [h0]
    exact μ.derivable_zero

private theorem bridge (h : Ledger a D W Y μ (N+M) l Ψ e) (hn : 0 < N)
    {A B : Pad L} (ha : D.reg (melt A)) (hab : A ≤ B) (he : melt A = melt B) :
    Say l Ψ (side N M A) (side N M B) 0 := by
  rw [← μ.mean_const 0]
  refine h.simple ha (he ▸ ha) hab (by positivity) (by simp [ballast]) 0 0 _ ?_ (by simp)
  rw [← he]
  simp

private def Wide (a : ℝ) (μ : Sampler (Probe ι)) (b : ℝ) : Prop :=
  ∀ w ∈ μ.supp, a * ‖w.1‖^2 + |w.2| ≤ b

private theorem Wide.endpoints (wide : Wide a μ b) (box : BoxField a D W)
    {w : Probe ι} (hw : w ∈ μ.supp) :
    W w.1 (w.2-b) 0 = 0 ∧ W w.1 (b+w.2) 0 = (b+w.2) * total L := by
  obtain ⟨M,_,i,r,hr⟩ := box.horizontal w.1
  rw [← neg_neg (w.2-b), ← hr.call]
  constructor
  · exact (box.bounded hr).call (by cash only [wide w hw, le_abs_self w.2])
  · have e := (box.bounded hr).put (s := -(b+w.2))
      (by cash only [wide w hw, neg_le_abs w.2])
    rw [Degree.put_eq, hr.call, neg_neg, hr.d_top box.toBoxBase, hr.total_eq] at e
    cash only [e]

private theorem enter (h : Ledger a D W Y μ (N+M) l Ψ e)
    (box : BoxField a D W) (hy : 0 ≤ Y) (hn : 0 < N) (hm : 0 < M) (hw : Wide a μ (N+M)) :
    Say l Ψ (one (2*(N+M)) ⊥) (side N M ⊥)
      (μ.mean fun w => -(a*Y.trace) * W w.1 (w.2-N) 0) := by
  let p : Penalty (Pad L) := one (2*N) ⊥ + one M ⊥
  have hn' : 0 ≤ 2*N := by positivity
  have hb' : 0 ≤ 2*(N+M) := by positivity
  refine h.rewire (h.simple (A := ⊥) (B := ⊤) D.reg_bot D.reg_top bot_le hm
    (p := p) (by simp [p]) (-(a*Y.trace)) 0 _ ?_ ?_) ?_ ?_
  · intro U _ hU
    have he := (box.bounded_scalar Y hy).upper hU
    rw [QDegree.d_scalar] at he
    simp only [melt_bot, D.d_bot, sub_zero, len_bot]
    cash only [he]
  · intro w wμ
    rw [desk_eq box w (t := w.2-N) (q := 0) (by simp [p]) (by simp),
        desk_eq box w (t := w.2-(N+M)) (q := 0) (by simp [p]) (by simp),
        (hw.endpoints box wμ).1, sub_zero, mul_zero, sub_zero]
    all_goals
      intro g hg
      simp [p, max_eq_left hn', max_eq_left hm.le, hg]
      ring
  · intro g
    simp [p, max_eq_left hn', max_eq_left hm.le, max_eq_left hb']
    ring
  · intro g
    simp [side, p, ballast]
    ring

private theorem leave (h : Ledger a D W Y μ (N+M) l Ψ e)
    (box : BoxField a D W) (hy : 0 ≤ Y) (hn : 0 < N) (hm : 0 < M) (hw : Wide a μ (N+M)) :
    Say l Ψ (side N M ⊤) (one (2*(N+M)) ⊤)
      (μ.mean fun w => a*Y.trace * ((N+w.2) * total L - W w.1 (N+w.2) 0)) := by
  let p : Penalty (Pad L) := one (2*N) ⊤ + one M ⊤
  have hn' : 0 ≤ 2*N := by positivity
  have hb' : 0 ≤ 2*(N+M) := by positivity
  refine h.rewire (h.simple (A := ⊥) (B := ⊤) D.reg_bot D.reg_top bot_le hm
    (p := p) (by simp [p]) (a*Y.trace) (a*Y.trace * total L) _ ?_ ?_) ?_ ?_
  · intro U _ hU
    have he := (box.bounded_scalar Y hy).lower hU
    rw [QDegree.d_scalar, QDegree.d_scalar, box.top, inner_zero_left] at he
    simp only [melt_bot, D.d_bot, sub_zero, len_bot]
    cash only [he]
  · intro w wμ
    rw [desk_eq box w (t := N+M+w.2) (q := 0) (by simp [p]) (by simp),
        desk_eq box w (t := N+w.2) (q := 0) (by simp [p]) (by simp),
        (hw.endpoints box wμ).2]
    · ring
    · intro g hg; simp [p, max_eq_left hm.le, hg]
    · intro g hg; simp [p, hg]
  · intro g; simp [side, p, ballast]; ring
  · intro g
    simp [p, max_eq_left hn', max_eq_left hm.le, max_eq_left hb']
    ring

/-! ### Putting these together -/

private theorem eventual_wide : ∀ᶠ b in atTop, Wide a μ b := by
  obtain ⟨r,hr⟩ := (μ.compact.image
    (by fun_prop : Continuous (fun w : Probe ι => a * ‖w.1‖^2 + |w.2|))).bddAbove
  exact (eventually_ge_atTop r).mono fun _ hb w hw => (hr ⟨w,hw,rfl⟩).trans hb

universe u

theorem dual (box : BoxField a D W)
    (many : ∀ Y, 0 ≤ Y → ∀ μ, ∀ᶠ b in atTop, ∃ (J : Type u) (l : Filter J), ∃ Ψ,
      Ledger a D W Y μ b l Ψ e) :
    DualVariation a D W e := by
  constructor
  intro Y hy μ I _ A B hp K _ N x y hg c hc
  obtain ⟨b,hb,hw,J,l,Ψ,h⟩ := ((eventually_gt_atTop N).and
    ((eventual_wide (a := a) (μ := μ)).and (many Y hy μ))).exists
  obtain ⟨M,hm,rfl⟩ : ∃ M > 0, b = N + M := ⟨_, sub_pos.mpr hb, (add_sub_cancel ..).symm⟩
  have s := h.enter box hy hg.pos hm hw
  have u := h.leave box hy hg.pos hm hw
  have t := h.interior box hm.le hp hg c hc
  have p := ((s.trans (h.bridge hg.pos D.reg_bot bot_le (B := tuck ⊥) rfl)).trans t).trans
    ((h.bridge hg.pos (A := tuck ⊤) D.reg_top le_top rfl).trans u)
  have := h.ne
  have z := AtMost.le p h.terminal
  rw [SFunc.const_mul, SFunc.const_mul, SFunc.sub] at z
  unfold boundary
  rw [SFunc.sub, SFunc.add]
  cash only [z]

end Ledger
end OAI.NumberTheory.BSD.C10.Var
