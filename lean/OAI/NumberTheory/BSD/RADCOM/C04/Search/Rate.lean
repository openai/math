module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tree

/-!
**Rate** for a shape at a history and block: expected marginal cost per
unit rank of the shape in this window (so per `ρ * shape.amount`).
Computed with that shape on the selected label, at the pile through
*earlier* blocks. We will greedily choose probe shapes with small rates.

Two exchangeabilities:
* Budgeting probe label marginals via rate, thanks to symmetry between
the role of a probe and that of the selected label.
* When accessing such rates for the central extension by the actual
prefix (`pre`), the bin and block can be resampled independently.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable {g n k : ℕ} {L : Type 1} [RankLat L]

lemma Env.bin_exists (h : Env g n k) : Nonempty (Bin n) := ⟨⟨0,h.pos⟩⟩

lemma Fine.block_exists (h : Fine g k) : Nonempty (Fin k) := ⟨⟨0,h.kpos⟩⟩

lemma Env.draw_exists (h : Env g n k) : Nonempty (Draw g n k) := by
  have := h.bin_exists
  have := h.block_exists
  infer_instance

/-- The increment for the join is bounded by the rank available even without
freeness. -/
lemma Rent.marginal_cap {c : L → ℝ} {w} (h : Rent c w) {x y z}
    (le : x ≤ y) (below : x ≤ z) :
    c (y ⊔ z) - c y ≤ w * (len z - len x) := by
  refine (h.marginal le z).trans ?_
  rw [sup_eq_right.mpr below]
  exact h.cap (s := ⟨x,z⟩) below

lemma quotient_rule {r y w : ℝ} (w0 : 0 ≤ w) (r0 : 0 ≤ r)
    (lo : 0 ≤ y) (hi : y ≤ w * r) :
    y / r ∈ Set.Icc 0 w ∧ y = (y/r) * r := by
  rcases r0.eq_or_lt with eq|pos
  · subst r; simp [w0, le_antisymm (hi.trans (by simp)) lo]
  · exact ⟨⟨div_nonneg lo r0, (div_le_iff₀ pos).mpr hi⟩,
      (div_mul_cancel₀ y pos.ne').symm⟩

namespace Layout

variable (p : Layout g n k L) (c : L → ℝ) (i : Axis g) (x : Hist k i.val)

/-- Pile through b blocks (blocks 0 to b-1). -/
def pileB (b : ℕ) (r : Frame g n k) : L :=
  p.pile r i x (through b)

/-- Marginal rent at the pile from the first b blocks, at label a. -/
def onMargin (b : ℕ) (s : Shape n i) (r : Frame g n k) (a : Lab n i) : ℝ :=
  c (p.pileB i x b r ⊔ (p.win r x).view (p.A.onLabel r a s)) - c (p.pileB i x b r)

/-- Marginal rent, at the selected label. -/
def ask (b : ℕ) (s : Shape n i) (d : Draw g n k) : ℝ :=
  p.onMargin c i x b s d.frame (d.frame.lab i)

def rate (b : ℕ) (s : Shape n i) : ℝ :=
  (𝔼 d, p.ask c i x b s d) / (p.ρ i.val * s.amount)

/-- Probe shapes have low rate compared to any bin and tick. -/
def Greedy : Prop :=
  ∀ (i : Axis g) (x : Hist k i.val) (b : Fin k) (z : Bin n) (t : ℕ), t ≤ k →
    p.rate c i x b (p.plan i b x) ≤ p.rate c i x b ((p.rule i).pre z t) + η k

variable {p}

lemma Valid.rate_spec (h : p.Valid) {c : L → ℝ} {w} (rent : Rent c w)
    (b) {s : Shape n i} (ok : s.Ok) :
    p.rate c i x b s ∈ Set.Icc 0 w ∧
      𝔼 d, p.ask c i x b s d = p.rate c i x b s * (p.ρ i.val * s.amount) := by
  have := h.draw_exists
  apply quotient_rule rent.nonneg (mul_nonneg (h.ρ_pos _).le ok.nonneg)
  · exact Finset.expect_nonneg fun _ _ => sub_nonneg.mpr (rent.mono le_sup_left)
  · exact Finset.expect_le Finset.univ_nonempty fun d _ => by
      rw [← ((h.drawn d).node i x).view_len_label (d.frame.lab i) ok]
      exact rent.marginal_cap (p.base_pile ..) (Window.le_view ..)

namespace Before

variable {i} {q : Layout g n k L}

lemma onMargin (h : p.Before q i.val) {r r' : Frame g n k} (e : r.Before r' i.val)
    (b : ℕ) (plan : ∀ a : Fin k, a.val < b → p.plan i a = q.plan i a)
    (tag : ∀ t ∈ through b, r.tag i x t = r'.tag i x t)
    {a a'} (eq : a = a') (s) :
    p.onMargin c i x b s r a = q.onMargin c i x b s r' a' := by
  unfold Layout.onMargin pileB Atlas.onLabel
  rw [h.pile e x _ (fun _ m => plan _ (mem_through.mp m)) tag, h.win e x, h.atlas]
  rw [(e.withLab eq).put s]

lemma rate (h : p.Before q i.val)
    (b : ℕ) (plan : ∀ a : Fin k, a.val < b → p.plan i a = q.plan i a) :
    p.rate c i x b = q.rate c i x b := by
  have eq : p.ask c i x b = q.ask c i x b := by
    funext s d
    exact h.onMargin c x .refl b plan (fun _ _ => rfl) rfl s
  funext s
  rw [Layout.rate, Layout.rate, eq, h.ρ]

end Before
end Layout

/-! ### Exchanges with extra labels -/

namespace Draw

variable {i : Axis g} (d : Draw g n k) (p : Pos n k i)

def flip : Perms g n :=
  Function.update 1 i (Equiv.swap (Frame.roles n k i none) (Frame.roles n k i (some p)))

def exchange : Draw g n k ≃ Draw g n k :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight (flip p))

lemma exchange_role (j z) :
    (exchange p d).frame.role j z = d.2 j (flip p j (Frame.roles n k j z)) := rfl

lemma exchange_before : d.frame.Before (exchange p d).frame i.val := by
  refine ⟨fun _ => rfl, fun j lt => ⟨rfl, ?_⟩⟩
  funext z
  rw [exchange_role, flip, Function.update_of_ne (show j < i from lt).ne]
  rfl

lemma exchange_lab : d.frame.extra i p = (exchange p d).frame.lab i := by
  rw [Frame.lab, exchange_role, flip, Function.update_self, Equiv.swap_apply_left]
  rfl

lemma exchange_extra (h : Env g n k) {q} (ne : q ≠ p) :
    d.frame.extra i q = (exchange p d).frame.extra i q := by
  unfold Frame.extra
  rw [exchange_role, flip, Function.update_self, Equiv.swap_apply_of_ne_of_ne]
  · rfl
  · exact (h.roles_inj i).ne (by simp)
  · exact (h.roles_inj i).ne (by simpa)

end Draw

lemma Layout.exchange (p : Layout g n k L) (h : Env g n k) (c : L → ℝ)
    (i : Axis g) (x : Hist k i.val) (t : Token n k) :
    (𝔼 d : Draw g n k, (c (p.pileB i x t.1 d.frame ⊔ p.showToken d.frame i x t) -
      c (p.pileB i x t.1 d.frame))) =
    𝔼 d, p.ask c i x t.1 (p.patch i x t) d := by
  apply Fintype.expect_equiv (Draw.exchange (t.pos i x))
  intro d
  refine Before.onMargin c x (p := p) .refl (d.exchange_before _) _ (fun _ _ => rfl) ?_
    (d.exchange_lab (t.pos i x)) _
  intro u mem
  apply d.exchange_extra _ h
  apply (Token.pos_injective i x).ne
  rintro rfl
  exact (mem_through.mp mem).false

/-! ### Resampling the block and bin -/

lemma expect_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι × κ → ℝ) :
    𝔼 p, f p = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

lemma resampling {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [Nonempty ι] [Nonempty κ] {e : ι × κ × α → ι × κ × α}
    (inv : Function.Involutive e)
    (f : α → ℝ) (F : ι → κ → α → ℝ)
    (eq : ∀ i j a, let y := e (i,j,a)
                   f a = F y.1 y.2.1 y.2.2) :
    𝔼 a, f a = 𝔼 i, 𝔼 j, 𝔼 a, F i j a := by
  have h := Fintype.expect_equiv (inv.toPerm e) (fun x => f x.2.2)
    (fun y => F y.1 y.2.1 y.2.2) (fun _ => eq ..)
  simpa only [expect_prod, Fintype.expect_const] using h

namespace Draw

variable (i : Axis g)

def replace (d : Draw g n k) (z : Bin n) (b : Fin k) : Draw g n k :=
  ((if i = 0 then z else d.1.1, Function.update d.1.2 i b), d.2)

def switch (x : Bin n × Fin k × Draw g n k) : Bin n × Fin k × Draw g n k :=
  let d := x.2.2
  (if i = 0 then d.1.1 else x.1, d.1.2 i, replace i d x.1 x.2.1)

lemma involutive_switch : Function.Involutive (switch (n := n) (k := k) i) := by
  intro x
  by_cases e : i = 0 <;> simp [switch, replace, e]

lemma replace_before (d : Draw g n k) (z b) :
    d.frame.Before (replace i d z b).frame i.val :=
  ⟨fun pos => (ite_eq_right (show 0 < i from pos).ne').symm,
    fun j lt => ⟨(Function.update_of_ne (show j < i from lt).ne ..).symm, rfl⟩⟩

end Draw

namespace Layout

variable (p : Layout g n k L) (c : L → ℝ) (i : Axis g) (x : Hist k i.val)

def actualAsk (t : ℕ) (d : Draw g n k) : ℝ :=
  p.ask c i x ((d.frame.block i).val+1) ((p.rule i).pre d.frame.bin t) d

lemma resample (h : Env g n k) (t : ℕ) :
    𝔼 d, p.actualAsk c i x t d =
      𝔼 z, 𝔼 b : Fin k, 𝔼 d, p.ask c i x (b.val+1) ((p.rule i).pre z t) d := by
  have := h.bin_exists
  have := h.block_exists
  apply resampling (Draw.involutive_switch i)
  intro z b d
  have eq : (p.rule i).pre d.frame.bin t =
      (p.rule i).pre (Draw.switch i (z,b,d)).1 t := by
    by_cases e : i = 0
    · simp only [Draw.switch, ite_eq_left e]; rfl
    · exact (p.rule i).pre_const e ..
  dsimp only [actualAsk]
  rw [eq]
  exact Before.onMargin c x .refl (Draw.replace_before i d z b) _ (fun _ _ => rfl)
    (fun _ _ => rfl) rfl _

end Layout

/-! ### Paying for a block -/

lemma Rent.marginal_stack {c : L → ℝ} {w} (h : Rent c w)
    {ι : Type*} (x : L) (P : ι → L) (s : Finset ι) :
    c (stack x P s) - c x ≤ ∑ i ∈ s, (c (x ⊔ P i) - c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stack_empty]
  | @insert i s m ih =>
    rw [stack_insert, Finset.sum_insert m]
    exact (sub_add_sub_cancel _ (c (stack x P s)) _).symm.trans_le
      (add_le_add (h.marginal (show x ≤ stack x P s from le_sup_left) _) ih)

namespace Layout

variable (p : Layout g n k L) (c : L → ℝ)
    (i : Axis g) (x : Hist k i.val)

/-- Rate for the actual block probe shape. -/
def price (b : Fin k) : ℝ :=
  p.rate c i x b (p.plan i b x)

/-- Mean rent at a pile. -/
def balance (b : ℕ) : ℝ :=
  𝔼 d : Draw g n k, c (p.pileB i x b d.frame)

lemma pileB_le (r : Frame g n k) (b : Fin k) :
    p.pileB i x (b.val+1) r ≤
      stack (p.pileB i x b r) (fun s => p.showToken r i x (b,s)) Finset.univ := by
  have base := p.base_pile r i x (through b)
  refine stack_le (base.trans le_sup_left) ?_
  rintro ⟨a,s⟩ m
  rcases (show a ≤ b from Nat.le_of_lt_succ (mem_through.mp m)).eq_or_lt with rfl|lt
  · exact le_stack (P := fun s => p.showToken r i x (a,s)) (Finset.mem_univ s)
  · exact (p.le_pile r i x (mem_through.mpr lt)).trans le_sup_left

variable {c} {w : ℝ}

lemma block_diff (rent : Rent c w) (r : Frame g n k) (b : Fin k) :
    c (p.pileB i x (b.val+1) r) - c (p.pileB i x b r) ≤
      ∑ s, (c (p.pileB i x b r ⊔ p.showToken r i x (b,s)) - c (p.pileB i x b r)) :=
  (sub_le_sub (rent.mono (p.pileB_le i x r b)) le_rfl).trans (rent.marginal_stack ..)

namespace Valid

variable {p} (h : p.Valid) (rent : Rent c w)
include h rent

lemma price_mem (b : Fin k) : p.price c i x b ∈ Set.Icc 0 w :=
  (h.rate_spec i x rent b (h.suitable i b x).ok).1

lemma token_pays (t : Token n k) :
    (𝔼 d : Draw g n k,
      (c (p.pileB i x t.1 d.frame ⊔ p.showToken d.frame i x t) - c (p.pileB i x t.1 d.frame))) =
    p.price c i x t.1 * (p.ρ i.val * (p.patch i x t).amount) := by
  rw [p.exchange h.toEnv, (h.rate_spec i x rent _ (h.patch_ok ..)).2]
  rcases p.patch_cases i x t with e|e <;> rw [e]
  · rfl
  · rw [Shape.empty_amount, mul_zero, mul_zero, mul_zero]

/-- Each block's cost increment is at most its price, times η times the node rank. -/
lemma block_pays (b : Fin k) :
    p.balance c i x (b.val+1) - p.balance c i x b ≤ p.price c i x b * (p.ρ i.val * η k) := by
  unfold balance
  rw [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect (fun d _ => p.block_diff i x rent d.frame b)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.block_mass i x b) (h.ρ_pos _).le) (h.price_mem i x rent b).1)
  rw [Finset.expect_sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun s _ => h.token_pays i x rent (b,s))).le

end Valid
end Layout
end OAI.NumberTheory.BSD.RADCOM.Find.Search
