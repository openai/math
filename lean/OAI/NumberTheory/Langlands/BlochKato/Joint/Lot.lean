module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Mesh
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Calls on a sublattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

structure House (L : Type) [CompleteLattice L] where
  good : L → Prop
  bot : good ⊥
  top : good ⊤
  sup {x y} : good x → good y → good (x ⊔ y)
  inf {x y} : good x → good y → good (x ⊓ y)

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Normalized raw degree on a common domain.
Only one-sided regularity at **top**. -/
structure Lot (S : House L) where
  bill : L → ℝ
  zero : bill ⊥ = 0
  super {x y} : S.good x → S.good y →
    bill x + bill y ≤ bill (x ⊔ y) + bill (x ⊓ y)
  fence {ε : ℝ} (he : 0 < ε) : ∃ t : ℝ, ∀ x, S.good x →
    bill x + t * rk x ≤ bill ⊤ + t * rk (⊤ : L) + ε

namespace Lot

variable {S : House L} (A : Lot S)

def ask (t : ℝ) (x : L) := A.bill x + t * rk x

@[simp] lemma ask_bot t : A.ask t ⊥ = 0 := by simp [ask,A.zero]

def value (t : ℝ) := sSup (A.ask t '' {z | S.good z})

lemma bounded (t : ℝ) : ∃ C, ∀ z, S.good z → A.ask t z ≤ C := by
  obtain ⟨s,b⟩ := A.fence zero_lt_one
  refine ⟨A.ask s ⊤ + 1 + |t-s| *rk (⊤ : L),fun z hz => ?_⟩
  have w := mul_le_mul (le_abs_self (t-s)) (rk_mono (le_top (a := z))) (rk_nonneg _) (abs_nonneg _)
  unfold ask
  linarith only [b z hz, w]

lemma hit (t : ℝ) {z} (hz : S.good z) : A.ask t z ≤ A.value t := by
  obtain ⟨c,b⟩ := A.bounded t
  exact le_csSup ⟨_,Set.forall_mem_image.mpr b⟩ ⟨z,hz,rfl⟩

omit [CutOK L] in
lemma bound {t c} (b : ∀ z, S.good z → A.ask t z ≤ c) : A.value t ≤ c :=
  csSup_le ⟨_,_,S.bot,rfl⟩ (Set.forall_mem_image.mpr b)

lemma dif (t s d : ℝ) (h : t-s ≤ d) (p : 0 ≤ d) :
    A.value t - A.value s ≤ rk (⊤ : L)*d := by
  apply sub_le_iff_le_add.mpr
  refine A.bound fun z hz => ?_
  have v := A.hit s hz
  unfold ask at *
  linarith only [v,mul_le_mul h (rk_mono (le_top (a := z))) (rk_nonneg _) p]

lemma put : Antitone (fun t => A.value t - A.ask t ⊤) := by
  intro s t st
  unfold ask
  linarith only [A.dif t s _ le_rfl (sub_nonneg.mpr st)]

def call : Call (rk (⊤ : L)) where
  A := A.value
  total := A.bill ⊤
  mono := fun s t h => by simpa using A.dif s t _ (sub_nonpos.mpr h) le_rfl
  continuous := LipschitzWith.continuous
    (K := ⟨rk (⊤ : L), rk_nonneg _⟩) (LipschitzWith.of_dist_le_mul fun t s => by
      rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
      exact ⟨A.dif _ _ _ (le_abs_self _) (abs_nonneg _), by
        rw [abs_sub_comm]
        exact A.dif _ _ _ (le_abs_self _) (abs_nonneg _)⟩)
  nonneg t := by simpa using A.hit t S.bot
  put_anti := A.put
  put_lim := tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun t =>
      hb.trans_le (sub_nonneg.mpr (A.hit t S.top)),
    fun b hb => by
      obtain ⟨t,h⟩ := A.fence (half_pos hb)
      exact (eventually_ge_atTop t).mono fun s hs => (A.put hs).trans_lt <|
        (sub_le_iff_le_add'.mpr (A.bound h)).trans_lt (half_lt_self hb)⟩

lemma test (t) {z} (hz : S.good z) : A.ask t z ≤ A.call.A t := A.hit t hz

lemma call_le {t c} (b : ∀ z, S.good z → A.ask t z ≤ c) :
    A.call.A t ≤ c := A.bound b

lemma total : A.call.total = A.bill ⊤ := rfl

variable (B : Lot S)

def mix (l : ℝ) (hl : 0 < l) : Lot S where
  bill z := l * A.bill z + B.bill z
  zero := by simp [A.zero,B.zero]
  super hx hy := by
    linarith only [mul_le_mul_of_nonneg_left (A.super hx hy) hl.le, B.super hx hy]
  fence {ε} he := by
    obtain ⟨t,h⟩ := A.fence (div_pos (half_pos he) hl)
    obtain ⟨s,k⟩ := B.fence (half_pos he)
    refine ⟨l*t+s, fun x hx => ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (h x hx) hl.le,k x hx,mul_div_cancel₀ (ε/2) hl.ne']

/-- Eligible at this width/price: adding z cannot decrease net returns. -/
structure Sight (t : ℝ) (z : L) : Prop where
  good : S.good z
  add (y : L) : S.good y → A.ask t y ≤ A.ask t (y ⊔ z)

omit [CutOK L] in
lemma sight_bot (t) : A.Sight t ⊥ := ⟨S.bot,fun _ _ => by simp⟩

def horizon (t : ℝ) := ⨆ z : {z : L // A.Sight t z}, z.val

namespace Sight

variable {A} {t : ℝ} {x y : L}

omit [CutOK L] in
lemma mono (h : A.Sight t x) {s} (e : t ≤ s) : A.Sight s x := by
  refine ⟨h.good,fun y hy => ?_⟩
  have := h.add y hy
  unfold ask at *
  linarith only [this,mul_le_mul_of_nonneg_left (rk_mono (le_sup_left : y ≤ y ⊔ x))
    (sub_nonneg.mpr e)]

omit [CutOK L] in
lemma sup (h : A.Sight t x) (k : A.Sight t y) : A.Sight t (x ⊔ y) :=
  ⟨S.sup h.good k.good,fun z hz => by
    rw [← sup_assoc]
    exact (h.add _ hz).trans (k.add _ (S.sup hz h.good))⟩

omit [CutOK L] in
lemma le (h : A.Sight t x) : x ≤ A.horizon t :=
  le_iSup (fun z : {z : L // A.Sight t z} => z.val) ⟨x,h⟩

lemma nonneg (h : A.Sight t x) : 0 ≤ A.ask t x := by simpa using h.add ⊥ S.bot

lemma secant (h : A.Sight t x) {d} (p : 0 ≤ d) :
    d * rk x ≤ A.call.A (t+d) - A.call.A t := by
  rw [le_sub_comm]
  refine A.call_le fun y hy => (h.add _ hy).trans ?_
  have := A.test (t+d) (S.sup hy h.good)
  unfold ask at *
  linarith only [this,mul_le_mul_of_nonneg_left (rk_mono (le_sup_right : x ≤ y ⊔ x)) p]

end Sight

omit [CutOK L] in
lemma horizon_mono : Monotone A.horizon :=
  fun _ _ h => iSup_le fun z => (z.property.mono h).le

open scoped RankMetric in
lemma horizon_cost (n : ℝ) (p : 0 ≤ n) : n * rk (A.horizon (-n)) ≤ A.call.A 0 := by
  let := Ranked.metricSpace L
  let Z := {z : L // A.Sight (-n) z}
  let : Nonempty Z := ⟨⟨⊥,A.sight_bot _⟩⟩
  let : IsDirectedOrder Z :=
    ⟨fun x y => ⟨⟨_,x.property.sup y.property⟩,le_sup_left,le_sup_right⟩⟩
  have lim : Tendsto (fun z : Z => z.val) atTop (𝓝 (A.horizon (-n))) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  refine le_of_tendsto' (((continuous_rk.tendsto _).comp lim).const_mul n) fun z => ?_
  have := z.property.secant p
  rw [neg_add_cancel] at this
  exact this.trans (sub_le_self _ (A.call.nonneg _))

def veil (n : ℕ) := A.horizon (-n)

omit [CutOK L] in
lemma veil_anti : Antitone A.veil :=
  fun _ _ h => A.horizon_mono (neg_le_neg (Nat.cast_le.mpr h))

lemma dawn : ⨅ n, A.veil n = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  simp only [rk_bot]
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt (A.call.A 0 / rk (⨅ n, A.veil n))
  exact ((div_lt_iff₀ pos).mp hn).not_ge
    ((mul_le_mul_of_nonneg_left (rk_mono (iInf_le A.veil n)) (by positivity)).trans
      (A.horizon_cost _ (by positivity)))

end Lot
end OAI.NumberTheory.Langlands.BlochKato.Joint
