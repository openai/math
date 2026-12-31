module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.MarketBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DuoCost.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DuoCost.Trial
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Two-port calibration

With tethers stable and slack in the account, the gain in relaxed
tests translates exactly to the price witness. Use the row price
and stable dissociation theorems in opposite directions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace DuoCost

open Probability.Langlands

open scoped NNReal

open PairTest

lemma pos_scale {J : Type} {l : Filter J} [NeBot l] {M x N E : J → ℝ}
    {m p : ℝ} (pos : 0 < m) (n : ∀ j, 0 < N j)
    (mass : Tendsto (fun j => M j * exp (-E j)) l (𝓝 m))
    (h : Tendsto (fun j => exp (-E j) / N j * x j) l (𝓝 p)) :
    0 < p ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in l, δ * N j * M j ≤ x j := by
  have cmp j (δ : ℝ) :
      δ * N j * M j ≤ x j ↔ δ * (M j * exp (-E j)) ≤ exp (-E j) / N j * x j := by
    have ne := n j
    rw [← mul_le_mul_iff_right₀ (show 0 < exp (-E j) / N j by positivity)]
    field_simp
  constructor
  · intro hp
    obtain ⟨δ,hδ,b⟩ := exists_between (div_pos hp pos)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [(mass.const_mul δ).eventually_lt h ((lt_div_iff₀ pos).mp b)]
      with j hj
    exact (cmp j δ).mpr hj.le
  · rintro ⟨δ,b,hδ⟩
    exact (mul_pos b pos).trans_le (le_of_tendsto_of_tendsto (mass.const_mul δ) h
      (hδ.mono fun j => (cmp j δ).mp))

variable {I : Type} {C : Ac.{0}} [Tensor C]

private lemma term_eq {A B X Y U V : C}
    (f : Mor A B) (p : Jack .send X U A) (q : Jack .take Y V B) :
    p ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ U ◁ₐ (f ▷ₐ Y) ≫ₐ U ◁ₐ ((tBraid ..).hom ≫ₐ q) =
      Jack.attach f p q := by
  unfold Jack.attach
  strings

variable {H : Type}
variable {A B : C} {L : Label I}
variable (c e : ℝ≥0) (d : ℝ) (f : Mor A B)

lemma eval_eq {t : Timer I} (p : Sender t L A) (q : Taker t L B)
    (fin : ∀ i, Fintype (L i)) (i : I) :
    (trial p q fin i).eval (shot t f i) = (bid c e d f p q (H := H)).total i := by
  unfold PairTest.eval
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_congr fun _ => term_eq ..

variable [QLinear C] [Zero H] {w : World I C H}

lemma win_iff {p : Sender w.t L A} {q : Taker w.t L B}
    (a : p.Valid w.t w.k) (b : q.Valid w.t w.k) (bal : Balanced p q)
    (fin : ∀ i, Fintype (L i)) (u : ℝ) :
    (bid c e d f p q).Win w (u + d*q.rate) ↔
    Gain w.t w.k w.b.obs c e (shot w.t f) (trial p q fin) u := by
  let T := trial p q fin
  let o : Offer C H L := bid c e d f p q
  have bill : u + d*q.rate - o.bill = u := by
    change _ - (0*p.rate + d*q.rate) = u
    ring
  have s : w.Safe o.src o.tgt o.total := (legal c e d f a b).safe bal
  let ι := w.b.obs.proj
  have m : Tendsto (fun j => (T (ι j)).source w.k * exp (-o.src.energy (ι j)))
      w.b.obs.fl (𝓝 (w.mass o.src)) := by
    apply (s.src.size_limit.comp w.law.observation.tendsto).congr
    intro j
    exact congrArg (· * _) (w.k.rank_tensor _ _)
  calc
    _ ↔ 0 < w.b.call o.src o.tgt o.total u := by
      constructor
      · intro h
        rw [← bill]
        exact h.pos
      · intro h
        exact ⟨bal, bill.symm ▸ h⟩
    _ ↔ _ := by
      apply pos_scale s.src.mass_pos (fun j => w.t.N_pos (ι j)) m
      apply (w.law.scan s ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ u).congr
      intro j
      dsimp only [PairTest.law,T]
      rw [eval_eq c e d (H := H)]

private lemma of_margin {z d : ℝ} {v : WithBot ℝ}
    (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, x < z → ↑(x - d*ε) ≤ v) :
    ↑z ≤ v := by
  by_contra! lt
  obtain ⟨y,hy,b⟩ := exists_between lt
  cases y with
  | bot => exact not_lt_bot hy
  | coe y =>
    have yz : y < z := WithBot.coe_lt_coe.mp b
    have p : 0 < d+1 := by linarith
    obtain ⟨ε,hε,k⟩ := exists_between (div_pos (sub_pos.mpr yz) p)
    have u := (lt_div_iff₀ p).mp k
    have g := h ε hε (y+d*ε) (by linarith)
    rw [add_sub_cancel_right] at g
    exact hy.not_ge g

lemma lists (row : RowPriceTheorem) (stable : StablePriceTheorem)
    (du : HasDuels w.t w.k w.b.obs)
    (a : w.k.good A) (b : w.k.good B) (hd : 0 ≤ d) :
    (booth c e d f w).Lists
      (thermal (w.b.obs.base.law (.leaf A c) (.leaf B e) f) d) := by
  intro z
  constructor
  · intro h
    apply of_margin hd
    intro ε pos x hx
    obtain ⟨S,s,p,q,hp,hq,g⟩ := buy_of_hit (h pos hx)
    let fin : ∀ i, Fintype (S i) := fun _ => Fintype.ofFinite _
    have k := trial_stable fin s.small hp hq g.balance
    have gain := (win_iff c e d f hp hq g.balance fin (x-d*q.rate)).mp
      (by simpa only [sub_add_cancel] using g)
    rw [show x-d*ε = (x-d*q.rate)+d*(q.rate-ε) by ring]
    exact (row w.law.observation (card_phase w.t) c e a b f hd).upper k.toRelaxBound gain
  · intro h ε x pos hx
    obtain ⟨δ,dpos,lt⟩ := exists_between pos
    obtain ⟨T,u,β,hT,g,lt'⟩ :=
      stable w.law.observation du (card_phase w.t) a b hd
        (lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hx) h) dpos
    obtain ⟨S,s,p,q,hp,hq,bal,rfl,fin,rfl⟩ := trial_rep dpos.le hT
    have win := (win_iff c e d f hp hq bal fin u).mpr g
    exact Buy.hit ⟨S,s.slack lt,p,q,hp,hq,win.mono (legal c e d f hp hq) lt'.le⟩

public theorem market_pair (row : RowPriceTheorem) (stable : StablePriceTheorem)
    (listed : ListedMarket w) (du : HasDuels w.t w.k w.b.obs)
    (a : w.k.good A) (b : w.k.good B) (hd : 0 ≤ d) :
    (market w).cost (.leaf A 0 c) (.leaf B d e) f =
      thermal (w.b.obs.base.law (.leaf A c) (.leaf B e) f) d := by
  refine Player.Lists.unique ?_ (lists c e d f row stable du a b hd)
  exact listed.triv ⟨(fun _ => a), (fun _ => b), .const _, fun _ => .forward (fun _ _ => hd)⟩

end DuoCost

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
