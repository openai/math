module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Roll
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Mast
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Normal
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Prep
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Dawn

/-!
# Arithmetic comparison grammar

We can pay for each X-caption using the angular market theorem and
the grid of Mast. The normal-form grammar meets the requirements.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Filter Topology
open Dusk Fan Rostrum Mast

section
variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
variable {c : Camp F M A}

variable (R : Tape.Request F M) (W : Tape.Modulus) (ψ : ℕ → Profile R.B.band)
variable {x : Path F A (captionRows R W)}

private lemma cash_sum {I : Type} [Fintype I]
    {X : Type*} [AddCommMonoid X] [PartialOrder X] [Purse X] {x y : I → X}
    (h : ∀ i, ∃ b, x i = y i + cash b) :
    ∃ b, ∑ i, x i = (∑ i, y i) + cash b := by
  choose b e using h
  exact ⟨∑ i, b i, by simp only [e, map_sum, Finset.sum_add_distrib]⟩

variable [BranchAPI] [SlideAPI]

/-- Single X play, pulled back to joint alphabet, agrees up to cash
with one row's actual demand. -/
private lemma pre_xray (c : Camp F M A)
    (i : ℕ) {e : ℝ} (t H : ℝ) (n : ℕ) (u : ℝ)
    {a : Ap} (ha : a.eps = e) (g : Grid) (j : Fin g.n)
    (h : (slide R W ψ i t H n u a g j).Valid)
    {α : Type} [Finite α] [Nonempty α]
    (f : α → OAI.NumberTheory.HeckeWeil.Tile.Box R.K (slide R W ψ i t H n u a g j).side) (l v) :
    ∃ b, pre f (Play.get l v
        (Play.xray c (stride i) R.K R.σ (slide R W ψ i t H n u a g j))) =
      postX c.deck v.val R n (ψ n) f
        (Tape.n n * (cut (e^2/2) l * t / rate (hop i l))) (g.tilt j)
        (aftSite M i n u (g.tilt j) (e^2/2) H l) + cash b := by
  subst e
  let r := cut (a.eps^2/2) l
  rw [Play.pre_xray c (stride_pos i) R.K R.ok R.σ h, leg_rule,
    aftSite, aft, smul_neg, smul_smul, ← sub_eq_add_neg,
    show Tape.n n * (r * t / rate (hop i l)) =
      factor (stride i) l * r * (Tape.n n * (t/rate i)) by
        rw [rate_hop, div_div_eq_mul_div]; ring]
  exact ⟨_,rfl⟩

variable [Fintype (Tape.Local F A)]

private lemma xclear (G : Gala c)
    (dvd : ∀ p ∈ A, ∀ n, p.val ^ layers R.B n ∣ W.val n)
    (hx : x.Play R W c.deck ψ)
    (i : ℕ) {e t : ℝ} (he : 0 < e) (ht : 0 < t) (H : ℝ) :
    ∀ᶠ n in Tape.limFilter, ∀ (u : ℝ) (a : Ap), a.eps = e →
    ∀ (g : Grid) (j : Fin g.n), (slide R W ψ i t H n u a g j).Valid →
    ∀ (o : Offer),
      Available G.prizes R.σ (layers R.B n) (a.wedge (g.tilt j))
        (slab R.B.band (g.tilt j)) (pad g (W.val n)) o →
      Clears G (stride i) u (page c x i (e^2/2) t H n u (g.tilt j))
        (roomUnit M i n * Mast.pay R W ψ c.rhythm.mass i t H n u a g j o) := by
  have ht' (l) : 0 < cut (e^2/2) l * t := mul_pos (cut_pos (by positivity) _) ht
  filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (fun v =>
    hx (hop i l) v _ (ht' l)))] with n hn u a ha g j hv o offer
  let sl := slide R W ψ i t H n u a g j
  have ready := ((Outright.xray (G := G) (stride_pos i) R.K R.ok R.σ sl hv
    (fun p hp => dvd p hp n) o offer).roll (R.d.idx n)).roll (Fin (N n))
  rw [Fintype.card_fin, ← mul_assoc] at ready
  rw [Mast.pay, pounds, ← mul_assoc, mul_div_cancel₀ _ (roomUnit_pos ..).ne', clears_iff]
  refine ⟨_,ready.trade,fun l v => ?_,ready.cost⟩
  rw [get_page x i (e^2/2) t H n]
  refine cash_both (hn l v _ _) ?_
  erw [Play.roll_twice]
  exact cash_sum fun j' => cash_sum fun k =>
    pre_xray R W ψ c i t H n u ha g j hv (fun z : captionRows R W n => z j' k) l v

private lemma xallowed (hA : A.Nonempty)
    {G : Gala c} {C D : ℝ} (hC : 0 ≤ C) (pan : Pan G.prizes C)
    {g : ℕ → Grid} (fine : Fine M D g)
    (dvd : ∀ p ∈ A, ∀ n, p.val ^ layers R.B n ∣ W.val n)
    (hψ : Tendsto (fun n => (ψ n).error) Tape.limFilter (𝓝 0))
    (hx : x.Play R W c.deck ψ) :
    Allowed G g (R.budget (C*D) W.width) x := by
  have := R.ok.gal
  have := FieldOK.imaginary R.ok
  have := Tape.local_nonempty F hA
  obtain ⟨p,hp⟩ := hA
  intro i e t H he ht hH ε hε
  obtain ⟨a,eps,zero,matchV,fits⟩ := fine.aperture he (div_pos ht hH)
  obtain ⟨δ,_,hδ,event⟩ := pan R.σ R.B W a g D fine.ge fits fine.small zero
    (.of_forall fun n => ⟨p,dvd p hp n⟩)
  have hm := c.rhythm.mass_pos
  filter_upwards [eventually_ge_atTop (t/rate i)] with z hz
  filter_upwards [event, matchV, xclear R W ψ G dvd hx i he.1 ht H,
    invoice_event R W ψ hm (mul_nonneg hC (zero_le_one.trans fine.ge)) hψ hδ i he.1 ht hH z hε]
    with n ho hv clear cap
  obtain ⟨o,terms⟩ := ho
  have hcost := pay_estimate R W ψ hm i t H ((div_pos ht (rate_pos i)).trans_le hz) hv terms
  rw [eps] at hcost
  exact ⟨_,hcost.trans cap,fun j => clear _ _ (eps n) _ _
    (slide_valid _ _ _ i hH hz n hv _ _) _ (terms.available j)⟩

private lemma reads [TradeAPI] (hA : A.Nonempty)
    {G : Gala c} {C D : ℝ} (hC : 0 ≤ C) (pan : Pan G.prizes C)
    {g : ℕ → Grid} (fine : Fine M D g) :
    (G.grammar g).Reads c.deck (C*D) where
  static _ _ _ h := Gala.takes_allowed h.allowed
  caption R w := by
    obtain ⟨W,hw,dvd⟩ := modulus R.B A w
    exact ⟨W,hw,dvd,fun _ ψ hψ hx =>
      Gala.takes_allowed (xallowed R W ψ hA hC pan fine dvd hψ hx)⟩

end

public theorem arithmeticAPI
    (tpm : TPM.Theorem) (land : TPM.LandingTheorem) [Stamp.ColdTransfer]
    (market : MarketTheorem)
    [Delivery] [TradeAPI] [BranchAPI] [SlideAPI] :
    ArithmeticAPI where
  arithmetic := by
    obtain ⟨C,hC,prizes⟩ := market
    obtain ⟨D,hD,grids⟩ := exists_fine
    refine ⟨C*D, zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hC hD), ?_⟩
    intro F hF M A hA _
    have := hF.gal
    obtain ⟨c,hc⟩ := Camp.nonempty_common tpm land hF M A
    obtain ⟨g,fine⟩ := grids M
    have lift : Lift.Good (B := c.board) (u := ut) (fun _ s => s.day) :=
      fun _ s => s.fast.day_map
    obtain ⟨P,hP⟩ := prizes c.table _ lift
    let G : Gala c := ⟨_,lift,P⟩
    have pan : Pan G.prizes C := hP
    exact ⟨c,G.grammar g,G.takes_paid g,reads hA (zero_le_one.trans hC) pan fine,
      fun d hd => Delivery.wins hF hA G g _ (G.normal g) (G.closed g) d hd (hc d)⟩

end OAI.NumberTheory.BSD.RADCOM.CT
