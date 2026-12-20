module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Lamp
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Make
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Area

/-!
# The caption range and its prices
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT Fan Dusk Filter MeasureTheory OAI.NumberTheory.RankCircuits Momentum OAI.NumberTheory.HeckeWeil
open scoped RealInnerProductSpace

namespace Lamp
variable {I : Band} (L : Lamp I) {p : Nat.Primes}

def arm (t u : ℝ) (n : ℕ) (ι : Tilt) (H : ℝ) : Span Base :=
  ⟨-H • z ι, 0, up ι (L.depth t n), up ι (L.depth u n)⟩

lemma up_out (t) (n) (ι : Tilt) {q} (hq : q ∉ cone p I.nuHi⁻¹ ι) :
    up ι (L.depth t n) q = 0 := by
  apply L.depth_out
  intro hr
  apply hq
  change |radius ι q| ∈ Set.Ioo _ _
  rw [abs_of_pos (beam_pos hr)]
  exact ⟨hr.1, hr.2.trans_le (beam_width ..)⟩

variable [Density] {t u H : ℝ}

lemma arm_ok (p : Nat.Primes) (ht : 0 ≤ t) (hu : 0 ≤ u) (n) (ι) (H) :
    (L.arm t u n ι H).OK (cone p I.nuHi⁻¹ ι) :=
  ⟨(L.radial ht n).licit ι, (L.radial hu n).licit ι,
   .of_forall fun _ h => (L.up_out t n ι h).le,
   .of_forall fun _ h => (L.up_out u n ι h).le⟩

omit [Density] in
private lemma max_delta (a b k : ℝ) (h : k ≤ 0) :
    max (k+a) b - max k 0 = b + (a-b+k)⁺ := by
  rw [max_eq_right h, sub_zero, posPart_def, add_max, add_zero]
  congr 1
  ring

omit [Density] in
private lemma max_delta' (a b k : ℝ) (h : 0 ≤ k) :
    max (k+a) b - max k 0 = a + (b-a-k)⁺ := by
  rw [max_eq_left h, posPart_def, add_max, add_zero, ← max_sub_sub_right]
  ring_nf
  exact max_comm ..

lemma arm_ang (ht : 0 ≤ t) (hu : 0 ≤ u) (n) (ι) (hp : 0 ≤ H) (w) :
    ∀ᵐ q ∂Λ Base, w * ((L.arm t u n ι H).j q - (L.arm t u n ι H).h q) =
      (L.side t u n w).pair (L.side u t n w) H (ang ι q) := by
  filter_upwards [ae_radius ι 0] with q hq
  let r := (ang ι q).1
  let y := (ang ι q).2
  let a := L.depth t n r
  let b := L.depth u n r
  simp only [Span.j, Span.h, arm, real_inner_smul_left, inner_zero_left,
    zero_add, ← ang_aux ι hq, Side.pair, side]
  change w * (max (-H * (y * |r|) + a⁺) b⁺ - _) =
    if 0 ≤ y then w * b + w * (a-b-H*y*|r|)⁺ else w * a + w * (b-a-H*(-y)*|r|)⁺
  rw [posPart_eq_self.mpr (show 0 ≤ a from (L.radial ht n).nonneg r),
      posPart_eq_self.mpr (show 0 ≤ b from (L.radial hu n).nonneg r)]
  split
  · rw [max_delta a b _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (by positivity))]
    ring_nf
  · rename_i h
    rw [max_delta' a b _ (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp)
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (abs_nonneg _)))]
    ring_nf

lemma arm_fee (p : Nat.Primes) (ht : 0 ≤ t) (hu : 0 ≤ u) (n) (ι) (hp : 0 ≤ H)
    {w} (hw : 0 ≤ w) :
    let a := L.arm t u n ι H
    let s := L.side t u n w
    let s' := L.side u t n w
    w * (∫ q in cone p I.nuHi⁻¹ ι, a.j q - a.h q ∂Λ Base) + s'.offset + s.offset =
      s.excess H + s'.excess H := by
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_const_mul, integral_congr_ae (L.arm_ang ht hu n ι hp w)]
    exact (L.side_good ht hu n hw).integral_ang (L.side_good hu ht n hw) hp ι
  · intro q h
    simp only [arm, Span.j, Span.h, L.up_out _ n ι h, posPart_zero, add_zero, sub_self]

end Lamp

namespace BandCaption

variable {F : NF} {M : Tape.WeightPlan}
  (D : TPM.Deck E) (v : FinPlace F) (R : Tape.Request F M)
  (W : Tape.Modulus) (L : Lamp R.B.band)

abbrev label (n : ℕ) := Tile.Box R.K (W.val n)
abbrev rows := labels (R.reg W)

abbrev stripe (t : ℝ) (n : ℕ) (ι : Tilt) (q : Base) : Ledger D.S v.1 (label R W n) :=
  branch D.frm (v.2.comp R.σ) q Tile.read (layers R.B n) (up ι (L.depth t n))

abbrev side (t u : ℝ) (n : ℕ) := L.side t u n (candle R n)

abbrev ticket (t : ℝ) (n : ℕ) (ι : Tilt) (q : Base) : Ledger D.S v.1 (rows R W n) :=
  repeatBy (R.d.idx n) (stripe D v R W L t n ι q) + cash (side R L 0 t n).offset

variable [Density] {t u : ℝ}

lemma cost [BoxPriceAPI] (ht : 0 ≤ t) (hu : 0 ≤ u) (n)
    (dvd : v.1.val ^ layers R.B n ∣ W.val n)
    (d : Day D.S v.1) (ι) {H} (hp : 0 ≤ H) :
    cost d (ticket D v R W L t n ι (-H • z ι) + ticket D v R W L u n ι 0) =
      ↑(H * logCard (rows R W n) +
        ((side R L t u n).excess H + (side R L u t n).excess H)) := by
  rw [ticket, ticket, add_add_add_comm, ← map_add, ← map_add, cost_cash, cost_repeatBy]
  let a := L.arm t u n ι H
  have := R.ok.gal
  change _ • Dusk.cost d (a.tag D.frm (v.2.comp R.σ) (layers R.B n)
    (Tile.read : label R W n → _)) + _ = _
  have sh := shell v.1 (by positivity : 0 < R.B.nuHi⁻¹) ι
  have ok := L.arm_ok v.1 ht hu n ι H
  rw [cost_tag D.frm _ d dvd sh ok, ← EReal.coe_nsmul, ← EReal.coe_add]
  congr 1
  have card : Nat.card (rows R W n) = _ := Tape.card_cell R.K R.d W n
  have dist : dist a.x a.y = H := by
    change dist (-H • z ι) 0 = H
    rw [dist_zero_right, norm_smul, norm_z, mul_one, norm_neg, Real.norm_of_nonneg hp]
  rw [ok.quote_eq _ _ _ sh, dist, nsmul_eq_mul, logCard, card, Nat.cast_pow,
    Nat.cast_pow, Real.log_pow, Real.log_pow]
  rw [show (side R L 0 t n).offset = (side R L u t n).offset from rfl,
    show (side R L 0 u n).offset = (side R L t u n).offset from rfl]
  unfold side
  rw [← L.arm_fee v.1 ht hu n ι hp (show 0 ≤ candle R n by unfold candle; positivity)]
  unfold candle
  ring

variable [BranchAPI]

lemma make [Witt.JetRowAPI] [RealizeAPI] [DigitAPI] (ht : 0 ≤ t) (n) :
    Make D (Lamp.slope t n) (ticket D v R W L t n) := by
  have := R.ok.gal
  obtain ⟨rs,e⟩ := Witt.exists_jet_rows (v.2.comp R.σ) (layers R.B n)
    (Tape.n n * t / R.B.nuLo)
  suffices h : Make D (Lamp.slope t n) (stripe D v R W L t n) from
    (h.copies _).cash _
  refine (Make.uniform Tile.read rs (by unfold Lamp.slope; positivity)
    (L.pulse_depth ht n)).eq ?_
  intro ι q
  symm
  exact (branchLaw D.frm _).conversion q _ _ ((L.radial ht n).licit ι) _
    (.of_forall fun _ => e _ (L.depth_cap ht n _))

lemma stamp_ticket (ht : 0 ≤ t) (n) (ι) (q) :
    Free (stamp D.S v.1 (D.a.site q) id) (ticket D v R W L t n ι q) := by
  have := R.ok.gal
  apply Free.more
  apply free_iff.mpr
  have h : stamp D.S v.1 (D.a.site q) id ≤ stripe D v R W L t n ι q :=
    (stamp_le _ _ _ (f := id) (g := Tile.read) (fun _ _ e => Tile.read_inj e)).trans
      ((branchLaw D.frm _).stamp q _ _ ((L.radial ht n).licit ι))
  have g := OrderHomClass.mono (repeatBy (R.d.idx n)) h
  rw [repeatBy_stamp] at g
  exact g

omit [Density] in
lemma ticket_zero (n) (ι) (q) :
    ticket D v R W L 0 n ι q = stamp D.S v.1 (D.a.site q) id := by
  have := R.ok.gal
  have offset : (side R L 0 0 n).offset = 0 := by
    simp [Side.offset, side, Lamp.side, Lamp.depth]
  have h : stripe D v R W L 0 n ι q = stamp D.S v.1 (D.a.site q) id := by
    unfold stripe
    rw [show up ι (L.depth 0 n) = 0 by funext; simp [up,Lamp.depth]]
    exact ((branchLaw D.frm _).zero ..).trans
      (stamp_congr _ _ _ fun _ _ => Tile.read_inj.eq_iff)
  rw [ticket, offset, map_zero, add_zero, h, repeatBy_stamp]
  rfl

structure Starts (x : Range v.1 (rows R W)) : Prop where
  close {t : ℝ} : 0 ≤ t → (x t).Close
  bill {t : ℝ} : 0 ≤ t → ∀ᶠ n in Tape.limFilter, ∀ ι q,
    (x t).bill D n ι q = ticket D v R W L t n ι q

lemma has_start [Witt.JetRowAPI] [RealizeAPI] [DigitAPI] :
    ∃ x, Starts D v R W L x := by
  have aux (t) : ∃ x : Vox v.1 (rows R W), 0 ≤ t →
      x.Close ∧ ∀ᶠ n in Tape.limFilter, ∀ ι q,
        x.bill D n ι q = ticket D v R W L t n ι q := by
    by_cases ht : 0 ≤ t
    · obtain ⟨x,h⟩ := make_vox (A := rows R W) ((Lamp.slope_le t).mono
        (fun n hn => (make D v R W L ht n).mono hn))
      exact ⟨x, fun _ => h⟩
    · exact ⟨.origin _ _, fun h => (ht h).elim⟩
  choose x h using aux
  exact ⟨x, fun ht => (h _ ht).1, fun ht => (h _ ht).2⟩

variable {D v R W L} {x : Range v.1 (rows R W)}

lemma Starts.good [BoxPriceAPI] (h : Starts D v R W L x)
    (dvd : ∀ n, v.1.val ^ layers R.B n ∣ W.val n) :
    x.Good D M R.mass where
  close := h.close
  stamp ht := (h.bill ht).mono fun n e ι q => e ι q ▸ stamp_ticket D v R W L ht n ι q
  zero := (h.bill le_rfl).mono fun n e ι q => by rw [e, ticket_zero, Vox.bill_origin]
  cross ht hu := by
    rw [← two_tent_area]
    apply cross_of_side (lamp_runs R L ht hu) (lamp_runs R L hu ht)
    filter_upwards [h.bill ht,h.bill hu] with n e e' d ι H hp
    rw [Vox.price,e,e']
    exact cost D v R W L ht hu n (dvd n) d ι hp.le

lemma Starts.bills (h : Starts D v R W L x) (ht : 0 < t) :
    ∀ᶠ n in Tape.limFilter, ∀ ι a, ∃ b,
      ((x t).rep N).bill D n ι a =
        (∑ j : Fin (N n), ∑ k : R.d.idx n,
          postX D v R n (L.ψ n)
            (fun z : captionRows R W n => z j k)
            (Tape.n n * t) ι a) + cash b := by
  have := R.ok.gal
  filter_upwards [h.bill ht.le] with n e ι q
  rw [Vox.bill_rep, e, ticket, map_add, repeatBy_cash]
  refine ⟨_, congrArg (· + _) ?_⟩
  simp only [repeatBy_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [pre_pre]
  exact (branchLaw D.frm _).pre _ q _ _ ((L.radial ht.le n).licit ι)

end BandCaption
end OAI.NumberTheory.BSD.RADCOM.Rays
