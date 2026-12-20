module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Area

/-!
# Crossings for records from the digit model

Calibrate using exponentials of a single prime,
to transfer exact limiting price formulas to all records.
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Filter Topology OAI.NumberTheory.RankCircuits CT Fan Dusk
open OAI.NumberTheory.HeckeWeil Ent Vox
open scoped Classical

variable {p : Nat.Primes}

section
variable {S : Scene}

def frameCost (d : State S p) (a b c e : S.Site) : ℝ :=
  let : DecidableEq S.Site := fun _ _ => Classical.propDecidable _
  d.market.q.width {a,b,c,e}

lemma stamp4 (α : Type) [Finite α] [Nonempty α]
    (d : Day S p) (a b c e : S.Site) :
    Tendsto (fun i => ((frameCost i a b c e * logCard α : ℝ) : EReal)) d.f
      (𝓝 (cost d ((stamp S p a (@id α) + stamp S p b id) +
        (stamp S p c id + stamp S p e id)))) := by
  simp only [stamp, ← pack_add]
  refine (cost_spec ..).congr (fun i => ?_)
  simpa [Fin.sum_univ_succ, Fin.univ_succ, frameCost, logCard, add_assoc] using
    Aero.cost_stamps (α:=α) (P:=i.market) ![a,b,c,e]

end

section
variable (D : TPM.Deck E) (t u : ℝ) (n : ℕ) (ι : Tilt) (H : ℝ)

def widthTerm (i : State D.S p) : ℝ :=
  frameCost i (D.a.site (-H • z ι))
      (D.a.site (-H • z ι + ((Tape.n n : ℝ) * t) • r ι))
      (D.a.site 0) (D.a.site (0 + ((Tape.n n : ℝ) * u) • r ι)) -
    Tape.n n * (t + u) / 2

lemma price_widthTerm (A : Rows ℕ) (d : Day D.S p) :
    Tendsto (fun i => ((widthTerm D t u n ι H i * logCard (A n) : ℝ) : EReal)) d.f
      (𝓝 (price D (record p A t) (record p A u) n d ι H)) := by
  rw [price, bill_record, bill_record, add_add_add_comm, ← map_add, cost_cash]
  refine (eadd_real (stamp4 ..) tendsto_const_nhds).congr (fun i => ?_)
  rw [← EReal.coe_add]
  unfold recordShift widthTerm
  congr 1
  ring

end

lemma record_calibrate {D : TPM.Deck E} {M : Tape.WeightPlan} {t u : ℝ}
    (A B : Reg M.scale) (hB : B.rate ≠ 0)
    (h : (record p (labels B) t).Cross D M N (record p (labels B) u) (B.rate * (t-u)^2)) :
    (record p (labels A) t).Cross D M N (record p (labels A) u) (A.rate * (t-u)^2) := by
  intro J hJ
  obtain ⟨b,T,H⟩ := h J hJ
  let f (n : ℕ) := logCard (A n) / logCard (B n)
  have L : Tendsto f Tape.limFilter (𝓝 (A.rate/B.rate)) := by
    refine (A.tendsto_rate.div B.tendsto_rate hB).congr (fun n => ?_)
    have h : M.scale.weight n ≠ 0 :=
      inv_ne_zero (mul_pos (Tape.n_pos_real n) (M.pos_real n)).ne'
    exact mul_div_mul_left (logCard (A n)) (logCard (B n)) h
  refine ⟨fun n => b n * f n, ?_, ?_⟩
  · have t := T.mul L
    simp only [mul_assoc] at t
    convert t using 2
    field_simp
  filter_upwards [H, B.tendsto_rate.eventually_ne hB] with n h hn d ι
  have hb : logCard (B n) ≠ 0 := right_ne_zero_of_mul hn
  have fe : logCard (labels B n) * f n = logCard (labels A n) :=
    mul_div_cancel₀ _ hb
  have l := price_widthTerm D t u n ι (J*U M n) (labels B) d
  rw [h, EReal.tendsto_coe] at l
  have l' := l.mul_const (f n)
  simp only [mul_assoc, fe] at l'
  rw [add_mul, mul_assoc J, fe] at l'
  exact tendsto_nhds_unique (price_widthTerm ..) (EReal.tendsto_coe.mpr l')

lemma exists_digit (M : Tape.WeightPlan) (p : Nat.Primes) :
    ∃ G : Witt.Digit p M, G.reg.rate ≠ 0 := by
  let z (i : ℕ) := ZMod (p.val ^ (Tape.n i * M.val i))
  have hne (i) : NeZero (p.val ^ (Tape.n i * M.val i)) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have h (i) : M.scale.cost z i = Tape.lg p := by
    rw [Scale.cost]
    rw [Nat.card_eq_fintype_card, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      ← mul_assoc, inv_mul_cancel₀ (mul_pos (Tape.n_pos_real i) (M.pos_real i)).ne', one_mul]
    rfl
  let B : Reg M.scale :=
    { carrier := z
      bd := ⟨_, .of_forall fun i => (h i).le⟩ }
  have hb : B.rate = Tape.lg p :=
    tendsto_nhds_unique B.tendsto_rate (tendsto_const_nhds.congr (fun i => (h i).symm))
  refine ⟨⟨B, fun i x => ⟨Tape.n i * M.val i, ?_⟩⟩, hb.trans_ne (Tape.lg_pos p).ne'⟩
  change _ • (x : ZMod _) = 0
  simp [nsmul_eq_mul]

public theorem deliverRecords [Material] [Witt.DigitAPI] : Records where
  good D M p A := by
    refine ⟨fun _ => close_record _, like_record_zero, ?_, fun _ => stamped_record _⟩
    intro t u ht hu
    obtain ⟨G,hG⟩ := exists_digit M p
    apply record_calibrate A G.reg hG
    obtain ⟨_,h,_⟩ := Material.has D M
    have c := (h p).cross ((h p).scalar G ht) ((h p).scalar G hu)
    rwa [d2_shift _ ht hu] at c

end OAI.NumberTheory.BSD.RADCOM.Rays
