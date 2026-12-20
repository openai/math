module

public import OAI.NumberTheory.HeckeWeil.Prism.Shot.Sound
public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

namespace Mask

variable (m : Mask Site)

/-- Mask as a shot. -/
def shot : Shot (Fin m.n) :=
  ⟨.one m.main, fun i => .one (m.branch i), m.branch⟩

lemma page : m.shot.page = m.profile :=
  congrArg finInf (funext (by
    rintro (_ | i)
    · exact Tile.page_one _
    · exact Tile.page_one _))

lemma Good.shot {m : Mask Site} (h : m.Good) : m.shot.Good := by
  refine ⟨fun _ => Tile.top_one _, fun i => ?_⟩
  simpa [Mask.shot] using h i

lemma base : m.shot.base = 0 := by simp [shot, Shot.base, Tile.rate]

lemma liftCost : m.shot.liftCost = m.normer := by
  rw [Shot.liftCost, page]; simp [shot, normer]

/-- Requested degrees of side variables. -/
def tint (d : m.Data) : Fin m.n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d (some i)

lemma unique {d e : m.Data} (h : m.tint d = m.tint e) (t : m.total d = m.total e) : d = e := by
  have hi (i) : d (some i) = e (some i) := DFunLike.congr_fun h i
  funext i; cases i
  · simpa [total, Fintype.sum_option, hi] using t
  · exact hi _

lemma pigment (y : A) (n : ℕ) :
    (C y + Shot.sumX (Fin m.n) A) ^ n =
      ∑ d ∈ Finset.univ.piAntidiag n, monomial (m.tint d) ((m.raw y).val d) := by
  rw [show C y + Shot.sumX (Fin m.n) A = ∑ i : Option (Fin m.n), i.elim (C y) X by
    rw [Fintype.sum_option]; rfl]
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [raw, Fintype.prod_option, mul_assoc, tint]

lemma painted (y : A) (d : m.Data) :
    ((C y + Shot.sumX (Fin m.n) A) ^ m.total d).coeff (m.tint d) = (m.raw y).val d := by
  simp only [pigment, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single d]
  · rw [ite_eq_left rfl]
  · intro e he ne; exact ite_eq_right fun h => ne (m.unique h (Finset.mem_piAntidiag.mp he).1)
  · simp [total]

variable [SaleAPI]

lemma wash (y : A) :
    bill m.branch (Prism.tap P (C y + Shot.sumX (Fin m.n) A) m.main) =
      bell P (m.raw y) := by
  rw [Prism.tap, bill_bell]
  refine eq_match (fun d : m.Data => (m.tint d, m.total d)) id
    ⟨fun _ _ _ => and_comm, ?_, fun d _ => ⟨d, rfl⟩, m.painted y, ?_⟩
  · rintro ⟨(k : Fin m.n →₀ ℕ), (n : ℕ)⟩ h
    by_contra hm; apply h
    change ((C y + Shot.sumX (Fin m.n) A) ^ n).coeff k = 0
    simp only [pigment, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun d hd => ite_eq_right fun e =>
      hm ⟨d, Prod.ext e (Finset.mem_piAntidiag.mp hd).1⟩
  · exact fun d _ => add_comm (coeffFee m.branch (m.tint d)) ((m.total d : ℝ) * m.main.b)

lemma shot_play (y : A) : m.shot.play P y = m.packet P y := by
  rw [Shot.play, Shot.load, base, liftCost, zero_add, bill_cash, packet, play,
    bell_shift, Shot.gunpowder]
  simp only [shot, Shot.innerStem, Tile.play_one]
  rw [mul_comm (∏ _, _)]
  rw [← pipe, bill_basis, wash]

lemma packet_send (y : A) (g : A →ₐ[K] B) :
    (m.packet P y).send g = m.packet P (g y) := by rw [← shot_play, Shot.play_send, shot_play]

section Tap

variable (a : Pair Site)

omit [SaleAPI] in
lemma normer_tap : (tap a).normer = 0 := by
  simp [normer, profile_tap, show (tap a).main = a from rfl]

lemma packet_tap (y : A) :
    (tap a).packet P y = Prism.tap P y a := by
  let m := tap a
  have : IsEmpty (Fin (tap a).n) := ⟨Fin.elim0⟩
  rw [packet, play, bell_shift, normer_tap, neg_zero, cash_zero, mul_one, ← wash, Shot.sumX,
    Fintype.sum_empty, add_zero]
  have e : Prism.tap P (C y : MvPolynomial (Fin m.n) A) (tap a).main =
      (Prism.tap P y a).send (includeC K A (Fin m.n)) := by rw [tap_send]; rfl
  rw [e, bill_include]

end Tap

end Mask

end OAI.NumberTheory.HeckeWeil.Prism
