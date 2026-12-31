module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.PlantSize
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Plant

/-!
# The root proxy

Normalize by the binomial order at root. We get nearly full bonus,
and the degree overhead fits within half the stock degree rate. Use it
without bonus to issue a row for the sum from the two operand rows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial MPoly

namespace Speed
variable (g : Speed)

@[expose] public def root : Branch g.n := Branch.root g.s g.n_size

/-- Retained bonus rate. -/
@[expose] public def gain : ℝ := (g.n - (g.s:ℝ)) / g.n

public lemma gain_nonneg : 0 ≤ g.gain :=
  div_nonneg g.root.bonus_nonneg g.n_pos'.le

lemma bonus_rate : g.n * g.gain = g.root.bonus := mul_div_cancel₀ _ g.n_pos'.ne'

lemma degree_rate (F : ℝ) : g.root.ask F ≤ g.n * (F + g.degree/2) := by
  rw [Branch.ask,mul_add]
  apply add_le_add le_rfl
  change g.H * (2*g.P) ≤ _
  rw [g.P_eq]
  calc
    _ ≤ g.H * (2*(2*g.n*g.H^5)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right g.N_le (pow_nonneg g.H_pos.le _))
          (by norm_num))
        g.H_pos.le
    _ = g.n * g.H^6 * 4 := by ring
    _ ≤ g.n * g.H^6 * (g.H/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [g.deep']) (by positivity)
    _ = _ := by unfold degree; ring

lemma budget_rate : g.root.budget ≤ g.spend/2 := by
  rw [Branch.budget]
  change g.H * (32*g.H)*(g.n+1) ≤ _
  have hs : (g.n:ℝ)+1 = g.N := by exact_mod_cast g.n_size
  rw [hs]
  calc
    _ = g.N * g.H^2 * 32 := by ring
    _ ≤ g.N * g.H^2 * (g.H/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [g.deep']) (by positivity)
    _ = _ := by unfold spend; ring

end Speed

namespace Plant

variable {g : Speed} {ι R : Type} [CommRing R] {B : Bench g ι R}
    (p : Plant B)

public theorem root : B.shop.Earn (g.spend/2) p.feeds (p.node g.root) :=
  (p.tree g.root).mono g.budget_rate

public theorem proxy {a : ℚ} {k : ℕ} (hk : B.Match (a/g.n) k) :
    B.Proxy (p.node g.root) (p.l+p.r) a (p.X + arch 1) (p.F + g.degree/2) g.gain := by
  let f := p.l + p.r
  have hf := p.il.add p.ir
  have eq : g.root.poly p.l p.r = f ^ g.n := Branch.poly_root ..
  have he : g.n * (a/g.n) = a := mul_div_cancel₀ _ (Nat.cast_pos.mpr g.n_pos).ne'
  have ht : B.r.Twin (B.v.write f a) (B.v.write (g.root.poly p.l p.r) (a/g.n)) := by
    have h := B.twin_amount hf hk.nonneg g.n
    rw [he] at h
    rw [eq]
    exact h.trans (B.twin_pow hf hk.nonneg g.n).symm
  refine ⟨_,ht.trans (hk.twin (g.root.integral_poly p.il p.ir)),?_⟩
  intro b W hp
  apply W.mono (hk.paid hp)
  have he' : ((a/g.n:ℚ):ℝ) * g.n = a := by rw [mul_comm]; exact_mod_cast he
  rw [← he',mul_smul, ← B.tag_smul g.n]
  apply smul_le_smul_of_nonneg_left _ (Rat.cast_nonneg.mpr hk.nonneg)
  exact B.tag_mono (Branch.tight_root _ g.n_size _).le (g.degree_rate p.F) g.bonus_rate.le

/-- Issuing the addition row; not to be used in extraction mode. -/
public theorem add_row
    (h : B.Ready (p.l+p.r) (p.X + arch 1) (p.F + g.degree)) :
    B.shop.Earn g.spend p.feeds
      (B.row (p.l+p.r) (p.X + arch 1) (p.F + g.degree) 0) := by
  obtain ⟨k,hk⟩ := B.match_div B.frame.root
  have hp := (p.proxy hk).mono zero_le_one le_rfl le_rfl g.gain_nonneg
  have earn := Bench.issue_proxy h zero_lt_one le_rfl B.match_one hp (by
    rw [Rat.cast_one,one_mul,one_mul]
    linarith only [g.degree_deep])
  exact (p.root.trans earn).mono (by linarith only [g.spend_deep])

end Plant
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
