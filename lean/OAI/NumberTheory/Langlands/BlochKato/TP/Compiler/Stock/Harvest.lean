module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Crown
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Fund

import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Wallet.Reserve

/-!
# Extracting the release

Rerun a binomial tree in release mode over the reserve wallet. Descend
the root proxy with output bonus degraded by the leak. It retains enough
bonus to split the release to prescribed terms. Their residuals have
managed payments in ordinary mode; hence powered formulas.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
open Binomial

@[expose] public def Speed.Room (g : Speed) (a : ℚ) (d : ℕ) : Prop :=
  (d+1) * ((a:ℝ)/(d+2)) ≤ a * g.gain - g.spend/2 * g.pulse

namespace Plant

variable {g : Speed} {ι R : Type} [CommRing R] {B : Bench g ι R}
    (p : Plant B) {a : ℚ} {d k : ℕ}

def fee (b : Bool) := (B.part:ℝ) • B.tag p.X p.F 1 b

lemma fee_debt : (fee p false).2.2 = 0 := by simp [fee,Bench.tag]

lemma fee_true : fee p true = fee p false - debt B.part := by
  simp [fee,Bench.tag,debt]

def gross (a : ℚ) : Cost ι :=
  (a:ℝ) • B.tag (p.X+arch 1) (p.F+g.degree/2) g.gain true +
    debt (g.spend/2 * g.pulse)

lemma gross_debt (hr : g.Room a d) (hk : B.Match (a/(d+2)) k) :
    (gross p a).2.2 ≤ -(((d+1)*k : ℕ):ℝ) * B.part := by
  have he := hk.cast
  push_cast at he ⊢
  rw [neg_mul,mul_assoc,← he]
  simp [gross,Bench.tag,debt]
  unfold Speed.Room at hr
  linarith only [hr]

lemma net_box (hk : B.Match (a/(d+2)) k) (t : ℝ) :
    (gross p a - (d*k) • fee p false + debt t).1 =
      env B.read ((a:ℝ) • ((gap d:ℝ) • p.X + arch 1)) := by
  have he := hk.cast
  push_cast at he
  have key : (((d*k):ℕ):ℝ) * B.part = (a:ℝ) - a*gap d := by
    rw [Nat.cast_mul,mul_assoc,← he,gap]
    push_cast
    rw [← mul_div_assoc, eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div,
      div_eq_iff (by positivity)]
    ring
  simp only [gross,fee,Bench.tag,debt,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,add_zero,
    map_smul,map_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, key, sub_smul, sub_sub_eq_add_sub,
    mul_smul, smul_add, smul_add]
  abel

lemma net_degree (ha : (a:ℝ) ≤ g.H) (hf : p.F ≤ g.H*g.degree) (m : ℕ) (t : ℝ) :
    (gross p a - m • fee p false + debt t).2.1 ≤ g.charge := by
  simp only [gross,fee,Bench.tag,debt,Prod.snd_add,Prod.snd_sub,Prod.smul_snd,
    Prod.fst_add,Prod.fst_sub,Prod.smul_fst,add_zero,smul_eq_mul,nsmul_eq_mul]
  apply le_trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg B.part_pos'.le p.deg)))
  exact mul_le_mul ha (add_le_add hf (by linarith only [g.degree_pos]))
    (add_nonneg p.deg (by linarith only [g.degree_pos])) g.H_pos.le

lemma twin_terms (hk : B.Match (a/(d+2)) k) (i : Fin (d+1)) :
    B.r.Twin
      (B.token p.l ^ (i.val*k) * B.token p.r ^ ((d-i.val)*k))
      (B.v.write p.l (a*front i) * B.v.write p.r (a*back i)) := by
  rw [front, back, ← Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
  have aux (n : ℕ) : a * (n/(d+2)) = n * (a/(d+2)) := by ring
  rw [aux, aux]
  exact (((hk.mul _).twin p.il).mul ((hk.mul _).twin p.ir)).symm

public theorem harvest {j : ℕ} {u : ℝ}
    (hM : (B.M:ℝ) ≤ (g.N:ℝ)^10)
    (h : B.shop.Earn u ⊤ p.feeds.plain) (hv : u + g.spend/2 ≤ g.drive)
    (hf : p.F ≤ g.H*g.degree)
    (ha : 0 < a) (ha' : (a:ℝ) ≤ g.H)
    (hj : B.Match (a/g.n) j)
    (hk : B.Match (a/(d+2)) k)
    (hr : g.Room a d) :
    ∃ y : Fin (d+1) → R,
      B.v.write (p.l+p.r) a =
        ∑ i, B.v.write p.l (a*front i) * B.v.write p.r (a*back i) * y i ∧
      ∀ i, Funded g B.r (y i) (env B.read ((a:ℝ) • ((gap d:ℝ) • p.X + arch 1))) := by
  obtain ⟨W,m,hp,_,rel⟩ := practice hM h p.root hv
  let U := Wallet.reserve W (B.token p.l) (B.token p.r) (fee p true)
  obtain ⟨Z,s,r⟩ := rel U Wallet.le_reserve ⟨Wallet.reserve_left,Wallet.reserve_right⟩
  obtain ⟨x,tx,px⟩ := p.proxy hj
  have hx : U.has x (gross p a) := s.cover (px true Z r)
  unfold U at hx
  rw [fee_true] at hx
  obtain ⟨z,he,hz⟩ := Wallet.reserve_extract B.part_pos'
    (fun _ _ h' => (m.cap h').2) hp.1 hp.2 p.fee_debt hx
    d k (hk.pos (div_pos ha (by positivity))) (p.gross_debt hr hk)
  obtain ⟨c,_,hc,_,_,eq⟩ := tx
  have adj (i : Fin (d+1)) :
      ∃ y, B.token p.l ^ (i.val*k) * B.token p.r ^ ((d-i.val)*k) * z i * c =
        B.v.write p.l (a*front i) * B.v.write p.r (a*back i) * y ∧
        Funded g B.r y (env B.read ((a:ℝ) • ((gap d:ℝ) • p.X + arch 1))) := by
    obtain ⟨e,_,he,_,_,eq⟩ := p.twin_terms hk i
    obtain ⟨t,ht⟩ := hz i
    refine ⟨z i * (e*c), by rw [eq]; ring, W, m, z i, e*c,
      (gross p a - (d*k) • fee p false + debt t).2.2,
      W.mono ht ⟨(p.net_box hk t).le,p.net_degree ha' hf _ t,le_rfl⟩,
      Reactor.small_mul he hc, rfl⟩
  choose y hy hy' using adj
  refine ⟨y,?_,hy'⟩
  rw [eq,he,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => hy i)

end Plant
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
