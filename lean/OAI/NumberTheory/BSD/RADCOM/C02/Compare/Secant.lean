module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Wind

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

variable [Finite Ω] [Nonempty Ω] [Finite ξ] [Nonempty ξ]
variable (w : Wind Ω ξ)

lemma badge_joint (g : Gust Ω ξ) (b : Base) :
    badge D p b (g.x ∘ Prod.snd) + badge D p b g.mix =
    badge D p b (g.x ∘ Prod.snd) + badge D p b (g.y ∘ Prod.fst : Ω × ξ → _) := by
  apply le_antisymm <;>
    apply add_le_token (le_add_of_nonneg_right (token_nn _)) <;>
    apply badge_le_add <;> intro a c hx hy
  · exact congrArg₂ (· + ·) hx hy
  · change g.x a.2 + g.y a.1 = g.x c.2 + g.y c.1 at hy
    rw [show g.x a.2 = g.x c.2 from hx] at hy
    exact add_left_cancel hy

lemma hold_mix {t : ℝ} :
    grab Prod.snd (w.xs D p t) + w.mixes D p t =
    grab Prod.snd (w.xs D p t) +
      grab (Prod.fst : Ω × ξ → Ω) (w.ys D p t) := by
  simp only [Wind.xs, Wind.mixes, Wind.ys, map_sum, grab_badge, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => badge_joint ..

omit [Finite Ω] [Nonempty Ω] in
lemma xs_token (t : ℝ) : Token (w.xs D p t) := by
  unfold Wind.xs
  infer_instance

attribute [local instance] xs_token

lemma decouple {t} {L : Pouch D p ξ} (hx : Free (w.xs D p t) L)
    (P : Pouch D p Ω) :
    grab Prod.fst P + grab Prod.snd L + w.mixes D p t =
    grab Prod.fst (P + w.ys D p t) + grab Prod.snd L := by
  rw [← hx.eq]
  simp only [map_add, add_assoc]
  rw [hold_mix]
  ac_rfl

omit [Finite Ω] [Nonempty Ω] in
lemma xs_fee : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ →
    w.xs D p (-δ) ≤ w.xs D p 0 + cash (δ*K) := by
  use ∑ i, ‖(w.gust i).d‖ * Real.log (Nat.card (Set.range (w.gust i).x))
  intro δ hd
  unfold Wind.xs
  rw [Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : dist ((w.gust i).atPos 0) ((w.gust i).atPos (-δ)) = δ * ‖(w.gust i).d‖ := by
    simp [Gust.atPos, norm_smul, abs_of_pos hd]
  rw [← mul_assoc, ← e]
  exact badge_move ..

omit [Finite ξ] [Nonempty ξ] in
lemma ys_fee (t) : ∃ B : ℝ, w.ys D p t ≤ w.ys D p (-1) + cash B := by
  unfold Wind.ys
  exact ⟨∑ i, _, by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => badge_move ..⟩

variable {v : FinPlace F} {g : Day D.S v.1}
variable {P : Pouch D v.1 Ω} {L : Pouch D v.1 ξ} {z l b h : ℝ}

omit [Nonempty ξ] in
lemma upo {x y : Pouch D v.1 ξ} {r B : ℝ}
    (hx : tab g x ≤ r) (hy : y ≤ x + cash B) : tab g y ≤ ↑(r+B) := by
  refine ((tab g).monotone hy).trans ?_
  rw [tab_cash, EReal.coe_add]
  exact add_le_add_left hx _

omit [Nonempty ξ] in
lemma priceBetween {x y : Pouch D v.1 ξ} {r s : ℝ}
    (hx : tab g x = r) (hl : x ≤ y) (hu : tab g y ≤ s) :
    ∃ b : ℝ, tab g y = b ∧ r ≤ b := by
  have h := hx.symm.trans_le ((tab g).monotone hl)
  have e := EReal.coe_toReal ((lt_of_le_of_lt hu (by simp)).ne)
    ((lt_of_lt_of_le (by simp) h).ne')
  exact ⟨_,e.symm,EReal.coe_le_coe_iff.mp (h.trans_eq e.symm)⟩

omit [Finite ξ] [Nonempty ξ] in
lemma ys_price (hP : tab g P = z) (hb : tab g (P + w.ys D v.1 (-1)) ≤ b) (t) :
    ∃ c : ℝ, tab g (P + w.ys D v.1 t) = c := by
  obtain ⟨B,hB⟩ := ys_fee (D:=D) (p:=v.1) w t
  have u := upo hb ((add_le_add_right hB P).trans_eq (add_assoc ..).symm)
  obtain ⟨c,e,_⟩ := priceBetween hP (le_add_of_nonneg_right (by unfold Wind.ys; exact token_nn _)) u
  exact ⟨c,e⟩

omit [Nonempty Ω] [Nonempty ξ] in
lemma lift_tip {H : Pouch D v.1 ξ} {e : ℝ} (hH : H ≤ L + cash e)
    (tip : tab g (grab Prod.fst P + grab Prod.snd L + w.mixes D v.1 1) ≤ h) :
    tab g (grab Prod.fst P + grab Prod.snd H + w.mixes D v.1 1) ≤ ↑(h+e) := by
  apply upo tip
  have hh : grab (Prod.snd (α:=Ω)) H ≤ grab Prod.snd (L + cash e) :=
    (grab _).monotone' hH
  apply (add_le_add_left (add_le_add_right hh _) _).trans_eq
  rw [map_add, grab_cash]
  ac_rfl

/-- Scalar secant calculation used below. -/
lemma chords {f g : ℝ → EReal} (hf : ConvexTab f) (hg : ConvexTab g)
    {δ c b l h : ℝ} (hd : δ ∈ Set.Ioo (0:ℝ) 1)
    (fc : f 0 = c) (fb : f (-1) ≤ b)
    (gc : g 0 = f 0 + l) (gd : g (-δ) = f (-δ) + l)
    (tip : g 1 ≤ h) :
    2*c + l ≤ b + h := by
  have p := hd.1
  have m : g (-δ) ≤ ↑((1-δ)*c + δ*b + l) := by
    rw [gd, EReal.coe_add]
    exact add_le_add_left (by simpa using hf.le fc.le fb hd) _
  have pd : 0 < 1+δ := by positivity
  have ht : δ/(1+δ) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one pd).mpr (by linarith)⟩
  have H := hg.le m tip ht
  rw [show (1-δ/(1+δ))*(-δ)+δ/(1+δ)*1 = 0 by field_simp; ring, gc, fc,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at H
  field_simp at H
  apply le_of_mul_le_mul_left _ p
  linarith only [H]

lemma secant (ward : Ward v g)
    (hP : tab g P = z) (hL : tab g L = l) (hold : Free (w.xs D v.1 0) L)
    (back : tab g (P + w.ys D v.1 (-1)) ≤ b)
    (tip : tab g (grab Prod.fst P + grab Prod.snd L + w.mixes D v.1 1) ≤ h) :
    tab g (P + w.ys D v.1 0) ≤ ↑((b + h - l)/2) := by
  obtain ⟨c,hc⟩ := ys_price w hP back 0
  rw [hc, EReal.coe_le_coe_iff]
  suffices 2*c+l ≤ b+h by linarith
  obtain ⟨K,hK⟩ := xs_fee (D:=D) (p:=v.1) w
  have lim : Tendsto (fun δ : ℝ => b + (h + δ*K)) (𝓝[>] 0) (𝓝 (b+h)) := by
    have t : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.mul_const K
      |>.const_add h |>.const_add b)
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hd
  let H := L + w.xs D v.1 (-δ)
  have hH : H ≤ L + cash (δ*K) := by
    apply (add_le_add_right (hK δ hd.1) L).trans_eq
    rw [← add_assoc, hold.eq]
  obtain ⟨l',hl',ll⟩ := priceBetween hL (le_add_of_nonneg_right (token_nn _)) (upo hL.le hH)
  have couple (t) (ht : Free (w.xs D v.1 t) H) :
      tab g (grab Prod.fst P + grab Prod.snd H + w.mixes D v.1 t) =
        tab g (P + w.ys D v.1 t) + l' := by
    obtain ⟨_,hp⟩ := ys_price w hP back t
    rw [decouple w ht, tab_joint g hp, hp, hl']
  have hδ : Free (w.xs D v.1 (-δ)) H := by
    rw [show H = _ + L by exact add_comm ..]
    exact (free_refl _).more _
  have hf : ConvexTab (fun t => tab g (P + w.ys D v.1 t)) :=
    ward.stamps (fun i => (w.gust i).y) _ _ P
  have hg : ConvexTab (fun t => tab g (grab Prod.fst P + grab Prod.snd H + w.mixes D v.1 t)) :=
    ward.stamps (fun i => (w.gust i).mix) _ _ _
  exact (add_le_add_right ll _).trans
    (chords hf hg hd hc back (couple 0 (hold.more _)) (couple _ hδ) (lift_tip w hH tip))

public theorem secantAPI : SecantAPI where
  bound ward _ _ _ _ _ _ w _ _ _ _ _ _ := secant w ward

end OAI.NumberTheory.BSD.RADCOM.CT
