module

public import OAI.NumberTheory.Langlands.BlochKato.SR.ThetaBand

/-!
# Station settings for edge control

We will estimate the drop from `-2h` to `-h` via one dive. The source
horizontal level is further to the left; vertical costs also sampled
over an interval of length ~1+h to make all the errors small when h
is large.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR
open Real Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι} {K : ℝ}

structure Shot.Bounded (z : Shot R K) (M : ℝ) : Prop where
  one : 1 ≤ M
  trace : z.trace ≤ M
  energy : z.energy ≤ M
  doubling : z.doubling ≤ M
  time : z.τ ≤ M

lemma Shot.Bounded.flip [Nonempty ι] {z : Shot R K} {M} (b : z.Bounded M) :
    z.flip.Bounded M :=
  ⟨b.one,z.flip_trace.le.trans b.trace,z.flip_energy.le.trans b.energy,
    z.flip_doubling.le.trans b.doubling,b.time⟩

open Filter in
lemma Admiss.bounded {I : Type*} {l : Filter I} {z : I → Shot R K} {ρ i}
    (h : Admiss ρ i l z) :
    ∃ M : ℝ, ∀ᶠ n in l, (z n).Bounded M := by
  let M := max 1 (max i (budget ρ i)) + 1
  have one : 1 ≤ M := by unfold M; linarith [le_max_left (1:ℝ) (max i (budget ρ i))]
  have lt : max i (budget ρ i) < M :=
    (le_max_right ..).trans_lt (lt_add_one _)
  have pos : 0 < M := zero_lt_one.trans_le one
  refine ⟨M, ?_⟩
  filter_upwards [h.trace.eventually (ge_mem_nhds (max_lt_iff.mp lt).1),
    h.energy M (max_lt_iff.mp lt).2, h.doubling.eventually (ge_mem_nhds pos),
    h.time.eventually (ge_mem_nhds pos)] with n ht he hd ht'
  exact ⟨one,ht,he,hd,ht'⟩

namespace Verge

structure Prep (z : Shot R K) (A M h L P : ℝ) : Prop extends z.Bounded M where
  big : 5 ≤ A
  pos : 0 < h
  reach : 3*h+A+1 ≤ z.B
  len : L = 1+h
  pOne : 1 ≤ P
  pLen : P^4 * (h/2) = L

structure Edge (z : Shot R K) (A M h L P s r a : ℝ) : Prop
    extends Prep z A M h L P where
  horizontal : s ∈ Icc (-h) (-h/2)
  source : s-a ∈ Icc (-3*h-A-1) (-2*h-A)
  vertical : r ∈ Icc (-h/4-3) (-h/8-2)
  dh₀ : z.DH (s-a) ≤ (64*M)/L
  ev : z.Ev (s-a) ≤ (64*M)/L
  dv₀ : z.DV (r+1) ≤ (64*M)/L
  dv : z.DV r ≤ (64*M)/L
  eh : z.Eh r ≤ (64*M)/L
  dh : z.DH s ≤ 2*(64*M)*P^36/L
  surplus : z.S s r ≤ 2*(64*M)*P^36/L^2

variable {z : Shot R K} {A M h L P s r a : ℝ}

namespace Prep

variable (p : Prep z A M h L P)
include p
lemma lOne : 1 ≤ L := by linarith [p.len,p.pos]

lemma lPos : 0 < L := zero_lt_one.trans_le p.lOne
lemma pPos : 0 < P := zero_lt_one.trans_le p.pOne
lemma mPos : 0 < M := zero_lt_one.trans_le p.one

lemma band {s r} (hs : -3*h-A-1 ≤ s) (hr : r ≤ -h/2) :
    ThetaBand z.B (P^32) s r := by
  refine .of_weight (by linarith [p.reach]) (by linarith [p.pos])
    (one_le_pow₀ p.pOne) ?_
  calc
    _ ≤ L^8 := one_le_pow₀ p.lOne
    _ = P^32 * (h/2)^8 := by rw [← p.pLen,mul_pow,← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [p.pos]) (by linarith) _) (by positivity)

variable [Nonempty ι]

private lemma exists_source :
    ∃ t ∈ Icc (-3*h-A-1) (-2*h-A), z.DH t ≤ (64*M)/L ∧ z.Ev t ≤ (64*M)/L := by
  have band : ThetaBand z.B 1 (-3*h-A-1) (-2*h-A) :=
    .leftBand (by linarith [p.reach]) (by linarith [p.pos,p.big])
  have c : Continuous (fun s => z.DH s + z.Ev s) := z.continuous_DH.add z.continuous_Ev
  obtain ⟨t,ht,h⟩ := band.low (by linarith [p.pos]) c
    (fun t => add_nonneg (z.DH_nn t) (z.Ev_nn t))
  rw [arθ_add z.continuous_DH z.continuous_Ev,z.arθ_Ev] at h
  have low : z.DH t + z.Ev t ≤ (64*M)/L := by
    rw [le_div_iff₀' p.lPos,p.len]
    linarith [z.arθ_DH,p.doubling,p.energy,p.mPos]
  exact ⟨t,ht,(le_add_of_nonneg_right (z.Ev_nn t)).trans low,
    (le_add_of_nonneg_left (z.DH_nn t)).trans low⟩

open intervalIntegral in
private lemma exists_vertical :
    ∃ r ∈ Icc (-h/4-3) (-h/8-2),
      z.DV (r+1) ≤ (64*M)/L ∧ z.DV r ≤ (64*M)/L ∧ z.Eh r ≤ (64*M)/L := by
  let u := -h/4-3
  let v := -h/8-2
  have len : L ≤ 8*(v-u) := by unfold u v; linarith [p.len]
  have le : u ≤ v := by linarith [p.lPos]
  have left : -z.B ≤ u := by unfold u; linarith [p.pos,p.big,p.reach]
  have right : v ≤ -2 := by unfold v; linarith [p.pos]
  have raw : ThetaBand z.B 1 u v := .leftBand left (by linarith)
  have shifted : ThetaBand z.B 1 (u+1) (v+1) := .leftBand (by linarith) (by linarith)
  have c₁ := raw.integral le z.continuous_DV z.DV_nn
  have c₂ := raw.integral le z.continuous_Eh z.Eh_nn
  rw [z.arθ_Eh] at c₂
  have c₃ := shifted.integral (by linarith) z.continuous_DV z.DV_nn
  have ct : Continuous (fun r => z.DV (r+1)) :=
    z.continuous_DV.comp' (continuous_id'.add continuous_const)
  obtain ⟨r,hr,g⟩ := meanLow ((z.continuous_DV.add z.continuous_Eh).add ct) le
  simp only [Pi.add_apply] at g
  have c : Continuous (fun r => z.DV r + z.Eh r) := z.continuous_DV.add z.continuous_Eh
  rw [integral_add (c.intervalIntegrable ..) (ct.intervalIntegrable ..),
    integral_add (z.continuous_DV.intervalIntegrable ..) (z.continuous_Eh.intervalIntegrable ..),
    integral_comp_add_right] at g
  have nn₁ := z.DV_nn r
  have nn₂ := z.Eh_nn r
  have nn₃ := z.DV_nn (r+1)
  have low : z.DV r + z.Eh r + z.DV (r+1) ≤ (64*M)/L := by
    rw [le_div_iff₀' p.lPos]
    refine (mul_le_mul_of_nonneg_right len (by positivity : 0 ≤ z.DV r + z.Eh r + z.DV (r+1))).trans ?_
    linarith only [c₁,c₂,c₃,g,z.arθ_DV,p.doubling,p.energy,p.mPos]
  refine ⟨r,hr,?_,?_,?_⟩ <;> linarith only [nn₁,nn₂,nn₃,low]

theorem edge :
    ∃ s r a, Edge z A M h L P s r a := by
  obtain ⟨t,ht,ct,ev⟩ := p.exists_source
  obtain ⟨r,hr,dv₀,dv,eh⟩ := p.exists_vertical
  have band : ThetaBand z.B (P^32) (-h) (-h/2) :=
    p.band (by linarith [p.pos,p.big]) le_rfl
  have ci : Continuous (fun s => L * z.S s r) :=
    continuous_const.mul (z.continuous_hS r)
  have c : Continuous (fun s => z.DH s + L * z.S s r) := z.continuous_DH.add ci
  obtain ⟨s,hs,low⟩ := band.low (by linarith [p.pos]) c
    (fun s => add_nonneg (z.DH_nn s) (mul_nonneg p.lPos.le (z.S_nn ..)))
  rw [arθ_add z.continuous_DH ci,arθ_mul] at low
  have both : z.DH s + L * z.S s r ≤ 2*(64*M)*P^36/L := by
    have fee : arθ z.B z.DH + L * arθ z.B (fun t => z.S t r) ≤ 2*(64*M) := by
      change arθ z.B z.DH + L * z.Eh r ≤ _
      linarith only [(le_div_iff₀' p.lPos).mp eh,z.arθ_DH,p.doubling,p.mPos]
    rw [le_div_iff₀' p.lPos]
    linear_combination
      -(z.DH s + L * z.S s r) * p.pLen + P^4 * low + P^36 * fee
  refine ⟨s,r,s-t,p,hs,?_,hr,?_,?_,dv₀,dv,eh,?_,?_⟩
  · simpa using ht
  · simpa using ct
  · simpa using ev
  · exact (le_add_of_nonneg_right (mul_nonneg p.lPos.le (z.S_nn s r))).trans both
  · rw [sq, ← div_div,le_div_iff₀' p.lPos]
    exact (le_add_of_nonneg_left (z.DH_nn s)).trans both

end Prep

lemma prep (b : z.Bounded M) (big : 5 ≤ A) (pos : 0 < h) (reach : 3*h+A+1 ≤ z.B) :
    ∃ L P, Prep z A M h L P := by
  let u := (1+h)/(h/2)
  have hu : 1 ≤ u := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨1+h,√(√u),b,big,pos,reach,rfl,
    one_le_sqrt.mpr (one_le_sqrt.mpr hu), ?_⟩
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (zero_le_one.trans hu)]
  exact div_mul_cancel₀ _ (by positivity)

end Verge
end OAI.NumberTheory.Langlands.BlochKato.SR
