module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Award
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Angle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain.HeightBasis

noncomputable section

/-!
Release of the angular price bound.

Choose a well-conditioned basis. Use the angular argument,
then change back to requested basis (fixed width cost, made negligible
by multiplicity) and width.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real MeasureTheory Filter

namespace Surface

variable {S T : Surface}

structure Pass (S T : Surface) (c : ℕ) : Prop where
  dim : T.d = S.d
  pos : 0 < c
  step {r q} : S.feasible r q → 0 < r.side →
    ∃ q', T.feasible (r.resize (c*r.side)) q' ∧ q'.E = q.E ∧ q'.h ≤ q.h

lemma Pass.price {c} (pass : Pass S T c) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {r : Request} (hr : r.Regular) {n} (hn : 0 < n) (narrow : n ≤ r.side) :
    T.bill (r.resize n) a s ≤ S.bill r a s +
      s * r.sector.share * S.d * (log c + 2) := by
  have reg : (r.resize (c*r.side)).Regular := by
    obtain ⟨h,p,hp,d,b⟩ := hr
    exact ⟨mul_pos pass.pos h,p,hp,dvd_mul_of_dvd_right d _,b⟩
  rw [← sub_le_iff_le_add]
  refine S.le_bill hr.1 fun q h => ?_
  obtain ⟨q',h',e,g⟩ := pass.step h hr.1
  rw [sub_le_iff_le_add]
  apply (T.bill_narrow ha.le hs reg.1 hn).trans
  apply (add_le_add (T.bill_le ha.le hs h') le_rfl).trans
  have cp := pass.pos
  have rp := hr.1
  have nr : (n:ℝ) ≤ c*r.side := by
    exact_mod_cast narrow.trans (Nat.le_mul_of_pos_left _ cp)
  have gap : 2*(n:ℝ)/(c*r.side) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by gcongr)
  have w := r.sector.share_nonneg
  have d := S.pos
  rw [T.cost_regular h' reg,S.cost_regular h hr]
  simp only [Φ,Request.U,floor,pass.dim,e,Request.width,Request.resize,Nat.cast_mul,
    log_mul (by positivity : (c:ℝ) ≠ 0) (by positivity : (r.side:ℝ) ≠ 0)]
  linear_combination a*g + (s*r.sector.share*S.d)*gap

def Payment (T : Surface) (req : Frame → Request) (P budget : ℝ) : Prop :=
  ∃ price : Frame → ℝ, Integrable price haar ∧
    (∫ u, price u ∂haar) ≤ budget ∧
    ∀ u, ∃ q, T.feasible (req u) q ∧ (req u).price T.d P q ≤ price u

end Surface

lemma Aspect.rent (Y : Aspect) : Y.target.len ≤ 2 * Y.target.mass := by
  have y := one_pos.trans Y.lt
  simp only [Band.len,Band.mass,Aspect.target, div_one]
  apply (log_le_sub_one_of_pos y).trans
  have e := one_div_mul_cancel y.ne'
  have pos : 0 ≤ 1 - 1/Y.y := by simpa [Aspect.target,Band.mass] using Y.target.mass_pos.le
  have high : Y.y ≤ 2 := by linarith [Y.le]
  linear_combination (1 - 1/Y.y)*high + e

namespace Port

variable {τ : Dial} {p : Port τ} {S T : Surface}
    {C c : ℕ} {R M : ℝ}

lemma payment (Y : Aspect) (s : Slit τ) (pass : S.Pass T c)
    (success : p.Success S C R s.e) (hr : 1 ≤ R)
    (large : τ.T/10 * (log c + 2) ≤ p.m) (hM : 1 ≤ M) (cap : 100*M ≤ τ.T)
    (σ : Stamp) (mult : p.m = σ.m) (aspect : σ.band.b / σ.band.a = Y.y)
    (n : ℕ) (hn : 0 < n) (w : log n ≤ M * σ.m) (P : ℝ) (hp : P ≤ M * σ.mass) :
    T.Payment (fun u => ⟨s.atFrame u,σ,n⟩) P (s.share * σ.mass *
      (log n + σ.m * (2*(angleCost C + 2)*S.d*R / σ.band.len))) := by
  have mp := p.pos
  have d := S.pos
  have ω := s.share_pos
  have R0 : 0 < R := zero_lt_one.trans_le hr
  have s0 : 0 ≤ τ.T/10 := by linarith
  have M0 := zero_lt_one.trans_le hM
  let a := σ.band.a / p.m
  have ha := div_pos σ.band.pos mp
  change 0 < a at ha
  let r u := p.req a Y.target (s.atFrame u)
  have eq : p.m * a = σ.band.a := mul_div_cancel₀ _ mp.ne'
  have b : p.band a Y.target = σ.band := by
    rw [band,eq]
    ext
    · rw [stretch_a σ.band.pos]; exact mul_one _
    · rw [stretch_b σ.band.pos, mul_comm]
      exact ((div_eq_iff σ.band.pos.ne').mp aspect).symm
  have stamp u : (r u).stamp = σ := Stamp.ext b mult
  have rent : a * σ.mass = Y.target.mass := by
    have key := p.mass ha Y.target (s.atFrame 1)
    change a * (r 1).stamp.mass = _ at key
    rwa [stamp] at key
  have len : σ.band.len = Y.target.len := by
    rw [← b]
    exact stretch_len (mul_pos mp ha) _
  have charge : a * P ≤ τ.T/10 := by
    apply (mul_le_mul_of_nonneg_left hp ha.le).trans
    rw [mul_left_comm,rent]
    nlinarith only [M0,cap,Y.mild.mass_le]
  have narrow : n ≤ p.n := by
    rw [← mult] at w
    have base := (le_div_iff₀ mp).mp ((show M ≤ τ.T/2 by linarith).trans p.lower)
    have np := p.safe
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp (w.trans base)
  let g := p.target S ha Y s
  let ε := s.share * S.d * p.m
  have ε0 : 0 < ε := by unfold ε; positivity
  let baseline := a * (s.share * σ.mass * log n)
  refine ⟨fun u => (g.env u + (2*ε + baseline))/a,
    (g.integrable.add (integrable_const _)).div_const _, ?_, ?_⟩
  · rw [integral_div, integral_add g.integrable (integrable_const _),
      integral_const,probReal_univ, one_smul, div_le_iff₀' ha,len, ← mult]
    have mean : (∫ u, g.env u ∂haar) ≤ angleCost C * S.d * R * p.m * s.share :=
      success ha Y s rfl
    have two : 1 ≤ a * σ.mass * 2 / Y.target.len := by
      rw [rent,le_div_iff₀ Y.target.len_pos,one_mul,mul_comm]
      exact Y.rent
    have cost := angleCost_pos C
    unfold ε baseline
    linear_combination mean + (2 * s.share * S.d * p.m) * hr +
      (s.share * p.m * (angleCost C + 2) * S.d * R) * two
  · intro u
    have request : (r u).resize n = ⟨s.atFrame u,σ,n⟩ :=
      Request.ext rfl (stamp u) rfl
    dsimp only
    rw [← request]
    have safe : 0 < ((r u).resize n).side := hn
    obtain ⟨q,hq,cheap⟩ := T.near_bill a (τ.T/10) safe ε0
    refine ⟨q,hq,(le_div_iff₀' ha).mpr ?_⟩
    apply (T.price_le ha.le hq safe charge).trans
    rw [← add_assoc]
    refine add_le_add (cheap.trans ?_) ?_
    · have ωu : (r u).sector.share = s.share := s.share_at _
      have cross := pass.price ha s0 (show (r u).Regular from p.regular ha Y.mild _) hn narrow
      rw [ωu] at cross
      have good : S.bill (r u) a (τ.T/10) ≤ g.env u := g.le_env u
      unfold ε
      linear_combination cross + good + (s.share * S.d) * large
    · rw [request]
      simp only [s.share_at]
      exact le_rfl

end Port

def tariff (C : ℕ) : Model.Tariff where
  C := 140 * (angleCost C + 2)
  pos := by have := angleCost_pos C; positivity
  A := 6

lemma tariff_fee (C) (d H : ℝ) :
    (tariff C).C * d^(tariff C).A * H =
      2 * (angleCost C + 2) * d * (70*d^5*H) := by
  simp only [tariff]
  ring

lemma awarded (C) (hc : rigCost ≤ C) : Award (tariff C) := by
  intro F _ _ _ _ K _ b g H generators e z orth y lo hi M hM
  let T := market b g
  obtain ⟨b₀,grain⟩ := Grain.of_generators generators
  let S := market b₀ g
  let R := 70*S.d^5*H
  have h : Rig S C R := market_rig g grain hc
  obtain ⟨c,cp,step⟩ := cross_market b₀ b g
  have pass : S.Pass T c := ⟨rfl,cp,step⟩
  let τ : Dial := ⟨10000 + ⌈100*M⌉₊, by omega⟩
  have cap : 100*M ≤ τ.T := by
    simp only [τ,Dial.T,Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((h.angle τ e).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ.T/10*(log c + 2)))))
  refine ⟨τ.η / 1000, div_pos τ.η_pos (by norm_num), k, ?_⟩
  intro σ big aspect n hn width P _ hp l r low high lt narrow
  obtain ⟨⟨p,eq,success⟩,large⟩ := hk _ big
  rw [tariff_fee]
  let s : Slit τ := ⟨e,z,orth,l,r,low,high,lt,narrow⟩
  exact Port.payment ⟨y,lo,hi⟩ s pass success h.grain (eq.symm ▸ large)
    hM cap σ eq aspect n hn width P hp

public theorem released : ∃ t, Award t := ⟨_,awarded rigCost le_rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
