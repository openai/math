module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jet

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma card_pos_real (ι : Type) [Fintype ι] [Nonempty ι] :
    (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos

lemma form_route_part (f : Form (ST ι)) (Y)
    (hf : ∀ Q, Frame Q → ∀ X, f (turn Q X) Y = f X Y)
    (a : Route) (P : Finset ι) :
    f (a.part P) Y = P.card * f (a.avg ι) Y := by
  let i : ι := Classical.arbitrary _
  have e j : f (a.atV (spike j)) Y = f (a.atV (spike i)) Y := by
    obtain ⟨Q,hQ,h,_⟩ := frame_send (spike i) (spike j) (by simp)
    rw [←h,←Route.turn_atV,hf _ hQ]
  have g (R : Finset ι) : f (a.part R) Y = R.card * f (a.atV (spike i)) Y := by
    rw [Route.part,f.sum1, Finset.sum_congr rfl (fun j _ => e j)]
    simp
  rw [g,Route.avg,f.smul1,Route.total,g, Finset.card_univ,
      inv_mul_cancel_left₀ (card_pos_real ι).ne']

variable {κ : Fin 2 → ℝ} {s : SS ι}


lemma Round.b_part (h : Round s) (a : Route) (P : Finset ι) {Y} (hy : Central Y) :
    s.b (a.part P) Y = P.card * s.b (a.avg ι) Y :=
  form_route_part _ _ (fun Q hQ X => by simpa only [hy Q hQ] using h.b_turn hQ X Y) _ _

private lemma compression_step {t : SS ι} {X : ST ι} (p : Pivot κ s X t)
    (a : Route) (P : Finset ι) {ε M : ℝ} (he : 0 < ε) (hM : 0 ≤ M)
    (hx : X = a.part P + ε • 1) :
    2*M*(κ a.blk * s.r X + 2*s.b X (a.avg ι)) ≤
      (κ a.blk * P.card + 2)*(s.r X + M^2*s.r (a.avg ι))
        + κ a.blk * M * ε * (s.r X + s.r 1) := by
  have kp := p.pos a.blk
  set D := t.g - s.g
  set H := t.h - s.h
  set T := a.avg ι
  have m1 : (1 : ST ι) ∈ tests _ := interior_subset one_interior
  have hs := p.spin_all a (P:=P) zero_lt_one (central_one.smul ε)
    (by rw [one_smul,add_comm,← hx])
  have hT : T ∈ tests _ := a.avg_mem
  have h1 : 0 ≤ H 1 T := sub_nonneg.mpr (p.h_le m1 hT)
  have ha : H (a.part P) T ≤ D X T - s.b X T := by
    refine le_trans ?_ (p.h_bound hT)
    change _ ≤ H X T
    rw [hx,H.add1,H.smul1]
    exact le_add_of_nonneg_right (by positivity)
  have hb := p.toJet.tangent p.legal_s (tests_cone _) p.inside
    ((tests_cone _).smul hM hT)
  rw [D.smul2,p.legal_s.r_smul hT hM] at hb
  have hc := p.toJet.tangent p.legal_s (tests_cone _) p.inside m1
  have eq : D X (a.part P) + ε * D X 1 = s.r X := by
    rw [←D.smul2,←D.add2,← hx,p.toJet.D_touch]
  change κ a.blk * (D X (a.part P) - P.card * D X T) ≤ 2 * 1 * H (a.part P) T at hs
  change 2 * D X 1 ≤ _ at hc
  linear_combination
    2*M*hs + 4*M*ha + (κ a.blk * P.card + 2)*hb +
    (κ a.blk * M * ε)*hc - 2*κ a.blk*M*eq

theorem compression (p : ∀ X ∈ interior (tests _), ∃ t, Pivot κ s X t)
    (a : Route) (P : Finset ι) {M : ℝ} (hM : 0 ≤ M) :
    2*M*(κ a.blk * s.r (a.part P) + 2*(P.card*s.b (a.avg ι) (a.avg ι))) ≤
      (κ a.blk * P.card + 2)*(s.r (a.part P) + M^2*s.r (a.avg ι)) := by
  let X (ε : ℝ) := a.part P + ε • 1
  obtain ⟨_,ht⟩ := p _ one_interior
  rw [← ht.round.b_part a P a.central_avg]
  have te : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tx : Tendsto X (𝓝[>] 0) (𝓝 (a.part P)) := by
    simpa using (tendsto_const_nhds (x:=a.part P)).add (te.smul (tendsto_const_nhds (x:=1)))
  have hx ε (he : 0 < ε) : X ε ∈ interior (tests _) :=
    (tests_cone _).add_int (a.part_mem _) ((tests_cone _).smul_int he one_interior)
  have tr := state_r_limit (tests_cone _) (Eventually.of_forall fun _ => ht.legal_s)
    tendsto_const_nhds tx (a.part_mem _) (eventually_mem_nhdsWithin.mono
      fun ε he => interior_subset (hx ε he))
  have tb := Form.tendsto (tendsto_const_nhds (x:=s.b)) tx (tendsto_const_nhds (x:=a.avg ι))
  have err := (te.const_mul (κ a.blk * M)).mul (tr.add_const (s.r 1))
  rw [mul_zero,zero_mul] at err
  conv_rhs => rw [←add_zero (_ * _)]
  apply le_of_tendsto_of_tendsto (((tr.const_mul _).add (tb.const_mul _)).const_mul _)
    (((tr.add_const _).const_mul _).add err)
  filter_upwards [eventually_mem_nhdsWithin] with ε (he : 0 < ε)
  obtain ⟨_,ht⟩ := p _ (hx ε he)
  exact compression_step ht a P he hM rfl

namespace Bank

variable {B : Bank} {δ L ε : ℝ} {n : ℕ}

lemma Good.pivot (h : Good κ δ L ε B) (hp : Params κ δ)
    {v} (hs : v ∈ B n) (hr : Round v) (X) (hx : X ∈ interior (tests _)) :
    ∃ t ∈ B n, Pivot κ v X t := by
  obtain ⟨t,ht,j⟩ := (h.graded n).jet_cl (tests_cone _) (subset_closure hs) hx
  rw [(h.closed n).closure_eq] at ht
  exact ⟨_,ht,j,hp.pos,h.legal hs,hr,h.legal ht,(h.seed hs).toCorrect,
    (h.seed ht).toCorrect,hx⟩

lemma Good.spins_mem (h : Good κ δ L ε B)
    {v} (hs : v ∈ B n) : spins v ⊆ B n :=
  spins_subset (h.closed _) (h.convex _) fun _ hQ => h.map hQ hs

end Bank

/-- Prefix frame (when dimension sufficient; zero otherwise). -/
def prefixFrame (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  if h : m ≤ n then posts (Fin.castLEEmb h) else 0

lemma frame_prefix {m n} (h : m ≤ n) : Frame (prefixFrame n m) := by
  rw [prefixFrame,dite_eq_left h]; exact frame_posts _

theorem compress_limit {I : Type*} {l : Filter I} {n : I → ℕ} (hn : Tendsto n l atTop)
    {v : ∀ i, SS (Fin (n i))}
    (p : ∀ᶠ i in l, ∀ X ∈ interior (tests _), ∃ t, Pivot κ (v i) X t)
    (a : Route) {θ : ℝ} (hp : 0 < κ a.blk)
    (hr : Tendsto (fun i => (v i).r (a.avg _)) l (𝓝 0))
    (hb : Tendsto (fun i => (v i).b (a.avg _) (a.avg _)) l (𝓝 θ))
    (m : ℕ) {d : ℝ} (hd : 0 < κ a.blk*d + 2*(m*θ)) :
    ∀ᶠ i in l, (project (prefixFrame (n i) m) (v i)).r (a.total _) < d := by
  set k := κ a.blk
  set b := k*m + 2
  obtain ⟨M,h0,h1⟩ := exists_gt (max (b/k) (b*d/(k*d+2*(m*θ)))) |>.imp
    fun _ h => max_lt_iff.mp h
  rw [div_lt_iff₀ hp] at h0
  rw [div_lt_iff₀ hd] at h1
  have b0 : 0 < b := by unfold b; positivity
  have M0 := pos_of_mul_pos_left (b0.trans h0) hp.le
  have he : ∀ᶠ i in l,
      b*(d + M^2*(v i).r (a.avg _)) <
        2*M*(k*d + 2*(m*(v i).b (a.avg _) (a.avg _))) := by
    apply Tendsto.eventually_lt
      (((hr.const_mul _).const_add _).const_mul _)
      ((((hb.const_mul _).const_mul _).const_add _).const_mul _)
    linarith [mul_pos M0 hd]
  filter_upwards [p,he, hn.eventually (eventually_ge_atTop m),hn.eventually (eventually_gt_atTop 0)]
    with i hi he (hm : m ≤ n i) hpos
  have : Nonempty (Fin (n i)) := ⟨⟨0,hpos⟩⟩
  rw [project_def,prefixFrame,dite_eq_left hm,State.r_pull _ _ a.total_mem,a.turn_posts_total]
  have hc := compression hi a (Finset.univ.map (Fin.castLEEmb hm)) M0.le
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hc
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*M*k-b by linarith)
  linear_combination hc + he

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
