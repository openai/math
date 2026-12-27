module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Lens.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis.Run.Cable

/-!
# The quantitative thread theorem at the core of the stadium
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis

open DivTable Propagation Scene PowerSeries
open Filter Metric
open Real (exp)
open scoped Classical

variable {T : Tower} {S : DivTable T} {n : ℕ+}
  {C : Scene T} {M : C.Mark S} {σ : Emb} {L : Link T C.τ σ}
  {D : Stadium M} {hs : L.Sync S}

lemma conv_inv {m : ℕ} {A : ℝ} (h : S.Assay S n σ m A) :
    DiskSeries.Converges (Δ S σ n)⁻¹ (exp (-rate m A)) := by
  let V := (PowerSeries.map σ).mapMatrix (S.V n)
  have e : V * S.Flocal σ n = 1 := by
    change V * (PowerSeries.map σ).mapMatrix _ = _
    rw [show V = _ from rfl, ← map_mul, V_F, map_one]
  have d : V.det^2 * Δ S σ n = 1 := by
    rw [Δ, ← mul_pow, ← Matrix.det_mul, e, Matrix.det_one, one_pow]
  have e' := PowerSeries.mul_inv_cancel (Δ S σ n)
    (isUnit_iff_constantCoeff.mp ((unitF σ).pow _)).ne_zero
  rw [← left_inv_eq_right_inv d e']
  let P := DiskSeries.algebra ℂ (exp (-rate m A))
  change _ ∈ P
  exact P.pow_mem (good_det_adj (· ∈ P) (fun _ _ => P.add_mem) (fun _ _ => P.mul_mem)
    (fun _ => P.neg_mem) P.one_mem V h.conv_V).1 _

lemma peels (h : Radial M) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ σ (L : Link T C.τ σ), L.Sync S → ∀ n,
      ∀ᶠ d : ℕ in atTop, ∀ (a : S.Index n) q, q ≤ a.mult*(3*d) →
        ‖(peel σ a).coeff q‖ ≤ exp (P*d) := by
  obtain ⟨m, hm⟩ := (capped_ev S).exists
  obtain ⟨A, hA⟩ := (assay_ev h S hm).exists
  let F := max (rate m A) 0 + 1
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨3*F+1, by positivity, fun σ L hs n => ?_⟩
  have e : exp (-F) < exp (-rate m A) :=
    Real.exp_lt_exp.mpr (by unfold F; linarith [le_max_left (rate m A) 0])
  obtain ⟨Z, hZ⟩ := (conv_inv (hA σ L hs hs n) (Real.exp_pos _).le e).tendsto_atTop_zero.bddAbove_range
  filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop Z)] with d hd a q hq
  change Z ≤ exp d at hd
  rw [peel, coeff_expand]
  split
  · have t := (hZ (Set.mem_range_self (q/a.mult))).trans hd
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      ← Real.exp_add] at t
    have hk : (↑(q/a.mult) : ℝ) ≤ 3*d := by
      exact_mod_cast Nat.div_le_of_le_mul hq
    exact t.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hk hF]))
  · rw [norm_zero]; positivity

lemma disks (D : Stadium M) (hs : L.Sync S) (n) :
    ∀ᶠ i in atTop, ∀ (G : Ride C L n) (z : S.Mon n i → ℂ)
      (a) (x), x ∈ M.disk → ‖(G.form hs z).t (M.d a x)‖ ≤ exp (1*i) * ‖z‖ := by
  have e : Aligned M L := ⟨D.radial, hs⟩
  choose g hg using fun a : S.Index n => Ride.thru e a
  have h (a) (z) (hz : z ∈ M.disk) :
      ‖BasisRatio.ratio T.refLow S.low (C.foot (M.d a z))‖ ≤ exp 0 := by
    rw [(D.radial a _ (disk_sub M hz)).2, norm_pow, Real.exp_zero]
    have t : ‖z‖ ≤ M.r/2 := mem_closedBall_zero_iff.mp hz
    exact pow_le_one₀ (norm_nonneg _) (by linarith [D.short])
  filter_upwards [eventually_all.mpr
    (fun a => disk_charge e hs le_rfl h (g a) a.base)] with i hi G z a x hx
  obtain ⟨b, rfl, hb⟩ := G.hit e a
  rw [G.unique _ hb (hg b), ← zero_add (1:ℝ)]
  exact hi b z x hx

def margin (η : ℝ) (d : ℕ) := ⌊η*d/4⌋₊

lemma margin_top {η : ℝ} (h : 0 < η) :
    Tendsto (margin η) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop h).atTop_div_const (by norm_num))

lemma margin_bounds {η : ℝ} (h : 0 < η) (h' : η ≤ 1) :
    ∀ᶠ d in atTop, 2*margin η d ≤ d ∧
      (1-η)*(d+1 : ℝ) ≤ (↑(d - 2*margin η d) : ℝ) ∧
      η*d ≤ 10*margin η d := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop h).eventually
    (eventually_ge_atTop 10)] with d hd
  have hu : (margin η d : ℝ) ≤ η*d/4 := Nat.floor_le (by positivity)
  have hl : η*d/4 < (margin η d : ℝ) + 1 := Nat.lt_floor_add_one _
  have le : 2*margin η d ≤ d := by
    exact_mod_cast (show (2:ℝ)*margin η d ≤ d by nlinarith)
  exact ⟨le, by rw [Nat.cast_sub le, Nat.cast_mul]; push_cast; linarith, by linarith⟩

lemma absorbs (A : ℝ) : ∀ᶠ d : ℕ in atTop, A*d ≤ exp d := by
  filter_upwards [eventually_gt_atTop 0,
    ((Real.tendsto_exp_div_pow_atTop 1).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop A)] with d hd h
  simpa only [Function.comp_apply, pow_one, le_div_iff₀ (by positivity : (0:ℝ)<d)] using h

lemma degrees {η : ℝ} (h : 0 < η)
    {P : ℕ → Prop} (hp : ∀ᶠ i in atTop, P i) :
    ∀ᶠ d in atTop, ∀ i, Degree d (margin η d) i → P i := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop k, (margin_top h).eventually (eventually_ge_atTop k)]
    with d hd hm i hi
  exact hk i (by unfold Degree at hi; omega)

lemma saves {K A : ℝ} (hK : 0 ≤ K) (hA : 34*A ≤ K) {d i : ℕ} (hi : i ≤ 2*d) :
    A*i ≤ K/17*d := by
  calc
    _ ≤ (K/34)*(2*d) := mul_le_mul (by linarith) (by exact_mod_cast hi)
      (by positivity) (by positivity)
    _ = _ := by ring

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.core_thread (D : Stadium M) :
    ∀ᶠ K in atTop, ∀ σ (L : Link T C.τ σ) (hs : L.Sync S) (n : ℕ+) {η J : ℝ},
      0 < η → η ≤ 1/3 → 1 ≤ J → ∀ᶠ d in atTop, CoreThread M hs n d η J K := by
  obtain ⟨A, hA, lens⟩ := ((eventually_ge_atTop 1).and (Lens.eventually_lens D)).exists
  obtain ⟨F, _, fare⟩ := fares M
  obtain ⟨E, _, scr⟩ := screen D.radial S
  obtain ⟨H, _, amp⟩ := amplifier D
  obtain ⟨P, _, prices⟩ := peels D.radial
  filter_upwards [eventually_ge_atTop (34*A), eventually_ge_atTop (34*F),
    eventually_ge_atTop (34*E), eventually_ge_atTop (34*H), eventually_ge_atTop (34*P)]
    with K hKA hKF hKE hKH hKP σ L hs n η J hη hη' hJ
  have hK : 0 ≤ K := by linarith only [hKA, hA]
  have hK1 : 34*(1:ℝ) ≤ K := by linarith only [hKA, hA]
  have hη1 : η ≤ 1 := by linarith only [hη']
  obtain ⟨book⟩ := recipe (S:=S) (n:=n) σ
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (shift S n),
    margin_bounds hη hη1, (margin_top hη).eventually (eventually_ge_atTop (2*book.b)),
    (tendsto_natCast_atTop_atTop.comp (margin_top hη)).eventually (eventually_ge_atTop A),
    absorbs (T.deg n), eventually_all.mpr (fun a : S.Index n => absorbs (3*(a.mult:ℝ)+1)),
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop book.norm),
    degrees hη (amp σ L hs n), degrees hη (disks D hs n), prices σ L hs n] with
    d hd slot hm mid lo count tally cost amplify print peel
  let m := margin η d
  let B := K/17*d
  obtain ⟨late, key, high⟩ := hm
  have wide {i} (hi : Degree d m i) : m ≤ i ∧ i ≤ 2*d := by
    change 2*m ≤ d at late
    unfold Degree at hi
    omega
  have N : d+m+shift S n ≤ 3*d := by change 2*m ≤ d at late; omega
  have tw : d ≤ 2*d := by omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have b : d ≤ B := by simpa [B] using saves hK hK1 tw
  have pays := Real.exp_le_exp.mpr b
  have J0 : 0 ≤ J := zero_le_one.trans hJ
  have A0 : 0 ≤ A := zero_le_one.trans hA
  let r : Run D hs n := {
    d := d
    m := m
    B := B
    unit := d1.trans b
    R := A*J^2
    loss := 10*J*m
    radius := by positivity
    manual := book
    mid := mid
    late := late
    slot := slot
    recipeCost := cost.trans pays
    probe := fun hi φ _ _ ready =>
      Display.mono (lens hJ lo (wide hi).1 φ ready)
        (add_le_add le_rfl (saves hK hKA (wide hi).2))
    screen := fun hi _ _ shown _ _ hx =>
      (shown.showDisk D.radial scr _ _ hx).trans
        (Real.exp_le_exp.mpr (add_le_add le_rfl (saves hK hKE (wide hi).2)))
    amp := fun hi _ _ _ hy =>
      (amplify _ hi _ _ _ hy).trans (pay_mono (saves hK hKH (wide hi).2) (norm_nonneg _))
    print := fun hi _ _ _ _ hx =>
      (print _ hi _ _ _ _ hx).trans (pay_mono (saves hK hK1 (wide hi).2) (norm_nonneg _))
    fare := fun a q hq =>
      (fare a.base d q (hq.trans (by
        rw [mul_comm (4*d)]; exact Nat.mul_le_mul_left _ (by omega)))).trans
          (Real.exp_le_exp.mpr (saves hK hKF tw))
    size := fun a => by
      refine le_trans ?_ ((tally a).trans pays)
      have : (↑(a.mult*(d+m+shift S n)) : ℝ) ≤ a.mult*(3*(d:ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_left a.mult N
      linarith only [this, d1]
    height := fun a => by
      refine le_trans ?_ ((tally a).trans pays)
      exact (show (a.mult : ℝ) ≤ 3*a.mult + 1 by
        linarith only [Nat.cast_nonneg (α:=ℝ) a.mult]).trans
        (le_mul_of_one_le_right (by positivity) d1)
    peelCost := fun a q hq => (peel a q (hq.trans (Nat.mul_le_mul_left _ N))).trans
      (Real.exp_le_exp.mpr (saves hK hKP tw)) }
  have rad : r.R+r.R ≤ K*J^2 := by
    change A*J^2+A*J^2 ≤ _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA, hKA]) (sq_nonneg _)
  refine r.thread hη hη1 (count.trans pays) key rad ?_
  change 17*B - 10*J*m ≤ (K-J*η)*d
  unfold B
  change η*d ≤ 10*m at high
  linarith only [mul_le_mul_of_nonneg_left high J0]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Lapis
