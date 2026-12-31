module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRWindow
import OAI.NumberTheory.Langlands.BlochKato.SR.Turn
import OAI.NumberTheory.Langlands.BlochKato.SR.Arrive
import OAI.NumberTheory.Langlands.BlochKato.SR.Clockwork
import OAI.Analysis.Langlands.Age.Convolve

/-!
# Diagonal transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology
open Filter _root_.MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

lemma convolve_ne {f g : Age R.G} (hf : f.Compact) (hg : g.Compact) {z}
    (hz : f.convolve g z ≠ 0) : ∃ x y, x * y = z ∧ f x ≠ 0 ∧ g y ≠ 0 := by
  by_contra! h
  have eq : (fun x => f x * g (x⁻¹ * z)) = fun _ => 0 := by
    funext x
    by_cases hx : f x = 0
    · exact mul_eq_zero_of_left hx _
    exact mul_eq_zero_of_right _ (h _ _ (mul_inv_cancel_left ..) hx)
  exact hz (by rw [Age.convolve_apply hf hg, eq, integral_zero])

lemma tiny_tile {z : R.Time} {S : Set R.Time} (h : S ∈ 𝓝 z) :
    ∃ f, R.Tile f ∧ R.Narrow f ∧ 0 < f z ∧ (∀ y, f y ≠ 0 → y ∈ S) := by
  have hp : {w : R.Time | |w.1.toAdd-z.1.toAdd| ≤ 1/25} ∈ 𝓝 z := by
    have c : Continuous (fun w : R.Time => |w.1.toAdd-z.1.toAdd|) :=
      (continuous_fst.sub continuous_const).abs
    exact c.continuousAt (ge_mem_nhds (by norm_num))
  have hc : {w : R.Time | R.paint w.2 = R.paint z.2} ∈ 𝓝 z :=
    continuous_snd.continuousAt ((R.color _).mem_nhds rfl)
  let U := S ∩ {w : R.Time | |w.1.toAdd-z.1.toAdd| ≤ 1/25 ∧ R.paint w.2 = R.paint z.2}
  have nh : {p : R.Time × R.Time | p.1 * p.2 ∈ U} ∈ 𝓝 (1,z) := by
    have hu : U ∈ 𝓝 z := inter_mem h (inter_mem hp hc)
    exact continuous_mul.continuousAt (show U ∈ 𝓝 (1*z) by simpa)
  obtain ⟨B,hB,D,hD,incl⟩ := mem_nhds_prod_iff.mp nh
  obtain ⟨f,cf,ff,nf,pf,sf⟩ := R.valid.rich.bump _ _ hB
  obtain ⟨g,cg,fg,ng,pg,sg⟩ := R.valid.rich.bump _ _ hD
  have inside {w} (hw : f.convolve g w ≠ 0) : w ∈ U := by
    obtain ⟨x,y,rfl,hx,hy⟩ := convolve_ne cf cg hw
    apply incl (a := (x,y))
    exact ⟨of_not_not (fun h => hx (sf _ h)), of_not_not (fun h => hy (sg _ h))⟩
  refine ⟨_, Spectrum.Tile.convolve cf cg nf ng,
    ⟨_,_,fun _ hw => (inside hw).2⟩, ?_, fun _ hw => (inside hw).1⟩
  obtain ⟨_,bd⟩ := g.bounded
  rw [Age.convolve_apply cf cg]
  exact integral_pos_of_integrable_nonneg_nonzero
    (ff.mul (fg.comp (continuous_inv.mul continuous_const)))
    (Age.conv_integrable f.integrable g.measurable bd _)
    (fun w => mul_nonneg (nf w) (ng _))
    (mul_ne_zero pf.ne' (by simpa using pg.ne'))

structure Dive (R : Spectrum ι) (K k : ℝ) where
  f : Age R.G
  tile : R.Tile f
  v : 0 < Age.V f
  δ : ℝ
  pos : 0 < δ
  C : ℝ
  nn : 0 ≤ C
  transfer {s r a x : ℝ} (ha : 0 ≤ a) (near : |Real.exp (-a) - k| < δ)
    (room : s-r+x ≤ 10)
    {G : Ground} {p : Ports ι G} {w : p.D.X → R.M.Space}
    (hb : p.Bright K w)
    {y : G.X} {i j : Station p.D}
    (hi : i.x = p.ax y (s-a) (r+1)) (hj : j.x = p.ax y s r)
    {ℓ d m n : ℝ} (H : Terms i j (vol x) ℓ d m n) (hn : a ≤ n) :
    R.rate w (f.slide x) i - R.rate w (f.slide x) j ≤
      C * (n * Real.sqrt (2*j.S) + (vol x/j.a) * (d*(ℓ + m)))

variable [Nonempty ι]

theorem atlas (R : Spectrum ι) : Atlas R := arrive (clockwork R)

theorem dive (R : Spectrum ι) {K} (hk : 0 ≤ K) (k : ℝ) : Nonempty (Dive R K k) := by
  obtain ⟨W,hW,ow⟩ := atlas R _ _ (Turn.smooth k) (Turn.qsmall k)
  obtain ⟨δ,hδ,incl⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨f,tf,nf,pf,sf⟩ := tiny_tile (R := R) (z := 1)
    (R.continuous_hue.continuousAt (Metric.ball_mem_nhds _ hδ))
  let b := 2*Real.log δ - 11
  obtain ⟨B,hB,parcel⟩ := (tf.slide b).parcel (nf.slide b)
  obtain ⟨C,hC,mc⟩ := ow K B hk hB f tf
  refine ⟨⟨_,tf.slide b, ?_, δ,hδ, _, Trip.Cover.shield_nonneg hC hB, ?_⟩⟩
  · rw [slide_V]
    exact mul_pos (vol_pos _) (V_pos tf.continuous tf.nonneg pf.ne')
  intro s r a x ha near room G p w hb y i j hi hj ℓ d m n H hn
  let u := b + x
  let param := (Real.exp (-a), vol (s-r+u))
  have ins (z) (hz : f z ≠ 0) : (param,R.hue z) ∈ W := by
    apply incl
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist param (k,0) < δ
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨near, ?_⟩
      change dist (vol _) 0 < _
      rw [Real.dist_eq, sub_zero, abs_of_pos (vol_pos _)]
      rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.mpr (by unfold u b; linarith)
    · change dist (R.hue z) (0,1) < _
      have e : R.hue 1 = (0,1) := Prod.ext rfl R.U_one
      rw [← e]
      exact sf z hz
  have M : Mission R K B ((f.slide b).slide x) (rect (s-a) (r+1)) (rect s r) ℓ n C := by
    have go := mc param ins u _ _ _ _ (by linarith)
      (fun z _ => Turn.call R s r a u z)
      0 ℓ n le_rfl (by linarith [H.space]) (by rw [mul_zero]; positivity)
    rw [mul_zero, sub_zero] at go
    rw [slide_add]
    exact go
  rw [← p.main_rect] at hi hj
  exact M.transfer (parcel x) hk hb hi hj H

end OAI.NumberTheory.Langlands.BlochKato.SR
