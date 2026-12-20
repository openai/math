module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Samples
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch

import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw

/-!
# Cone comparison arrows

At each level construct a single arrow pulling comparison-test
rectangles to target-test rectangles. Thus pulling the comparison
test sandwiches the target tests with level slack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
open Sheet

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {ι : Type}
  (k : Case W Ps E ι)

variable [SlotTheory] [SpectralSwitch.{0}]
  [Coh.MarkerAPI] [Coh.HJetAPI]

private theorem switched (l : ℕ) :
    ∃ f, W.Rational (k.V' * k.H) (k.V' * k.H) f ∧
      W.pole (k.V' * k.H) (k.V' * k.H) f ≤ W.r (k.V' * k.H) * k.P * (l+1 : ℝ)^2 ∧
      ∀ t (s : k.Sample l t),
        f.comap (k.xRect s) = k.Vg'.cross k.Hg (k.vertical k.A' s.u s.g)
          (k.horiz (k.shift s.g + k.τ s.a) s.d s.a) := by
  obtain ⟨d,comm,pow,shift⟩ := deck_shifts W E k.M k.p.horiz k.p.axes
    (n := 2 ^ k.n l) (by positivity)
    (k.shift (l := l)) (fun _ _ _ => k.label_mem ..)
  obtain ⟨f,hf,hpole,hs⟩ := SpectralSwitch.switch
    k.bundleV' k.d_nonneg k.neutralH (k := k.cell l)
    (by rw [k.etaV']; exact k.cellPart _)
    (c := k.cellFee l) (by
      intro S
      rw [k.etaV']
      have h := k.retro.dyad k.p.enlarged k.p.left (k.n_pos l) k.B S
      exact ⟨h.reg,h.le⟩)
    comm pow
  refine ⟨f,hf,hpole.trans (k.pole_le l), fun t s => ?_⟩
  have on : W.η.arr (d s.g).arr :ₒ k.Hg ⟶ k.Hg := by
    rw [← k.etaH]
    exact W.η.arr_on (d s.g).on
  rw [k.etaV', k.etaH] at hs
  have tr : (W.η.arr (d s.g).arr).comap (k.horiz (k.τ s.a) s.d s.a) =
      k.horiz (k.shift s.g + k.τ s.a) s.d s.a := shift _ _ _ _ (k.ub s.ha)
  rw [hs s.g, xRect,
    comap_right on (k.vertical_bound ..) (k.horiz_bound _ _ s.ha), tr]
  rw [xRect, k.vertical_eq]
  exact le_trans (mul_le_mul_left le_sup_right _) le_sup_left

variable [W.TorComplete] [PacketRF.RetrofitTheory]

private theorem arrow (l : ℕ) :
    ∃ f, W.Rational (k.V * k.H) (k.V' * k.H) f ∧
      W.pole (k.V * k.H) (k.V' * k.H) f ≤ W.r (k.V' * k.H) * k.P * (l+1 : ℝ)^2 ∧
      ∀ t (s : k.Sample l t), f.comap (k.xRect s) = k.yRect s := by
  obtain ⟨r,hr,pull⟩ := PacketRF.RetrofitTheory.raise k.full k.retro
    k.p.dp k.p.enlarged k.le_enlarged k.B k.w
  obtain ⟨g,hg,pole,test⟩ := k.switched l
  have on : r :ₒ k.Vg ⟶ k.Vg' := by
    rw [← k.etaV, ← k.etaV']
    exact hr.rational.on
  have h : W.Integral (k.V * k.H) (k.V' * k.H) (r * k.Hg.id) := by
    rw [← k.etaH]
    exact hr.mul (W.integral_id k.neutralH.bundle)
  refine ⟨_, hg.comp h.rational, (hg.pole_precomp_le h).trans pole, fun t s => ?_⟩
  have eq : r.comap (k.vertical k.A' s.u s.g) = k.vertical k.A s.u s.g :=
    pull _ (k.box_le s.u.property) _ k.p.left _ _
  rw [Arr.comap_comp (h.rational.on.tgt.trans hg.on.src.symm), test,
    comap_left on (k.vertical_bound ..) (k.horiz_bound _ _ s.ha), eq, k.yRect_eq]

variable [LoomTheory] [PairedThm.{0,1}]

theorem arrows (l : ℕ) :
    ∃ f, W.Rational (k.V * k.H) (k.V' * k.H) f ∧
      W.pole (k.V * k.H) (k.V' * k.H) f ≤ W.r (k.V' * k.H) * k.P * (l+1 : ℝ)^2 ∧
      ∀ t, t + k.δ l ≤ k.T →
        k.Y (t + k.δ l) ≤ f.comap (k.X t) ∧ f.comap (k.X t) ≤ k.Y (t - k.δ l) := by
  obtain ⟨f,hf,pole,test⟩ := k.arrow l
  refine ⟨f,hf,pole,fun t ht => ?_⟩
  have s := hf.on.src.trans k.etaY
  have u := hf.on.tgt.trans k.etaX
  constructor
  · have b : k.Y (t + k.δ l) ≤ f.src.full := by rw [s]; exact k.Y_bound _
    refine (Arr.map_le_iff_le_comap b).mp (k.le_X l (by rw [← u]; exact f.map_le_full _) ?_)
    intro r
    rw [Arr.map_le_iff_le_comap b, test]
    exact k.Y_le r
  · refine k.le_Y ((le_add_of_nonneg_right (k.δ_nn l)).trans ht)
      (by rw [← s]; exact f.comap_le_full _) ?_
    intro r
    rw [← test]
    exact f.comap_mono (k.X_le r)

theorem result [Coh.FeeTheory] :
    W.MeanFee k.T (k.V * k.Z * k.M) k.Y
      (costBound k.K k.I k.B k.A k.A' k.T k.N k.F * W.r (k.V * k.Z * k.M)) := by
  rw [mul_assoc]
  refine Coh.MeanFee.mono ?_ k.p.pos.le k.final_bound
  exact Coh.FeeTheory.compare
    (k.bundleV'.mul k.neutralH.bundle)
    (k.bundleV.mul k.neutralH.bundle)
    k.X_qdeg_nonneg k.X_anti k.Y_anti k.p.pos
    (mul_nonneg (W.r_nonneg _) k.P_nn)
    (fun _ ht => by rw [k.X_nonpos ht, k.etaX])
    (fun _ ht => by rw [k.Y_nonpos ht, k.etaY])
    (fun _ ht => k.X_fee ht)
    k.arrows

end OAI.NumberTheory.BSD.RADCOM.Cones.CostProof.Case
