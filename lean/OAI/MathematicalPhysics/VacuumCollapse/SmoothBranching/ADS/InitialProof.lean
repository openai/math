module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection

/-!
# Data representatives in given coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InitialProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cone.Extensions

open Set _root_.Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

variable {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}

/-! ## Building a representative in given coordinates -/

private lemma sliced_near {g : Lor (flat 4)} (hg : RegNear g ∞ sheet)
    (hs : ∀ z ∈ disk, (g.first (flat 3) (tx 0) z).PosDef)
    (ht : ∀ p ∈ sheet, g.time p (tx 1 0)) :
    ∃ O, sheet ⊆ O ∧ (Rep.wall g.mat).h.Regular ∞ O ∧
      EqOn (Rep.wall g.mat).h.cone g.cone O := by
  obtain ⟨U, hU, hu⟩ := hg
  let h := (Rep.wall g.mat).h
  let O := U ∩ interior {p | h.cone p = g.cone p}
  have ho : IsOpen O := hu.isOpen.inter isOpen_interior
  have he : EqOn h.cone g.cone O := fun _ hp => by have := interior_subset hp.2; exact this
  refine ⟨O, ?_, ?_, he⟩
  · intro p hp
    have hgood := hu.good p (hU hp)
    have hsli : Sliced (g.cone p).g := by
      obtain ⟨z, hz, rfl⟩ := hp
      exact sliced_iff_sliceMetric.mpr ⟨hgood.toLorentz, first_tx .. ▸ hs z hz⟩
    have hslice : g.cone p = Cone.ofSlice (g.cone p).g :=
      hgood.eq_of_time hsli.good rfl (ht p hp) ⟨hgood.neg (ht p hp), by simp⟩
    have htem : (g.cone p).temporal (Pi.single 0 1) := by rw [hslice]; exact hsli.temporal
    have hm := hu.isOpen.mem_nhds (hU hp)
    have hc := (Lor.goodOn_flat.mp hu.toGoodOn).2.continuousAt hm
    refine ⟨hU hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hm, hc.tendsto.eventually_temporal tendsto_const_nhds htem] with q hq ht
    exact (hu.good q hq).slice_eq ht
  · exact (hu.mono ho inter_subset_left).congr he

variable {D : Set (V 4)} {f : V 4 → M} {r : V 4 → ℝ}

def transform (W : Wall M) (f : V 4 → M) (r : V 4 → ℝ) : Rep := fun p =>
  ((r p)^2)⁻¹ • pull (W.h.mat (f p)) (jac (flat 4) M f p)

def Ticking (W : Wall M) (f : V 4 → M) (p : V 4) : Prop :=
  W.h.time (f p) (jac (flat 4) M f p *ᵥ tx 1 0)

/-- Transfer to a representative. Coordinate domain, smooth coordinate data and compatibility
with defining function and marking can all be kept fixed when varying the regular solutions,
as long as σ remains a spanning disk and the vertical remains future timelike. -/
lemma reframe [CurvatureAPI] [SurfaceAPI] (ho : RelOpen D tube) (hs : sheet ⊆ D)
    (hc : CdNear (flat 4) M ∞ f D)
    (hd : ∀ p ∈ D, (jac (flat 4) M f p).det ≠ 0)
    (hr : CdNear (flat 4) line ∞ r D)
    (hp : ∀ p ∈ D, 0 < r p)
    (hz : ∀ p ∈ D, W.Ω (f p) = r p * defZ p)
    (hm : ∀ p ∈ D, defZ p = 0 → W.mark (f p) = Function.invFun cylMap p)
    (hsli : W.Span σ)
    (he : EqOn (f ∘ tx 0) σ disk)
    (ht : ∀ p ∈ sheet, Ticking W f p) :
    (transform W f r).Germ ∧ (transform W f r).data = W.data σ := by
  let a := transform W f r
  let ρ := fun p => ((r p)^2)⁻¹
  let g := rescale (W.h.pullback (flat 4) f) ρ
  have bot := mapsTo_iff_image_subset.mpr hs
  have s := hsli.congr (hc.comp (cdNear_of_cd (cd_tx 0)) bot) he
  obtain ⟨U, hw, hU⟩ := s.around
  have hu : MapsTo f sheet U := by rintro _ ⟨_, hx, rfl⟩; exact hU ⟨_, hx, rfl⟩
  have hg : RegNear g ∞ sheet := by
    refine (RegNear.pullback hw.regularNear reg_flat (hc.mono hs)
      hu (fun _ h => hd _ (hs h))).scale (cdNear_iff.mpr ?_)
      (fun _ h => inv_pos.mpr (pow_pos (hp _ (hs h)) _))
    intro p h
    have h' := hr.eventually (hs h)
    filter_upwards [h', h'.self_of_nhds.continuousAt.eventually (lt_mem_nhds (hp p (hs h)))]
      with q hq hq' using (hq.pow 2).inv (pow_pos hq' _).ne'
  have hspace (z) (h : z ∈ disk) : (g.first (flat 3) (tx 0) z).PosDef := by
    change (pull (ρ _ • pull (W.h.mat _) _) _).PosDef
    rw [smul_pull, ← pull_mul, ← jac_comp _ ((hc.cdAt (bot h)).of_le (by decide)) (cd_tx 0 z)]
    exact (s.spacelike z h).smul (inv_pos.mpr (pow_pos (hp _ (bot h)) _))
  obtain ⟨O, hO, hreg, hEq⟩ := sliced_near hg hspace ht
  change EqOn a.wall.h.cone _ _ at hEq
  let E := D ∩ f ⁻¹' U ∩ O
  have hE : sheet ⊆ E := fun _ h => ⟨⟨hs h, hu h⟩, hO h⟩
  have heo : RelOpen E tube := by
    refine ((hw.isOpen.preimage hc.continuousOn ?_).trans ho).inter_open hreg.isOpen
    intro p h
    exact le_of_le_of_eq (mul_nonneg (hp p h).le (defZ_nonneg.mpr (ho.subset h))) (hz p h).symm
  have hb := a.basic (by decide) le_rfl heo ⟨O, inter_subset_right, hreg⟩
  have i : a.wall.Imm W ∞ E U f := by
    refine .of_conformal hb hw.toBasic (fun _ h => h.1.2) (hc.mono fun _ h => h.1.1) ?_
      (fun _ h => hm _ h.1.1.1 h.2)
    intro p h
    refine ⟨_, hp p h.1.1, hz p h.1.1, ?_⟩
    rw [hEq h.2]
    change _ = (Cone.scale _ (((r p)^2)⁻¹)).scale _
    rw [Cone.scale_scale, mul_inv_cancel₀ (pow_pos (hp p h.1.1) _).ne', Cone.scale_one]
    rfl
  have hlocal := hw.transfer hb i
  have had : a.Adapted :=
    ⟨hspace, fun p h => by rw [Lor.time, hEq (hO h)]; exact ht p h⟩
  have s' := had.slice hE
  exact ⟨⟨had, E, hE, a.good hlocal⟩,
    ((s'.span hlocal).imm_data hlocal.toDirichlet hw.toBasic i s'.maps).symm.trans
      (Wall.data_congr he)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InitialProof
