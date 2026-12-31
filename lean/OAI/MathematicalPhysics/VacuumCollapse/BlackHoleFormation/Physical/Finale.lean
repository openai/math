module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalFinale
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.DeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Fly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-! Transfer of the full Bondi frame from the face chart. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
section
namespace Physical.Finale
open SmoothBranching
open Set Filter Topology Matrix Kerr SmoothBranching.Cau.Plus
open scoped Matrix.Norms.Elementwise

variable {R : ℝ} {m : V 4 → Mat 4 4} {h : Lor (flat 4)}
variable {S : Scene} {c : OpenPartialHomeomorph S.N (V 4)} {z : V 4}

/-! ## Generators agree on the common time range -/

lemma air_transfer {k M : ℕ} {J : Set ℝ} {g : V 4 → Mat 4 4} (a : Scri.Air k M g J)
    (e : ∀ z, z 0 ∈ J → x z = 0 → m =ᶠ[𝓝 z] g) :
    Scri.Air k M m J where
  order := a.order
  pos := a.pos
  even := a.even
  interval := a.interval
  smooth ht hz := (a.smooth ht hz).congr (e _ ht hz)
  det ht hz := by rw [(e _ ht hz).eq_of_nhds]; exact a.det ht hz
  forward ht hz := by rw [Scri.normal_congr (e _ ht hz).eq_of_nhds]; exact a.forward ht hz
  null ht hz := by rw [Scri.normal_congr (e _ ht hz).eq_of_nhds]; exact a.null ht hz

lemma same_pt (d : Finale R m h) {t} (ht : 0 ≤ t) (n) :
    Scri.toFace m 0 t n = Scri.toFace h.mat 0 t n := by
  obtain ⟨_, a⟩ := d.air
  have e (z : V 4) (hz : z 0 ∈ Ici (0:ℝ)) (hx : x z = 0) : m =ᶠ[𝓝 z] h.mat :=
    (d.agree z ⟨hz, hx.ge, hx.trans_le wallX_pos.le⟩).mono fun _ eq => congrArg Cone.g eq.symm
  have b := air_transfer (a.restrict ordConnected_Ici (subset_univ _)) e
  rw [Scri.toFace, Scri.toFace, b.fly_congr a (subset_univ _)
    (fun _ hz hx => (e _ hz hx).eq_of_nhds) self_mem_Ici ht]

/-! ## Boundary normal -/

lemma gradx : jac (flat 4) line x z 0 = fun i => pd i x z := by rw [jac_eq_fderiv]; rfl

lemma collar_normal (R : ℝ) (h : Lor (flat 4)) (z) :
    (Stamps.collar R h).normal z = R⁻¹ • Scri.normal h.mat z := by
  have e : (fun w => x w / R) = R⁻¹ • x := funext fun _ => div_eq_inv_mul ..
  have j : jac (flat 4) line (fun w => x w / R) z = R⁻¹ • jac (flat 4) line x z := by
    rw [e, jac_eq_fderiv, jac_eq_fderiv, fderiv_const_smul_field, Pi.smul_apply, map_smul]
  change (h.mat z)⁻¹ *ᵥ jac (flat 4) line (fun w => x w / R) z 0 = _
  rw [j, Scri.normal, ← gradx, ← mulVec_smul]
  rfl

namespace Face
variable (hc : Face S R h c)
include hc

lemma mat (hz : x z = 0) :
    pull (S.h.mat (c.symm z)) (jac (flat 4) S.N c.symm z) = h.mat z :=
  congrArg Cone.g (hc.metric _ hz).eq_of_nhds

lemma normal (hz : x z = 0) :
    S.normal (c.symm z) = jac (flat 4) S.N c.symm z *ᵥ (Stamps.collar R h).normal z := by
  -- For the chain rule we also need differentiability of Ω.
  have ht := hc.target _ hz
  have ce := hc.chart.of_le (show (1 : WithTop ℕ∞) ≤ 41 by decide)
  have cd : CdAt (flat 4) line 1 (S.Ω ∘ c.symm) (c (c.symm z)) := by
    rw [c.right_inv ht]
    exact ((cdAt_iff_contDiffAt (flat 4) line).mpr
      ((contDiffAt_x (hz.trans_lt zero_lt_two)).div_const R)).congr_of_eventuallyEq (hc.omega _ hz)
  have cs := c.map_target ht
  have co : CdAt S.N line 1 S.Ω (c.symm z) :=
    (cd.comp _ (ce.cdAt cs)).congr_of_eventuallyEq
      ((c.eventually_left_inverse cs).mono fun _ eq => congrArg S.Ω eq.symm)
  have grad : jac (flat 4) line (fun w => x w / R) z 0 =
      (jac (flat 4) S.N c.symm z)ᵀ *ᵥ jac S.N line S.Ω (c.symm z) 0 := by
    rw [← jac_congr (hc.omega _ hz), jac_comp _ co (ce.symm_cdAt ht), mulVec_transpose]
    rfl
  have det := (S.h.isoEmb_chart_symm₁ ce).det _ ht
  symm
  change (_ : Mat 4 4) *ᵥ (h.mat z)⁻¹ *ᵥ jac (flat 4) line (fun w => x w / R) z 0 = _
  rw [← hc.mat hz, grad, raise_pull _ det]
  rfl

lemma light' (d : Finale R m h) (hz : x z = 0) (hg : (S.h.cone (c.symm z)).Good) :
    S.h.causal (c.symm z) (S.normal (c.symm z)) ∧
    bil (S.h.mat (c.symm z)) (S.normal (c.symm z)) (S.normal (c.symm z)) = 0 ∧
    S.normal (c.symm z) ≠ 0 := by
  obtain ⟨_, a⟩ := d.air
  have ht := hc.target _ hz
  have e := (hc.metric _ hz).eq_of_nhds
  have i := S.h.isoEmb_chart_symm₁ (hc.chart.of_le (by decide))
  have sig : Lorentz (h.mat z) := (e ▸ i.good ht hg : (h.cone z).Good).toLorentz
  have pos := inv_pos.mpr d.R_pos
  rw [hc.normal hz, collar_normal]
  refine ⟨(i.causal_iff ht).mpr ?_, ?_, ?_⟩
  · rw [Lor.causal, e, Cone.causal_smul_iff _ pos]
    exact d.future _ hz
  · have b : bil (h.mat z) (Scri.normal h.mat z) (Scri.normal h.mat z) = 0 := by
      conv => lhs; arg 2; rw [Scri.normal, ← gradx]
      rw [sig.bil_raise_left]
      change (jac (flat 4) line x z *ᵥ _) 0 = _
      rw [jac_mulVec]
      exact a.null trivial hz
    rw [← bil_pull, hc.mat hz, bil_smul_left, bil_smul_right, b, mul_zero, mul_zero]
  · exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (i.det _ ht))
      (smul_ne_zero pos.ne' (fun eq => (a.forward trivial hz).ne' (congrFun eq 0)))

lemma co (d : Finale R m h) (hz : x z = 0) :
    ∃ M, 0 < M ∧ Even M ∧ Scri.Co 2 M (S.h.inChart c).mat z :=
  let ⟨_, a⟩ := d.air
  ⟨_, a.pos, a.even, (a.smooth trivial hz).congr
    ((hc.metric _ hz).mono fun _ eq => congrArg Cone.g eq)⟩

/-! ## The FF marking -/

lemma marking (d : Finale R m h) {f} (hl : (deck S R m h c f).Late)
    (he : S.scri = c.symm '' {z | x z = 0}) :
    (deck S R m h c f).Marked := by
  let s := Stamps.choice R h
  have st : s.Valid R h := Classical.epsilon_spec d.stamps
  have dom (p) : p ∈ s.bondi.dom := WithTop.coe_lt_top _
  have im : s.e '' s.bondi.dom = {z | x z = 0} :=
    st.frame.image.trans sdiff_empty
  have hx (p) : x (s.e p) = 0 := im.subset (mem_image_of_mem s.e (dom p))
  have ht (p) := hc.target _ (hx p)
  have right (p) := c.right_inv (ht p)
  have scri : S.full.D \ S.full.P = c.symm '' {z | x z = 0} :=
    (sdiff_self_inter ..).trans he
  have ce := hc.chart.of_le (show (1 : WithTop ℕ∞) ≤ 41 by decide)
  have j (p) : jac (line ×ᵐ sph 2) S.N (c.symm ∘ s.e) p =
      jac (flat 4) S.N c.symm (s.e p) * jac (line ×ᵐ sph 2) (flat 4) s.e p :=
    jac_comp (M := line ×ᵐ sph 2) (N := flat 4) (P := S.N) (f := s.e) p
      (ce.symm_cdAt (ht p)) (st.frame.cd.cdAt (st.frame.isOpen.mem_nhds (dom p)))
  have time (p : ℝ × sph 2) : s.e p 0 = s.tau p.2 p.1 := by rw [st.coord]; rfl
  have nn (p : ℝ × sph 2) : 0 ≤ s.tau p.2 p.1 ↔ 0 ≤ p.1 := by
    simpa only [st.zero] using (s.tau p.2).le_iff_le (x := 0) (y := p.1)
  refine {
    frame := ?_
    late_iff := ?_
    zero := st.zero
    coord := ?_
    rest_rate := st.rest_rate
    rest_angle := ?_ }
  · change (Bondi.mk (c.symm ∘ s.e) (fun _ => ⊤) (s.scale ∘ c)).Frame S.full
    constructor
    · exact st.frame.isOpen
    · change (c.symm ∘ s.e) '' s.bondi.dom = _
      rw [image_comp, im, scri]
    · let f' (p : s.bondi.dom) : c.target := ⟨s.e p.val, ht _⟩
      have ei : IsEmbedding f' :=
        IsEmbedding.of_comp (st.frame.emb.continuous.subtype_mk _)
          continuous_subtype_val st.frame.emb
      exact IsEmbedding.subtypeVal.comp (c.toHomeomorphSourceTarget.symm.isEmbedding.comp ei)
    · exact ce.symm_cdOn.comp st.frame.cd (fun _ _ => ht _)
    · intro p hp
      change 0 < s.scale (c (c.symm (s.e p)))
      rw [right]
      exact st.frame.scale_pos p hp
    · rw [scri]
      change CdOn S.N line 2 (s.scale ∘ c) _
      refine CdOn.comp (N := flat 4) st.frame.scale_cd (((hc.chart.of_le (by decide)).cdOn).mono
        (image_subset_iff.mpr fun _ hz => c.map_target (hc.target _ hz))) ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [c.right_inv (hc.target _ hz)]
      exact ⟨hz, id⟩
    · intro p hp v w
      dsimp only [Function.comp_apply]
      rw [right, j, ← mulVec_mulVec, ← mulVec_mulVec, ← bil_pull]
      rw [show S.full.h = S.h from rfl, hc.mat (hx p)]
      exact st.frame.round p hp v w
    · intro p hp
      dsimp only [Function.comp_apply]
      rw [right, j, show S.full.normal = S.normal from rfl, hc.normal (hx p),
        show (Stamps.collar R h).normal (s.e p) = _ from (st.frame.normalization p hp).symm,
        mulVec_smul]
      rfl
  · intro p
    rw [← nn p, ← time p]
    constructor
    · intro hp
      have hp' := (hl.halfL hp).1.1
      change 0 ≤ c (c.symm (s.e p)) 0 at hp'
      rwa [right] at hp'
    · intro hp
      exact hl.late ⟨⟨hp, (hx p).ge, (hx p).trans_le wallX_pos.le⟩, (hx p).trans_lt wallX_pos⟩
  · intro p hp
    change c (c.symm (s.e p)) = Scri.toFace m 0 (s.tau p.2 p.1) (s.lab p.2).val
    rw [right, st.coord, d.same_pt ((nn p).mpr hp)]
  · intro ε hε
    filter_upwards [st.rest_angle ε hε] with t ht n
    change ‖ang (c (c.symm (s.e ((s.tau n).symm t, n)))) - n.val‖ ≤ ε
    rw [right]
    exact ht n

end Face

public theorem provider : API where
  light d hc _ hz := hc.light' d hz
  ok d hc hs hl he ha :=
    ⟨hs, hl, hc.marking d hl he, ha, (fun _ hz => hc.target _ hz), he,
      hc.omega, (fun _ hz => hc.co d hz)⟩

end Physical.Finale
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Finale.provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
