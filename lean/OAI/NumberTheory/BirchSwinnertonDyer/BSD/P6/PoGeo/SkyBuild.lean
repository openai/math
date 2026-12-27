module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.SkyData.SkyLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentVaries
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerGift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerCurrent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Craft.Craft

/-!
# Assembling the Sky
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open scoped Common.Analytic

section Flower

variable {L : Latch} {n : ℕ} (F : Flower L (2*n))
  {t : Tip L.U} {z : L.U}

private theorem top_eval (J : Current n t F.deck) (p : Arc t.base z) :
    ∃ v, J.F ⟨_,p⟩ n = ℂ ∙ v ∧ (J.basis ℂ p).eval v = (F.spec_good z).volClass := by
  let h := F.spec_good z
  let v := (J.basis ℂ p).coord h.volClass
  have ev : (J.basis ℂ p).eval v = h.volClass := (J.basis ℂ p).of_anti h.volClass_anti
  have e : (n:ℤ)+n = (↑(2*n : ℕ)) := by omega
  refine ⟨v,le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)),ev⟩
  · intro w hw
    rw [J.mem_eval,e] at hw
    obtain ⟨u,hu,eu⟩ := hw
    obtain ⟨x,hx,hf,dx,rfl⟩ := DG.Sub.hIm_deg hu (J.per_deg p eu)
    have ep : h.stage.per (h.stage.record x.val) = (J.basis ℂ p).eval w := by
      rw [h.stage.record_val hx]
      exact eu
    obtain ⟨c,hc⟩ := h.span_volClass_of_rep ((J.basis ℂ p).anti w)
      (h.stage.holds_val hx) (h.stage.dR_deg.mp dx) hf ep
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,(J.basis ℂ p).injective ?_⟩
    rw [map_smul,ev]
    exact hc.symm
  · change v ∈ J.F _ _
    rw [J.mem_eval,e]
    refine ⟨h.stage.record h.volume, ?_, ev.symm⟩
    rw [h.stage.record_cl h.volume_holds]
    exact DG.Sub.cl_hIm _ _ h.high_volume

private theorem build_of_current (J : Current n t F.deck)
    (a : Arc t.base L.one) (hn : 0 < n) :
    ∃ D : SkyData F t a, D.Laws := by
  -- Craft the arithmetic seed in Current coordinates.
  obtain ⟨S,hB,hF,hM,hgal,haux,hpol⟩ :=
    Craft.seed a J.B J.F J.M J.R J.continuous_R J.spin J.invariant
      J.equivariant J.varies
  choose omega top hω using fun x : Univ t.base ↦ top_eval F J x.q
  let D : SkyData F t a := {
    pos := hn
    ι := J.ι
    seed := S
    basis A _ _ _ p := J.basis A p
    eval_coeff p c v := J.eval_coeff p c v
    eval_deg A _ _ _ p v := J.eval_deg A p v
    eval_M A _ _ g _ p v := by rw [hM]; exact J.eval_M A g p v
    omega
    top x := by rw [hF]; exact top x
  }
  refine ⟨D,?_,?_,hpol,?_,?_,?_,?_⟩
  · intro x
    change S.F x _ = _
    rw [hF,J.F_bot]
  · exact J.bud a S hF haux (F.gift hn)
  · intro A _ _ z z' p q v
    exact J.eval_motion A p q v
  · intro g v
    change (J.basis ℚ_[2] _).eval (extendMat _ (S.gal g) *ᵥ v) = _
    rw [hgal]
    exact J.tangent g v
  · intro z p g hg i _ k hk
    have h := Craft.column S _ hg i
    have e : S.BC = extendMat ℂ J.B := congrArg _ hB
    rw [hF,e] at h
    exact J.unit_primitive p _ h.1 h.2.1 h.2.2 k hk
  · intro z p
    exact hω ⟨_,p⟩

end Flower

theorem sky_build {L : Latch} {n : ℕ} (hn : 0 < n)
    (F : Flower L (2*n)) (t : Tip L.U) (a : Arc t.base L.one) :
    ∃ D : SkyData F t a, D.Laws := by
  obtain ⟨J⟩ := F.current t
  exact build_of_current F J a hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
