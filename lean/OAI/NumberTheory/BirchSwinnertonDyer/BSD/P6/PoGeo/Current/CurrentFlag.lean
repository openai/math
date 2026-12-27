module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene

/-!
# Family Hodge flag
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

open scoped Common.Analytic
variable {z : L.U}
local notation "C" => X.scene (L.param z)

/-- Shifted Hodge flag in anti coordinates. -/
def F (x : Univ t.base) : Fil J.ι := fun p ↦
  let S := X.scene (L.param x.proj)
  ((S.dRF (n+p)).hIm.toSubmodule ℂ).map
    ((J.basis ℂ x.q).coord.comp S.per_linear.map)

theorem mem_F (a : Arc t.base z) (p v) :
    v ∈ J.F ⟨_,a⟩ p ↔
      ∃ u ∈ ((C).dRF (n+p)).hIm, (J.basis ℂ a).coord ((C).per u) = v := Iff.rfl

private theorem per_pull (u : (C).dR.H) :
    (C).per (((C).dRPull (C).toStage (d.hol_pt _).smooth).H u) =
      d.B _ ℂ ((C).per u) :=
  (C).per_dRPull _ _ _

/-- Equivalent condition with exact evaluation (not just projection). -/
theorem mem_eval (a : Arc t.base z) (p v) :
    v ∈ J.F ⟨_,a⟩ p ↔
      ∃ u ∈ ((C).dRF (n+p)).hIm, (C).per u = (J.basis ℂ a).eval v := by
  rw [J.mem_F]
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(2⁻¹:ℂ) • (u - ((C).dRPull _ (d.hol_pt _).smooth).H u), ?_, ?_⟩
    · exact Submodule.smul_mem (DG.Sub.toSubmodule _ ℂ) _ (DG.Sub.sub_mem _ hu
        (DG.Hom.hIm _ (fun _ hv ↦ (C).dRF_pull _ (d.hol_pt _) hv) hu))
    · rw [Stage.per_smul,map_sub,per_pull, AntiBasis.eval_coord]
  · rintro ⟨u,hu,e⟩
    exact ⟨u,hu,by rw [e,AntiBasis.coord_eval]⟩

theorem equivariant (g) (x : Univ t.base) (p v) :
    extendMat ℂ (J.M g) *ᵥ v ∈ J.F (g • x) p ↔ v ∈ J.F x p := by
  obtain ⟨z,a⟩ := x
  change _ ∈ J.F ⟨z,g • a⟩ p ↔ _
  simp only [mem_eval, J.eval_M']

theorem F_anti (x) : Antitone (J.F x) := by
  obtain ⟨z,a⟩ := x
  intro p q h v
  simp only [mem_F]
  rintro ⟨u,hu,e⟩
  exact ⟨u,DG.Sub.hIm_mono ((X.scene _).dRF_anti (by omega)) hu,e⟩

theorem F_top (x) : J.F x (-(n:ℤ)) = ⊤ := by
  obtain ⟨z,a⟩ := x
  refine top_unique ?_
  intro v _
  rw [J.mem_eval, (X.scene _).dRF_top (by omega), DG.Sub.hIm_top]
  obtain ⟨u,e⟩ := (X.scene _).per_bijective.surjective ((J.basis ℂ a).eval v)
  exact ⟨u,trivial,e⟩

theorem F_bot (x) : J.F x ((n:ℤ)+1) = ⊥ := by
  obtain ⟨z,a⟩ := x
  refine eq_bot_iff.mpr ?_
  intro v hv
  rw [J.mem_F, (X.scene _).dRF_bot (fun y ↦ by rw [J.dim.cdim]; omega),
    DG.Sub.hIm_bot] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  rw [show u = 0 from hu,map_zero,map_zero]
  exact Submodule.zero_mem _

theorem per_deg (a : Arc t.base z) {u v} (e : (C).per u = (J.basis ℂ a).eval v) :
    (C).dR.H.Deg (↑(2*n : ℕ)) u := by
  apply (C).per_bijective.injective
  rw [← DG.Hom.part_apply₀, e]
  exact (J.eval_deg ℂ a v).eq

theorem per_deck (a : Arc t.base z) {u v} (e : (C).per u = (J.basis ℂ a).eval v) :
    ((C).dRPull _ (d.hol_pt _).smooth).H u = -u := by
  apply (C).per_bijective.injective
  rw [per_pull,map_neg,e]
  exact (J.basis ℂ a).anti v

theorem per_bar (a : Arc t.base z) {u v} (e : (C).per u = (J.basis ℂ a).eval v) :
    (C).per ((C).dRBar.H u) = (J.basis ℂ a).eval (star v) := by
  rw [Stage.per_dRBar,e]
  exact J.eval_coeff a (starRingEnd ℂ).toAddMonoidHom v

include J in
theorem deck_deg {u}
    (h : ((C).dRPull _ (d.hol_pt _).smooth).H u = -u) :
    (C).dR.H.Deg (↑(2*n : ℕ)) u := by
  have e := congrArg (C).per h
  rw [per_pull,map_neg] at e
  apply (C).per_bijective.injective
  rw [← DG.Hom.part_apply₀]
  exact (J.antiDeg _ ℂ e).eq

theorem decomp [CompactSpace (X.space.pt (L.param z))] (a : Arc t.base z)
    (k : Kahler (C)) (p v) :
    ∃ w ∈ J.F ⟨_,a⟩ p, star (v - w) ∈ J.F ⟨_,a⟩ (1-p) := by
  obtain ⟨u,e⟩ := (C).per_bijective.surjective ((J.basis ℂ a).eval v)
  obtain ⟨r,hr,s,hs,rfl⟩ := k.pure.split _ (n+p) u (J.per_deg a e)
  have hs' : (C).dRBar.H s ∈ ((C).dRF (n + (1-p))).hIm := by
    rw [show (n:ℤ)+(1-p) = (↑(2*n : ℕ):ℤ) + 0 + 1 - (n+p) by omega]
    exact DG.Hom.hIm _ (fun _ hx ↦ hx) hs
  simp only [mem_F]
  refine ⟨_,⟨r,hr,rfl⟩,_,hs',?_⟩
  have h := congrArg (J.basis ℂ a).coord e
  rw [AntiBasis.coord_eval,map_add,map_add] at h
  rw [Stage.per_dRBar, ←h]
  erw [add_sub_cancel_left]
  exact J.coord_coeff a (starRingEnd ℂ).toAddMonoidHom _

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
