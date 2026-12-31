module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Corresponds
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Genuine
public import OAI.NumberTheory.Langlands.MoveFinite
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component

/-!
# The curve induces a joint pair
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

open GlobalLanglandsGroup
variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K] [GenuineWeil K]
    {G : Type} [Group G] [TopologicalSpace G]
    {F : Type} [Field F] [NumberField F]
    (r : W →ₜ* G)
    (c : Cover K W)
    {v : FinPlace ℚ}
    (P : Prolong K (.id ℚ) v)

omit [FullLocalMoveFinite K] in
/-- The compact pair of the curve. -/
@[expose] def pair : Source v →ₜ* G :=
  ((((r.comp c.π).comp (KF.subtype K _)).comp
    (ContinuousMonoidHom.snd ..)).comp P.genuineLocFin)

private theorem restriction {e : ClosureHom ℚ F} (s : Extension P.loc e) :
    ∃ t : KF K e, ∀ y,
      pair r c P (s.map y) =
        r (c.map e (t * (locFin K e s.u y).2 * t⁻¹)) := by
  let Q := Prolong.std K e s.u
  obtain ⟨σ,hσ⟩ := Q.loc.exists_auto s.loc (Q.loc_base.trans s.loc_base.symm)
  obtain ⟨b,hf,hg⟩ := LocalArc.exists_square P Q ((ClosureHom.auto σ).comp e)
    s.g s.continuous (by rw [← ClosureHom.comp_assoc, hσ, s.square])
  obtain ⟨d, hd, hf', hg', -⟩ := b.exists_strictFinite
  have hk := d.a.eq
  rw [hf', hf, ClosureHom.comp_id, e.auto_comp, ClosureHom.comp_assoc,
    ← ClosureHom.auto_mul] at hk
  have hk' : e.galMap σ * GalCompact.gal K d.a.k = 1 :=
    ClosureHom.auto_injective (e.comp_left_cancel hk)
  have hm : d.a.k ∈ KF K e :=
    (mem_KF _ _ _).mpr ⟨σ⁻¹, by rw [map_inv, inv_eq_of_mul_eq_one_right hk']⟩
  refine ⟨⟨_, hm⟩, fun y => ?_⟩
  have eq : s.map = d.weilFin := by
    unfold Extension.map LocalArc.weilFin
    congr 2
    exact (hg'.trans hg).symm
  change r (c.π (P.genuineLocFin (s.map y)).2) = _
  rw [eq, hd.genuine]
  rw [d.a.map_snd, d.a.coe_mapK]
  rfl

private lemma plays {e : ClosureHom ℚ F} {u : FinPlace F} (L : Source u →ₜ* G)
    (X : FRep ℂ (KF W e)) (Y : FRep ℂ (Source u))
    (f : Source u →* KF W e) (t : KF W e)
    (h : (X.comp f).Iso Y) (hf : Factors r X)
    (he : ∀ y, L y = r (((t * f y * t⁻¹ : KF W e) : W))) :
    Plays r L X Y := by
  let m := r.comp (KF.subtype W e)
  obtain ⟨E⟩ := h
  let T : X ≃ₗ[ℂ] X := LinearEquiv.ofLinearMap (X.ρ t⁻¹) (X.ρ t)
    (by change X.ρ t⁻¹ * X.ρ t = 1; rw [← map_mul, inv_mul_cancel, map_one])
    (by change X.ρ t * X.ρ t⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
  refine ⟨T.trans E.toLinearEquiv, fun y z hz x => ?_⟩
  change E.toIntertwiningMap (X.ρ t⁻¹ (X.ρ z x)) =
    Y.ρ y (E.toIntertwiningMap (X.ρ t⁻¹ x))
  rw [← E.toIntertwiningMap.isIntertwining]
  let a := t⁻¹ * z
  let b := f y * t⁻¹
  have key : m z = m (t * f y * t⁻¹) := hz.trans (he y)
  have hm : m (a * b⁻¹) = 1 := by
    simp only [a, b, map_mul, map_inv, key]
    group
  have hρ : X.ρ a = X.ρ b := by
    calc
      X.ρ a = X.ρ ((a * b⁻¹) * b) := by group
      _ = _ := by rw [map_mul, hf (a * b⁻¹) hm, one_mul]
  rw [map_mul, map_mul] at hρ
  exact congrArg E.toIntertwiningMap (DFunLike.congr_fun hρ x)

variable [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (A : Label p W)

variable {A ι}

theorem compatible [ComponentArtin W]
    (cor : Corresponds ι A c)
    (act : Actuation K ι) :
    Compatible ι A r P.loc (pair r c P) := by
  constructor
  · intro y w hw
    change r (c.π (P.genuineLocFin y).2) / r w ∈ _
    apply component_of_gal_eq
    rw [c.gal, hw]
    have h := KF.galMap_gal K (.id ℚ) (P.genuineLocFin y).2
    rw [← h, ClosureHom.id_galMap_apply]
    exact P.gal_genuineLocFin y
  · intro E _ _ e s X _ hg hs hf
    obtain ⟨t, ht⟩ := restriction r c P s
    let a := locFin K e s.u
    let f := (c.map e).comp ((ContinuousMonoidHom.snd ..).comp a)
    refine plays r _ _ _ f.toMonoidHom (c.map e t) ?_ hf ?_
    · have Y := act e hg hs
      rw [← Y.loc s.u]
      refine (FRep.Iso.trans ?_
        ((Y.rep.symm.comp a.toMonoidHom).trans
          ((response K ι e X).rep_comp a).symm))
      exact (cor e X hg hs.semisimple).comp ((MonoidHom.snd ..).comp a.toMonoidHom)
    · intro y
      change pair r c P (s.map y) = _
      rw [ht, map_mul, map_mul, map_inv]
      rfl

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
