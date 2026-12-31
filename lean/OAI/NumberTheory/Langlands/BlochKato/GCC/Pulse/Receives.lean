module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Resound
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Signal
public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.LocalWDAPI
import OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse.Uncenter
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Ordinary
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Tabs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Square
import OAI.NumberTheory.Langlands.FRep.LocalGeometric.ResAPI
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.Param.Semisimple

/-! # The simultaneous pair supplies a signal on every split field -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

set_option autoImplicit false
open Module FRep Semi Prolongation WeilDegree

variable {p : ℕ} [Fact p.Prime] [PeriodRings] {ι : QpBar p ≃+* ℂ}
  {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
  {D : Wall ι W}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  [LocalWDData] {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
  {φ : LocalWeil v.Comp} {L : Source v →ₜ* W} {z : (QpBar p)ˣ}
  {X : FRep (QpBar p) (AbsGal F)}

section Square

variable (s : Extension l e) {m : ClosureHom F v.Comp}
    (hm : m.comp e = l)

include hm

omit [PeriodRings] [LocalWDData] in
private theorem lift_phi (hφ : deg φ = 1) :
    ∃ ψ : LocalWeil s.u.Comp,
      s.map (ψ,1) = (φ,1) ∧ deg ψ = 1 ∧ q (LocalWeil s.u.Comp) = q (LocalWeil v.Comp) := by
  have hl : (φ, (1 : SU2)) ∈ Set.range s.map := by
    rw [s.range_iff, projection]
    rw [← hm, ClosureHom.comp_galMap_apply]
    exact ⟨_,rfl⟩
  obtain ⟨⟨ψ,t⟩,h⟩ := hl
  have : t = 1 := congrArg Prod.snd h
  subst t
  have r : (LocalWeil.map s.g s.continuous).toMonoidHom ψ = φ := congrArg Prod.fst h
  have c := LocalWeil.compatible_map s.g s.continuous
  rw [← r,c.deg_eq,Int.mul_eq_one_iff_eq_one_or_neg_one] at hφ
  obtain (⟨d,hp⟩|⟨d,_⟩) := hφ
  · exact ⟨ψ,h,hp,by rw [c.q_eq,show c.d=1 by omega,pow_one]⟩
  · omega

omit [PeriodRings] [LocalWDData] in
private theorem square_eq : s.g.comp m = s.loc := by
  have t : (s.g.comp m).comp e = s.loc.comp e := by
    rw [ClosureHom.comp_assoc,hm,s.square]
  refine ClosureHom.ext (RingHom.ext fun a => ?_)
  obtain ⟨a,rfl⟩ := (e.bijective_bar e.finite).surjective a
  exact congrArg (fun r => ClosureHom.bar r a) t

private theorem wd_iso [GeoAPI] [LocalWDTheory] (hx : X.Geometric) :
    ((X.galRes m).localWD.comp _ (LocalWeil.compatible_map s.g s.continuous)).Iso (X.wd s.u) := by
  refine ((hx.localGalRes m).localWD_galRes_of_continuous s.g s.continuous).symm.trans ?_
  rw [galRes_galRes, square_eq s hm]
  exact (hx.localGalRes s.loc).localWD_iso (hx.loc s.u) (X.galRes_iso_of_base s.loc_base)

end Square

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.HasLoc K]
  [GeoWeightPurity] [GeoAPI]
  (act : Actuation K ι) (h : Prolongation.Compatible ι D.label (.id W) l L)

include act h

private theorem plays (s : Extension l e) {ψ : LocalWeil s.u.Comp} (hf : deg ψ = 1)
    {k : KF W e} (hk : k.val = L (s.map (ψ,1)))
    (hz : ι z.val = qCpow (LocalWeil s.u.Comp) (-(1/2)))
    (hx : Eligible X) (hs : X.Simple) (hn : (X.wd s.u).N = 0) :
    Aligned (propose D k z X) ((X.wd s.u).r.ρ ψ) := by
  have play := h.all_plays s hx.1 hs
  rw [D.label_row _ hx] at play
  obtain ⟨E,hE⟩ := play
  have audition := act e hx.1 hs
  let A := localType ι X s.u
  have hw : X.HasWeight ι (geometricWeight X) := by
    obtain ⟨j,hj⟩ := GeoWeightPurity.simple_weight hx.1 hs ι
    have : (geometricWeight X : ℚ) = j := by
      rw [audition.weight, GeoWeightPurity.arithWeight_eq hx.1 hj hs.dim_pos, neg_neg]
    rwa [show geometricWeight X = j by exact_mod_cast this]
  refine uncenter (Q := A.rep) (w := geometricWeight X) (hc := A.isContinuous_rep)
    hf hn A.semisimple_rep ?_ _ ((across ι X).trans E) hz ?_
  · rw [Param.toParam_rep]
    exact (audition.wd _).symm
  · intro x
    simp only [LinearEquiv.trans_apply]
    rw [propose_pure D k z hx hw, map_smul]
    exact congrArg (_ • ·) (hE _ k hk _)

variable [IndGeomAPI] [LocalWDTheory] [LAG.CompactAPI] [Stabilizers K]

theorem receives (hd : Restored D) (hf : deg φ = 1)
    (hz : ι z.val = qCpow (LocalWeil v.Comp) (-(1/2))) :
    Extends l φ (propose D (home (L (φ,1))) z) := by
  intro F _ _ e m hm
  obtain ⟨s⟩ := exists_extension K l e
  obtain ⟨ψ,hψ,hp,hq⟩ := lift_phi s hm hf
  obtain ⟨k,hk⟩ := (h.lands Function.surjective_id
    (fun x h => (show x = 1 from h).symm ▸ one_mem _) s (φ,1)).mpr ⟨_,hψ⟩
  change k.val = L (φ,1) at hk
  rw [← hk]
  refine ⟨propose D k z, {
    natural := propose_natural D k z
    tensor := propose_tensor D k z hd
    one := propose_one D k z
    match_simple := ?_
    }, fun _ hu => propose_restrict D k z hu⟩
  intro X hx hs hn
  obtain ⟨i⟩ := (wd_iso s hm hx.1).symm
  have hN : (X.wd s.u).N = 0 := by
    refine LinearMap.ext fun x => i.r.injective ?_
    rw [LinearMap.zero_apply,map_zero]
    exact (i.map_N' x).trans
      (show (X.galRes m).localWD.N _ = 0 by rw [hn]; rfl)
  have r : Similar ((X.wd s.u).r.ρ ψ) ((X.galRes m).localWD.r.ρ φ) := by
    have eq : LocalWeil.map s.g s.continuous ψ = φ := congrArg Prod.fst hψ
    rw [← eq]
    exact ⟨i.r.toLinearEquiv,i.r.comm ψ⟩
  rw [← hψ] at hk
  obtain ⟨a,b⟩ := plays (z := z) act h s hp hk (by rw [hz,coe_qCpow,coe_qCpow,hq]) hx hs hN
  exact ⟨a.trans r,r.ss.mp b⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
