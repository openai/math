module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Stalk

/-!
# Evaluating the Lie bundle gives the tangent functor
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S}
  {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}

def tanStalk (G : AGp S) (s : S.pt R) (p : Sp R) :
    G.Tan s →ₛₗ[Sp.stalkPt p] G.Lie (s.atStalk p) :=
  (G.lieTan _).symm.toLinearMap.comp (G.tanMap _ rfl)

lemma dualPt_tanStalk (v : G.Tan s) (p : Sp R) :
    (G.tanStalk s p v).dualPt.val = v.pt.val.hom.pt (Sp.dualOs p) := by
  change ((G.lieTan (s.atStalk p)).symm (G.tanMap _ rfl v)).dualPt.val = _
  rw [dualPt_symm_lieTan]
  rfl

lemma ext_tanStalk {v w : G.Tan s} (h : ∀ p, G.tanStalk s p v = G.tanStalk s p w) :
    v = w :=
  Tan.ext (pt.ext (Scheme.pt.ext (Sp.ext_dual _ _ fun p => by
    rw [← dualPt_tanStalk, ← dualPt_tanStalk, h])))


lemma raw_tanStalk (v : G.Tan s) (p : Sp R) (z : G.alg.X.Raw) :
    (G.tanStalk s p v).tan.raw z =
      ((Sp.dualOs p).eval (v.pt.val.hom.rawMap z)).snd := by
  rw [← Scheme.pt.eval_pt, ← dualPt_tanStalk, eval_dualPt]
  rfl

lemma support_dualPt_stalk (p : Sp R) (l : G.Lie (s.atStalk p)) :
    l.dualPt.val.support = G.zLie (s.hom p) := by
  rw [dualPt_val, Scheme.Hom.Tangent.support_dualPt, ← zeroHom_val,
    Scheme.pt.support_pt, Scheme.pt.atStalk_support]

lemma regAt_tanStalk (v : G.Tan s) (p : Sp R)
    (z : G.alg.X.Raw) (hz : G.alg.X.RegAt (G.zLie (s.hom p)) z) :
    (Sp R).RegAt p (fun q => (G.tanStalk s q v).tan.raw z) := by
  simp only [raw_tanStalk]
  apply Sp.regAt_snd
  apply Scheme.RegAt.map
  rwa [← Sp.support_dualOs, ← Scheme.pt.support_pt, ← dualPt_tanStalk,
    support_dualPt_stalk]


lemma assemble_tan (l : ∀ p, G.Lie (s.atStalk p))
    (reg : ∀ p z, G.alg.X.RegAt (G.zLie (s.hom p)) z →
      (Sp R).RegAt p (fun q => (l q).tan.raw z)) :
    ∃ v : G.Tan s, ∀ p, G.tanStalk s p v = l p := by
  obtain ⟨f,h⟩ := Sp.assemble_dual (fun p => (l p).dualPt.val)
    (by simp only [support_dualPt_stalk]; exact G.zLie.continuous.comp s.hom.continuous)
    (by
      intro p z hz
      rw [support_dualPt_stalk] at hz
      simp only [eval_dualPt, ← zeroHom_val, ← Scheme.pt.pt_ptOs_eq,
        Scheme.pt.eval_pt, Scheme.pt.eval_ptOs]
      exact (hz.map G.zLie (s.hom p)).map s.hom p)
    (by
      intro p z hz
      rw [support_dualPt_stalk] at hz
      simp only [eval_dualPt]
      exact reg p z hz)
  have base : f ≫ G.alg.π = (thick s).hom := by
    apply Sp.ext_dual
    intro p
    change _ = (Sp.dualProj R ≫ s.hom).pt _
    rw [Scheme.pt.pt_comp, h, pt.property, Scheme.pt.pt_comp, Sp.dualProj_dualOs,
      Scheme.pt.pt_map, Scheme.pt.pt_ptOs_eq]
  have redf : Sp.map (red R) ≫ f = (0 : G.pt s).val.hom := by
    apply Scheme.Hom.ext_ptOs
    intro p
    rw [Scheme.pt.pt_comp, ← Sp.dualOs_red, Scheme.pt.pt_map, h, ← val_redDual,
      redDual_dualPt, ← zeroHom_val, ← Scheme.pt.pt_ptOs_eq]
    rw [← zeroHom_val, ← Scheme.pt.pt_comp]
    rfl
  let v := G.mkPt (s := thick s) ⟨f⟩ (Scheme.pt.ext base)
  have hv : v.val = ⟨f⟩ := by simp [v]
  have rv : G.redDual s v = 0 := by
    apply pt.ext
    rw [val_redDual, hv]
    exact Scheme.pt.ext redf
  refine ⟨Tan.mk v rv, fun p => dualPt_injective (pt.ext ?_)⟩
  rw [dualPt_tanStalk, Tan.pt_mk, hv]
  exact h p


lemma raw_tanStalk_map (φ : R →+* R') (h : s.map φ = s') (v : G.Tan s)
    (q : Sp R') (z : G.alg.X.Raw) :
    (G.tanStalk s' q (G.tanMap φ h v)).tan.raw z =
      (Sp.map φ).mapOs q ((G.tanStalk s (Sp.map φ q) v).tan.raw z) := by
  let ψ := (Sp.map φ).mapOs q
  let p := Sp.map φ q
  have : IsLocalHom (mapCoeff ψ) := by
    constructor
    intro a h
    apply isUnit_of_map_unit (red _)
    exact isUnit_of_map_unit ψ _ (h.map (red _))
  have e : (Sp.map (mapCoeff φ)).pt (Sp.dualOs q) =
      (Sp.dualOs p).map (mapCoeff ψ) := by
    rw [Sp.dualOs, Sp.dualOs, Sp.map_pt, Sp.pt_map, Sp.toRingHom_pt]
    have w : (Sp.stalkPt q).comp φ = ψ.comp (Sp.stalkPt p) := by
      have g := congrArg Scheme.pt.toRingHom (Scheme.pt_ptOs (Sp.map φ) q)
      rwa [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_map] at g
    exact congrArg (fun t => Sp.pt (mapCoeff t)) w
  rw [raw_tanStalk, raw_tanStalk, ← Scheme.pt.eval_pt, pt_tanMap, val_map,
    Scheme.pt.hom_map, Scheme.pt.pt_comp, e, Scheme.pt.pt_map,
    Scheme.pt.eval_map, Scheme.pt.eval_pt]
  rfl


variable [Smooth G.alg.π]

lemma exists_tanEval (v : G.Tan s) :
    ∃ m : G.lieBundle.pt s, ∀ p, G.stalkLie s p (m.germ p) = G.tanStalk s p v := by
  let w : (G.lieBundle.pb s.hom).Raw :=
    fun p => (G.stalkLie s p).symm (G.tanStalk s p v)
  have r p : (G.lieBundle.pb s.hom).RegAt p w := by
    rw [regAt_iff_stalkLie]
    intro z hz
    simp only [w, LinearEquiv.apply_symm_apply]
    exact regAt_tanStalk v p z hz
  refine ⟨(G.lieBundle.pb s.hom).sheets.mkSec _ (Sheets.global_of_regAt r ⊤), ?_⟩
  intro p
  exact (G.stalkLie s p).apply_symm_apply _

def tanEval (G : AGp S) [Smooth G.alg.π] (s : S.pt R) : G.Tan s →ₗ[R] G.lieBundle.pt s where
  toFun v := (exists_tanEval v).choose
  map_add' v w := ModSh.pt.ext (fun p => (G.stalkLie s p).injective (by
    rw [(exists_tanEval _).choose_spec, ModSh.pt.germ_add, LinearEquiv.map_add,
      (exists_tanEval _).choose_spec, (exists_tanEval _).choose_spec, map_add]))
  map_smul' a v := ModSh.pt.ext (fun p => (G.stalkLie s p).injective (by
    rw [(exists_tanEval _).choose_spec, ModSh.pt.germ_smul, LinearEquiv.map_smul,
      (exists_tanEval _).choose_spec, LinearMap.map_smulₛₗ]; rfl))


lemma stalkLie_tanEval (v : G.Tan s) (p : Sp R) :
    G.stalkLie s p ((G.tanEval s v).germ p) = G.tanStalk s p v :=
  (exists_tanEval _).choose_spec _

lemma bijective_tanEval : Bijective (G.tanEval s) := by
  constructor
  · intro v w e
    exact ext_tanStalk fun _ => by rw [← stalkLie_tanEval, ← stalkLie_tanEval, e]
  · intro m
    have r p : (G.lieBundle.pb s.hom).RegAt p m.germ := by
      exact (m.sec.regOn_extend trivial).congr
        (Filter.Eventually.of_forall fun _ => m.sec.extend_of_mem trivial)
    obtain ⟨v,h⟩ := assemble_tan (fun p => G.stalkLie s p (m.germ p))
      (fun p => (G.regAt_iff_stalkLie s).mp (r p))
    exact ⟨v, ModSh.pt.ext (fun p => (G.stalkLie s p).injective (by rw [stalkLie_tanEval, h]))⟩

def tanEquiv (G : AGp S) [Smooth G.alg.π] (s : S.pt R) :
    G.Tan s ≃ₗ[R] G.lieBundle.pt s :=
  LinearEquiv.ofBijective (G.tanEval s) bijective_tanEval

lemma tanEquiv_tanMap (φ : R →+* R') (h : s.map φ = s') (v : G.Tan s) :
    G.tanEquiv s' (G.tanMap φ h v) = G.lieBundle.ptMap φ h (G.tanEquiv s v) := by
  unfold tanEquiv
  simp only [LinearEquiv.ofBijective_apply]
  refine ModSh.pt.ext fun q => (G.stalkLie s' q).injective ?_
  rw [stalkLie_tanEval, ModSh.germ_ptMap]

  refine Lie.ext (Scheme.Hom.Tangent.ext_raw fun z => ?_)
  rw [raw_tanStalk_map, raw_stalkLie_ptArrow, stalkLie_tanEval]

end OAI.NumberTheory.Transcendence.AGp
