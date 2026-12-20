module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Read
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.DualAssembly
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Evaluating the Lie bundle, stalkwise

Pull the bundle back along a test point. At each stalk we recover
the tangent space of the group over the corresponding local test
ring. A family is regular iff all velocity readings (against
functions near the zero section) are regular.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function Filter Topology

variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

namespace AlgebraicGeometry.Scheme.pt

variable (s : S.pt R) (p : Sp R)

abbrev atStalk : S.pt ((Sp R).Os p) := s.map (Sp.stalkPt p)

lemma pt_ptOs_eq : s.hom.pt ((Sp R).ptOs p) = s.atStalk p := by
  change _ = s.hom.pt (Sp.pt _)
  rw [Sp.stalkPt, Sp.pt_toRingHom]

lemma atStalk_support : (s.atStalk p).support = s.hom p := by
  rw [← pt_ptOs_eq, support_pt, support_ptOs]

lemma mapOs_eq_atStalk : (S.ptOs (s.hom p)).map (s.hom.mapOs p) = s.atStalk p :=
  (Scheme.pt_ptOs s.hom p).symm.trans (s.pt_ptOs_eq p)

end AlgebraicGeometry.Scheme.pt


namespace OAI.NumberTheory.Transcendence.AGp

variable (G : AGp S) (s : S.pt R) [Smooth G.alg.π]

def stalkLie (p : Sp R) :
    G.lieBundle.pb s.hom p ≃ₗ[(Sp R).Os p] G.Lie (s.atStalk p) :=
  (G.lieBundle.isBC_unit s.hom p).liftEquiv (G.isBC_localLie _ (s.mapOs_eq_atStalk p))

lemma stalkLie_unit (p : Sp R) (m : G.lieBundle (s.hom p)) :
    G.stalkLie s p (G.lieBundle.unit s.hom p m) =
      G.localLie _ (s.mapOs_eq_atStalk p) m :=
  (G.lieBundle.isBC_unit s.hom p).liftEquiv_apply (G.isBC_localLie _ (s.mapOs_eq_atStalk p)) m

lemma raw_stalkLie_unit (p : Sp R) (m : G.lieBundle (s.hom p)) (z : G.alg.X.Raw) :
    (G.stalkLie s p (G.lieBundle.unit s.hom p m)).tan.raw z =
      s.hom.mapOs p (G.readLie z (s.hom p) m) := by
  rw [stalkLie_unit, raw_localLie]


lemma regAt_raw_stalkLie {p : Sp R} {m : (G.lieBundle.pb s.hom).Raw}
    (hm : (G.lieBundle.pb s.hom).RegAt p m)
    {z : G.alg.X.Raw} (hz : G.alg.X.RegAt (G.zLie (s.hom p)) z) :
    (Sp R).RegAt p (fun q => (G.stalkLie s q (m q)).tan.raw z) := by
  suffices ∀ w, ∃ n, (G.lieBundle.pb s.hom).RegAt p n ∧ n p = w ∧
      (Sp R).RegAt p (fun q => (G.stalkLie s q (n q)).tan.raw z) by
    obtain ⟨n,hn,e,hz⟩ := this (m p)
    apply hz.congr
    filter_upwards [hn.eventuallyEq hm e] with q hq using by rw [hq]
  refine (G.lieBundle.isBC_unit s.hom p).induction _ ?_ ?_
  · intro a n
    obtain ⟨r,hr,rfl⟩ := (Sp R).exists_regAt a
    obtain ⟨w,hw,rfl⟩ := G.lieBundle.exists_regAt n
    refine ⟨_, ((Sp R).regAt_𝒪.mpr hr).smul ((G.lieBundle.unit s.hom).regAt hw), rfl, ?_⟩
    change (Sp R).RegAt p (fun q => (G.stalkLie s q (r q • G.lieBundle.unit s.hom q (w (s.hom q)))).tan.raw z)
    simp only [ map_smul, Lie.tan_smul, Scheme.Hom.Tangent.smul_raw]
    apply hr.mul
    exact ((G.regAt_readLie hw hz).map s.hom p).congr
      (Eventually.of_forall fun q => (G.raw_stalkLie_unit s q (w (s.hom q)) z).symm)
  · rintro _ _ ⟨n,hn,rfl,h⟩ ⟨n',hn',rfl,h'⟩
    exact ⟨n+n',hn.add hn',rfl,by simp; exact h.add h'⟩


lemma regAt_iff_stalkLie {p : Sp R} {m : (G.lieBundle.pb s.hom).Raw} :
    (G.lieBundle.pb s.hom).RegAt p m ↔
      ∀ z, G.alg.X.RegAt (G.zLie (s.hom p)) z →
        (Sp R).RegAt p (fun q => (G.stalkLie s q (m q)).tan.raw z) := by
  refine ⟨fun h _ => G.regAt_raw_stalkLie s h, fun h => ?_⟩
  obtain ⟨n,hn,e⟩ := (G.lieBundle.pb s.hom).exists_regAt (m p)
  obtain ⟨z,r,c⟩ := (G.alg.π.smoothAt (G.zLie (s.hom p))).exists_chart_raw
  apply hn.congr
  have he i := (G.regAt_raw_stalkLie s hn (r i)).eventuallyEq (h _ (r i)) (by rw [e])
  filter_upwards [((G.zLie.continuous.comp s.hom.continuous).tendsto p).eventually
    (c.eventually z r), eventually_all.mpr he] with q cq eq
  apply (G.stalkLie s q).injective
  apply Lie.ext
  have c' : G.alg.π.Chart (0 : G.pt (s.atStalk q)).val.support
      (fun i => z i (0 : G.pt (s.atStalk q)).val.support) := by
    rw [← zeroHom_val, Scheme.pt.support_pt, Scheme.pt.atStalk_support]; exact cq
  exact c'.bijective_tangentEval.injective (funext eq)


lemma raw_stalkLie_ptArrow {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
    (q : Sp R') (m : G.lieBundle.pb s.hom (Sp.map φ q)) (z : G.alg.X.Raw) :
    (G.stalkLie s' q (G.lieBundle.ptArrow φ h q m)).tan.raw z =
      (Sp.map φ).mapOs q ((G.stalkLie s (Sp.map φ q) m).tan.raw z) := by
  subst s'
  induction m using (G.lieBundle.isBC_unit s.hom (Sp.map φ q)).induction with
  | add m n hm hn =>
    rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add]
    simp [hm,hn]
  | smul a n =>
    rewrite [LinearMap.map_smulₛₗ, ModSh.ptArrow_unit, map_smul, map_smul,
      Lie.tan_smul, Lie.tan_smul, Scheme.Hom.Tangent.smul_raw,
      Scheme.Hom.Tangent.smul_raw]
    erw [raw_stalkLie_unit, raw_stalkLie_unit, map_mul]
    exact congrArg (fun b => (Sp.map φ).mapOs q a * b) (DFunLike.congr_fun
      ((Sp.map φ).comp_mapOs s.hom q) (G.readLie z (s.hom (Sp.map φ q)) n))

end OAI.NumberTheory.Transcendence.AGp
