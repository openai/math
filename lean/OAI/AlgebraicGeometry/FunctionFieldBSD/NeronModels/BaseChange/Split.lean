module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Local
import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.Assembly
/-!
# Density on a finite scheme
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.AGp

variable {Y : Scheme.{0}} (G : AGp Y)
  {R : Type} [CommRing R] [DiscreteTopology (Sp R)] (y : Y.pt R)

omit [DiscreteTopology (Sp R)] in
private lemma inj (Z : Scheme.{0}) :
    Injective (fun z : Z.pt R => z.atStalk) :=
  fun a b h => Scheme.pt.ext (Scheme.Hom.ext_ptOs _ _ fun i => by
    rw [a.pt_ptOs_eq,b.pt_ptOs_eq]; exact congrFun h i)

private lemma surj (Z : Scheme.{0}) :
    Surjective (fun z : Z.pt R => z.atStalk) := by
  intro t
  have all (i : Sp R) (s : (Sp R).Raw) : (Sp R).RegAt i s := by
    obtain ⟨v,h,e⟩ := (Sp R).exists_regAt (s i)
    exact h.congr (by simpa [nhds_discrete] using e)
  obtain ⟨g,hg⟩ := Scheme.assemble_ptOs t continuous_of_discreteTopology (fun i _ _ => all i _)
  exact ⟨⟨g⟩,funext fun i => ((Scheme.pt.pt_ptOs_eq ⟨g⟩ i).symm.trans (hg i))⟩

lemma card_pt_pi :
    Nat.card (G.pt y) = Nat.card (∀ i, G.pt (y.atStalk i)) := by
  let F (t : G.pt y) (i) := G.map (Sp.stalkPt i) (show y.map _ = y.atStalk i from rfl) t
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun a b h => ?_,fun t => ?_⟩)

  · exact pt.ext (inj _ (funext fun i => congrArg (fun x => x.val) (congrFun h i)))
  · obtain ⟨s,hs⟩ := surj _ (fun i => (t i).val)
    have e : G.alg.π.pt s = y := by
      refine inj _ (funext fun i => ?_)
      change (G.alg.π.pt s).map _ = _
      rw [← Scheme.pt.pt_map, show s.map _ = _ from congrFun hs i]
      exact (t i).property
    exact ⟨⟨s,e⟩,funext fun i => pt.ext (congrFun hs i)⟩

-- Analog of Flag.FitEuler.sections_discrete, using top sections
lemma _root_.OAI.NumberTheory.Transcendence.ModSh.pt_germ_discrete (M : Y.Mod) :
    Bijective (fun m : M.pt y => m.germ) := by
  refine ⟨fun _ _ h => ModSh.pt.ext (congrFun h),fun v => ?_⟩
  have hv : (M.pb y.hom).RegOn ((⊤ : (Sp R).Opens) : Set (Sp R)) v := by
    intro i _
    obtain ⟨t,h,e⟩ := (M.pb y.hom).exists_regAt (v i)
    exact h.congr (by simpa [nhds_discrete] using e)
  exact ⟨hv.sec,rfl⟩


lemma card_tan_pi [Smooth G.alg.π] :
    Nat.card (G.Tan y) = Nat.card (∀ i, G.Tan (y.atStalk i)) :=
  Nat.card_congr ((G.tanEquiv y).toEquiv.trans
    ((Equiv.ofBijective _ (G.lieBundle.pt_germ_discrete y)).trans
      (Equiv.piCongrRight (fun i => (G.stalkLie y i).toEquiv.trans
        (G.lieTan (y.atStalk i)).toEquiv))))

lemma density_split [Fintype (Sp R)] [Smooth G.alg.π] :
    G.density y = ∏ i, G.density (y.atStalk i) := by
  unfold density
  rw [card_pt_pi, card_tan_pi, Nat.card_pi, Nat.card_pi, Nat.cast_prod,
    Nat.cast_prod, Finset.prod_div_distrib]

end OAI.NumberTheory.Transcendence.AGp
