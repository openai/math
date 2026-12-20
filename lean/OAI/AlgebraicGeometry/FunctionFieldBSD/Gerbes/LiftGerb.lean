module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LiftRoot
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.RadCochain
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.LocalCycle

/-!
# Root lifting in gerbes

Across a universal homeomorphism, a root lift of a gerbe (in raw
2-cochains) automatically satisfies the cycle condition. Indeed
the defect is in μ_n and killed by pullback in cochain degree 3.
-/

noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD Mu GerbBridge

namespace AlgebraicGeometry.Scheme.Hom

variable [EtIntegralBC.{1}] {X Y : Scheme.{0}} (f : X ⟶ Y)
  [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
  {n : ℕ}

omit [EtIntegralBC.{1}] in
private lemma times_nsmul (i) (x : (U Y).E i) :
    (((times n Y).single 0).rg.f i) x = n • x := by
  change ((n • AbSh.Hom.id (units Y)).single _).rg.f i x = _
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, AbSh.Hom.single_add, CxSh.Hom.rg_add,
      AbSh.Hom.single_id,CxSh.Hom.rg_id,succ_nsmul, ← ih]; rfl

private lemma detect (hn : Good n Y) {i} (x : (U Y).E i)
    (h : n • x = 0) (k : (uPull f).f i x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := ((hn.shortExact.single 0).rg.exact i x).mp
    ((times_nsmul i x).trans h)
  have zm : ((muMap n f).single 0).rg.f i z = 0 := by
    apply ((hn.pull f).shortExact.single 0).rg.inj i
    rw [map_zero]
    have sq := congrArg (fun a => (AbSh.Arrow.single 0 a).rg) (incl_muMap n f)
    rw [AbSh.Arrow.single_comp,AbSh.Arrow.single_comp, CxSh.Arrow.rg_comp,
      CxSh.Arrow.rg_comp] at sq
    simp only [← AbSh.Hom.single_arrow,CxSh.Hom.rg_arrow] at sq
    exact (congrArg (fun a => a.f i z) sq).trans k
  suffices z = 0 by rw [this,map_zero]
  apply (EtSite.bijective_rg f ((muMap n f).single 0) rfl _ i).injective
  · rw [zm,map_zero]
  · exact fun p j =>
      ⟨Cx.single.map_f_injective 0 j _ (muMap_bijective hn f p).1,
       Cx.single.map_f_surjective 0 j _ (muMap_bijective hn f p).2⟩

public lemma reflect_isGerb (hn : IsUnit (n : Γ(Y, ⊤))) (g : Y.R2ˣ)
    (e : IsGerb (g ^ n))
    (h : IsGerb (Units.map f.r2.toMonoidHom g)) : IsGerb g := by
  obtain ⟨x,rfl⟩ := trace2_bijective.surjective g
  rw [← trace2_nsmul, ← cycle_iff, Cx.Cycle, map_nsmul] at e
  rw [← trace2_pull, ← cycle_iff, Cx.Cycle, Cx.Hom.comm] at h
  exact (cycle_iff _).mp (detect f hn _ e h)

/-- Includes (taking `g := 1`) lifting μ_n-gerbes. -/
public lemma gerbMap_lift_root (hn : IsUnit (n : Γ(Y, ⊤)))
    {g : Y.Gerb} {h : X.Gerb} (e : h ^ n = f.gerbMap g) :
    ∃ k : Y.Gerb, k ^ n = g ∧ f.gerbMap k = h := by
  obtain ⟨k,p,q⟩ := f.r2_lift_root hn (a := g.unit) (b := h.unit) (congrArg Gerb.unit e)
  have hk := f.reflect_isGerb hn k (p.symm ▸ g.isGerb) (q.symm ▸ h.isGerb)
  exact ⟨.mk k hk, Subtype.ext p, Subtype.ext q⟩

end AlgebraicGeometry.Scheme.Hom
