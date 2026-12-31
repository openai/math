module

public import OAI.AlgebraicGeometry.Langlands.Betti.Analytic
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Diamond
public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
public import OAI.AlgebraicGeometry.Langlands.Betti.L.Lens
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.GeoAPI

/-!
# Line classes and curvature
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space HTheory

/-- Classes computed by curvature of any potential. -/
def Lit (c : Z.Classes Bt.theory) : Prop :=
  ∀ {X : Over (spec ℂ)} (hx : SP X) (t : Lantern X) {θ ω}
    (h : Realizes t.p t.r θ ω),
    Form.cls ω ⟨h.degree', h.closed⟩ = c hx t.M.cls

namespace Lit
variable (C : An.Claims) {c : Z.Classes Bt.theory}
variable {d : ℕ} {X Y : Over (spec ℂ)}
include C
open scoped ComplexOrder

lemma point [CartierAPI] (G : GeoAPI ℂ) (A : AnalyticClaim) (L : Lit c)
    {x : basePt ℂ ⟶ X} {q : Y ⟶ X} {I} {s} (P : Z.PointChart d x q I s) :
    (Bt Y).pow (c P.cspU.toSP s.L.cls) d ≠ 0 := by
  have hx := SS.of_sp P.cspX.toSP
  have hy := SS.of_sp P.cspU.toSP
  have := An.t2 hx.scheme hx.sep
  have := C.nice hy
  have := An.compact P.cspU.proper
  have := C.pure hy.smooth (G.pure P.cspU P.dimU)
  obtain ⟨tr, h⟩ := A (An Y) d
  obtain ⟨t⟩ := Seed.spike G.toGeometry P
    (C.axes hx.smooth (G.pure P.cspX P.dimX) _)
  obtain ⟨_, _, ω, u⟩ := t.pair
  have ht : 0 < tr (-(ω ^ d)) := by
    obtain ⟨e, z, hz, hw⟩ := u.strict
    refine h.positive _ ?_ ⟨e, z, hz, ?_⟩
    · intro e z hz
      rw [Form.ev_neg, map_neg, neg_nonneg]
      exact u.nonpos _ _ hz
    · rwa [Form.ev_neg, map_neg, neg_pos]
  have eq := L P.cspU.toSP (lamp Y s) u.realizes
  rw [show s.L = (lamp Y s).M from rfl, ← eq, Form.pow_cls]
  intro w
  obtain ⟨a, ha⟩ := (Form.cls_eq_zero _).mp w
  rw [map_neg, ← ha, h.stokes, neg_zero] at ht
  exact lt_irrefl _ ht

lemma fs (L : Lit c) (hx : SP X) {n : ℕ}
    (g : X ⟶ proj ℂ n) (hg : ClosedImm g.left) :
    ∃ (ω : Form (An X)) (h : Form.Kaehler ω),
      Form.cls ω ⟨h.mem_grade, h.closed⟩ = c hx (Pic.pull g.left (projO ℂ n)) := by
  have r : Retraction := fun _ h _ => C.immerse h
  obtain ⟨_, ω, h, k⟩ := Projection.realizes g r hg hx.smooth
  exact ⟨ω, k, L hx _ h⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma real (L : Lit c) (m : Z.Measure c) (hx : SP X) (l : Pic X.left) :
    Bt.cc X 2 (c hx l) = c hx l := by
  let c' : Z.Classes Bt.theory := fun {X} h => (Bt.cc X 2).toAddMonoidHom.comp (c h)
  refine m.unique c' ?_ ?_ hx l
  · intro X Y hx hy g l
    exact (Form.pullH_ccH (An.holo g) (c hy l)).trans
      (congrArg (Bt.cc X 2) (m.natural hx hy g l))
  · obtain ⟨ω, h, e⟩ := L.fs C m.sp (𝟙 _) (ClosedImm.of_isIso _)
    rw [Over.id_left, Pic.pull_id] at e
    change Form.ccH _ 2 (c _ _) = _
    rw [← e, Form.ccH_cls]
    exact Form.cls_congr h.real

end Lit
end OAI.AlgebraicGeometry.Langlands.Betti.L
