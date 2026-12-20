module

public import OAI.NumberTheory.BSD.C14.Detect.Packer
public import OAI.NumberTheory.BSD.C14.Detect.Hatch
public import OAI.NumberTheory.BSD.C14.Detect.Quote
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Graph test for mixed packets

We instantiate the plane stroke calculus (`Hatch`) in the mixed system,
deducing graph interpolation.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR Mixed FMat Horiz
open scoped HeckeWeil.AR.DualLen

/-- Restrict the test to a smaller group of sites. -/
public theorem GraphTest.pull {Y V H Γ Γ' : Type*}
    [RankLat Y] [RankLat V] [RankLat H] [AddCommGroup Γ] [AddCommGroup Γ']
    {s : Sizes} {r : Rect Y V H}
    {J : Γ → Y} {Q : Γ → V} (φ : Γ' →+ Γ) {t p : Γ'} {U : Y}
    (h : GraphTest s r J Q (φ t) (φ p) U) :
    GraphTest s r (fun u => J (φ u)) (fun u => Q (φ u)) t p U := by
  obtain ⟨g,span,ov,ok⟩ := h
  exact ⟨g, span, ov, fun k hk u => by
    dsimp only
    rw [map_add, map_zsmul, map_add]
    exact ok k hk _⟩

variable {X : Case} {S : ArithSys} {F : Mixed.Bank X S}

namespace Plane
variable {P : Plane} {s : Shape}

private lemma wall_tor (P : Plane) {z : Scope} (h : WallRow z .E P.y.row) :
    WallRow z .E P.tor := by
  rw [tor, ← natCast_zsmul]
  exact h.zsmul (by exact_mod_cast P.s.M_pos.ne')

namespace OnPlane
variable (h : P.OnPlane s)
include h

private lemma wall (a : Stroke) : WallRow s.z .E (P.row a) := by
  have y := WallRow.axis_uniform h.y_mem h.unif_z
  have v := WallRow.axis_uniform h.v_mem h.unif_z
  rcases a with ⟨e, _⟩
  cases e with
  | Y => exact y
  | V => exact v
  | T => exact P.wall_tor y
  | line k =>
      change WallRow _ _ (P.v.row - k • P.y.row)
      by_cases hk : k = 0
      · rwa [hk, zero_smul, sub_zero]
      apply v.sub (y.zsmul hk)
      intro eq
      have := congrArg (· P.v) eq
      simp [Axis.row_apply, P.ne.symm] at this

private lemma costZ (a : Stroke) : GoodWidthIn s.z (P.cost a) :=
  (h.wall a).smul h.unif_z.2 _

private lemma step (a : Stroke) :
    (P.dec s a).Step s (a.d • outer (P.row a)) :=
  .dec h.toValid (h.costZ a)

private lemma lower (a : Stroke) : P.OnPlane (P.dec s a) :=
  h.dec (h.costZ a)

end OnPlane

variable [MulAPI] [TorsAPI]

private def hatch (P : Plane) (p : Port F) : P.Hatch (fun s => (F.obj s).fiber) where
  j s a := F.J s (P.row a) a.p a.d
  f s a := F.short (P.dec s a) s (P.row a) a.p a.d
  ker h a := by
    rw [p.rat h.toValid (h.wall a), F.dker_short (h.step a) a.pos.le]
  comm {s} h a b := by
    have aa : (P.dec (P.dec s a) b).Step (P.dec s b) (a.d • outer (P.row a)) :=
      (h.step a).unshift ((h.costZ b).mono s.sub_z)
    have bb := (h.lower a).step b
    rw [p.rat (h.lower a).toValid ((h.lower a).wall b),
        p.rat (h.lower b).toValid ((h.lower b).wall a),
        ← F.dker_short bb b.pos.le, ← F.dker_short aa a.pos.le,
        ← Hom.comp_dker, ← Hom.comp_dker]
    congr 1
    exact F.short_comm bb (h.step b) aa (h.step a) (h.wall b) (h.wall a) b.pos.le a.pos.le
  add h a b c hb hc gb gc total := by
    have vb : P.row b = P.row a := by rw [row, row, hb]
    have vc : P.row c = P.row a := by rw [row, row, hc]
    rw [p.rat (h.lower a).toValid ((h.lower a).wall b),
      p.rat h.toValid (h.wall c), vb, gb, vc, gc, ← total, add_comm a.d b.d]
    exact F.dcomap_short_j (h.step a) (h.wall a) a.pos.le b.pos.le
  triangle h a b c m n total row site pair :=
    p.triangle h.toValid m n (h.wall a) (h.wall b) (h.wall c) row site a.pos b.pos total pair

variable [SplitAPI]

/-- The graph test on a split plane of two unary widths.
We only need each unary packet family has the panel law. -/
public theorem Loft.graphTest {Y V : Shape} {w : ℚ} (L : P.Loft Y V s w)
    (p : Port F)
    (y : Panel (F.obj Y).DCut Dyad) (wy : y.width = P.s.wide w)
    (v : Panel (F.obj V).DCut Dyad) (wv : v.width = P.s.f)
    (py : y.pkt = F.J Y P.y.row)
    (pv : v.pkt = F.J V P.v.row) (t z : Dyad) :
    GraphTest P.s (via (F.splitIso L.join).fiber)
      (fun u => F.J Y P.y.row u P.s.h)
      (fun u => F.J V P.v.row u (2*P.s.h))
      t z (F.J Y P.tor (-(P.s.M • t)) P.s.r) := by
  have hy : WallRow Y.z .E P.y.row :=
    .axis_uniform (by rw [L.fst.axis]; simp) L.join.left.unif_z
  have hv : WallRow V.z .E P.v.row :=
    .axis_uniform (by rw [L.snd.axis]; simp) L.join.right.unif_z
  have cols {A B : Shape} (h : A.Join V B) :
      (P.hatch p).Columns v (via (F.splitIso h).fiber) := by
    intro u d _
    rw [pv]
    exact p.right h hv u d
  have eq : 2*(P.s.h:ℝ) = ↑(2*P.s.h) := by push_cast; rfl
  simp_rw [eq, ← py, ← pv]
  refine (P.hatch p).test L _ y wy v wv ?_ (cols L.join) t z _ ?_ (cols (L.knot t))
  · intro u d _
    rw [py]
    exact p.left L.join hy u d
  · exact p.left L.join (P.wall_tor hy) _ _

end Plane
end OAI.NumberTheory.BSD.C14.Detect
