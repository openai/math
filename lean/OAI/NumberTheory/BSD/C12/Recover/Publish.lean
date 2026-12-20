module

public import OAI.NumberTheory.BSD.C12.Recover.Display
public import OAI.NumberTheory.BSD.C12.Division.Window
import OAI.NumberTheory.BSD.AG.Stage.IsPi
import OAI.NumberTheory.BSD.AG.Stage.SubBasic
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Space.Over
import OAI.NumberTheory.BSD.AG.Widths.Sq
public import OAI.NumberTheory.BSD.C12.BLex.Pre
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.C06.XP.Pre
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C03.Slope.HN

/-!
# Putting displays on ordinary axes
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C12.Recover
open RankCircuits.EC (Geo)
open AG Division

variable (E : Geo) {a : ℕ}

namespace Core

theorem map_exists {X : Space} [Over Kalg X] (m : Hom X (Curve auxCurve))
    {i : Axis} (c : i.color = .M) (d : i.div = false) :
    ∃ α : Hom X (stage E Kalg true {i}), α.IsOver Kalg ∧
      (stage.row E Kalg.I true {i} .M i.row).comp α = m := by
  obtain ⟨_, _, t⟩ := i
  dsimp only at c d
  subst_vars
  let i : Axis := ⟨.M, false, t⟩
  let g := stage.axisCell E Kalg true i
  refine ⟨g.comp ((AG.base Kalg X).pair m), fun _ => rfl, ?_⟩
  change (stage.row E Kalg.I true {i} i.color i.row).comp _ = _
  rw [stage.row_axis, stage.coord, stage.coordQ_eq, Hom.comp_assoc, ← Hom.comp_assoc (stage.get ..),
    stage.get_comp_axisCell]
  exact Hom.ext _ _ fun x => cell.evalQ_one_false (m x)

variable {C : ShaFiniteness.Stage} [C.Full] [C.Tensor] (c : Core C a)

def put (p : Slot a false) : Hom c.S.X (widthChart E {p.i}).X :=
  (map_exists E (c.marks p.j) p.ci p.hi).choose

theorem put_over (p : Slot a false) : (c.put E p).IsOver Kalg :=
  (map_exists E (c.marks p.j) p.ci p.hi).choose_spec.1

theorem put_row (p : Slot a false) :
    (stage.row E Kalg.I true {p.i} .M p.i.row).comp (c.put E p) = c.marks p.j :=
  (map_exists E (c.marks p.j) p.ci p.hi).choose_spec.2

theorem pull (p : Slot a false) (k : ℤ) :
    (k • testLine E {p.i} p.i.row).pull (c.put E p) = k • c.axis p.j := by
  rw [Line.zsmul_pull, axis, ← c.put_row E p]
  rfl

abbrev slots (p p' : Slot a false) : Scope := {p.i} ∪ {p'.i}

theorem parts {p p' : Slot a false} (hne : p.i ≠ p'.i) :
    FParts₂ {p.i} {p'.i} (slots p p') :=
  ⟨by simpa using hne, rfl⟩

theorem put_comp (p : Slot a false) {J : Scope} (x : AG.Hom c.T.X c.S.X)
    {w : AG.Hom c.T.X (widthChart E J).X}
    (h : (stage.resize E Kalg true J {p.i}).comp w = (c.put E p).comp x) :
    (stage.row E Kalg.I true J .M p.i.row).comp w = (c.marks p.j).comp x := by
  have hs : p.i.row.support ⊆ {p.i} := p.i.support_row.subset
  rw [← stage.row_comp_resize hs, Hom.comp_assoc, h, ← Hom.comp_assoc, put_row]

theorem row_ok (p : Slot a false) : AGRow true .M p.i.row :=
  p.ci ▸ p.i.agRow

theorem pair_map {p p' : Slot a false} (hne : p.i ≠ p'.i) :
    let J := slots p p'
    ∃ w : AG.Hom c.T.X (widthChart E J).X,
      (stage.resize E Kalg true J {p.i}).comp w = (c.put E p).comp c.p ∧
      (stage.resize E Kalg true J {p'.i}).comp w = (c.put E p').comp c.q ∧
      (testLine E J (p.i.row + p'.i.row)).pull w = c.axis₂ p.j p'.j := by
  intro J
  let : ∀ i, Over Kalg (Bool.rec c.S.X c.S.X i) := Bool.rec c.overS c.overS
  have hp : c.p.IsOver Kalg := c.geometry.kunneth.over false
  have hq : c.q.IsOver Kalg := c.geometry.kunneth.over true
  obtain ⟨w, ⟨-, h, h'⟩, -⟩ := ((parts hne).isProd E Kalg true).lifts _ _
    ((c.put_over E p).comp hp) ((c.put_over E p').comp hq)
  refine ⟨w, h, h', ?_⟩
  change ((Curve.θ auxCurve).pull (stage.row E Kalg.I true (slots p p') .M _)).pull _ = _
  rw [← Line.pull_comp, stage.row_add (row_ok p) (row_ok p'), Hom.add_comp,
    c.put_comp E p _ h, c.put_comp E p' _ h']
  rfl

end Core

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}

/-- Dependencies on the Full and Box APIs. -/
public structure PublishOK (s : D.Screen I) : Prop where
  pre {S T : LexChart} {f : Facet} (L : s.Full S f) (x : Hom S.X T.X) :
    ∃ L' : s.Full T f, ∀ z, Nonempty ((L'.eval z).Iso ((L.eval z).pull T x))
  box {J K R : Scope} (h : FParts₂ J K R)
    {F : BLex (widthChart E J) s.B}
    {F' : BLex (widthChart E K) s.B}
    {H : BLex (widthChart E R) s.B}
    (xp : BLex.IsBox₂ F F' H) :
    Nonempty ((F.box R F').Iso H)

namespace Display
open Core C11

variable {c : Core s.B.G a} {v : Roster a} {ε : ℝ}
  (d : Display s c v ε) (h : PublishOK E s)

private def program (p : Slot a false) : Program := ⟨p.f, p.r, p.hr⟩

private abbrev target (p : Slot a false) (z : p.f.Zs I G) :=
  ((d.gen (program p)).eval z).pull (widthChart E {p.i}) (c.put E p)

lemma pull_sec {A : AC} {S T : LexChart} (F : BLex S A) (g : Hom S.X T.X) (L : Line T.X) :
    (F.pull T g).sec L = F.sec (L.pull g) :=
  rfl

variable {E}

lemma line' (p : Slot a false) (z) {F} (e : BLex.Iso F (d.target E p z)) : F.IsLine s.k :=
  have t := d.line (program p) z
  { linear := e.symm.over.isLinear (t.linear.pull (c.put_over E p))
    exact := e.symm.exact (t.exact.pull _ _)
    rank := e.base.rank_eq.trans t.rank
    neutral := e.base.neutral_iff.mpr t.neutral }

lemma slope_target (p : Slot a false) (z) (k : ℤ) :
    let B := (d.target E p z).sec (k • testLine E {p.i} p.i.row)
    let m := k * ‖p.vec v (z.lim s.u)‖^2
    let δ := ε * |(k : ℝ)| * ‖p.q (z.lim s.u)‖^2
    B.SlopesLE (m + δ) ∧ B.SlopesGE (m - δ) := by
  rw [target, pull_sec, Core.pull]
  exact d.slopes (program p) z p.j k

include h

lemma pair' (p p' : Slot a false) (hne : p.i ≠ p'.i) (z z') {F F'}
    (e : BLex.Iso F (d.target E p z)) (e' : BLex.Iso F' (d.target E p' z')) :
    let J := slots p p'
    |((F.box J F').sec (testLine E J (p.i.row + p'.i.row))).mass -
        ‖p.vec v (z.lim s.u) + p'.vec v (z'.lim s.u)‖^2| ≤
      ε * (‖p.q (z.lim s.u)‖ + ‖p'.q (z'.lim s.u)‖)^2 := by
  intro J
  obtain ⟨w, hw, hw', hwθ⟩ := c.pair_map E hne
  obtain ⟨H, ⟨x⟩, hx⟩ := d.pair (program p) (program p') z z'
  let y : BLex.IsBox₂ (d.target E p z) (d.target E p' z') (H.pull (widthChart E J) w) :=
    .ofOver _ _ _ (x.over.pull _ _ _ _ _ _ _ _ hw hw')
  obtain ⟨i⟩ := h.box (parts hne) (y.congr e.symm e'.symm (.refl _))
  have mass (L) : ((F.box J F').sec L).mass = (H.sec (L.pull w)).mass :=
    (i.on L.vb).mass_eq
  rw [mass, hwθ]
  exact hx p.j p'.j

include d

public theorem publish : Nonempty (s.Window E v ε) := by
  choose g hg using show ∀ p : Slot a false, ∃ g : s.Full (widthChart E {p.i}) p.f,
      ∀ z, Nonempty ((g.eval z).Iso (d.target E p z)) from
    fun p => h.pre (d.gen (program p)) (c.put E p)
  refine ⟨⟨g, fun p z => d.line' p z (hg p z).some, ?_, ?_⟩⟩
  · intro p z k
    have i := (hg p z).some.on (k • testLine E {p.i} p.i.row).vb
    have hs := d.slope_target (E := E) p z k
    exact ⟨i.slopesLE_iff.mpr hs.1, i.slopesGE_iff.mpr hs.2⟩
  · exact fun p p' hne z z' => d.pair' h p p' hne z z' (hg p z).some (hg p' z').some

end Display
end OAI.NumberTheory.BSD.C12.Recover
