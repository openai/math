module

public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C06.LexCut.Short
import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict
import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C06.Decor.XPExtend
import OAI.NumberTheory.BSD.C06.Decor.IntegralCogen

/-!
# Decorating the cokernel of a pencil map

Works with a diagram coat compatible through rotations, without
any requirement of exactness on the whole module. At high
probes (jointly cogenerating, both acyclic on the input and acyclic
there after adding the pencil width), strict cokernels inherit
decorations. Pushing to a rotation preserves both the map and
its strictness; we still have a strict cokernel at these probes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C12.Change
open ShaFiniteness Stage AG AC Deck Screen

variable {S : LexChart} {A : AC}

/-- Strict SES on bundles expressed solely via forms and generic arrows. -/
private def Row {X Y Z : A.G.Obj} (L : A.Form X) (M : A.Form Y) (N : A.Form Z)
    (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) : Prop :=
  L.IsStrict M f ∧ M.IsStrict N g ∧ f.Short g

section
variable {F H J : BLex S A}

private theorem row_iff (f : F.Hom H) (q : H.Hom J) (U : S.Obj) :
    Row (F.form.obj U) (H.form.obj U) (J.form.obj U) (f.gen.app U) (q.gen.app U) ↔
      (f.over.app U).Short (q.over.app U) :=
  (and_congr (f.app U).form_strict_iff (and_congr (q.app U).form_strict_iff Iff.rfl)).trans
    ((f.app U).short_iff (q.app U)).symm

/-- Having such rows on a joint cogenerating set gives a short
exact sequence of modules; the right arrow is integral everywhere. -/
private theorem of_rows {K : Type} {B : K → S.Obj} (hb : LexMod.Cogen B)
    (f : F.Hom H) (q : H.gen.Hom J.gen)
    (hs : ∀ i, Row (F.form.obj (B i)) (H.form.obj (B i)) (J.form.obj (B i))
      (f.gen.app (B i)) (q.app (B i))) :
    ∃ p : H.Hom J, LexMod.Short f.over p.over := by
  have h : H.Integral J q := (H.form_integral ..).mp <|
    (BLex.Form.integral_iff_cogen hb).mpr fun i => (hs i).2.1.integral
  exact ⟨h.lift, LexMod.Short.of_cogen hb fun i => (row_iff f h.lift _).mp (hs i)⟩

end

private theorem row_rep {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {t : Facet}
    [s.Orbits t] {a : I → ℝ}
    {X Y Z : s.B.G.Obj} {f : X ⟶ₒ Y} {q : Y ⟶ₒ Z}
    {x : (s.decor t a).Mark X} {y : (s.decor t a).Mark Y} {w : (s.decor t a).Mark Z}
    (h : Row x.form y.form w.form f q) (hf : x.Allows y f) (hq : y.Allows w q)
    (z : t.Zs I G) :
    Row (x.rep.form z) (y.rep.form z) (w.rep.form z) f q := by
  rw [← s.push_form z, ← s.push_form z, ← s.push_form z]
  exact ⟨(s.push t a z).strict hf h.1, (s.push t a z).strict hq h.2.1, h.2.2⟩

private theorem row_lift {D : A.Decor} [D.Lawful] {F H J : LexMod S A.G}
    {K : Type} {B : K → S.Obj} (hb : LexMod.Cogen B)
    (x : ∀ i, D.Mark (F.obj (B i))) (y : ∀ i, D.Mark (H.obj (B i)))
    (hy : ∀ i j g, (y i).Allows (y j) (H.map (B i) (B j) g))
    {m : BLex.Form A J} (hm : m.Exact)
    (f : F.Hom H) (q : H.Hom J) (hf : ∀ i, (x i).Allows (y i) (f.app (B i)))
    (h : ∀ i, Row (x i).form (y i).form (m.obj (B i)) (f.app (B i)) (q.app (B i))) :
    ∃ d : D.Lift J, d.form = m ∧ ∀ i, (y i).Allows (d.obj (B i)) (q.app (B i)) :=
  Decor.Lift.exists_of_coker hb y hy q hm
    (fun i => ⟨(h i).2.1, (h i).2.2.surjective⟩)
    (fun i => ⟨_, x i, _, hf i, (h i).1, (h i).2.2.rexact⟩)

open RankCircuits.EC (Geo)

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {t : Facet}
variable [s.Orbits t] {a : I → ℝ} {E : Geo} {S₀ : Scope}
variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]

/-- A pencil cokernel extends to a full decorated module if the input
is compatibly decorated on acyclic values and at rotation 1 we have
a short exact sequence and exactness of the cokernel. -/
public theorem lift_shift
    {T : LexMod (widthChart E S₀) s.B.G}
    (m : t.Zs I G → BLex.Form s.B T)
    (c : (s.decor t a).Coat (m 1))
    (rep : ∀ z U h, (c.obj U h).rep.form z = (m z).obj U)
    {V : Width} (hv : GoodWidthIn S₀ V) {r : MarkVal} (hr : r ∈ marks E V)
    {J : BLex (widthChart E S₀) s.B}
    (p : ((m 1).toBLex.shift hv).Hom J)
    (hs : LexMod.Short ((m 1).toBLex.shiftMap hv hr).over p.over)
    (he : J.Exact)
    {K : Type} (W : K → Width)
    (hb : LexMod.Cogen (S := widthChart E S₀) fun i => .ofTag (W i))
    (h₁ : ∀ i, (m 1).toBLex.IsAcyclic (W i))
    (h₂ : ∀ i, (m 1).toBLex.IsAcyclic (W i + V)) :
    ∃ L : s.Full (widthChart E S₀) t, ∀ z,
      ∃ q : ((m z).toBLex.shift hv).Hom (L.eval z),
        LexMod.Short ((m z).toBLex.shiftMap hv hr).over q.over := by
  let B (i) : (widthChart E S₀).Obj := .ofTag (W i)
  let C (i) : (widthChart E S₀).Obj := .ofTag (W i + V)
  let x (i) := c.obj (B i) (h₁ i)
  let y (i) := c.obj (C i) (h₂ i)
  let f := T.shiftMap hv hr
  have hy : ∀ i j g, (y i).Allows (y j) ((T.shift hv).map (B i) (B j) g) := fun i j g =>
    c.map_allows (C i) (C j) (h₂ i) (h₂ j)
      (((WidthAffine.shift hv).pre E).map (B i) (B j) g)
  have hf (i) : (x i).Allows (y i) (f.app (B i)) := by
    have e : f.app (B i) = T.act (W i) (W i + V) r := T.shiftMap_eval hv hr (W i)
    rw [e]
    exact c.map_allows (B i) (C i) (h₁ i) (h₂ i) _
  have fm (z) (i) :
      ((m z).toBLex.shift hv).form.obj (B i) = (m z).obj (C i) :=
    congrArg (·.obj (C i)) (m z).toBLex_form
  have h (i) : Row (x i).form (y i).form (J.form.obj (B i)) (f.app (B i)) (p.gen.app (B i)) := by
    have h := (row_iff ((m 1).toBLex.shiftMap hv hr) p (B i)).mpr (hs.app (B i) (h₁ i))
    rw [fm, (m 1).toBLex_form] at h
    unfold x y
    rw [c.form_obj, c.form_obj]
    exact h
  obtain ⟨d, ed, hd⟩ := row_lift hb x y hy (J.form_exact.mpr he) f p.gen hf h
  refine ⟨⟨J.gen, a, d⟩, fun z => ?_⟩
  refine of_rows (J := d.view z) hb ((m z).toBLex.shiftMap hv hr) p.gen fun i => ?_
  rw [d.view_form, d.turn_obj, fm, (m z).toBLex_form]
  rw [← rep _ (B i) (h₁ i), ← rep _ (C i) (h₂ i)]
  rw [← ed] at h
  exact row_rep (x := x i) (y := y i) (w := d.obj _) (h i) (hf i) (hd i) z

end OAI.NumberTheory.BSD.C12.Change
