module

public import OAI.NumberTheory.BSD.C06.Decor.Width
import OAI.NumberTheory.BSD.C06.Decor.Coat
import OAI.NumberTheory.BSD.AG.Widths.Add

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AG

variable {A : AC}

namespace AC.Form

/-- If the first map in a generic short exact sequence is strict,
strictness of the second is equivalent to additivity of mass.
(This additivity alone should not be used to infer strictness of both.) -/
theorem Embeds.projects_iff_mass {X Y Z : A.G.Obj} {L : A.Form X} {M : A.Form Y}
    {N : A.Form Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hf : L.Embeds M f) (hg : M.Integral N g) (h : f.Short g) :
    M.Projects N g ↔ L.mass + N.mass = M.mass := by
  have ht : N.deg ⊤ = ↑N.mass := N.bundle.deg_top
  have e : (M.deg g.ker + N.deg g.range = ↑M.mass) ↔ L.mass + N.mass = M.mass := by
    rw [← h.exact.range, ← hf.mass_eq, Obj.Hom.range_eq_top.mpr h.surjective, ht,
      ← WithBot.coe_add, WithBot.coe_eq_coe]
  exact ⟨fun h' => e.mp h'.strict.balance,
    fun h' => ⟨⟨hg,e.mpr h'⟩,h.surjective⟩⟩

end AC.Form

variable [DecorGridAPI]
variable {E : Geo} {J : Scope} {F G : LexMod (widthChart E J) A.G} {R : Set Width}

namespace BLex.Form

variable (m : Form A F) {W : Width} {i : Axis}

theorem embeds_stepCol (hW : GoodWidthIn J W) (hi : i ∈ J) :
    let y := m.eval (W + 2 • i.sq)
    (m.eval W).Embeds (y.prod y) (F.stepCol W i) :=
  (DecorGridAPI.facts F).embeds m hW hi

theorem projects_stepRow (hW : GoodWidthIn J W) (hi : i ∈ J) (ha : m.IsAcyclic W) :
    let y := m.eval (W + 2 • i.sq)
    (y.prod y).Projects (m.eval (W + 2 • i.sq + 2 • i.sq)) (F.stepRow W i) :=
  (DecorGridAPI.facts F).projects hW hi ha

theorem projects_stepRow_iff_mass (hW : GoodWidthIn J W) (hi : i ∈ J)
    (ha : F.IsAcyclic W) :
    let y := m.eval (W + 2 • i.sq)
    let z := m.eval (W + 2 • i.sq + 2 • i.sq)
    (y.prod y).Projects z (F.stepRow W i) ↔ (m.eval W).mass + z.mass = 2 * y.mass := by
  dsimp only
  rw [(m.embeds_stepCol hW hi).projects_iff_mass (m.integral_stepRow ..)
    ((DecorGridAPI.facts F).short hW hi ha), AC.Form.mass_prod, two_mul]

theorem mass_step (hW : GoodWidthIn J W) (hi : i ∈ J) (ha : m.IsAcyclic W) :
    (m.eval W).mass + (m.eval (W + 2 • i.sq + 2 • i.sq)).mass =
      2 * (m.eval (W + 2 • i.sq)).mass :=
  (m.projects_stepRow_iff_mass hW hi ha.gen).mp (m.projects_stepRow hW hi ha)

theorem acyclic_grid (h : IsGrid J R) :
    (∀ W ∈ R, m.IsAcyclic W) ↔
    (∀ W ∈ R, ∀ i : Axis, i ∈ J →
      let y := m.eval (W + 2 • i.sq)
      (y.prod y).Projects (m.eval (W + 2 • i.sq + 2 • i.sq)) (F.stepRow W i)) :=
  ⟨fun ha W hW _ hi => m.projects_stepRow (h.valid hW) hi (ha W hW),
    (DecorGridAPI.facts F).acyclic m h⟩

theorem acyclic_grid_mass (h : IsGrid J R) :
    (∀ W ∈ R, m.IsAcyclic W) ↔
    (∀ W ∈ R, F.IsAcyclic W) ∧
    (∀ W ∈ R, ∀ i : Axis, i ∈ J →
      (m.eval W).mass + (m.eval (W + 2 • i.sq + 2 • i.sq)).mass =
        2 * (m.eval (W + 2 • i.sq)).mass) :=
  ⟨fun ha => ⟨fun W hw => (ha W hw).gen, fun W hw _ hi =>
    m.mass_step (h.valid hw) hi (ha W hw)⟩, fun g =>
    (m.acyclic_grid h).mpr fun W hw i hi =>
      (m.projects_stepRow_iff_mass (h.valid hw) hi (g.1 W hw)).mpr (g.2 W hw i hi)⟩

theorem exact_grid (h : IsGrid J R)
    (back : ∀ W ∈ R, ∀ i : Axis, i ∈ J → W - 2 • i.sq ∈ R) :
    m.Exact ↔ ∀ W ∈ R, m.IsAcyclic W :=
  ⟨fun he _ _ => he _, (DecorGridAPI.facts F).exact_grid m h back⟩

variable (F)

theorem exists_of_grid (h : IsGrid J R) (x : ∀ W ∈ R, A.Form (F.eval W))
    (hact : ∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Integral (x V hV) (F.act U V s))
    (hcol : ∀ W hW (i : Axis) (hi : i ∈ J),
      let y := x _ (h.step hW hi)
      (x W hW).IsStrict (y.prod y) (F.stepCol W i)) :
    ∃ m : Form A F, ∀ W hW, m.eval W = x W hW :=
  (DecorGridAPI.facts F).extend h x hact hcol

/-- Exact form constructor on all valid widths, using strictness on
pencil columns and additivity of mass. -/
theorem exists_exact_of_grid (hF : F.Exact)
    (x : ∀ W, GoodWidthIn J W → A.Form (F.eval W))
    (hact : ∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Integral (x V hV) (F.act U V s))
    (hstep : ∀ W (hW : GoodWidthIn J W) (i : Axis) (hi : i ∈ J),
      let hV := (IsGrid.all J).step hW hi
      let y := x _ hV
      let z := x _ ((IsGrid.all J).step hV hi)
      (x W hW).IsStrict (y.prod y) (F.stepCol W i) ∧
      (x W hW).mass + z.mass = 2 * y.mass) :
    ∃ m : Form A F, m.Exact ∧ ∀ W hW, m.eval W = x W hW := by
  have h := IsGrid.all J
  obtain ⟨m,hm⟩ := exists_of_grid F h x hact (fun W hW i hi => (hstep W hW i hi).1)
  refine ⟨m, (m.exact_grid h (fun _ hw _ hi => GoodWidthIn.sub hw (.step hi))).mpr
    ((m.acyclic_grid_mass h).mpr ⟨fun _ _ => hF _, ?_⟩), hm⟩
  intro W hW i hi
  rw [hm _ hW, hm _ (h.step hW hi), hm _ (h.step (h.step hW hi) hi)]
  exact (hstep W hW i hi).2

end BLex.Form

namespace BLex.Form

variable {m m' : Form A F} {n : Form A G}

theorem integral_iff_grid {t : F.Hom G} (h : IsGrid J R) :
    m.Integral n t ↔ ∀ W ∈ R, (m.eval W).Integral (n.eval W) (t.eval W) :=
  (integral_iff_cogen (DecorGridAPI.cogen E h)).trans Subtype.forall

theorem le_iff_grid (h : IsGrid J R) :
    m ≤ m' ↔ ∀ W ∈ R, m.eval W ≤ m'.eval W :=
  integral_iff_grid (t := F.id) h

theorem ext_grid (h : IsGrid J R) (he : ∀ W ∈ R, m.eval W = m'.eval W) : m = m' :=
  ext_cogen (DecorGridAPI.cogen E h) fun w => he w.val w.property

end BLex.Form

namespace AC.Decor

variable {D : A.Decor} [D.Lawful]

namespace Lift

variable {d d' : D.Lift F} {e : D.Lift G}

theorem allows_iff_grid {t : F.Hom G} (h : IsGrid J R) :
    d.Allows e t ↔ ∀ W ∈ R, (d.eval W).Allows (e.eval W) (t.eval W) :=
  (allows_iff_cogen (DecorGridAPI.cogen E h)).trans Subtype.forall

theorem le_iff_grid (h : IsGrid J R) :
    d ≤ d' ↔ ∀ W ∈ R, d.eval W ≤ d'.eval W :=
  allows_iff_grid (t := F.id) h

theorem ext_grid (h : IsGrid J R) (he : ∀ W ∈ R, d.eval W = d'.eval W) : d = d' :=
  ext_cogen (DecorGridAPI.cogen E h) fun w => he w.val w.property

end Lift

theorem Coat.exists_of_grid (m : BLex.Form A F)
    (h : IsGrid J R) (x : ∀ W ∈ R, D.Mark (F.eval W))
    (hx : ∀ W hW, (x W hW).form = m.eval W)
    (hact : ∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Allows (x V hV) (F.act U V s)) :
    ∃ c : D.Coat m, ∀ W hW ha, c.eval W ha = x W hW := by
  have claim := Coat.exists_of_cogen m (DecorGridAPI.cogen E h)
    (fun w => x w.val w.property) (fun w => hx w.val w.property)
    (by
      rintro ⟨U,hU⟩ ⟨V,hV⟩ f
      obtain ⟨s,hs,rfl⟩ := DecorGridAPI.marker (h.valid hU) (h.valid hV) f
      exact hact U V hU hV s hs)
  exact claim.imp fun _ hc W hW => hc ⟨W,hW⟩

theorem Lift.exists_of_grid_form {m : BLex.Form A F} (hm : m.Exact)
    (h : IsGrid J R) (x : ∀ W ∈ R, D.Mark (F.eval W))
    (hx : ∀ W hW, (x W hW).form = m.eval W)
    (hact : ∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Allows (x V hV) (F.act U V s)) :
    ∃ d : D.Lift F, d.form = m ∧ ∀ W hW, d.eval W = x W hW := by
  obtain ⟨c,hc⟩ := Coat.exists_of_grid m h x hx hact
  exact ⟨c.lift hm,c.form_lift hm, fun W hW => hc W hW _⟩

variable (F)

/-- Decorated lift on an exact grid. -/
theorem Lift.exists_of_grid (h : IsGrid J R)
    (back : ∀ W ∈ R, ∀ i : Axis, i ∈ J → W - 2 • i.sq ∈ R)
    (x : ∀ W ∈ R, D.Mark (F.eval W))
    (hact : ∀ U V hU hV s, s ∈ marks E (V - U) →
      (x U hU).Allows (x V hV) (F.act U V s))
    (hstep : ∀ W hW (i : Axis) (hi : i ∈ J),
      let y := (x _ (h.step hW hi)).form
      let z := (x _ (h.step (h.step hW hi) hi)).form
      (x W hW).form.IsStrict (y.prod y) (F.stepCol W i) ∧
      (y.prod y).Projects z (F.stepRow W i)) :
    ∃ d : D.Lift F, ∀ W hW, d.eval W = x W hW := by
  obtain ⟨m,hm⟩ := BLex.Form.exists_of_grid F h (fun W hW => (x W hW).form)
    (fun U V hU hV s hs => (hact U V hU hV s hs).integral)
    (fun W hW i hi => (hstep W hW i hi).1)
  have em : m.Exact := by
    rw [m.exact_grid h back, m.acyclic_grid h]
    intro W hW i hi
    dsimp only
    rw [hm _ (h.step hW hi), hm _ (h.step (h.step hW hi) hi)]
    exact (hstep W hW i hi).2
  obtain ⟨d,_,hd⟩ := Lift.exists_of_grid_form em h x (fun W hW => (hm W hW).symm) hact
  exact ⟨d,hd⟩

end AC.Decor
end OAI.NumberTheory.BSD
