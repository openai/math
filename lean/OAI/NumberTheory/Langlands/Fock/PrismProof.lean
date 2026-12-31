module

public import OAI.NumberTheory.Langlands.Fock.HotelProof
public import OAI.NumberTheory.Langlands.Fock.Palette.GlassPrism
public import OAI.NumberTheory.Langlands.Fock.Ladder.Mix.PrismEcho

/-! Action on labels via weft, tint, and rigidity on display. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG LatticeModifications Probe _root_.CategoryTheory Filter

set_option backward.isDefEq.lazyProjDelta false

namespace Mural

variable {Q : DG.Graph} {α : Type} {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {s : Seal B.base} {E : Ac.{0}}
    {wire : Q.Obj → Q.Obj → Type} {u : Mural s wire}
    {w : Wallpaper E wire (Tick d)}
    {m} {f : w.Move m} {i : AF E C.triCat.ac} {ink : Ink s w i}
    {A : Reel E s.S.triCat} {e : Notice s f A}

lemma prism_ray
    {W : Weft (enter i) m}
    {M : Bia C (cat ℚ d C) (cat ℚ d C)}
    (mix : (ladder d C).Mix W.prod M)
    {c : (ladder d C).Marks (enter i) (u.palette.push (display s)) w}
    (mark : ∀ v t, c.ink v t = cord (ink v t))
    {q : (u.palette.push (display s)).Tint (enter i) f M}
    (good : c.Good W q)
    (r : Palette.Ray q e) :
    Nonempty (Prism ink e) := by
  refine ⟨fun x {t _ X} l =>
    mix.card (U := (display s).ob X) (t := t) x l ≫
      (Probe.eval ℚ d C t).map (r.app x X).hom, ?_, ?_, ?_⟩
  · intro x t y X l hl
    dsimp only
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (mix.card_iso hl)
      ((Probe.eval ℚ d C t).mapIso (r.app x X)).isIso_hom
  · intro t x x' y y' X X' a b g l l' through
    have card : (i.map (m.map a b)).untri ≫
        mix.card (U := (display s).ob X') (t := t) x' l' =
        mix.card (U := (display s).ob X) (t := t) x l ≫ (Probe.eval ℚ d C t).map
          (M.map ((enter i).map a.cat) ((display s).h.map g)) :=
      mix.card_nat a b ((display s).h.map g) through
    dsimp only
    rw [← Category.assoc, card, Category.assoc, Category.assoc]
    exact congrArg (mix.card (t := t) (U := (display s).ob X) x l ≫ ·)
      ((r.natural a g).map (Probe.eval ℚ d C t)).eq
  · intro x a
    filter_upwards [good x a] with t h
    have cmp : (i.map (f.cmp x a t)).untri ≫ ink (f.dest x a) t =
        mix.card (U := (display s).ob (s.gen.ob a)) (t := t) x (ink a t) ≫
          (Probe.eval ℚ d C t).map (q.hue x a).hom := by
      apply mix.card_cmp (u := (q.hue x a).hom)
      rw [Palette.Tint.hue, (q.link ..).iso_cord]
      rw [mark, mark] at h
      exact h
    rw [cmp, ← r.vertex, Functor.map_comp, ← Category.assoc]
    rfl

lemma prism_glass [Fintype α] [Abel E] [QLinear E] [PricingAPI]
    [FrontAPI] [SubLine.PatchAPI.{0}] [MoritaLaw]
    {r : Length E ℝ} {P : Val C} (v : Venue r P.1 i)
    {k} (g : u.Glass r P i k)
    (fit : u.FitsInk ink)
    (hr : ∀ x y, r (m x y) = r x * r y) (hf : f.Valid)
    (hA : u.Plays r f A) (he : u.Wired e) :
    Nonempty (Prism ink e) := by
  obtain ⟨W⟩ := v.weft m
  obtain ⟨c,hc⟩ := fit.marks
  obtain ⟨q,hq⟩ := c.tint (tests v.noNeg) (shaded d C W.prod) hf
  obtain ⟨z⟩ := q.ray k (g.slice (v.product W hr)) (hA.lifts.admits (g.mild hA.projects)) e (fun g a => he g a)
  exact prism_ray (shaded d C W.prod) hc hq z

end Mural

theorem prismLaw [PricingAPI] [ComparisonAPI] [FrontAPI]
    [SubLine.PatchAPI.{0}] [MoritaLaw] : PrismLaw where
  turn h P i v t _ fit _ hr _ hf _ hA _ he := by
    obtain ⟨_,g⟩ := Mural.glass (P := ⟨_,v.complete⟩) v h.covers h.spec h.narrow
      (Mural.tariff t)
    exact Mural.prism_glass v g fit hr hf hA he

end OAI.NumberTheory.Langlands.Fock
