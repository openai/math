module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Pane
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Fleet
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor

/-!
# Providing sites

Split the pair leaves between the two letters. All nonempty
background edges between them are passive-passive. Use the pane
and Fleet results with the same dial and noise.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle
namespace Dial
variable (d : Dial) (s : Kit)

private def seat : Axes → Bool := Sum.elim id id

private abbrev Half (b : Bool) := {i : Leaves s.a // seat i.1 = b}

private abbrev picks (b : Bool) : Half s b ↪ Leaves s.a := .subtype _

private def panel (b : Bool) : Individuals (anc Unit) (Half s b) where
  ink := (picks s b).trans (d.pair s).ink
  bg := (d.pair s).bg.submatrix (picks s b)
  ind i :=
    { (d.pair s).ind i with ask := ((d.pair s).ind i).ask ∘ inset b }

private theorem sub (b : Bool) : (d.panel s b).Sub (d.pair s) (inset b) (picks s b) where
  ink _ := rfl
  bg _ _ := rfl
  ind i := by
    refine Ind.ext ?_ rfl rfl
    funext z
    change ((d.pair s).ind i).ask z = Function.extend (inset b) _ 0 z
    by_cases h : ∃ y, inset b y = z
    · obtain ⟨y,rfl⟩ := h
      exact ((inset b).injective.extend_apply ((d.panel s b).ind i).ask 0 y).symm
    · rw [Function.extend_apply' _ _ _ h]
      have ne : i.val.1 ≠ Sum.inl z.1 := by
        intro eqn
        have hs := i.property
        rw [eqn] at hs
        exact h ⟨((),z.2), Prod.ext hs.symm rfl⟩
      exact ite_eq_right (fun g => ne g.2)

private theorem covers :
    (d.panel s false).Covers (d.panel s true) (d.pair s)
      (inset false) (inset true) (picks s false) (picks s true) := by
  refine ⟨d.sub s _, d.sub s _, ?_, ?_⟩
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    change i = j at e
    subst j; exact Bool.false_ne_true (hi.symm.trans hj)
  · intro i
    cases h : seat i.1
    · exact .inl ⟨⟨i,h⟩,rfl⟩
    · exact .inr ⟨⟨i,h⟩,rfl⟩

private theorem passive {i j : Leaves s.a} (ne : seat i.1 ≠ seat j.1)
    (h : (d.pair s).bg i j ≠ 0) : ((d.pair s).ind i).Passive := by
  refine ⟨?_,rfl⟩
  funext z
  have hx : i.1 ≠ Sum.inl z.1 := by
    intro e
    apply h
    apply wind_zero
    rw [e] at ne ⊢
    revert ne
    cases j.1 with
    | inl b => exact fun g => (wish_zero g).1
    | inr b => exact fun g => (wish_zero g).2
  exact ite_eq_right (fun g => hx g.2)

private theorem panes [s.Law] [s.N.FullScale] (n : Noise) :
    ∃ (Z : s.N.Ob) (e : Z.rk = 1) (f : Sheet.Fat ((d.pair s).tray s) (Z.letter Bool 1)),
      0 < f.W.rk ∧ (Port.mk n Z e).r.Rect ((d.raw s).fat f) := by
  apply pane n (d.covers s)
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    change (d.pair s).bg i j ≠ 0 at h
    have ne : seat i.1 ≠ seat j.1 := by rw [hi,hj]; decide
    refine ⟨d.passive s ne h, d.passive s ne.symm ?_⟩
    intro e
    change (d.pair s).bg j i = 0 at e
    exact h (by rw [← C09.Edges.flip, e, star_zero])
  · rw [Individuals.tray, s.rk_tray _ (fun _ => rfl)]
    exact Finset.prod_pos (fun _ _ => d.width_pos s _)
end Dial

public theorem provideSites : SitesService where
  sites s _ _ _ _ _ _ := by
    intro δ hd
    have ha : (0 : ℝ) < s.a := by exact_mod_cast s.pos
    obtain ⟨n,d,h⟩ := hit_pair s (ε := δ / (4 * s.a)) (by positivity)
    obtain ⟨Z,e,f,hf,g⟩ := d.panes s n
    obtain ⟨q,hit⟩ := h f hf
    let fleet : Fleet s := {
      p := ⟨n,Z,e⟩
      T := (d.raw s).fat f
      η := d.η
      δ := δ
      q := q
      stead := Term.steady.fatten (d.raw_steady s) f
      pos := d.pos
      le := d.le_one
      accuracy := hd
      hit := hit
      rect := g
      rectK := (Port.mk n Z e).r.rect_erode g d.η }
    exact fleet.sites

end OAI.NumberTheory.BSD.RADCOM.C10.Isle
