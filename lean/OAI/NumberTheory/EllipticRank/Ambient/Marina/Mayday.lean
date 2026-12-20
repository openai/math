module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Humming
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.DialPrice
public import OAI.NumberTheory.EllipticRank.FQ.Commands
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) {R S : z.feed.sig.Wire}

abbrev Both := z.feed.prodVoice (a := R) (b := S)
abbrev Call := z.feed.Cmd (a := R)
abbrev Valid := @FQ.Input.Valid z.feed R
abbrev Clear := @FQ.Input.Clear z.feed R

/-- Ready horn on a feed. -/
structure Cued (x : z.Pool R) (r : z.Horn R) : Prop extends z.Feed x where
  listen : z.feed.Clear x r

variable {r : z.Horn R}

abbrev flood (p : HPrime) (x : z.Pool R) := z.base.red₂ p (z.rc x)
abbrev mute (p : HPrime) (x : z.Pool R) (t : z.Call r) : z.H.Zone R :=
  z.press.mute (z.label z.v p) x t

@[internal] def meter (p : HPrime) (x : z.Pool R) (t : z.Call r) : ℝˢ :=
  ℙᵖ(P.fee x p t)

@[internal] def Bonus (p : HPrime) (x : z.Pool R) (t u : z.Call r) : Prop :=
  ℙᵖ(P.Bonus x p t u)

variable {x : z.Pool R} {t u : z.Call r}

lemma mute_le (p) (h : z.Cued x r) (ht : z.Valid t) :
    z.mute p x t ≤ z.flood p x :=
  z.press.mute_le _ h.listen ht

lemma mute_add (p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u) :
    z.mute p x (t+u) = z.mute p x t ⊓ z.mute p x u :=
  z.press.mute_add _ h.listen ht hu

lemma mute_tap (p) (h : z.Cued x r) (f : z.Via R S) :
    z.mute p x (z.feed.tap r f) = (z.flood p x).ker f :=
  z.press.mute_tap _ h.listen f

lemma flood_combine {y : z.Pool S} (p) (h : z.Feed x) (g : z.Feed y) :
    z.flood p (z.combine x y) = (z.flood p x).prod (z.flood p y) := by
  rw [flood,z.rc_combine h g]
  exact z.base.Q.red_prod ..

lemma Cued.combine {z : Run} {R S} {x : z.Pool R} {r} {y : z.Pool S} {s}
    (h : z.Cued x r) (g : z.Cued y s) : z.Cued (z.combine x y) (z.Both r s) :=
  ⟨h.toFeed.combine g.toFeed, z.press.clear_prod h.listen g.listen⟩

variable {p : HPrime}

/-- Main grouped price identity. -/
lemma muted_meter (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) :
    ((z.flood p x).dim - (z.mute p x t).dim).val =ₐ[z.G.v] z.meter p x t := by
  refine (z.press.mute_price ((z.label_mem _ _).mp hp) h.listen ht).symm.trans ?_
  refine z.listen _ (z.feed.meter_bounded _ _ _) ?_
  have b := h.toFeed.plain
  pstd with hp b
  intro w hw; exact P.meter hp b hw t

lemma bonus (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u)
    (a : z.Bonus p x t u) :
    z.mute p x t ≤ z.mute p x u := by
  have l : z.meter p x (t+u) ≤ z.meter p x t := by
    pstd with a; exact P.bonus_le a
  rw [← inf_eq_left,← z.mute_add p h ht hu]
  refine Zone.eq_of_le_of_dim_ge ((z.mute_add p h ht hu).le.trans inf_le_left) ?_
  rtrop only [l,z.muted_meter hp h ht,z.muted_meter hp h (ht.add hu)]

end Run

end OAI.NumberTheory.EllipticRank.Casting
