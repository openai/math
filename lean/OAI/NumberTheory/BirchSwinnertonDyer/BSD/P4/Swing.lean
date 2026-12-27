module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Shelter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational

/-!
# Reading packet slots in a point window

`WX.Anchor` gives visibility of the scalar and primary dressings;
pole increase computes `Dress.res` and is rationally invertible,
with footprint support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {p : Packet}
namespace Rect.Backdrop

variable (D : Backdrop C)

theorem valid_pocket (τ : ℕ) (hp : Here C p.face) (a) : (D.pocket τ p 1 a).Valid :=
  TCell.Good.valid (TCell.good_of_exists (D.foot_block p hp) fun k =>
    let ⟨_,_,h⟩ := k.anchor τ
    ⟨_, h.addr_one (h.deck a), h.sound_one (h.deck a)⟩)

theorem valid_cuff (Y : Primary) (hp : Here C p.face) (c a) (τ : ℕ := Y.height) :
    (D.cuff Y p c a τ).Valid :=
  TCell.Good.valid (TCell.good_of_exists (D.foot_block p hp) fun k =>
    let ⟨_,_,h⟩ := k.anchor τ
    ⟨_, h.addr_plus (h.deck a) Y c, h.sound_voice (h.deck a) Y c⟩)

end Rect.Backdrop


open Log

namespace Rect

/-- The arrow is invertible, with support for both it and its inverse. -/
structure IsoOver {R : Type} [Ring R] {A B : Raw R} (f : A ⟶ B) (S : Subring R) : Prop where
  iso : IsIso f
  over : f.over S
  back' : letI := iso; (inv f).over S

namespace IsoOver

variable {R : Type} [Ring R] {A B : Raw R} {f : A ⟶ B} {S : Subring R}

theorem back [IsIso f] (h : IsoOver f S) : (inv f).over S := h.back'

theorem mk' (g : B ⟶ A) (lf : f ≫ g = 𝟙 _) (rt : g ≫ f = 𝟙 _)
    (hf : f.over S) (hg : g.over S) : IsoOver f S := by
  have i : IsIso f := ⟨g,lf,rt⟩
  refine ⟨i,hf,?_⟩
  rwa [IsIso.inv_eq_of_hom_inv_id lf]

theorem mono (h : IsoOver f S) {S'} (e : S ≤ S') : IsoOver f S' :=
  ⟨h.iso,fun i j => e (h.over i j),fun i j => e (h.back' i j)⟩

end IsoOver
end Rect


namespace WX

variable {W : WX C} {i : W.α}

namespace Box.SeesG

variable {X Y : Dress C} {g : Glass C.R}

/-- Invertibility over the available support, witnessed in a window. -/
theorem isoOver_send {x y : W.Box} (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    {f : x.secG g ⟶ y.secG g} (e : IsIso f) :
    IsoOver (hx.send hy f) (g.live (W.support i)) :=
  IsoOver.mk' (hy.send hx (inv f)) (by rw [←send_comp,IsIso.hom_inv_id,send_id])
    (by rw [←send_comp,IsIso.inv_hom_id,send_id]) (send_over _ _ _) (send_over _ _ _)

attribute [local irreducible] Γ

theorem send_raise {z : W.Tray} {d e}
    (hx : (z.box d).SeesG g i X) (hy : (z.box e).SeesG g i Y) (le : d ≤ e) :
    hx.send hy ((Γ (z.slotG g)).map (homOfLE le)) = g.push.map (X.res Y) := by
  have k : (z.box d).Refines (z.box e) := .of_subset rfl le (fun _ h => h)
  exact (congrArg (hx.send hy) (k.sendsG g).hom_eq_map).symm.trans
    (hx.send_resG hy k)

end Box.SeesG


namespace Anchor

variable {D : Backdrop C} {ps : List (Cut W.T)} {x : W.I}
variable (h : W.Anchor i D τ p ps x) (g : Glass C.R)
variable {d : W.T} {a b : Rect.Caps}
include h

theorem pocket (hd : W.Deck i D p a d) :
    ((W.shelf ps 1).box d).SeesG g i (D.pocket τ p 1 a) :=
  ((D.valid_pocket τ h.here a).sees _ h.covers (h.addr_one hd)).push g

theorem cuff (hd : W.Deck i D p a d) (Y : Primary) (c) :
    ((W.shelf ps (W.voice Y x c)).box d).SeesG g i (D.cuff Y p c a τ) :=
  ((D.valid_cuff Y h.here c a τ).sees _ h.covers (h.addr_plus hd Y _)).push g

attribute [local irreducible] Γ

theorem isoOver_raise (le : a ≤ b) {w : W.α → Wrd W.I} {X Y : Dress C}
    (s : ((W.shelf ps w).box (h.level a)).SeesG (.rat _) i X)
    (t : ((W.shelf ps w).box (h.level b)).SeesG (.rat _) i Y) :
    IsoOver (C.Q.map (X.res Y)) (C.R.paletteAQ.live (W.support i)) := by
  change IsoOver ((Glass.rat _).push.map _) ((Glass.rat _).live (W.support i))
  rw [← s.send_raise t (h.level_mono le)]
  exact s.isoOver_send t (h.iso_deck ⟨fun _ _ => rfl, fun i => by
      intro z; change _ - _ = 0; exact sub_self _⟩
    (h.deck a) (h.deck b) _ _)



end Anchor
end WX

namespace Rect.Backdrop

variable (D : Backdrop C) {a b : Rect.Caps}

theorem exists_anchor (τ : ℕ) (hp : Here C p.face) :
    ∃ (W : WX C) (i : W.α), W.support i = C.model.spread (D.foot p.face) ∧
      ∃ ps x, W.Anchor i D τ p ps x := by
  obtain ⟨W,i,h,e⟩ := (D.foot_block p hp).exists_exact
  exact ⟨_,_,e,h.anchor τ⟩

theorem isoOver_pocket (τ : ℕ) (hp : Here C p.face) (le : a ≤ b) :
    IsoOver (C.Q.map ((D.pocket τ p 1 a).res (D.pocket τ p 1 b))) (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,e,_,_,h⟩ := D.exists_anchor τ hp
  rw [Context.inBlockQ, ← e]
  exact h.isoOver_raise le (h.pocket _ (h.deck _)) (h.pocket _ (h.deck _))

theorem isoOver_cuff (Y : Primary) (hp : Here C p.face) (c) (le : a ≤ b) (τ : ℕ := Y.height) :
    IsoOver (C.Q.map ((D.cuff Y p c a τ).res (D.cuff Y p c b τ))) (C.inBlockQ (D.foot p.face)) := by
  obtain ⟨W,i,e,_,_,h⟩ := D.exists_anchor τ hp
  rw [Context.inBlockQ, ← e]
  exact h.isoOver_raise le (h.cuff _ (h.deck _) Y _) (h.cuff _ (h.deck _) Y _)

end Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
