module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Inking
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Link

/-!
# Restricting and transporting Collage evaluations

`push` just lifts templates to the bigger geometry (direction
opposite restriction of evaluations). This commutes definitionally
even with `peel`: lifting along the repeated pin map and then
adding spectator slots is the same as first adding the spectator
and then lifting. Then `ink` evaluates and applies the environment
(link) cut map.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace Prog

open Map.Link
variable {s : Kit} {Ω : Samples} {g : Prog s Ω} {q : SiteGeo Ω}
  (u : PinEmb g.geo.P q.P) {C C' J : Type} [Fintype C] [Fintype C'] [Fintype J]
  {Y : s.N.Ob}

def push (T : g.Tpl C Y) : (g.atGeo q).Tpl C Y :=
  T.lift (u.repeat C)

theorem push_bot : push u (⊥ : g.Tpl C Y) = ⊥ := rfl
theorem push_top : push u (⊤ : g.Tpl C Y) = ⊤ := rfl
theorem push_sup (T U : g.Tpl C Y) : push u (T ⊔ U) = push u T ⊔ push u U := rfl
theorem push_inf (T U : g.Tpl C Y) : push u (T ⊓ U) = push u T ⊓ push u U := rfl

theorem push_exterior (X) :
    push u (g.exterior C Y X) = (g.atGeo q).exterior C Y X := rfl
theorem push_image (Z f) (T : g.Tpl C Y) :
    push u (g.image Z f T) = (g.atGeo q).image Z f (push u T) := rfl
theorem push_preimage (Z f) (T : g.Tpl C Y) :
    push u (g.preimage Z f T) = (g.atGeo q).preimage Z f (push u T) := rfl

theorem push_amp (Z) (T : g.Tpl C Y) :
    push u (g.amp Z T) = (g.atGeo q).amp Z (push u T) := rfl
theorem push_rename (e : C ≃ J) (T : g.Tpl C Y) :
    push u (g.rename e T) = (g.atGeo q).rename e (push u T) := rfl
theorem push_peel (e : C ⊕ C' ≃ J) (Z) (T : g.Tpl C Y) :
    push u (g.peel e Z T) = (g.atGeo q).peel e Z (push u T) := rfl

variable [Nonempty C]
    {α : Type} [Fintype α] {A : Islands (g.atGeo q) α}
    {d : Collage A} (hd : d.Natural)
    {G : Sheet} [G.Tensor] [G.Rectangle]
    {Φ : s.N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym]
    (m : Φ.Link) (hm : m.src = A.M)

theorem ink_at (y : Φ.Link) (T : g.Tpl C y.src) :
    (g.ink u d m).atWord C y T = (m.env C y).cut (d.eval (push u T)) := by
  dsimp only [ink]
  rw [dite_eq_left (inferInstance : Nonempty C)]
  rfl

include hd hm

theorem pushed_le (y : Φ.Link) (T : g.Tpl C y.src) :
    d.eval (push u T) ≤ (m.env C y).src.full := by
  rw [src_env, hm, ← hd.eval_top, ← inf_eq_left, ← hd.eval_inf, inf_top_eq]

public theorem ink_natural : (g.ink u d m).Natural m.tgt where
  bot C _ _ y := by rw [ink_at, push_bot, hd.eval_bot, cut_bot]
  top C _ _ y := by rwₒ [ink_at, push_top, hd.eval_top, cut_full_of, tgt_env]

  sup y T U := by rw [ink_at, push_sup, hd.eval_sup, cut_sup, ink_at, ink_at]
  inf y T U := by rw [ink_at, push_inf, hd.eval_inf, cut_inf, ink_at, ink_at]
  exterior C _ _ y _ h := by
    rwₒ [ink_at, push_exterior, hd.eval_exterior _ h, env, cut_mul, cut_full_of, tgt_ten]
  image {C} _ _ y z _ h T := by
    rwₒ [ink_at, push_image, hd.eval_image h, ← hm, cut_map (m.env C y), arr_withCoeff, ink_at]
  preimage {C} _ _ y z _ h T := by
    rwₒ [ink_at, push_preimage, hd.eval_preimage h, ← hm, cut_comap _ (m.env C z),
      arr_withCoeff, ink_at]
  amp y z T := by
    rw [ink_at]
    dsimp only [src_mul]
    rwₒ [push_amp, hd.eval_amp, env_mul, cut_mul _ _ (pushed_le u hd m hm y T),
      cut_full, ink_at]
  rename {C _} _ _ _ _ r y T := by
    rwₒ [ink_at, push_rename, hd.eval_rename, ← hm, cut_comap _ (m.env C y), arr_rename, ink_at]
  peel {C C' _} _ _ _ _ _ r y z T := by
    rw [ink_at]
    dsimp only [src_mul]
    rwₒ [push_peel, hd.eval_peel, ← hm,
      cut_comap _ (m.env C y * m.env C' z), arr_peel,
      cut_mul _ _ (pushed_le u hd m hm y T), cut_full_of, tgt_env, ink_at]
