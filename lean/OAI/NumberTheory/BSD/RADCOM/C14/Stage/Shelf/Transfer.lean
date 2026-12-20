module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Systems
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Specializes

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
open Sheet OAI.NumberTheory.ShaFiniteness Mix Translation Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

variable {W : Coh} [W.Here] [BackAPI] {p : Param} {Λ : Type}
         {B : W.C.Ob} {f : W.G.Arr}

open Ob Arr Cut Coh
namespace Transport

section
variable {H J : Hz W p Λ}

theorem on_back (d : Transport H J B f) :
    f.back :ₒ (W.H H.E * W.H B) ⟶ W.H J.E := by
  rw [← W.H_mul]
  exact d.spec.on.back

theorem back_iso (d : Transport H J B f) : f.back.Iso := (iso_back _).mpr d.spec.iso

theorem rank (d : Transport H J B f) : W.r J.E = W.r H.E * W.r B := by
  have e := d.back_iso.rk_eq
  rw [d.on_back.src, d.on_back.tgt, ← W.H_mul, rk_H, rk_H, W.r_mul] at e
  exact e.symm

end

variable {E : Curve} {H J : Hz W p E.dyadic}

omit [BackAPI] in
theorem part (d : Transport H J B f) (r) :
    (sectors p E J).part r = f.back.map ((sectors p E H).part r * (W.H B).full) :=
  (d.rect _ _).symm

theorem even (d : Transport H J B f) (z : (sectors p E H).Even)
    (j : J.Good) (reg : ∀ r, W.Regular J.E ((sectors p E J).part r)) :
    (sectors p E J).Even := by
  have size (r) : len ((sectors p E J).part r) =
      W.r J.E / Fintype.card (Labels E p) := by
    have u : (sectors p E H).part r ≤ (W.H H.E).full := z.le _
    rw [d.part, d.back_iso.mono.len_map, len_mul u le_rfl, len_full, rk_H, z.len,
        d.rank, div_mul_eq_mul_div]
    · rfl
    · rw [d.on_back.src]
      exact mul_le_full u le_rfl
  refine ⟨⟨j.reg.bundle, reg, Direct.of_sup ?_ ?_⟩, j.reg, size⟩
  · have sup : univ.sup (sectors p E H).part = (W.H H.E).full := z.direct.sup_eq
    rw [funext d.part, ← map_finset_sup, ← finset_sup_mul, sup, ← full_mul,
      map_full d.on_back.src, d.back_iso.epi.im, d.on_back.tgt]
    rfl
  · simp only [size, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rk_H]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact le_rfl

theorem here [BackLocal] (d : Transport H J B f) {pr : Nat.Primes}
    (z : (sectors p E H).Even) (here : (sectors p E H).Here (W.place pr))
    (ev : (sectors p E J).Even) : (sectors p E J).Here (W.place pr) := by
  let v := W.place pr
  have e : v.Extended := W.extended pr
  apply ev.here_of_span e
  intro h hh
  have y : W.BHost B (W.H B).full := ⟨d.aux, le_rfl⟩
  let MUL (X : W.C.Back.Cut) := X ⊛ v.bar h B (W.H B).full
  let g := (v.shadow h J.E (H.E * B) f).back
  have transfer {X} (x : W.BHost H.E X) :
      v.bar h J.E (f.back.map (X * (W.H B).full)) =
      g.map (MUL (v.bar h H.E X)) :=
    (d.spec.bar_back_map pr e hh _).trans
      (congrArg g.map (e.bar_mul hh x y))
  have gen (r) : (sectors p E J).bar v h r =
      g.map (MUL ((sectors p E H).bar v h r)) := by
    rw [Sector.bar, d.part]
    exact transfer (z.regular r).toBHost
  have full : f.back.map ((W.H H.E).full * (W.H B).full) = (W.H J.E).full := by
    rw [← full_mul, map_full d.on_back.src, d.back_iso.epi.im, d.on_back.tgt]
  have sup : univ.sup ((sectors p E H).bar v h) = (v.bred h H.E).full :=
    (here.bar_direct hh).sup_eq
  have hb : W.Bundle H.E := z.bundle
  have jb : W.Bundle J.E := ev.bundle
  change (v.bred h J.E).full ≤ _
  rw [← v.bar_full hh jb, ← full, transfer ⟨hb, le_rfl⟩,
      v.bar_full hh hb, ← sup,
      Finset.map_sup_below _ MUL (Cut.bot_rmul _)
        (fun _ _ a b => e.sup_rmul_bar hh hb a b y) sup.le,
      map_finset_sup, funext gen]

end Transport
end OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
