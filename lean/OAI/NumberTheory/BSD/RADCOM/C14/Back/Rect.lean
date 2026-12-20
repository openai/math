module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-! The dual rectangle operation. In coherent categories the ordinary
rectangle is additive but need not preserve meets. On the dual, we
have a meet-preserving rectangle. On duals of abelian categories
with right exact tensor this amounts to ordinary subobject tensor,
but here the focus is its direct, lattice-formula behavior. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [BackAPI] [C.Tensor] [C.Rectangle]
variable {X Y Z : C.Ob} {A B : C.Back.Ob}
variable {U U' V V' W : C.Back.Cut}

theorem Ob.rmul_bot (X Y : C.Ob) (U) : X.rmul Y U ⊥ = ⊥ := by
  rw [rmul, orth_bot, sup_of_le_right (mul_le_mul' (orth_le ..) le_rfl),
    ← full_mul, perp_full]

theorem Ob.bot_rmul (X Y : C.Ob) (V) : X.rmul Y ⊥ V = ⊥ := by
  rw [rmul, orth_bot, sup_of_le_left (mul_le_mul' le_rfl (orth_le ..)),
    ← full_mul, perp_full]

namespace Cut

omit [BackAPI] in
@[simp] theorem bot_rmul (U : C.Back.Cut) : ⊥ ⊛ U = ⊥ := by rw [rmul, extend_bot]

omit [BackAPI] in
@[simp] theorem rmul_bot (U : C.Back.Cut) : U ⊛ ⊥ = ⊥ := by
  rw [rmul, extend]
  simp only [extend_bot, Finset.sup_bot]

private theorem left_zero (X : C.Ob) (V : C.Back.Cut) :
    extend (fun Y v => X.rmul Y.front ⊥ v) V = ⊥ := by
  simp only [extend, Ob.bot_rmul, Finset.sup_bot]

theorem rmul_le_iff : U ⊛ V ≤ W ↔ ∀ X Y : C.Ob, X.rmul Y U V ≤ W := by
  rw [rmul, extend_le _ (by exact fun _ => left_zero ..),
    Ob.back_surjective.forall]
  refine forall_congr' fun X => ?_
  rw [extend_le _ (by exact fun _ => Ob.rmul_bot ..), Ob.back_surjective.forall]
  refine forall_congr' fun Y => ?_
  simp only [Ob.front_back, Ob.rmul, orth_inf_full]

theorem rmul_mono (hu : U ≤ U') (hv : V ≤ V') : U ⊛ V ≤ U' ⊛ V' := by
  refine rmul_le_iff.mpr fun X Y => le_trans ?_ (rmul_le_iff.mp le_rfl X Y)
  exact (X * Y).perp_anti <| sup_le_sup
    (mul_le_mul' (X.orth_anti hu) le_rfl)
    (mul_le_mul' le_rfl (Y.orth_anti hv))

theorem rmul_eq (hu : U ≤ X.back.full) (hv : V ≤ Y.back.full) :
    U ⊛ V = (X*Y).perp (X.orth U * Y.full ⊔ X.full * Y.orth V) := by
  rw [rmul, extend_single _ (by exact fun _ => left_zero ..) hu,
    extend_single _ (by exact fun _ => Ob.rmul_bot ..) hv, Ob.front_back, Ob.front_back]
  rfl

theorem rmul_le_back (hu : U ≤ X.back.full) (hv : V ≤ Y.back.full) :
    U ⊛ V ≤ (X*Y).back.full := by
  rw [rmul_eq hu hv]
  exact perp_le ..

@[wt] theorem rmul_le_full (hu : U ≤ A.full) (hv : V ≤ B.full) :
    U ⊛ V ≤ (A*B).full := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  rw [← Ob.back_mul]
  exact rmul_le_back hu hv

end Cut

namespace Ob

theorem orth_rmul (hu : U ≤ X.back.full) (hv : V ≤ Y.back.full) :
    (X*Y).orth (U ⊛ V) = X.orth U * Y.full ⊔ X.full * Y.orth V := by
  rwₒ [rmul_eq hu hv, orth_perp]

theorem perp_cross {P Q} (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    (X*Y).perp (X.cross Y P Q) = X.perp P ⊛ Y.perp Q := by
  rw [cross, rmul_eq (X.perp_le _) (Y.perp_le _), orth_perp hp, orth_perp hq]

theorem perp_mul_full {P} (hp : P ≤ X.full) (Y : C.Ob) :
    (X*Y).perp (P * Y.full) = X.perp P ⊛ Y.back.full := by
  simpa only [cross, mul_bot_cut, sup_bot_eq, perp_bot] using
    perp_cross hp (Y := Y) bot_le

theorem perp_full_mul (X : C.Ob) {Q} (hq : Q ≤ Y.full) :
    (X*Y).perp (X.full * Q) = X.back.full ⊛ Y.perp Q := by
  simpa only [cross, bot_mul_cut, bot_sup_eq, perp_bot] using
    perp_cross (X := X) bot_le hq

theorem orth_rmul_full (hu : U ≤ X.back.full) (Y : C.Ob) :
    (X*Y).orth (U ⊛ Y.back.full) = X.orth U * Y.full := by
  rw [orth_rmul hu le_rfl, orth_full, mul_bot_cut, sup_bot_eq]

theorem orth_full_rmul (X : C.Ob) (hv : V ≤ Y.back.full) :
    (X*Y).orth (X.back.full ⊛ V) = X.full * Y.orth V := by
  rw [orth_rmul le_rfl hv, orth_full, bot_mul_cut, bot_sup_eq]

theorem full_rmul_full (A B : C.Back.Ob) :
    A.full ⊛ B.full = (A*B).full := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  rw [← X.perp_bot, ← perp_mul_full bot_le, bot_mul_cut, perp_bot, back_mul]

end Ob

namespace Cut

theorem rmul_assoc {D : C.Back.Ob} (hu : U ≤ A.full) (hv : V ≤ B.full) (hw : W ≤ D.full) :
    U ⊛ V ⊛ W = U ⊛ (V ⊛ W) := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  obtain ⟨Z, rfl⟩ := Ob.back_surjective D
  rw [rmul_eq (rmul_le_back hu hv) hw, rmul_eq hu (rmul_le_back hv hw),
    orth_rmul hu hv, orth_rmul hv hw, sup_mul_cut, mul_sup_cut,
    full_mul, full_mul, sup_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]

theorem one_rmul (hv : V ≤ B.full) : (1 : C.Back.Ob).full ⊛ V = V := by
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  rw [← Ob.back_one, rmul_eq le_rfl hv, orth_full, bot_mul_cut, bot_sup_eq,
    one_mul, full_one, one_mul, perp_orth hv]

theorem rmul_one (hu : U ≤ A.full) : U ⊛ (1 : C.Back.Ob).full = U := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  rw [← Ob.back_one, rmul_eq hu le_rfl, orth_full, mul_bot_cut, sup_bot_eq,
    mul_one, full_one, mul_one, perp_orth hu]

theorem rmul_inf_rmul (hu : U ≤ A.full) (hv : V ≤ B.full)
    (hu' : U' ≤ A.full) (hv' : V' ≤ B.full) :
    (U ⊛ V) ⊓ (U' ⊛ V') = (U ⊓ U') ⊛ (V ⊓ V') := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  rw [rmul_eq hu hv, rmul_eq hu' hv',
    rmul_eq (inf_le_of_left_le hu) (inf_le_of_left_le hv),
    orth_inf, orth_inf, sup_mul_cut, mul_sup_cut, ← perp_sup, sup_sup_sup_comm]

theorem inf_rmul (hu : U ≤ A.full) (hu' : U' ≤ A.full) (hv : V ≤ B.full) :
    (U ⊓ U') ⊛ V = (U ⊛ V) ⊓ (U' ⊛ V) := by
  rw [rmul_inf_rmul hu hv hu' hv, inf_idem]

theorem rmul_inf (hu : U ≤ A.full) (hv : V ≤ B.full) (hv' : V' ≤ B.full) :
    U ⊛ (V ⊓ V') = (U ⊛ V) ⊓ (U ⊛ V') := by
  rw [rmul_inf_rmul hu hv hu hv', inf_idem]

theorem exchange_rmul (hu : U ≤ A.full) (hv : V ≤ B.full) :
    U ⊛ B.full ⊓ A.full ⊛ V = U ⊛ V := by
  rw [rmul_inf_rmul hu le_rfl le_rfl hv, inf_of_le_left hu, inf_of_le_right hv]

end Cut

namespace Ob

theorem map_swap_rmul (hu : U ≤ A.full) (hv : V ≤ B.full) :
    (A.swap B).map (U ⊛ V) = V ⊛ U := by
  obtain ⟨X, rfl⟩ := Ob.back_surjective A
  obtain ⟨Y, rfl⟩ := Ob.back_surjective B
  rwₒ [rmul_eq hu hv, rmul_eq hv hu, ← back_swap, ← (swap_on Y X).perp_comap,
    comap_swap, map_sup, map_swap_mul, map_swap_mul, sup_comm]

theorem comap_swap_rmul (hu : U ≤ A.full) (hv : V ≤ B.full) :
    (A.swap B).comap (V ⊛ U) = U ⊛ V := by
  rw [comap_swap, map_swap_rmul hv hu]

theorem Apart.rmul_comm (p : A.Apart B) (hu : U ≤ A.full) (hv : V ≤ B.full) :
    U ⊛ V = V ⊛ U := by
  rw [← map_swap_rmul hu hv, p.swap, map_id, inf_of_le_left (rmul_le_full hu hv)]

end Ob

namespace Arr

theorem map_rmul_le {f g : C.Back.Arr} (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U ⊛ V) ≤ f.map U ⊛ g.map V := by
  obtain ⟨f, rfl⟩ := Arr.back_surjective f
  obtain ⟨g, rfl⟩ := Arr.back_surjective g
  rw [src_back] at hu hv
  have hm : f*g :ₒ f.src*g.src ⟶ f.tgt*g.tgt := by wt
  rwₒ [rmul_eq hu hv, rmul_eq (X := f.src) (Y := g.src), ← back_mul,
    hm.back_map_le_iff, orth_map, orth_map, map_sup, map_mul_cut, map_mul_cut,
    map_comap, map_comap]
  exact sup_le_sup (mul_le_mul' inf_le_right (map_le_full ..))
    (mul_le_mul' (map_le_full ..) inf_le_right)

theorem comap_rmul_le {f g : C.Back.Arr} (U V : C.Back.Cut) :
    f.comap U ⊛ g.comap V ≤ (f*g).comap (U ⊛ V) := by
  rw [← map_le_iff_le_comap]
  · apply (map_rmul_le (comap_le_full ..) (comap_le_full ..)).trans
    rw [map_comap, map_comap]
    exact rmul_mono inf_le_right inf_le_right
  rw [src_mul]
  exact rmul_le_full (comap_le_full ..) (comap_le_full ..)

theorem Mono.comap_rmul_full {g : C.Back.Arr} (hg : g.Mono) {f : C.Back.Arr}
    (hu : U ≤ f.tgt.full) :
    (f*g).comap (U ⊛ g.tgt.full) = f.comap U ⊛ g.src.full := by
  obtain ⟨f, rfl⟩ := Arr.back_surjective f
  obtain ⟨g, rfl⟩ := Arr.back_surjective g
  rw [tgt_back] at hu
  rw [mono_back] at hg
  have hm : f*g :ₒ f.src*g.src ⟶ f.tgt*g.tgt := by wt
  rwₒ [tgt_back, src_back, ← perp_orth hu, ← perp_mul_full, ← back_mul,
    ← hm.perp_map, map_mul_cut, map_full (f := g), hg.im, perp_mul_full, perp_map]

theorem Mono.comap_full_rmul {f : C.Back.Arr} (hf : f.Mono) {g : C.Back.Arr}
    (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.full ⊛ V) = f.src.full ⊛ g.comap V := by
  obtain ⟨f, rfl⟩ := Arr.back_surjective f
  obtain ⟨g, rfl⟩ := Arr.back_surjective g
  rw [tgt_back] at hv
  rw [mono_back] at hf
  have hm : f*g :ₒ f.src*g.src ⟶ f.tgt*g.tgt := by wt
  rwₒ [tgt_back, src_back, ← perp_orth hv, ← perp_full_mul, ← back_mul,
    ← hm.perp_map, map_mul_cut, map_full (f := f), hf.im, perp_full_mul, perp_map]

theorem Mono.comap_rmul {f g : C.Back.Arr} (hf : f.Mono) (hg : g.Mono)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U ⊛ V) = f.comap U ⊛ g.comap V := by
  rwₒ [← exchange_rmul hu hv, comap_inf, hg.comap_rmul_full hu,
    hf.comap_full_rmul hv, exchange_rmul]

theorem Mono.rmul {f g : C.Back.Arr} (hf : f.Mono) (hg : g.Mono) : (f*g).Mono := by
  rw [Mono, Arr.ker, ← Cut.bot_rmul ⊥, hf.comap_rmul hg bot_le bot_le,
    comap_bot, comap_bot, hf.ker, hg.ker]

theorem comap_rmul_full {f : C.Back.Arr} (hu : U ≤ f.tgt.full) (B : C.Back.Ob) :
    (f * B.id).comap (U ⊛ B.full) = f.comap U ⊛ B.full :=
  (mono_id _).comap_rmul_full hu

theorem comap_full_rmul (A : C.Back.Ob) {g : C.Back.Arr} (hv : V ≤ g.tgt.full) :
    (A.id * g).comap (A.full ⊛ V) = A.full ⊛ g.comap V :=
  (mono_id _).comap_full_rmul hv

theorem ker_rmul_full (f : C.Back.Arr) (B : C.Back.Ob) :
    (f * B.id).ker = f.ker ⊛ B.full := by
  simpa only [Cut.bot_rmul, comap_bot] using comap_rmul_full (f := f) bot_le B

theorem ker_full_rmul (A : C.Back.Ob) (g : C.Back.Arr) :
    (A.id * g).ker = A.full ⊛ g.ker := by
  simpa only [Cut.rmul_bot, comap_bot] using comap_full_rmul A (g := g) bot_le

theorem comap_rmul {f : C.Back.Arr} (hu : U ≤ f.tgt.full) (hv : V ≤ B.full) :
    f.comap U ⊛ V = f.src.full ⊛ V ⊓ (f * B.id).comap (U ⊛ V) := by
  apply le_antisymm
  · refine le_inf (rmul_mono (comap_le_full ..) le_rfl) ?_
    simpa only [comap_id, inf_of_le_left hv] using comap_rmul_le (f := f) (g := B.id) U V
  rw [← exchange_rmul (comap_le_full ..) hv, ← comap_rmul_full hu B]
  exact le_inf (inf_le_of_right_le (comap_mono _ (rmul_mono le_rfl hv))) inf_le_left

theorem rmul_comap {g : C.Back.Arr} (hu : U ≤ A.full) (hv : V ≤ g.tgt.full) :
    U ⊛ g.comap V = U ⊛ g.src.full ⊓ (A.id * g).comap (U ⊛ V) := by
  apply le_antisymm
  · refine le_inf (rmul_mono le_rfl (comap_le_full ..)) ?_
    simpa only [comap_id, inf_of_le_left hu] using comap_rmul_le (f := A.id) (g := g) U V
  rw [← exchange_rmul hu (comap_le_full ..), ← comap_full_rmul A hv]
  exact le_inf inf_le_left (inf_le_of_right_le (comap_mono _ (rmul_mono hu le_rfl)))

theorem Iso.map_rmul {f g : C.Back.Arr} (hf : f.Iso) (hg : g.Iso)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U ⊛ V) = f.map U ⊛ g.map V := by
  have h := hf.mono.comap_rmul hg.mono (f.map_le_full U) (g.map_le_full V)
  rw [hf.mono.comap_map hu, hg.mono.comap_map hv] at h
  rw [← h, map_comap, (hf.mul hg).epi.im, tgt_mul,
    inf_of_le_right (rmul_le_full (map_le_full ..) (map_le_full ..))]

end Arr

variable [C.Ab] {f g : C.Back.Arr}

section Flat

omit [BackAPI] [C.Tensor] [C.Rectangle] in
private theorem cyl_exact (f : C.Back.Arr) : Exact f (f.tgt.proj f.im) :=
  ⟨(src_proj ..).symm, (ker_proj f.im_le_full).symm⟩

namespace Ob.Flat

theorem im_rmul_full (p : B.Flat) (f : C.Back.Arr) :
    (f * B.id).im = f.im ⊛ B.full := by
  rw [(p.exact_mul_id (cyl_exact f)).eq, ker_rmul_full, ker_proj f.im_le_full]

theorem im_full_rmul (p : A.Flat) (g : C.Back.Arr) :
    (A.id * g).im = A.full ⊛ g.im := by
  rw [(p.exact_id_mul (cyl_exact g)).eq, ker_full_rmul, ker_proj g.im_le_full]

theorem map_rmul_full (p : B.Flat) (hu : U ≤ f.src.full) :
    (f * B.id).map (U ⊛ B.full) = f.map U ⊛ B.full := by
  rwₒ [← im_incl hu, ← p.im_rmul_full, ← im_comp, ← comp_mul_id,
    p.im_rmul_full, im_comp]

theorem map_full_rmul (p : A.Flat) (hv : V ≤ g.src.full) :
    (A.id * g).map (A.full ⊛ V) = A.full ⊛ g.map V := by
  rwₒ [← im_incl hv, ← p.im_full_rmul, ← im_comp, ← id_mul_comp,
    p.im_full_rmul, im_comp]

theorem sup_rmul_full (p : B.Flat) (hu : U ≤ A.full) (hu' : U' ≤ A.full) :
    (U ⊔ U') ⊛ B.full = U ⊛ B.full ⊔ U' ⊛ B.full := by
  have e : (A.proj U).comap ((A.proj U).map U') = U ⊔ U' := by
    rw [comap_map, ker_proj hu, src_proj, inf_of_le_left hu']
  rwₒ [← e, ← comap_rmul_full, ← p.map_rmul_full, comap_map, ker_rmul_full,
    ker_proj hu, src_mul, src_proj, src_id, inf_of_le_left (rmul_le_full hu' le_rfl)]

theorem full_rmul_sup (p : A.Flat) (hv : V ≤ B.full) (hv' : V' ≤ B.full) :
    A.full ⊛ (V ⊔ V') = A.full ⊛ V ⊔ A.full ⊛ V' := by
  rwₒ [← map_swap_rmul (sup_le hv hv') le_rfl, p.sup_rmul_full hv hv', map_sup,
    map_swap_rmul, map_swap_rmul]

end Ob.Flat
end Flat

section RightExact
variable [C.RightExact]

omit [C.Ab] [C.Rectangle] in
theorem Exact.id_mul_of_back_mono (e : Exact f g) (hf : f.Mono) (A : C.Back.Ob) :
    Exact (A.id * f) (A.id * g) := by
  rw [← exact_front, Arr.front_mul, Arr.front_mul, front_id]
  exact Exact.id_mul_of_epi ((exact_front ..).mpr e) ((epi_front _).mpr hf) _

omit [C.Ab] [C.Rectangle] in
theorem Exact.mul_id_of_back_mono (e : Exact f g) (hf : f.Mono) (B : C.Back.Ob) :
    Exact (f * B.id) (g * B.id) := by
  rw [← exact_front, Arr.front_mul, Arr.front_mul, front_id]
  exact Exact.mul_id_of_epi ((exact_front ..).mpr e) ((epi_front _).mpr hf) _

namespace Arr.Mono

theorem im_rmul_full (hf : f.Mono) (B : C.Back.Ob) :
    (f * B.id).im = f.im ⊛ B.full := by
  rw [((cyl_exact f).mul_id_of_back_mono hf B).eq,
    ker_rmul_full, ker_proj f.im_le_full]

theorem im_full_rmul (hg : g.Mono) (A : C.Back.Ob) :
    (A.id * g).im = A.full ⊛ g.im := by
  rw [((cyl_exact g).id_mul_of_back_mono hg A).eq,
    ker_full_rmul, ker_proj g.im_le_full]

theorem im_rmul (hf : f.Mono) (hg : g.Mono) :
    (f*g).im = f.im ⊛ g.im := by
  have e : (f * g.tgt.id).comap (f.tgt.full ⊛ g.im) = f.src.full ⊛ g.im := by
    rw [hf.comap_full_rmul, comap_id, inf_of_le_left g.im_le_full]
    exact g.im_le_full
  rw [mul_eq_comp, im_comp, hg.im_full_rmul, ← e, map_comap,
    hf.im_rmul_full, exchange_rmul f.im_le_full g.im_le_full]

theorem map_rmul (hf : f.Mono) (hg : g.Mono)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (U ⊛ V) = f.map U ⊛ g.map V := by
  rwₒ [← im_incl hu, ← im_incl hv,
    ← (mono_incl ..).im_rmul (mono_incl ..), ← im_comp, ← comp_mul_comp,
    Mono.im_rmul, im_comp, im_comp]

end Arr.Mono
end RightExact

section Biexact

variable [C.Biexact]

private theorem typed_eq (hu : U ≤ A.full) (hv : V ≤ B.full) :
    U ⊛ V = U * V := by
  rw [← im_incl hu, ← im_incl hv, ← (mono_incl ..).im_rmul (mono_incl ..), im_mul]

theorem Cut.rmul_eq_mul (U V : C.Back.Cut) : U ⊛ V = U * V := by
  apply le_antisymm
  · refine rmul_le_iff.mpr fun X Y => ?_
    have e := rmul_eq (U := U ⊓ X.back.full) (V := V ⊓ Y.back.full) inf_le_right inf_le_right
    rw [typed_eq inf_le_right inf_le_right, orth_inf_full, orth_inf_full] at e
    rw [Ob.rmul, ← e]
    exact mul_le_mul' inf_le_left inf_le_left
  · conv => lhs; rw [← U.sup_inf_full, ← V.sup_inf_full, finset_sup_mul]
    refine Finset.sup_le fun A _ => ?_
    rw [mul_finset_sup]
    refine Finset.sup_le fun B _ => ?_
    rw [← typed_eq inf_le_right inf_le_right]
    exact rmul_mono inf_le_left inf_le_left

namespace Ob

theorem perp_cross_mul {P Q} (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    (X*Y).perp (X.cross Y P Q) = X.perp P * Y.perp Q := by
  rw [perp_cross hp hq, rmul_eq_mul]

theorem orth_mul_cross (hu : U ≤ X.back.full) (hv : V ≤ Y.back.full) :
    (X*Y).orth (U * V) = X.cross Y (X.orth U) (Y.orth V) := by
  rw [← rmul_eq_mul, orth_rmul hu hv, cross]

theorem perp_mul_cross [C.PureRects] {P Q} (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    (X*Y).perp (P*Q) = X.back.cross Y.back (X.perp P) (Y.perp Q) := by
  rw [← Cut.exchange hp hq, perp_inf, perp_mul_full hp, perp_full_mul _ hq,
    rmul_eq_mul, rmul_eq_mul, cross]

theorem orth_cross_mul [C.PureRects] (hu : U ≤ X.back.full) (hv : V ≤ Y.back.full) :
    (X*Y).orth (X.back.cross Y.back U V) = X.orth U * Y.orth V := by
  rw [cross, orth_sup, ← rmul_eq_mul, ← rmul_eq_mul,
    orth_rmul_full hu, orth_full_rmul _ hv, Cut.exchange (orth_le ..) (orth_le ..)]

end Ob
end Biexact

end OAI.NumberTheory.BSD.RADCOM.Sheet
