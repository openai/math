module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Saturated monomorphisms of bundles

In particular, a monomorphism of bundles has saturated image if
this holds after postcomposing (and the composite is monic).
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {A B : W.C.Ob} {f g : W.C.Arr}

/-- Saturated monomorphism of bundles. -/
structure SatMono (W : Coh) (f : W.C.Arr) : Prop where
  mono : f.Mono
  tgt : W.Bundle f.tgt
  saturated : W.Saturated f.tgt f.im

namespace SatMono
variable (h : W.SatMono f)

section
include h

theorem src : W.Bundle f.src := h.tgt.of_mono f.on_self h.mono

theorem eta : (W.η.arr f).Mono := W.η.mono_arrT h.mono

theorem reg : W.Reg f.tgt (W.η.arr f).im := h.tgt.reg_im rfl

theorem sat_eq : W.sat f.tgt (W.η.arr f).im = f.im :=
  h.saturated.sat_eq (W.η.cut_imT f)

theorem length : len (W.η.arr f).im = W.r f.src := by
  rw [Arr.len_im, h.eta.len_eq, W.η.src_arr, W.rk_eta]

theorem deg : W.deg f.tgt (W.η.arr f).im = W.d f.src :=
  (h.saturated.deg_eq (W.η.cut_imT f)).trans (W.d_im rfl h.mono)

end

theorem of_iso (b : W.Bundle f.tgt) (i : f.Iso) : W.SatMono f :=
  ⟨i.mono, b, by rw [i.epi.im]; exact W.saturated_full _⟩

theorem id (a : W.Bundle A) : W.SatMono A.id := of_iso a A.iso_id

theorem of_shortExact (ex : ShortExact f g) (b : W.Bundle f.tgt)
    (c : W.Bundle g.tgt) : W.SatMono f :=
  ⟨ex.mono, b, by rw [ex.eq, ex.mid]; exact c.saturated_ker g.on_self⟩

theorem of_deg_le (m : f.Mono) (b : W.Bundle f.tgt)
    (le : W.deg f.tgt (W.η.arr f).im ≤ W.d f.src) : W.SatMono f := by
  have sat := W.sat_eq_of_le f.im_le_full (W.η.cut_imT f) (by rwa [W.d_im rfl m])
  exact ⟨m, b, sat ▸ (b.reg_im rfl).saturated⟩

theorem comp (k : W.SatMono g) (h : W.SatMono f)
    (mid : f.tgt = g.src) : W.SatMono (g ⊚ f) := by
  refine ⟨k.mono.comp h.mono mid, k.tgt, ?_⟩
  rw [Arr.im_comp]
  exact h.saturated.map_of_mono ⟨mid.symm,rfl⟩ k.mono k.saturated

theorem of_comp (h : W.SatMono (g ⊚ f)) (mid : f.tgt = g.src)
    (b : W.Bundle f.tgt) : W.SatMono f := by
  have c : W.Bundle g.tgt := h.tgt
  have mid' : (W.η.arr f).tgt = (W.η.arr g).src := by
    rw [W.η.tgt_arr, W.η.src_arr, mid]
  have le := W.map_supermod (f := g) ⟨mid.symm,rfl⟩
    (b.reg_im (f := f) rfl) c.reg_bot
  rw [c.deg_bot, add_zero, Arr.comap_bot, ← Arr.map_comap, ← Arr.ker_comp mid',
    bot_sup_eq, ← Arr.im_comp, ← W.η.arr_compT mid, h.eta.ker, Arr.map_bot,
    b.deg_bot, zero_add] at le
  exact of_deg_le h.mono.of_comp b (le.trans_eq h.deg)

include h

theorem plus (k : W.SatMono g) : W.SatMono (f ⊞ g) := by
  refine ⟨h.mono.plus k.mono, ?_, ?_⟩
  · rw [Arr.tgt_plus]; exact h.tgt.plus k.tgt
  · rw [Arr.tgt_plus, Arr.im_plus]; exact h.saturated.box k.saturated

theorem mul_id (a : W.Bundle A) : W.SatMono (f * A.id) := by
  refine ⟨a.flat.mono_mul_id h.mono, ?_, ?_⟩
  · rw [Arr.tgt_mul]; exact h.tgt.mul a
  · rw [Arr.tgt_mul, Arr.im_mul, Ob.im_id]; exact h.saturated.mul_full a

theorem id_mul (a : W.Bundle A) : W.SatMono (A.id * f) := by
  refine ⟨a.flat.mono_id_mul h.mono, ?_, ?_⟩
  · rw [Arr.tgt_mul]; exact a.mul h.tgt
  · rw [Arr.tgt_mul, Arr.im_mul, Ob.im_id]; exact h.saturated.full_mul a

theorem mul (k : W.SatMono g) : W.SatMono (f * g) := by
  rw [f.mul_eq_comp]
  exact (h.mul_id k.tgt).comp (k.id_mul h.src) (by simp)

/-- If the composite g after f has saturated image, then equality holds
in degree supermodularity for the image of f and kernel of g. -/
theorem modular (mid : f.tgt = g.src) (b : W.Bundle g.tgt)
    (s : W.Saturated g.tgt (g ⊚ f).im) :
    let x := (W.η.arr f).im
    let y := (W.η.arr g).ker
    let d := W.deg f.tgt
    d (x ⊓ y) + d (x ⊔ y) = d x + d y := by
  have u := f.im_le_full
  have v : g.ker ≤ f.tgt.full := by rw [mid]; exact g.ker_le_full
  have on : g :ₒ f.tgt ⟶ g.tgt := ⟨mid.symm,rfl⟩
  have xi := h.saturated
  have yi := b.saturated_ker on
  have sum : W.Saturated f.tgt (f.im ⊔ g.ker) := by
    have k := s.comap on
    have le : f.im ≤ g.src.full := by rw [← mid]; exact u
    rw [Arr.im_comp, Arr.comap_map, inf_eq_left.mpr le, sup_comm] at k
    exact k
  dsimp only
  rw [← W.η.cut_imT, ← W.η.cut_kerT,
    (xi.inf yi).deg_eq (W.η.cut_infT u v), sum.deg_eq (W.η.cut_sup ..),
    xi.deg_eq rfl, yi.deg_eq rfl]
  exact W.charge.val _ _

/-- Mixed incidence calculation. If g after f factors through an
epi r and saturated mono q, then equality holds in supermodularity
for the image of f and kernel of g, and their intersection has the
rank and degree of the kernel of r. -/
theorem pivot {q r k : W.C.Arr} (sq : W.SatMono q)
    (m : f.tgt = g.src) (n : r.tgt = q.src)
    (e : g ⊚ f = q ⊚ r) (ex : ShortExact k r) :
    let x := (W.η.arr f).im
    let y := (W.η.arr g).ker
    let d := W.deg f.tgt
    d (x ⊓ y) + d (x ⊔ y) = d x + d y ∧
      len (x ⊓ y) = W.r k.src ∧ d (x ⊓ y) = W.d k.src := by
  have src : f.src = r.src := by simpa using congrArg Arr.src e
  have tgt : g.tgt = q.tgt := by simpa using congrArg Arr.tgt e
  refine ⟨h.modular m (tgt.symm ▸ sq.tgt) ?_, ?_⟩
  · rw [e, ex.epi.im_comp n, tgt]
    exact sq.saturated
  have mid := ex.mid.trans src.symm
  have sk := of_shortExact ex (mid.symm ▸ h.src) (n.symm ▸ sq.src)
  have fk := h.comp sk mid
  have eq : (W.η.arr f).im ⊓ (W.η.arr g).ker = (W.η.arr (f ⊚ k)).im := by
    rw [← W.η.cut_imT, ← W.η.cut_kerT,
      ← W.η.cut_infT f.im_le_full (by rw [m]; exact g.ker_le_full),
      ← Arr.map_comap, ← Arr.ker_comp m, e, sq.mono.ker_comp n, ← ex.eq, ← Arr.im_comp,
      W.η.cut_imT]
  rw [eq]
  exact ⟨fk.length, fk.deg⟩

end SatMono
end OAI.NumberTheory.BSD.RADCOM.Coh
