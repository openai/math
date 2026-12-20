module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.LocalFree
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt

/-!
# Wall transversality

Assume a morphism into the deck is clear at t and has expected
source rank. Then the petal at a-t intersects the image trivially,
also on reductions.

Up to trivial boundaries, we actually prove local vanishing of
the preimage. To do so estimate its charge, using that for any
slightly smaller depth the tinted kernel plus morphism image is
full (outer approximant, with the clear hypothesis transported
by anchors).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
open Sheet Sheet.Arr OAI.NumberTheory.HeckeWeil.AR Filter FA

variable {W : Coh} {E : Curve} {D : Deck W E} {Ps : GoodSet}
  {v : QRow ℕ} {P : E.Point KB} {B : Box}
  {C a β γ t u : ℝ}
  {p : Nat.Primes} {z d : ℝ}
open Topology
variable [W.Zonal]

attribute [local wt_fwd] Table.Thread.toStable Ordinary.rf

namespace Ordinary
variable (h : D.Ordinary Ps C v a) (hp : p ∈ Ps) (hz : 0 ≤ z)
include h
variable {F : W.C.RF} {m : SlotV → W.C.Arr} (k : F.IsRF Ps)
    (hm : F.IsHom D.fam m)
include k hm

include hp in
lemma tint_spans (pos : 0 < z) (clear : D.Clear Ps v a t (fun u => m (.tape u)))
    (hP : P ∈ E.labels) (hd : 0 ≤ d) (lt : d < a-t) (B : Box) (w : ℝ) :
    ((W.place p).redArr z (m (.slot B w))).im ⊔ D.tint Ps v p z P d B w =
      (D.window p z B w).full := by
  have den : 0 < a - t - d := sub_pos.mpr lt
  let β := (B.h + 1) / (a - t - d)
  have hβ : 0 < β := div_pos (by linarith [B.h_nonneg]) den
  have margin : t + (roof B β d).h/β < a := by
    rw [← lt_sub_iff_add_lt', h_roof B hβ hd, div_lt_iff₀ hβ]
    have e : β * (a - t - d) = B.h + 1 := div_mul_cancel₀ _ den.ne'
    linarith
  obtain ⟨u,cover,le,lift,e⟩ := ((clear hp hP hβ margin z pos).and
    ((eventually_ge_atTop w).and
      ((h.anchor_stain hp pos.le hP hβ (B.h + β*d) B w).and
        (h.rf.anchor_epi hp pos.le w B)))).exists
  refine le_antisymm (sup_le (by wt) (h.tint_le pos.le hP ..)) ?_
  have top := congrArg (D.fam.anchor Ps p z w B u).map cover
  rwₒ [Arr.map_sup, ← im_comp, ← k.anchor_nat hp pos.le h.rf hm le,
    map_full, e.im, (h.rf.anchor_on ..).tgt, sup_comm] at top
  exact top.ge.trans (sup_le_sup (im_comp_le_im ..)
    (lift.trans (h.stain_le_tint pos.le hP hβ hd B w)))

variable (ht : 0 ≤ t) (ht' : t ≤ a)
    (clear : 0 < t → t < a → D.Clear Ps v a t (fun u => m (.tape u)))
    (ρ : F.ρ = D.fam.ρ * ((a-t)/a))
include ht' clear ρ

include hp hz in
lemma tint_comap (ht : 0 < t) (hP : P ∈ E.labels) (B : Box) (w : ℝ) :
    ((W.place p).redArr z (m (.slot B w))).comap (D.tint Ps v p z P (a-t) B w) = ⊥ := by
  let f := (W.place p).redArr z (m (.slot B w))
  let x d := D.tint Ps v p z P d B w
  let y d := f.comap (x d)
  have on := (W.place p).redArr_on z (hm.on (.slot B w))
  have st : StrictMonoOn W.charge (Set.Iic f.src.full) := by
    rw [on.src]
    exact ((W.place p).tor_red hz _).strict
  have mem (d) : y d ∈ Set.Iic f.src.full := comap_le_full ..
  have rank : W.charge f.src.full = z * D.rank B * ((a-t)/a) := by
    rw [on.src, W.charge_full, (W.place p).d_red hz (k.bundle_S ..),
      W.place_weight, k.rank_S, ρ, Deck.rank]
    ring
  suffices W.charge f.src.full ≤ W.charge.codim f.src (y (a-t)) by
    change W.charge f.src.full ≤ W.charge f.src.full - W.charge (y (a-t)) at this
    by_contra ne
    have lt := st (Set.mem_Iic.mpr bot_le) (mem (a-t)) (bot_lt_iff_ne_bot.mpr ne)
    rw [W.charge.zero] at lt
    linarith
  have base : 0 ≤ W.charge.codim f.src (y (a-t)) :=
    sub_nonneg.mpr (st.monotoneOn (mem _) (Set.mem_Iic.mpr le_rfl) (mem _))
  rw [rank]
  rcases hz.eq_or_lt with rfl|zp
  · simpa using base
  rcases ht'.eq_or_lt with rfl|ta
  · simpa using base
  have lim : Tendsto (fun d => z * D.rank B * (d/a)) (𝓝[<] (a-t)) (𝓝 _) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.div_const a)).const_mul _
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (sub_pos.mpr ta)] with d hd
  calc
    _ = W.charge.codim f.src (y d) := by
      rw [show y d = f.comap (x d) from rfl, W.charge.codim_comap, W.charge.gap_eq_sup,
        h.tint_spans hp k hm zp (clear ht ta) hP hd.1.le hd.2]
      refine Eq.trans ?_ (h.tint_codim hz p hP d B w).symm
      rw [clip01_eq (div_nonneg hd.1.le h.pos.le) ((div_le_one h.pos).mpr (by linarith [hd.2]))]
    _ ≤ _ := sub_le_sub_left (st.monotoneOn (mem _) (mem _)
      (comap_mono _ (h.tint_anti hz hP hd.2.le B w))) _

include ht

include hp hz in
lemma tint_clear (hP : P ∈ E.labels) (B : Box) (w : ℝ) :
    D.tint Ps v p z P (a-t) B w ⊓ ((W.place p).redArr z (m (.slot B w))).im = ⊥ := by
  rcases ht.eq_or_lt with rfl|pos
  · rw [sub_zero, tint, h.petal_bot hP le_rfl, spec,
      (W.place p).spec_bot hz (h.rf.bundle_S ..), bot_inf_eq]
  · rw [inf_comm, ← Arr.map_comap, h.tint_comap hp hz k hm ht' clear ρ pos hP, Arr.map_bot]

lemma petal_clear (hP : P ∈ E.labels) (B : Box) (w : ℝ) :
    D.petal Ps v P (a-t) B w ⊓ (W.η.arr (m (.slot B w))).im = ⊥ := by
  rcases ht.eq_or_lt with rfl|pos
  · rw [sub_zero, h.petal_bot hP le_rfl, bot_inf_eq]
  obtain ⟨p,hp⟩ := Ps.exists_mem
  have d := (h.petal_reg hP (a-t) B w).dom (W.place p)
  have e := h.tint_comap hp zero_le_one k hm ht' clear ρ pos hP B w
  have bot := le_bot_iff.mp ((d.spec_comap_le zero_le_one (k.bundle_S ..)
    (hm.on (.slot B w))).trans_eq e)
  have l := (d.comap (k.bundle_S ..) (hm.on (.slot B w))).charge_spec zero_le_one
  rw [bot, W.charge.zero, W.place_weight, one_mul, one_mul] at l
  rw [inf_comm, ← Arr.map_comap, ← eq_of_len bot_le (Cut.len_bot.trans l).ge, Arr.map_bot]

end Ordinary
end OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Deck
