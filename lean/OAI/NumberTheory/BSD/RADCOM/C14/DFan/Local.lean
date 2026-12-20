module
public import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Sheet
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local

/-!
# Transporting increasing packets

A mono respecting packets is automatically strict on each.
If each fan of a family specializes to a fan, the family specializes
to a fan family, and its rectangles specialize exactly.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Ob Arr Coh OAI.NumberTheory.HeckeWeil.AR

variable {Λ ι : Type*}

section
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

/-- If a mono respects both summands, inclusion is strict. -/
theorem Sheet.Arr.On.strict_pair (hf : f :ₒ X ⟶ Y) (hm : f.Mono) {a b c d : C.Cut}
    (hx : IsComplOn ⊥ X.full a b) (hy : IsComplOn ⊥ Y.full c d)
    (ha : f.map a ≤ c) (hb : f.map b ≤ d) :
    f.comap c = a := by
  rw [map_le_iff_le_comap (by rw [hf.src]; exact hx.left.2)] at ha
  rw [map_le_iff_le_comap (by rw [hf.src]; exact hx.right.2)] at hb
  have h0 : b ⊓ f.comap c = ⊥ := by
    refine bot_unique ((inf_le_inf hb le_rfl).trans ?_)
    rw [← comap_inf, hy.symm.inf, comap_bot, hm.ker]
  calc
    f.comap c = X.full ⊓ f.comap c :=
      (inf_eq_right.mpr (by rw [← hf.src]; apply comap_le_full)).symm
    _ = a := by rw [← hx.sup, sup_inf_assoc_of_le _ ha, h0, sup_bot_eq]

variable {P Q : Λ → ℝ → C.Cut} {a : ℝ} [Nontrivial Λ]

theorem IsDFan.comap (hp : IsDFan X.full a P) (hq : IsDFan Y.full a Q)
    (hf : f :ₒ X ⟶ Y) (hm : f.Mono) (map : ∀ g t, f.map (P g t) ≤ Q g t) (g t) :
    f.comap (Q g t) = P g t := by
  obtain ⟨g', hg⟩ := exists_ne g
  let b := min (max t 0) a
  rw [← (show P g b = P g t from hp.dual.clip ..), ← (show Q g b = Q g t from hq.dual.clip ..)]
  have hb : 0 ≤ b := le_min (le_max_right ..) hp.pos.le
  have hc : 0 ≤ a - b := sub_nonneg.mpr (min_le_right ..)
  exact hf.strict_pair hm
    (hp.compl (hp.dual.pair_two hg.symm hb hc (add_sub_cancel ..)))
    (hq.compl (hq.dual.pair_two hg.symm hb hc (add_sub_cancel ..)))
    (map ..) (map ..)

theorem IsDFan.map_iso (hp : IsDFan X.full a P) (hq : IsDFan Y.full a Q)
    (hf : f :ₒ X ⟶ Y) (hi : f.Iso) (map : ∀ g t, f.map (P g t) ≤ Q g t) (g t) :
    f.map (P g t) = Q g t := by
  rw [← hp.comap hq hf hi.mono map]
  exact hi.epi.map_comap (by rw [hf.tgt]; apply hq.le)
end

variable {W : Coh} [W.Strict] [BackAPI] [BackLocal] {v : W.Place} {A : W.C.Ob} {h : ℝ}

omit [BackAPI] in
theorem Coh.Place.strictOn_bred (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob) :
    IsStrictOn ⊥ (v.bred h A).full W.bmass := by
  have hs : StrictMonoOn W.bmass (Set.Icc ⊥ (v.bred h A).full) :=
    fun _ hx _ hy => v.strict_bred hh A hx.2 hy.2
  exact ⟨⟨bot_le, hs.monotoneOn, fun _ _ => W.bmass.val ..⟩, hs⟩

variable [Infinite Λ] {a : ℝ} {P : Λ → ℝ → W.G.Back.Cut}

theorem IsDFan.bar_stable (hp : IsDFan (W.H A).full a P) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : IsDFan (v.bred h A).full a (fun g t => v.bar h A (P g t)))
    {U} (hu : DFanStable (W.H A).full a P U) :
    DFanStable (v.bred h A).full a (fun g t => v.bar h A (P g t)) (v.bar h A U) := by
  have hs := v.strictOn_bred hh A
  refine hq.stable_of_inf hs W.bmass.zero (v.bar_le ..) fun g t ht => ?_
  refine le_trans ?_ (hs.mono ⟨bot_le, v.bar_le ..⟩
    ⟨bot_le, inf_le_left.trans (v.bar_le ..)⟩ (e.bar_inf_le hh ⟨ha,hu.le⟩ ⟨ha,hp.le _ _⟩))
  rw [e.bmass_bar hh ⟨ha,hu.le⟩, e.bmass_bar hh ⟨ha,inf_le_left.trans hu.le⟩,
    hp.rank_inf_of_mem (.ofLen bot_le) Cut.len_bot hu g ht, mul_assoc (v.weight * h)]

namespace IsDFanFam
variable {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → W.G.Back.Cut}

theorem bar (hp : IsDFanFam (W.H A).full C w F) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : ∀ i ∈ C, IsDFan (v.bred h A).full (w i) (fun g t => v.bar h A (F i g t))) :
    IsDFanFam (v.bred h A).full C w (fun i g t => v.bar h A (F i g t)) :=
  ⟨le_top, fun hi => hq _ hi, fun hi hj hn g t =>
    (hp.fan hi).bar_stable e hh ha (hq _ hi) (hp.stable hi hj hn g t)⟩

theorem bar_rect (hp : IsDFanFam (W.H A).full C w F) (e : v.Extended) (hh : 0 ≤ h)
    (ha : W.Bundle A)
    (hq : IsDFanFam (v.bred h A).full C w (fun i g t => v.bar h A (F i g t)))
    {s : Finset ι} (hs : ↑s ⊆ C) (g : ι → Λ) (d : ι → ℝ) :
    v.bar h A (fmeet (W.H A).full s (fun i => F i (g i) (d i))) =
      fmeet (v.bred h A).full s (fun i => v.bar h A (F i (g i) (d i))) := by
  have ht := v.strictOn_bred hh A
  refine ht.eq_of_le ⟨bot_le, v.bar_le ..⟩ ⟨bot_le, fmeet_le_self ..⟩
    (le_fmeet (v.bar_le ..) (fun i hi =>
      e.bar_mono hh ⟨ha, (hp.fan (hs hi)).le ..⟩ (fmeet_le _ _ hi))) ?_
  rw [e.bmass_bar hh ⟨ha, fmeet_le_self ..⟩,
    hp.rank_rect (.ofLen bot_le) Cut.len_bot hp.stable_hi hs g d,
    hq.rank_rect ht.toIsValOn W.bmass.zero hq.stable_hi hs g d,
    ← v.bar_full hh ha, e.bmass_bar hh ⟨ha, le_rfl⟩, mul_assoc]

end IsDFanFam
end OAI.NumberTheory.BSD.RADCOM
