module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Released

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory Frost

namespace Scenery
variable (z : Scenery) {r : Shard}

abbrev entrance (b : (z.Duo r).Label) (j) := z.album b (.inl j)
abbrev encore (b : (z.Duo r).Label) := z.album b (.inr 0)

end Scenery

namespace Flyer
variable {z : Scenery} {f : Flyer z} {r : Shard}
variable [PrismAPI]

/-- Muting the entrance yields color silence on the encore. -/
lemma encore_cut {α} {d : Desk z.theater.P α} {b : α → (z.Duo r).Label}
    (h : (z.shade f.s).check d (f.flicker ∘ b)) (k : d.Vanish (z.entrance ∘ b)) :
    (z.shade f.s).check d (fun u => z.sing (z.encore (b u))) := by
  let m := z.shade (r := r) f.s
  have a : m.check d (fun u => ∑ j, z.play (f.A j) (z.sing (z.entrance (b u) j))) :=
    m.vanish (k.comp fun x => ∑ j, z.play (f.A j) (z.sing (x j)))
  exact sub_add_cancel (fun u => z.sing (z.encore (b u))) _ ▸ m.add h a

namespace Released
variable {p : z.Demo r} (h : f.Released p)

include h

omit [PrismAPI] in
lemma whole :
    Function.Injective (fun u => (z.entrance (p.signal u), z.encore (p.signal u))) := by
  intro a b e
  apply p.inj
  apply z.album_injective
  funext i
  rcases i with j|j
  · exact congrFun (congrArg Prod.fst e) j
  by_cases l : j = 0
  · subst j; exact congrArg Prod.snd e
  · have c : f.span (.inr j) = 0 := ite_eq_right l
    rw [h.zero c,h.zero c]

lemma shortfall [Spectrum.WAPI] [Laws z.theater.P]
    (curtain : z.Curtained) (t : f.s.t ≤ z.N) (y : f.y ≤ f.s.t * f.s.ell) :
    z.theater.Pe r p ≤ p.desk.2.H (z.entrance ∘ p.signal) / z.stage.E r + 1/z.n := by
  let b := z.entrance ∘ p.signal
  let c := z.encore ∘ p.signal
  obtain ⟨d,_,k,-⟩ := Grading.reveal p.desk.2 b
  change p.desk.2.e / z.stage.E r ≤ _
  rw [← sub_le_iff_le_add',← sub_div,← k.e]
  have a : d.e ≤ d.H b + d.H c :=
    (d.H_inj h.whole).symm.trans_le (d.ctx.ent_pair_le b c)
  rw [k.trivial,zero_add] at a
  apply (div_le_div_of_nonneg_right a (z.stage.E_pos _).le).trans
  refine (z.reach_one t).quiet curtain.height (fun _ => ?_) ?_
  · apply (z.shade_sing ..).mp
    exact encore_cut (f := f)
      ((z.shade _).carry h.flicker (k.carry.comp (f.flicker ∘ p.signal))) k.vanish
  · intro u
    have g := h.span (.inr 0) u
    rw [show f.span (.inr 0) = f.y by simp [Flyer.span,Scenery.format]] at g
    exact g.mono (mul_le_mul_of_nonneg_left (sub_le_sub_right y _) (by positivity))

variable [Laws z.theater.P]

omit [PrismAPI] in
lemma album_cap {a} (nn : 0 ≤ f.span a) :
    p.desk.2.H (fun u => z.album (p.signal u) a) / z.stage.E r ≤ f.span a + 2/z.n := by
  have n : (z.n : ℝ) ≠ 0 := z.stage.n_pos.ne'
  rw [← mul_div_cancel_left₀ (f.span a) n, ← add_div]
  exact (z.timbre_album h.tone a).cap (by positivity)
    fun u => (h.span a u).mono
      (mul_le_mul_of_nonneg_left (sub_le_self _ z.fold_pos.le) (by positivity))

lemma peak [Spectrum.WAPI]
    (curtain : z.Curtained) (t : f.s.t ≤ z.N) (y : f.y ≤ f.s.t * f.s.ell)
    (nn : ∀ j, 0 ≤ f.x j) :
    z.theater.Pe r p ≤ ((∑ j, f.x j) + z.pad * (2/z.n)) + 1/z.n := by
  refine (h.shortfall curtain t y).trans (add_le_add ?_ le_rfl)
  apply (div_le_div_of_nonneg_right (subadd ..) (z.stage.E_pos _).le).trans
  rw [finsum_eq_sum_of_fintype, Finset.sum_div]
  apply (Finset.sum_le_sum (fun j _ => h.album_cap (a := .inl j) (nn j))).trans_eq
  simp [Flyer.span,Scenery.format,Finset.sum_add_distrib]

end Released
end Flyer

end OAI.NumberTheory.EllipticRank.Casting
