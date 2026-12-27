module

public import OAI.NumberTheory.BirchSwinnertonDyer.Visibility
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Digits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.SymUp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Up


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Probe Stone Privacy RAb Filter
open scoped ENNReal

namespace BSDSpec.Skylark.Patterns
open Pattern

variable {S : Type} [SemilatticeInf S] [OrderBot S]
  {M : Type} [AddCommGroup M] {v : S → ℝ}
  {G : Type*} [Group G] {A : Action v G} {r : ℝ}

namespace Fields

variable {P : Probe.{0}} {B : P.Stone} (F : Fields S B)
    (U : Pattern S) (e : U.Letter ↪ M)

/-- Sheaf image of solutions in class group. -/
def whole : (F.quiet.W M).Part :=
  Part.localize
    (fun z => ∃ x, F.solution U x ∧ F.quiet.cls (x.map e) = z)
    ⟨_, F.solution_const U Classical.ofNonempty, F.quiet.cls_const (e Classical.ofNonempty)⟩

theorem cls_whole {V} {x : B.L V U.Letter} (hx : F.solution U x) :
    F.whole U e (F.quiet.cls (x.map e)) :=
  Loc.pure fun a => ⟨_,hx.pull a,(res_cls _ a (x.map e)).symm⟩

theorem h_whole : h (F.whole U e) ⊥ = F.gain U := by
  apply le_antisymm
  · refine h_le fun _ _ hz => Part.cost_le_loc (Loc.mono hz ?_)
    rintro _ _ ⟨x,hx,he⟩
    rw [← he,bot_cost_cls,price_map _ e.injective]
    exact F.price_le_gain hx
  · refine F.gain_le fun _ x hx => ?_
    simpa only [bot_cost_cls, price_map _ e.injective] using
      cost_le_h ⊥ (F.cls_whole U e hx)

theorem whole_le {X : (F.quiet.W M).Part}
    (h : ∀ ⦃V⦄ (x : B.L V U.Letter), F.solution U x → X (F.quiet.cls (x.map e))) :
    F.whole U e ≤ X := by
  intro _ _ hz
  refine X.of_loc (Loc.mono hz ?_)
  rintro _ _ ⟨x,hx,he⟩
  rw [← he]; exact h x hx

theorem whole_le_sections (hf : F.Calibrated v) {s : S} (hs : U.Full s) :
    F.whole U e ≤ (F.sections M s).part :=
  F.whole_le U e fun _ _ hx => cls_group _ ((hx.read hf hs).map _)

theorem whole_image_intoUp :
    (F.up.whole U e).image (F.quiet.intoUp M) =
       Part.star _ _ (fun _ => F.whole U e) := by
  apply le_antisymm
  · rw [Part.image_le_iff_le_preimage]
    refine F.up.whole_le U e ?_
    intro V x hx
    obtain ⟨y,hy⟩ := exists_rep x
    change Part.star _ _ (fun _ => F.whole U e)
      (F.quiet.intoUp M (F.quiet.up.cls (x.map e)))
    rw [intoUp, intoStar_cls _ (hy.map e),Part.star_pack]
    refine (Site.loc_list (P := P.up)
      (fun t _ a => ∀ᶠ i in hyperfilter ℕ,
        (F.alg t.reader).read ((B.pull (Up.run a i) (y i)).map t.f)) U.tests
      (fun t ht => ((hy.map t.f).read _).mp (hx t ht))).mono ?_
    intro W a ha
    simp only [res_cls]
    have hs : ∀ᶠ i in hyperfilter ℕ, F.solution U (B.pull (Up.run a i) (y i)) :=
      (eventually_all_finite (List.finite_toSet U.tests)).mpr ha
    exact hs.mono fun _ he => F.cls_whole U e he
  · conv_lhs => unfold whole
    apply Part.star_localize_le
    · intro i V
      exact ⟨_,F.solution_const U Classical.ofNonempty,F.quiet.cls_const (e Classical.ofNonempty)⟩
    intro V z hz
    obtain ⟨y,hy⟩ := Up.eventually_choose (fun _ => .const _ Classical.ofNonempty) hz
    obtain ⟨x,hx⟩ := exists_of_finite (U := V) y
    rw [← pack_congr (hy.mono fun _ h => h.2), ← intoStar_cls _ (hx.map e)]
    refine Part.mem_image _ (F.up.cls_whole U e ?_)
    exact fun t ht => (hx.map t.f).read_of _ (hy.mono fun _ h => h.1 t ht)

theorem transfer_whole :
    F.quiet.transfer (F.whole U e) = F.up.whole U e := by
  rw [transfer, ← whole_image_intoUp, Part.preimage_image_of_mono]

theorem gain_up : F.up.gain U = F.gain U := by
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat U.Letter
  let e : U.Letter ↪ ℤ := ⟨fun x => i x, fun _ _ h => hi (Int.ofNat_inj.mp h)⟩
  rw [← F.up.h_whole U e, ← F.h_whole U e]
  simpa only [transfer_whole, transfer_bot] using F.quiet.h_transfer (F.whole U e) ⊥

variable {F} {L H : Fields S B}

theorem Calibrated.up (hf : F.Calibrated v) : F.up.Calibrated v := by
  intro s t
  change ((F.alg s).up ⊓ (F.alg t).up).Width _ _
  rw [← up_inf]; exact (hf s t).up

omit [OrderBot S] in
theorem Compatible.up (hf : F.Compatible A) : F.up.Compatible A := by
  intro g
  obtain ⟨t,hs,hh⟩ := hf g
  exact ⟨t.up,hs,fun s => (hh s).up⟩

namespace Splits

variable (k : Splits A F L H r)

include k

theorem up : Splits A F.up L.up H.up r :=
  ⟨k.nn,k.le_one,k.lo_sym.up,k.hi_sym.up,k.lo_cal.up,k.hi_cal.up,(by
    intro s
    change (L.alg s).up = _
    rw [k.lo,up_inf]; rfl),
    fun s => up_mono (k.hi s)⟩

theorem h_whole_le :
    h (F.whole U e) (H.quiet.group F.quiet M).part ≤ H.gain U := by
  refine h_le fun _ _ hz => Part.cost_le_loc (Loc.mono hz ?_)
  rintro _ _ ⟨x,hx,he⟩
  rw [← he,group_cost_cls k.quiet_le,price_map _ e.injective]
  exact H.price_le_gain (k.solution_hi hx)

theorem width_mod (hf : F.Calibrated v) (s) :
    (F.alg s).Width H.quiet ((1-r)*v s) := by
  rw [sub_mul,one_mul]
  apply (hf.width s).sub_inf _ k.quiet_le
  rw [← k.lo, ← k.quiet]
  exact k.lo_cal.width s

theorem h_mbox (hf : F.Calibrated v) (s) (m n : ℕ) [NeZero m] :
    h ((F.alg s).mbox F.quiet m n) (H.quiet.group F.quiet (ZMod m)).part =
      ENNReal.ofReal ((1-r)*v s * Real.log (min (n+1) (m:ℝ))) := by
  rw [mbox,h_box_group _ k.quiet_le,← h_box]
  exact (k.width_mod hf s).h_mbox m n

/-- Equivalently take the quotient by a smaller group, using the
bottom-system field at the sensor itself. -/
theorem h_local {s : S} {X : (F.quiet.W M).Part} (hx : X ≤ (F.sections M s).part) :
    h X ((L.alg s).group F.quiet M).part = h X (H.quiet.group F.quiet M).part := by
  rw [k.lo,group_inf k.quiet_le,CategoryTheory.Subobject.part_inf]
  exact h_inf_of_le hx _

end Splits
end Fields

namespace Site

variable [IsDirectedOrder S] (D : (kit S).RealDim) (hd : A.Best D.δ)

include hd

theorem visibility_whole {L H : Fields S (stone D).up}
    (k : Fields.Splits A (fields D).up L H r) (U : Pattern S) (e : U.Letter ↪ M) :
    h ((fields D).quiet.transfer ((fields D).whole U e))
      (H.quiet.group (fields D).quiet.up M).part =
      ENNReal.ofReal ((1-r) * D.δ U) := by
  refine le_antisymm ?_ ?_
  · rw [Fields.transfer_whole]
    exact (k.h_whole_le U e).trans (k.proportion hd (gain_up_ge D) U).2.le
  · rw [ENNReal.ofReal_mul (sub_nonneg.mpr k.le_one),
        ← gain_eq, ← Fields.h_whole _ _ e]
    exact visibility D hd k _

/-- Visibility on base too (by the same gain argument; here deduced by
passing everything to saturation). -/
theorem visibility_base {L H : Fields S (stone D)}
    (k : Fields.Splits A (fields D) L H r)
    (T : ((fields D).quiet.W M).Part) :
    ENNReal.ofReal (1-r) * h T ⊥ ≤
      h T (H.quiet.group (fields D).quiet M).part := by
  conv_rhs => rw [← (fields D).quiet.h_transfer, transfer_group _ k.quiet_le]
  exact visibility D hd k.up _

end Site
end BSDSpec.Skylark.Patterns

end OAI.NumberTheory.BirchSwinnertonDyer
