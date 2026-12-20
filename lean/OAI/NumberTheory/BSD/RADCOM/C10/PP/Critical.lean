module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Pivot
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Critical exits and term ranks

* Adding pins to a desk (`Desk.Adds`) multiplies mass by residual
  determinant to power `a`. Critical exit is bijective onto old
  core times windows. Consequently lengths of cuts can be compared:
  under containment in plate times old cut, normalized length can
  only decrease.
* Using also PP laws, in a split installation, term ranks after an
  arbitrary exit are given by rank-nullity with the same multiplier;
  at the critical exit the kernel term has rank zero.

Here a pin critical exit, for list R, colors t, old covariance X, is

`s.pinProject R t (pivots (R.res X))`

targeting the corresponding `s.pinWindows ...`. In split installations
`t = pinTint α`. Use `Kit.pinProject_on` for typing
(`Actual.Arrows`); `Term.exit_lift_le` gives containment in a left
amplification for exit after lift (`PP.Transit`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable (s : Kit) {I : Type} [Fintype I] {P R Q : Pins I}

namespace Kit
variable [s.PlugLaw]

theorem rk_pivot_windows (R : Pins I) (t : R.J ↪ Shade)
    {S : HMat R.J} (h : S.PosDef) (hle : S ≤ 1) :
    (s.pinWindows R t (pivots S)).rk = S.det ^ s.a := by
  rw [s.rk_pinWindows R t _ (pivots_pos h) (pivots_le_one h hle), Finset.prod_pow,
    prod_pivots h]

theorem rk_res_windows (R : Pins I) (t : R.J ↪ Shade)
    {X : HMat I} (hx : 0 ≤ X) (h : (R.res X).PosDef) :
    (s.pinWindows R t (pivots (R.res X))).rk = (R.res X).det ^ s.a :=
  s.rk_pivot_windows R t h (R.res_le_one hx)

end Kit

namespace Desk

variable {d d' : Desk} [s.RankLaw]

theorem len_core_pos (h : d.P.base.PosDef) : 0 < len (d.core s) := by
  rw [s.len_core _ h]
  exact pow_pos h.det_pos _

namespace Adds

variable {f : I ↪ d.I} {α : R.J ↪ ℕ} (k : d.Adds d' f R α)
include k

theorem len_core (h : d'.P.base.PosDef) :
    len (d'.core s) = len (d.core s) * (R.res (d.seen f)).det ^ s.a := by
  rw [s.len_core _ h, s.len_core _ (k.base_pos h), k.det_base (k.base_pos h), mul_pow]

variable [s.AtomLaw]
local notation "r" => pivots (R.res (d.seen f))
local notation "p" => s.pinProject R (pinTint α) r
local notation "W" => s.pinWindows R (pinTint α) r
local notation "g" => (Ob.id (d.board s) * p)

theorem critical (h : d'.P.base.PosDef) :
    d'.core s ⊓ (g).ker = ⊥ ∧ (g).map (d'.core s) = d.core s * (W).full := by
  rw [k.core_eq s]
  exact s.critical k.joint (k.base_pos h) (k.res_pos h)

omit [s.RankLaw] in
private theorem core_le_src : d'.core s ≤ (g).src.full := by
  rw [src_mul, src_id, Kit.src_pinProject, ← k.board s]
  exact d'.core_le s

variable {Y : s.N.Ob} {u v : s.N.Cut}

/-- Critical injectivity persists after amplification and restriction. -/
theorem critical_ker (h : d'.P.base.PosDef)
    (hv : v ≤ d'.core s * Y.full) :
    v ⊓ (g * Y.id).ker = ⊥ := by
  apply le_bot_iff.mp
  refine (inf_le_inf_right _ hv).trans ?_
  rw [ker_mul_id, ← inf_mul_cut (k.core_le_src s) (ker_le_full _) le_rfl,
    (k.critical s h).1, bot_mul_cut]

theorem len_map_critical (h : d'.P.base.PosDef)
    (hv : v ≤ d'.core s * Y.full) :
    len ((g * Y.id).map v) = len v := by
  have hv' : v ≤ (g * Y.id).src.full := by
    rw [src_mul, src_id]
    exact hv.trans (mul_le_full (k.core_le_src s) le_rfl)
  have := (g * Y.id).len_map_add hv'
  rwa [k.critical_ker s h hv, Cut.len_bot, add_zero] at this

omit [s.RankLaw] in
theorem map_le (hu : u ≤ (d.board s * Y).full)
    (hle : v ≤ (s.plate R (pinTint α)).full * u) :
    (g * Y.id).map v ≤ (W).full * u := by
  have hc : Commute (d.board s).id p := by
    apply commute_of_apart
    · rw [src_id, Kit.src_pinProject]
      exact k.apart s
    · rw [tgt_id, Kit.tgt_pinProject]
      exact k.apart_windows s _
  rw [hc.eq, mul_assoc, ← Ob.id_mul]
  refine (Arr.map_mono _ hle).trans ?_
  rwₒ [map_mul_id]
  exact mul_le_mul' (by wt) le_rfl

theorem len_le (h : d'.P.base.PosDef)
    (hu : u ≤ (d.board s * Y).full)
    (hv : v ≤ d'.core s * Y.full)
    (hle : v ≤ (s.plate R (pinTint α)).full * u) :
    len v ≤ (R.res (d.seen f)).det ^ s.a * len u := by
  rw [← k.len_map_critical s h hv]
  refine (len_mono (k.map_le s hu hle)).trans ?_
  rw [Cut.len_mul le_rfl hu, Ob.len_full,
    s.rk_res_windows R _ (d.seen_pos (k.base_pos h) f).nonneg (k.res_pos h)]

/-- Adding cannot increase normalized length. -/
theorem len_div_le (h : d'.P.base.PosDef)
    (hu : u ≤ (d.board s * Y).full)
    (hv : v ≤ d'.core s * Y.full)
    (hle : v ≤ (s.plate R (pinTint α)).full * u) :
    len v / len (d'.core s) ≤ len u / len (d.core s) := by
  have hm := len_core_pos s (k.base_pos h)
  rw [div_le_div_iff₀ (len_core_pos s h) hm]
  refine (mul_le_mul_of_nonneg_right (k.len_le s h hu hv hle) hm.le).trans ?_
  rw [k.len_core s h]
  exact le_of_eq (by ring)

end Adds
end Desk

/-! ## Weighing pairs -/

variable {X : HMat I}

section
variable [s.PPRank]
include s

namespace Pins.Legal

theorem exists_ctx_colors_uses (h : P.Legal X) (α : P.J ↪ ℕ) (S : Finset ℕ) :
    ∃ c : Ctx P, c.Weighs X ∧ c.colors = α ∧ c.Uses S := by
  obtain ⟨c,w⟩ := h.exists_ctx s
  obtain ⟨d,⟨e⟩,h⟩ := c.exists_iso_colors_uses α S
  exact ⟨d,w.iso e,h⟩

theorem exists_ctx_colors (h : P.Legal X) (α : P.J ↪ ℕ) :
    ∃ c : Ctx P, c.Weighs X ∧ c.colors = α := by
  obtain ⟨c,w,h,_⟩ := h.exists_ctx_colors_uses s α ∅
  exact ⟨c,w,h⟩

theorem exists_ctx_fresh {J : Type} [Finite J] (h : P.Legal X) (α : J ↪ ℕ) :
    ∃ c : Ctx P, c.Weighs X ∧ c.Fresh α := by
  obtain ⟨c,w⟩ := h.exists_ctx s
  obtain ⟨d,⟨e⟩,h⟩ := c.exists_iso_fresh α
  exact ⟨d,w.iso e,h⟩

end Pins.Legal

/-- Pair existence with given weight before. For positive residual
the right side weighs the updated covariance, by `weighs_after`. -/
theorem PinSplit.exists_pair_weighs (t : PinSplit P R Q)
    (α : R.J ↪ ℕ) (h : P.Legal X) :
    ∃ c d, Nonempty (t.Pair α c d) ∧ c.Weighs X := by
  obtain ⟨c,w,h⟩ := h.exists_ctx_fresh s α
  exact ⟨c,_,⟨t.pair_install h⟩,w⟩

end

theorem PinSplit.Pair.len_core [s.RankLaw] {t : PinSplit P R Q}
    {α : R.J ↪ ℕ} {c : Ctx P} {d : Ctx Q}
    (j : t.Pair α c d) (w : c.Weighs X) (hp : (R.res X).PosDef) :
    len (d.core s) = len (c.core s) * (R.res X).det ^ s.a := by
  rw [j.adds.len_core s ((j.pos_iff w).mpr hp), w.seen]

/-! ## Term ranks -/

variable {s} {Y : s.N.Ob}

namespace Term

theorem rk_lamp [s.PPRank] (h : P.Legal X) (U : Term s P Y) (W : s.N.Ob) :
    (U.lamp W).rk X = W.rk * U.rk X := by
  rw [lamp, rk_map_of_mono h (swap_on ..) (mono_swap ..), rk_amp h, mul_comm]

variable [s.PPLaw]
    (t : PinSplit P R Q) (α : R.J ↪ ℕ) (M : Term s Q Y)

theorem demote_inf_promote (U : Term s P (s.plate R (pinTint α) * Y)) :
    (M ⊓ t.promote α U).demote t α = M.demote t α ⊓ U := by
  apply ext_pair_left t α
  intro c d j
  rw [j.eval_demote, eval_inf, eval_inf, j.eval_demote, j.eval_promote, ← inf_assoc,
    inf_eq_left.mpr (inf_le_left.trans (M.eval_le d))]

theorem demote_ker (p : s.N.Arr) :
    (M.ker t α p).demote t α =
      M.demote t α ⊓ (⊥ : Term s P (p.tgt * Y)).comap _ (p * Y.id) :=
  M.demote_inf_promote t α _

variable [s.PPRank] [s.RankLaw]
    (h : P.Legal X) (hp : (R.res X).PosDef)
include h hp

theorem rk_demote :
    (M.demote t α).rk X = (R.res X).det ^ s.a * M.rk (R.after X) := by
  obtain ⟨c,d,⟨j⟩,w⟩ := t.exists_pair_weighs s α h
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, j.eval_demote,
    (j.weighs_after w hp).len_eval (t.legal_after h hp),
    j.len_core s w hp, mul_assoc]

theorem rk_exit {p : s.N.Arr} {W : s.N.Ob} (ht : p.tgt = W) :
    (M.exit t α W p).rk X = (R.res X).det ^ s.a *
      (M.rk (R.after X) - (M.ker t α p).rk (R.after X)) := by
  subst W
  rw [mul_sub, ← M.rk_demote t α h hp, ← (M.ker t α p).rk_demote t α h hp,
    eq_sub_iff_add_eq, demote_ker]
  exact rk_map_add h ..

variable [s.AtomLaw]
local notation "r" => pivots (R.res X)
local notation "p" => s.pinProject R (pinTint α) r
local notation "W" => s.pinWindows R (pinTint α) r

theorem rk_ker_critical :
    (M.ker t α p).rk (R.after X) = 0 := by
  obtain ⟨c,d,⟨j⟩,w⟩ := t.exists_pair_weighs s α h
  have wd := j.weighs_after w hp
  have ker := j.adds.critical_ker s wd.pos (M.eval_le d)
  rw [w.seen] at ker
  apply mul_left_cancel₀ (wd.pos_core s).ne'
  rw [← wd.len_eval (t.legal_after h hp), j.eval_ker M (s.src_pinProject ..),
    ker, Cut.len_bot, mul_zero]

theorem rk_exit_critical :
    (M.exit t α W p).rk X = (R.res X).det ^ s.a * M.rk (R.after X) := by
  rw [M.rk_exit t α h hp (s.tgt_pinProject ..), M.rk_ker_critical t α h hp, sub_zero]

/-- Rank can only drop upon lift installing pins. -/
theorem rk_lift_le (U : Term s P Y) :
    (U.lift t.left).rk (R.after X) ≤ U.rk X := by
  obtain ⟨α,_⟩ := freshColors (Set.finite_empty (α := ℕ)) R.J
  have := rk_mono h (U.exit_lift_le t α (s.pinProject_on _ _ r))
  rw [rk_exit_critical t α _ h hp, rk_lamp h,
    s.rk_res_windows R _ h.pos.nonneg hp] at this
  exact le_of_mul_le_mul_left this (pow_pos hp.det_pos _)

end Term
end OAI.NumberTheory.BSD.RADCOM.C10
