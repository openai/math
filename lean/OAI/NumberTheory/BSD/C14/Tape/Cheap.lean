module

public import OAI.NumberTheory.BSD.C14.Tape.Values
public import OAI.NumberTheory.BSD.C14.Tape.Rate
public import OAI.NumberTheory.BSD.C14.Dual.Sat

/-!
# Cheap cuts

Lattice operations; top and bottom good. In the low-frequency limit even
at fixed width (not necessarily box mass) stable cheap systems have cost
tending to zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C D : Box}

open AC

variable {u v : X.Cuts} {σ : ℝ}

theorem cheap_bot (X : Loom V p r) : X.Cheap ⊥ := by
  intro B
  simp only [Pi.bot_apply, fee_bot]
  exact tendsto_const_nhds

namespace OK

variable (ok : X.OK) {U W : X.Core B} {w : ℝ}
include ok

theorem fee_submod (hu : (X.slot B 0).DGood U) (hw : (X.slot B 0).DGood W) (w : ℝ) :
    X.fee B w (U ⊓ W) + X.fee B w (U ⊔ W) ≤ X.fee B w U + X.fee B w W := by
  unfold fee
  rw [read_sup, ok.read_inf]
  exact (X.slot B w).fee_submod ((ok.dgood_read_iff _ _).mpr hu) ((ok.dgood_read_iff _ _).mpr hw)

variable [SlotAPI]

theorem fee_sup_le (hu : (X.slot B 0).DGood U) (hw : (X.slot B 0).DGood W) (h : B.m ≤ w) :
    X.fee B w (U ⊔ W) ≤ X.fee B w U + X.fee B w W :=
  (le_add_of_nonneg_left (ok.fee_nonneg h (hu.inf hw))).trans (ok.fee_submod hu hw w)

theorem fee_inf_le (hu : (X.slot B 0).DGood U) (hw : (X.slot B 0).DGood W) (h : B.m ≤ w) :
    X.fee B w (U ⊓ W) ≤ X.fee B w U + X.fee B w W :=
  (le_add_of_nonneg_right (ok.fee_nonneg h (hu.sup hw))).trans (ok.fee_submod hu hw w)

theorem cheap_of_bound (hu : ∀ B, (X.slot B 0).DGood (u B))
    (f : Box → ℝ) (hf : ∀ B : Box, Tendsto (fun t => f (B.shift t)) atBot (𝓝 0))
    (h : ∀ B, X.fee B B.m (u B) ≤ f B) : X.Cheap u :=
  fun B => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf B)
    (fun _ => ok.fee_nonneg le_rfl (hu _)) (fun _ => h _)

theorem cheap_top : X.Cheap ⊤ := by
  obtain ⟨c, hc⟩ := ok.degree_bound
  refine ok.cheap_of_bound (fun B => (X.slot B 0).dgood_top)
    (fun B => X.rho * B.budget c B.m) ?_ (fun B => (ok.fee_top B B.m).le.trans (hc B B.m))
  intro B
  simp only [Box.budget, Box.shift_M, Box.shift_m, Box.shift_h, Box.shift_band, Band.shift_ell]
  have h := Real.tendsto_exp_atBot.const_mul B.M
  simpa only [mul_zero, zero_mul] using
    (h.mul_const (B.m + c * B.h * Real.log (2 / B.band.ell))).const_mul X.rho

end OK

namespace Cheap

variable [SlotAPI] (ok : X.OK) (h : X.Cheap u)
include ok h

section
variable (k : X.Cheap v) (hu : ∀ B, (X.slot B 0).DGood (u B)) (hv : ∀ B, (X.slot B 0).DGood (v B))
include k hu hv

theorem sup : X.Cheap (u ⊔ v) := by
  refine ok.cheap_of_bound (fun B => (hu B).sup (hv B)) _ ?_
    (fun B => ok.fee_sup_le (hu B) (hv B) le_rfl)
  intro B
  exact zero_add (0 : ℝ) ▸ ((h B).add (k B))

theorem inf : X.Cheap (u ⊓ v) := by
  refine ok.cheap_of_bound (fun B => (hu B).inf (hv B)) _ ?_
    (fun B => ok.fee_inf_le (hu B) (hv B) le_rfl)
  intro B
  exact zero_add (0 : ℝ) ▸ ((h B).add (k B))

end

variable [A.TorsionComplete]

omit h in
theorem rate_small (hu : ∀ B, X.Stable (u B)) (B : Box) :
    Tendsto (fun t => X.rate (u (B.shift t))) atBot (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => (hu _).rate_nonneg ok) (fun _ => (hu _).rate_mono ok (ok.stable_top _) le_top)
  simp only [ok.rate_top, Box.shift_M]
  simpa only [mul_zero] using (Real.tendsto_exp_atBot.const_mul B.M).const_mul X.rho

theorem tendsto_fee [SharpAPI] (hu : ∀ B, X.Stable (u B)) (B : Box) (w : ℝ) :
    Tendsto (fun t => X.fee (B.shift t) w (u _)) atBot (𝓝 0) := by
  have g := ((rate_small ok hu B).const_mul (w - B.m)).add (h B)
  rw [mul_zero, zero_add] at g
  refine g.congr fun t => ?_
  rw [← B.shift_m t, ← (hu _).fee_sub ok, sub_add_cancel]

end Cheap

theorem Good.tendsto_fee [SlotAPI] [SharpAPI] [A.TorsionComplete]
    (ok : X.OK) (g : X.Good u σ) (B : Box) (w : ℝ) :
    Tendsto (fun t => X.fee (B.shift t) w (u _)) atBot (𝓝 0) :=
  g.cheap.tendsto_fee ok g.stable B w

/-! ## Trivial systems -/

theorem red_bot (X : Loom V p r) (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    X.red q t B w ⊥ = ⊥ := by
  exact bot_unique (X.bar_bot q t B w).le

theorem OK.red_top (ok : X.OK) (q : pr) (t : ℝ) (B : Box) (w : ℝ) :
    X.red q t B w ⊤ = ⊤ := by
  exact top_unique (ok.bar_top q t B w).ge

theorem good_bot (X : Loom V p r) : X.Good ⊥ 0 where
  stable := X.stable_bot
  le_rest _ := bot_le
  len_eq B := by rw [Pi.bot_apply, DCut.len_bot, mul_zero]
  cheap := X.cheap_bot
  crossing q t _ _ w := by rw [redImage, Pi.bot_apply, red_bot, Hom.dmap_bot]; exact bot_le

theorem OK.good_top [SlotAPI] (ok : X.OK) : X.Good ⊤ 1 where
  stable := ok.stable_top
  le_rest _ := by rw [Pi.top_apply, Pi.top_apply, rest_top]
  len_eq B := by rw [Pi.top_apply, ok.len_top_slot, mul_one]
  cheap := ok.cheap_top
  crossing q t _ h w := by
    rw [redImage, redImage, ← (ok.hasCross q ⟨_, h⟩).eval w, Hom.comp_dmap,
      Pi.top_apply, Pi.top_apply, ok.red_top, ok.red_top]
    exact Hom.dmap_mono _ le_top

theorem Good.single [SlotAPI] (ok : X.OK) (g : X.Good u σ) {s : ℝ} (hs : 0 ≤ s) :
    X.GoodFlag (X.single u s) :=
  g.single_of ok.good_top X.good_bot hs

/-! ## Soft cuts and a criterion -/

/-- Fields of `Good` other than length and crossings. -/
structure Soft (X : Loom V p r) (u : X.Cuts) : Prop where
  stable (B : Box) : X.Stable (u B)
  le_rest {C B : Box} (h : C ≤ B) : u C ≤ X.rest h (u B)
  cheap : X.Cheap u

theorem Good.soft (g : X.Good u σ) : X.Soft u :=
  ⟨g.stable, g.le_rest, g.cheap⟩

variable [SlotAPI]

namespace Soft

variable (ok : X.OK)
include ok

theorem sup (hu : X.Soft u) (hv : X.Soft v) : X.Soft (u ⊔ v) where
  stable B := (hu.stable B).sup (hv.stable B)
  le_rest h := sup_le ((hu.le_rest h).trans (X.rest_mono h le_sup_left))
    ((hv.le_rest h).trans (X.rest_mono h le_sup_right))
  cheap := hu.cheap.sup ok hv.cheap (fun B => (hu.stable B).dgood) (fun B => (hv.stable B).dgood)

theorem inf (hu : X.Soft u) (hv : X.Soft v) : X.Soft (u ⊓ v) where
  stable B := (hu.stable B).inf ok (hv.stable B)
  le_rest h := by
    rw [Pi.inf_apply, Pi.inf_apply, rest_inf]
    exact inf_le_inf (hu.le_rest h) (hv.le_rest h)
  cheap := hu.cheap.inf ok hv.cheap (fun B => (hu.stable B).dgood) (fun B => (hv.stable B).dgood)

variable {ι : Type*} [Finite ι] {x : ι → X.Cuts}

theorem iSup (h : ∀ i, X.Soft (x i)) : X.Soft (⨆ i, x i) := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction X.good_bot.soft (fun _ ha _ hb => ha.sup ok hb) fun i _ => h i

theorem iInf (h : ∀ i, X.Soft (x i)) : X.Soft (⨅ i, x i) := by
  let := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ok.good_top.soft (fun _ ha _ hb => ha.inf ok hb) fun i _ => h i

end Soft

/-- Criterion for a join of good cuts to be good. The hypotheses on length
and on specialization can both be proved generically for suitable grid
joins. -/
theorem Good.iSup [A.TorsionComplete] (ok : X.OK) {ι : Type*} [Finite ι] {x : ι → X.Cuts}
    (g : ∀ i, ∃ σ, X.Good (x i) σ)
    (len_eq : ∀ B, len (⨆ i, x i B) = X.rho * B.m * σ)
    (bar : ∀ q : pr, ∀ {t : ℝ}, 0 < t → ∀ B w,
      X.bar q t B w (⨆ i, x i B) ≤ ⨆ i, X.bar q t B w (x i B)) :
    X.Good (⨆ i, x i) σ := by
  have h := Soft.iSup ok fun i => (g i).choose_spec.soft
  refine ⟨h.stable, h.le_rest, ?_, h.cheap, ?_⟩
  · intro B; rw [iSup_apply, len_eq]
  intro C B q t ht hc w
  rw [iSup_apply, iSup_apply]
  change (((V.place q).redL t).map (X.eval C w).obj).dmap (X.bar q t C w (⨆ i, x i C)) ≤
    (((V.place q).redL t).map (X.eval B w).obj).dmap (X.bar q t B w (⨆ i, x i B))
  refine (Hom.dmap_mono _ (bar q ht C w)).trans ?_
  rw [Hom.dmap_iSup]
  refine iSup_le fun i => le_trans ?_ (Hom.dmap_mono _ (X.bar_mono q t B w
    (le_iSup (fun j => x j B) i)))
  exact (g i).choose_spec.crossing q ht hc w

end OAI.NumberTheory.BSD.C14.Loom
