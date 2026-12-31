module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.Sat
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gap.RegRank
public import OAI.NumberTheory.Langlands.BlochKato.Section.Packing

/-!
# One normalization step for a family lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- Pure-axis length data for a single normalization step. -/
structure Unary (i : Bool) (g : ℝ → Gap F) : Prop where
  lower (a) : (g a).Lower
  cut (a) {p : D.pr} {b} (hp : D.deg p = wp i b 0) (x y) :
    g a (F.cut p x) (F.cut p y) = g (a - b) x y
  pr (p : D.pr) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ a, g a (F.scalar p) ⊥ = ofReal (a - D.deg p i) * c

variable {F} {i : Bool} {g : ℝ → Gap F}

/-- Sequence of normalized gaps. -/
def scaled (g : ℝ → Gap F) (a : ℝ) : Gap F :=
  ofReal (1 / a) • g a

/-- Regularized limit. -/
def mean (g : ℝ → Gap F) : Gap F := Gap.reg atTop (scaled g)

namespace Unary

variable (h : F.Unary i g) {p : D.pr} {x : F}
include h

theorem vanish (hx : x ≤ F.scalar p) {a} (ha : a ≤ D.deg p i) :
    g a x ⊥ = 0 := by
  obtain ⟨c, -, e⟩ := h.pr p
  refine nonpos_iff_eq_zero.mp (((g a).mono_left hx).trans ?_)
  rw [e, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ha), zero_mul]

theorem packs (hx : x ≤ F.scalar p) :
    Packs (D.deg p i) (fun a => g a x ⊥) where
  vanish := h.vanish hx
  add {a b} ha hb := by
    let c := a + b - D.deg p i
    obtain ⟨u,hu,eu⟩ := D.axis i (sub_nonneg.mpr hb)
    obtain ⟨v,hv,dis,ev⟩ := D.fresh i (show (0:D) ≤ u from hu) (sub_nonneg.mpr ha)
    have e : (u : D) ⊔ v = u + (v : D) := by
      simpa only [dis, zero_add] using inf_add_sup (u:D) v
    have h0 : g c (F.cut u x ⊓ F.cut v x) ⊥ = 0 := by
      apply h.vanish (p := u + v + p)
      · refine (inf_le_inf ((F.cut u).monotone hx) ((F.cut v).monotone hx)).trans ?_
        rw [cut_scalar, cut_scalar, ← scalar_sup, ← sup_add, e]
        exact le_rfl
      · simp only [Submodule.coe_add, map_add, eu, ev, Pi.add_apply, wp_self]
        dsimp [c]
        linarith
    have ea : g c (F.cut u x) ⊥ = g a x ⊥ := by
      simpa only [OrderIso.map_bot, show c - (b - D.deg p i) = a by dsimp [c]; ring] using
        h.cut c eu x ⊥
    have eb : g c (F.cut v x) ⊥ = g b x ⊥ := by
      simpa only [OrderIso.map_bot, show c - (a - D.deg p i) = b by dsimp [c]; ring] using
        h.cut c ev x ⊥
    rw [← ea, ← eb, (g c).split _ (bot_le (a := F.cut v x)), h0, add_zero,
      ← (g c).add (F.cut_le hv x) bot_le]
    exact add_le_add ((g c).mono_left (F.cut_le hu x)) le_rfl

theorem peak_fin (hx : x ≤ F.scalar p) :
    peak (D.deg p i) (fun a => g a x ⊥) ≠ ⊤ := by
  obtain ⟨c,hc,e⟩ := h.pr p
  refine ne_top_of_le_ne_top hc ?_
  apply le_of_tendsto_of_tendsto' (h.packs hx).tendsto
      (Packs.ratio_mul tendsto_id (D.deg p i) tendsto_const_nhds)
  intro a
  rw [← e]
  exact mul_le_mul_right ((g a).mono_left hx) _

theorem mean_eq (hx : x ≤ F.scalar p) :
    mean g x ⊥ = peak (D.deg p i) (fun a => g a x ⊥) := by
  let r y := peak (D.deg p i) (fun a => g a (y ⊓ F.scalar p) ⊥)
  suffices mean g x ⊥ = r x by simpa [r, inf_eq_left.mpr hx] using this
  exact Gap.reg_rank (r := r) (fun _ => (h.packs inf_le_right).tendsto)
    (fun _ => h.peak_fin inf_le_right)
    (by
      intro κ _ y dy
      unfold r peak
      refine iSup_le fun a => ?_
      have d := dy.mono_comp _ (g := (· ⊓ F.scalar p)) (fun _ _ h => inf_le_inf h le_rfl)
      dsimp only [Function.comp_def] at d ⊢
      rw [iSup_inf_dir dy, h.lower a d, ENNReal.mul_iSup]
      exact iSup_mono fun _ => le_iSup_of_le a le_rfl)
    hx

theorem rank_limit (hx : x ≤ F.scalar p) :
    Gap.HasLimit atTop (scaled g) (mean g) x ⊥ := by
  constructor
  · rw [h.mean_eq hx]; exact h.peak_fin hx
  · rw [h.mean_eq hx]; exact (h.packs hx).tendsto

theorem limit (hx : F.Small x) (y) : Gap.HasLimit atTop (scaled g) (mean g) x y := by
  obtain ⟨p,hp⟩ := hx
  exact .gap bot_le (h.rank_limit hp) (h.rank_limit (inf_le_left.trans hp))

theorem upper (hx : x ≤ F.scalar p) (a) :
    g a x ⊥ ≤ ofReal (a - D.deg p i) * mean g x ⊥ := by
  rw [h.mean_eq hx]
  exact (h.packs hx).upper a

end Unary

theorem lower_mean (g : ℝ → Gap F) : (mean g).Lower := Gap.lower_reg _ _

theorem Unary.mean_cut {g' : ℝ → Gap F}
    (h : F.Unary i g) (h' : F.Unary i g') (p : D.pr) (c : ℝ)
    (e : ∀ a x y, g a (F.cut p x) (F.cut p y) = g' (a - c) x y)
    (x y) : mean g (F.cut p x) (F.cut p y) = mean g' x y := by
  have sm {x} (hx : F.Small x) : mean g (F.cut p x) (F.cut p y) = mean g' x y := by
    apply tendsto_nhds_unique (h.limit (hx.cut p) _).lim
    have t : Tendsto (fun a => a - c) atTop atTop := by
      simp only [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
    refine (Packs.ratio_mul tendsto_id c ((h'.limit hx y).lim.comp t)).congr' ?_
    filter_upwards [eventually_gt_atTop c] with a ha
    simp only [id_eq, Function.comp_apply, scaled, Gap.smul_apply]
    rw [← mul_assoc (ofReal (a - c)), mul_comm (ofReal (a - c)),
        Packs.inv_mul _ (sub_pos.mpr ha), one_mul, e]
  have d := F.inf_pr_dir x
  have d' : Directed (· ≤ ·) (fun q : D.pr => F.cut p (x ⊓ F.scalar q)) :=
    d.mono_comp _ (g := F.cut p) (fun _ _ h => (F.cut p).monotone h)
  rw [← F.exhaust_inf x, OrderIso.map_iSup, lower_mean g d', lower_mean g' d]
  exact iSup_congr fun q => sm ⟨q,inf_le_right⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
