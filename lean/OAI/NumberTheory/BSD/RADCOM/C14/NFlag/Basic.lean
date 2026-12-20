module

public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Defs
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Wt

/-!
# Normalized flags: localization

Switch hosts and use `flag_at X` to rewrite a goal in terms of the
ordinary flags on `NC X`. Host side conditions use `wt`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {X Y : C.Ob} {U : C.Cut}

namespace NC

attribute [wt] NC.le

@[simp] theorem val_top : (⊤ : NC X).val = X.full := rfl
@[simp] theorem val_bot : (⊥ : NC X).val = ⊥ := rfl
@[simp] theorem val_inf (a b : NC X) : (a ⊓ b).val = a.val ⊓ b.val := rfl
@[simp] theorem val_sup (a b : NC X) : (a ⊔ b).val = a.val ⊔ b.val := rfl
theorem le_def {a b : NC X} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

variable [C.Length]

theorem len_eq (a : NC X) : len a = len a.val / X.rk := by
  rw [len_factor]
  rcases X.rk_nonneg.eq_or_lt with h|h
  · have ha : len a.val = 0 := le_antisymm ((len_mono a.le).trans h.ge) a.val.len_nonneg
    simp only [ha, mul_zero, zero_div]
  rw [Rescale.factor_eq (inv_pos.2 h), div_eq_inv_mul]

theorem gap_eq (a b : NC X) : gap a b = gap a.val b.val / X.rk := by
  rw [gap, gap, len_eq, len_eq, val_inf, sub_div]

variable [C.Complete]

theorem dist_eq (a b : NC X) : dist a b = dist a.val b.val / X.rk := by
  rw [dist_eq_d1, Cut.dist_eq, d1, d1, gap_eq, gap_eq, add_div]

theorem total_eq (X : C.Ob) : total (NC X) = X.rk / X.rk := len_eq ⊤

theorem total_one (h : 0 < X.rk) : total (NC X) = 1 :=
  (total_eq X).trans (div_self h.ne')

theorem rate_one (h : 0 < X.rk) : rate (F (NC X)) = 1 :=
  (rate_F _).trans (total_one h)

theorem rate_le_one (X : C.Ob) : rate (F (NC X)) ≤ 1 := by
  rw [rate_F, total_eq]
  by_cases h : X.rk = 0
  · simp [h]
  · rw [div_self h]

end NC

@[simp] theorem val_nc (h : U ≤ X.full) : (X.nc U).val = U := inf_of_le_left h

@[simp] theorem nc_val (a : NC X) : X.nc a.val = a := NC.ext (val_nc a.le)

variable [C.Length] [C.Complete]

namespace NFlag

variable {x y z : C.NFlag}

@[simp, wt] theorem host_mk (X : C.Ob) (f : F (NC X)) : (mk X f).host = X := rfl
@[simp] theorem val_mk (X : C.Ob) (f : F (NC X)) : (mk X f).val = f := rfl
@[simp] theorem mk_val (x : C.NFlag) : mk x.host x.val = x := rfl

theorem valAt_host (x : C.NFlag) : x.valAt x.host = x.val := by
  rw [valAt, dite_eq_left rfl]

theorem valAt_mk (X : C.Ob) (f : F (NC X)) : (mk X f).valAt X = f := valAt_host _

theorem mk_valAt (h : x.host = X) : mk X (x.valAt X) = x := by
  subst X; rw [valAt_host, mk_val]

theorem eq_at (X : C.Ob) (hx : x.host = X) (hy : y.host = X) :
    x = y ↔ x.valAt X = y.valAt X :=
  ⟨by rintro rfl; rfl, fun e => by rw [← mk_valAt hx, ← mk_valAt hy, e]⟩

theorem le_at (X : C.Ob) (hx : x.host = X) (hy : y.host = X) :
    x ≤ y ↔ x.valAt X ≤ y.valAt X := by
  subst X
  change _ ∧ _ ↔ _
  rw [valAt_host, and_iff_right hy.symm]

instance : PartialOrder C.NFlag where
  le_refl x := (le_at _ rfl rfl).mpr le_rfl
  le_trans x y z h h' := by
    have e := h.1
    have e' := h'.1
    rw [le_at _ e rfl] at h
    rw [le_at _ rfl e'.symm] at h'
    exact (le_at _ e e'.symm).mpr (h.trans h')
  le_antisymm x y h h' := by
    have e := h.1
    rw [le_at _ e rfl] at h
    rw [le_at _ rfl e] at h'
    exact (eq_at _ e rfl).mpr (le_antisymm h h')

theorem host_eq (h : x ≤ y) : x.host = y.host := h.1

@[wt] theorem cut_le (x : C.NFlag) (t : ℝ) : x.cut t ≤ x.host.full := NC.le _

theorem cut_at (X : C.Ob) (hx : x.host = X) (t : ℝ) :
    x.cut t = (OAI.NumberTheory.HeckeWeil.AR.cut (x.valAt X) t : NC X).val := by
  subst X
  rw [valAt_host]; rfl

open scoped unitInterval

@[wt, simp] theorem host_add (x y : C.NFlag) :
    (x + y).host = x.host := rfl

theorem valAt_add {X : C.Ob} (hx : x.host = X) :
    (x + y).valAt X = cadd (x.valAt X) (y.valAt X) := by
  subst X; rw [show (x + y).valAt x.host = (x + y).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_inf (x y : C.NFlag) :
    (x ⊓ y).host = x.host := rfl

theorem valAt_inf {X : C.Ob} (hx : x.host = X) :
    (x ⊓ y).valAt X = (x.valAt X) ⊓ (y.valAt X) := by
  subst X; rw [show (x ⊓ y).valAt x.host = (x ⊓ y).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_sup (x y : C.NFlag) :
    (x ⊔ y).host = x.host := rfl

theorem valAt_sup {X : C.Ob} (hx : x.host = X) :
    (x ⊔ y).valAt X = (x.valAt X) ⊔ (y.valAt X) := by
  subst X; rw [show (x ⊔ y).valAt x.host = (x ⊔ y).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_smul (x : C.NFlag) (t : ℝ) :
    (t • x).host = x.host := rfl

theorem valAt_smul {X : C.Ob} (hx : x.host = X) (t : ℝ) :
    (t • x).valAt X = dil t (x.valAt X) := by
  subst X; rw [show (t • x).valAt x.host = (t • x).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_mix (x y : C.NFlag) (t : I) :
    (x.mix y t).host = x.host := rfl

theorem valAt_mix {X : C.Ob} (hx : x.host = X) (t : I) :
    (x.mix y t).valAt X = chord (x.valAt X) (y.valAt X) t := by
  subst X; rw [show (x.mix y t).valAt x.host = (x.mix y t).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_shift (x : C.NFlag) (t : ℝ) :
    (x.shift t).host = x.host := rfl

theorem valAt_shift {X : C.Ob} (hx : x.host = X) (t : ℝ) :
    (x.shift t).valAt X = OAI.NumberTheory.HeckeWeil.AR.shift (x.valAt X) t := by
  subst X; rw [show (x.shift t).valAt x.host = (x.shift t).val from valAt_host _, valAt_host]; rfl

@[wt, simp] theorem host_clip (x : C.NFlag) (u v : ℝ) :
    (x.clip u v).host = x.host := rfl

theorem valAt_clip {X : C.Ob} (hx : x.host = X) (u v : ℝ) :
    (x.clip u v).valAt X = OAI.NumberTheory.HeckeWeil.AR.clip (x.valAt X) u v := by
  subst X; rw [show (x.clip u v).valAt x.host = (x.clip u v).val from valAt_host _, valAt_host]; rfl

theorem Simple_at (X : C.Ob) (hx : x.host = X) :
    x.Simple ↔ OAI.NumberTheory.ShaFiniteness.Simple (x.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem InCap_at (X : C.Ob) (hx : x.host = X) (u v : ℝ) :
    x.InCap u v ↔ OAI.NumberTheory.HeckeWeil.AR.InCap u v (x.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem mean_at (X : C.Ob) (hx : x.host = X) :
    x.mean = len (x.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem size_at (X : C.Ob) (hx : x.host = X) :
    x.size = OAI.NumberTheory.HeckeWeil.AR.size (x.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem law_at (X : C.Ob) (hx : x.host = X) :
    x.law = OAI.NumberTheory.HeckeWeil.AR.displ 0 (x.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem d₁_at (X : C.Ob) (hx : x.host = X) :
    x.d₁ y = d1 (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem d₂_at (X : C.Ob) (hx : x.host = X) :
    x.d₂ y = dist (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem gap_at (X : C.Ob) (hx : x.host = X) :
    x.gap y = OAI.NumberTheory.HeckeWeil.AR.gap (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem pair_at (X : C.Ob) (hx : x.host = X) :
    x.pair y = OAI.NumberTheory.HeckeWeil.AR.pair (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem displ_at (X : C.Ob) (hx : x.host = X) :
    x.displ y = OAI.NumberTheory.HeckeWeil.AR.displ (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

theorem call_at (X : C.Ob) (hx : x.host = X) :
    x.call y = OAI.NumberTheory.HeckeWeil.AR.call (x.valAt X) (y.valAt X) := by
  subst X; rw [valAt_host]; rfl

@[wt, simp] theorem host_anchor (X : C.Ob) (t : ℝ) : (X.anchor t).host = X := rfl
@[wt, simp] theorem host_indic (X : C.Ob) (U : C.Cut) : (X.indic U).host = X := rfl
@[wt, simp] theorem host_flag (X : C.Ob) (g : ℝ → C.Cut) : (X.flag g).host = X := rfl
@[wt, simp] theorem host_joinF (X : C.Ob) {ι : Type*} (s : Finset ι) (f : ι → C.NFlag) :
    (X.joinF s f).host = X := rfl

theorem valAt_anchor (h : X = Y) (t : ℝ) :
    (X.anchor t).valAt Y = OAI.NumberTheory.HeckeWeil.AR.anchor t := by subst Y; exact valAt_host _

theorem valAt_indic (h : X = Y) (U : C.Cut) :
    (X.indic U).valAt Y = OAI.NumberTheory.ShaFiniteness.indic (Y.nc U) := by subst Y; exact valAt_host _

@[wt, simp] theorem host_act (f : C.Arr) (x : C.NFlag) :
    (f.act x).host = f.tgt := rfl

section
variable [C.Tensor]

@[wt, simp] theorem host_one : (1 : C.NFlag).host = 1 := rfl

variable [C.Rectangle]

@[wt, simp] theorem host_rr (x : C.NFlag) (Y : C.Ob) :
    (x.rr Y).host = x.host * Y := rfl

@[wt, simp] theorem host_ll (y : C.NFlag) (X : C.Ob) :
    (y.ll X).host = X * y.host := rfl

@[wt, simp] theorem host_mul (x y : C.NFlag) : (x * y).host = x.host * y.host := rfl

end

open Lean.Parser.Tactic in
/-- Rewrite an NFlag claim into ordinary flag formulas at a chosen host.
The rewriting is best-effort like simp; ensure `wt` can solve shape
side conditions. A binary operation unfolds based on matching first
host: make sure the second argument is also typed in downstream usage
(`valAt` at incorrect host still exists but is a dummy zero).
Typical use: `flag_at x.host`. -/
macro "flag_at " X:term:max loc:(location)? : tactic =>
  `(tactic|
    simp (disch := wt) only [
      eq_at $X, le_at $X, cut_at $X,
      Simple_at $X, InCap_at $X, mean_at $X, size_at $X, law_at $X,
      d₁_at $X, d₂_at $X, gap_at $X, pair_at $X, displ_at $X, call_at $X,
      valAt_mk, valAt_anchor, valAt_indic, valAt_add, valAt_inf, valAt_sup,
      valAt_smul, valAt_shift, valAt_clip, valAt_mix
    ] $[$loc]?)

theorem le_iff_cut (h : x.host = y.host) : x ≤ y ↔ ∀ t, x.cut t ≤ y.cut t := by
  flag_at x.host
  exact OAI.NumberTheory.HeckeWeil.AR.le_iff_cut

theorem ext (h : x.host = y.host) (he : ∀ t, x.cut t = y.cut t) : x = y :=
  le_antisymm ((le_iff_cut h).mpr fun t => (he t).le)
    ((le_iff_cut h.symm).mpr fun t => (he t).ge)

theorem cut_anchor (X : C.Ob) (a t : ℝ) :
    (X.anchor a).cut t = if t ≤ a then X.full else ⊥ := by
  flag_at X; rw [OAI.NumberTheory.HeckeWeil.AR.cut_anchor]; split <;> rfl

theorem cut_indic (h : U ≤ X.full) (t : ℝ) :
    (X.indic U).cut t = if t ≤ 0 then X.full else if t ≤ 1 then U else ⊥ := by
  flag_at X
  rw [indic, OAI.NumberTheory.HeckeWeil.AR.cut_ind]
  split
  · rfl
  split
  · exact val_nc h
  · rfl

theorem cut_shift (x : C.NFlag) (a t : ℝ) : (x.shift a).cut t = x.cut (t-a) := by
  flag_at x.host; rw [OAI.NumberTheory.HeckeWeil.AR.cut_shift]

theorem cut_smul (x : C.NFlag) {a : ℝ} (h : 0 < a) (t : ℝ) :
    (a • x).cut t = x.cut (t / a) := by
  flag_at x.host; rw [OAI.NumberTheory.HeckeWeil.AR.cut_dil h]

theorem cut_inf (h : x.host = y.host) (t : ℝ) :
    (x ⊓ y).cut t = x.cut t ⊓ y.cut t := by
  flag_at x.host; rw [OAI.NumberTheory.HeckeWeil.AR.cut_inf]; rfl

theorem cut_sup (h : x.host = y.host) (t : ℝ) :
    (x ⊔ y).cut t = x.cut t ⊔ y.cut t := by
  flag_at x.host; rw [OAI.NumberTheory.HeckeWeil.AR.cut_sup]; rfl

theorem anti (x : C.NFlag) : Antitone x.cut := (isFil_cut x.val).anti

theorem simple_iff_finite : x.Simple ↔ (Set.range x.cut).Finite := by
  change _ ↔ (Set.range (NC.val ∘ OAI.NumberTheory.HeckeWeil.AR.cut x.val)).Finite
  rw [Set.range_comp, Set.finite_image_iff NC.val_injective.injOn]; rfl

theorem cut_flag {g : ℝ → C.Cut} (h : ∃ x : C.NFlag, x.host = X ∧ x.cut = g) :
    (X.flag g).cut = g := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact funext (@Classical.epsilon_spec (F (NC x.host))
    (fun z => ∀ t, (OAI.NumberTheory.HeckeWeil.AR.cut z t : NC x.host).val = x.cut t) ⟨x.val, fun _ => rfl⟩)

theorem flag_cut (hx : x.host = X) : X.flag x.cut = x :=
  ext (by wt) (congrFun (cut_flag ⟨x,hx,rfl⟩))

open Topology Filter

/-- Finite-level closed-cut recipe. -/
structure Step (X : C.Ob) (g : ℝ → C.Cut) : Prop where
  le : ∀ t, g t ≤ X.full
  anti : Antitone g
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, g s = g t
  top : ∃ t, g t = X.full
  bot : ∃ t, g t = ⊥
  finite : (Set.range g).Finite

variable {g : ℝ → C.Cut}

theorem Step.cut_flag (h : Step X g) : (X.flag g).cut = g := by
  let f : ℝ → NC X := fun t => ⟨g t, h.le t⟩
  have hf : IsFil f := by
    obtain ⟨a,ha⟩ := h.top
    obtain ⟨b,hb⟩ := h.bot
    apply isFil_bounded (X := F (NC X)) f h.anti _ a b
    · exact fun t ht => top_unique (show X.full ≤ g t from ha ▸ h.anti ht)
    · exact fun t ht => bot_unique (show g t ≤ ⊥ from (h.anti ht.le).trans hb.le)
    · intro t
      exact continuousWithinAt_const.congr_of_eventuallyEq
        ((h.left t).mono fun s hs => NC.ext hs) rfl
  apply NFlag.cut_flag
  refine ⟨⟨X, assemble _ f⟩, rfl, ?_⟩
  ext1 t
  flag_at X
  rw [cut_assemble hf]

theorem Step.simple (h : Step X g) : (X.flag g).Simple := by
  rw [simple_iff_finite, h.cut_flag]
  exact h.finite

theorem Simple.step (h : x.Simple) : Step x.host x.cut where
  le := x.cut_le
  anti := x.anti
  finite := simple_iff_finite.mp h
  top := by
    obtain ⟨t,ht⟩ := OAI.NumberTheory.ShaFiniteness.Simple.top_mem h
    exact ⟨t, congrArg NC.val ht⟩
  bot := by
    obtain ⟨t,ht⟩ := OAI.NumberTheory.ShaFiniteness.Simple.bot_mem h
    exact ⟨t, congrArg NC.val ht⟩
  left t := by
    let f : ℝ → NC x.host := OAI.NumberTheory.HeckeWeil.AR.cut x.val
    have ho : (Set.range f \ {f t})ᶜ ∈ 𝓝 (f t) :=
      (OAI.NumberTheory.ShaFiniteness.Simple.finite h).sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    have hl : Tendsto f (𝓝[≤] t) (𝓝 (f t)) := (isFil_cut x.val).left t
    have he : ∀ᶠ s in 𝓝[≤] t, f s ∈ (Set.range f \ {f t})ᶜ := hl ho
    filter_upwards [he] with s hs
    have : f s = f t := by
      by_contra hn
      exact hs ⟨Set.mem_range_self _, hn⟩
    exact congrArg NC.val this

section
variable {ι : Type*} {s : Finset ι} {f : ι → C.NFlag}
  (hs : s.Nonempty) (hf : ∀ i ∈ s, (f i).host = X)
include hs hf

theorem cut_joinF (t : ℝ) :
    (X.joinF s f).cut t = s.sup fun i => (f i).cut t := by
  apply congrFun (cut_flag _)
  refine ⟨⟨X, s.sup' hs (fun i => (f i).valAt X)⟩, rfl, ?_⟩
  ext1 r
  let φ (z : F (NC X)) := (OAI.NumberTheory.HeckeWeil.AR.cut z r : NC X).val
  have hφ (u v) : φ (u ⊔ v) = φ u ⊔ φ v := congrArg NC.val (OAI.NumberTheory.HeckeWeil.AR.cut_sup u v r)
  change φ (s.sup' hs _) = _
  rw [Finset.apply_sup'_eq_sup'_comp hs φ hφ, ← Finset.sup'_eq_sup hs]
  exact Finset.sup'_congr hs rfl fun i hi => (cut_at X (hf i hi) r).symm

theorem joinF_le (hx : x.host = X) : X.joinF s f ≤ x ↔ ∀ i ∈ s, f i ≤ x := by
  rwₒ [le_iff_cut]
  simp_rw [cut_joinF hs hf, Finset.sup_le_iff]
  exact ⟨fun h i hi => (le_iff_cut ((hf i hi).trans hx.symm)).mpr fun t => h t i hi,
    fun h t i hi => (le_iff_cut ((hf i hi).trans hx.symm)).mp (h i hi) t⟩

theorem le_joinF {i : ι} (hi : i ∈ s) : f i ≤ X.joinF s f :=
  (joinF_le hs hf rfl).mp le_rfl i hi

theorem valAt_joinF :
    (X.joinF s f).valAt X = s.sup' hs fun i => (f i).valAt X := by
  apply eq_of_forall_ge_iff
  intro z
  let y : C.NFlag := mk X z
  rw [Finset.sup'_le_iff]
  have hl : (X.joinF s f).valAt X ≤ z ↔ X.joinF s f ≤ y := by
    rw [le_at X rfl rfl, show y.valAt X = z from valAt_mk _ _]
  rw [hl, joinF_le hs hf rfl]
  exact forall₂_congr fun i hi => by
    rw [le_at X (hf i hi) rfl, show y.valAt X = z from valAt_mk _ _]

end

end NFlag
end OAI.NumberTheory.BSD.RADCOM.Sheet
