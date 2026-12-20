module
public import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Rounding
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Size
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Scales
import OAI.NumberTheory.HeckeWeil.AR.Displ

/-!
# Scaled readings and rounding

`e.scaled q` and naturality. Shared by beacon seeds and stabilization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory ProbabilityTheory Real C14 Sheet
open scoped NNReal

namespace Sheet.NFlag
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {X : C.Ob} {Y : D.Ob} {x y : C.NFlag}

lemma displ_smul (h : x.host = y.host) {s : ℝ} (hs : 0 ≤ s) :
    (s • x).displ (s • y) = (x.displ y).map (s * ·) := by
  flag_at x.host
  exact displ_scale_dil _ _ hs

lemma law_smul (x : C.NFlag) {s : ℝ} (hs : 0 ≤ s) :
    (s • x).law = x.law.map (s * ·) := by
  flag_at x.host
  simpa using displ_scale_dil 0 (x.valAt x.host) hs

lemma valAt_rnd (h : x.host = X) (g : Levels) :
    (x.rnd g).valAt X = Rounding.rnd g (x.valAt X) := by
  subst X
  cases x
  simp only [rnd, valAt_mk]

lemma Push.rnd {f : NC X → NC Y} {φ : C.NFlag → D.NFlag} (p : Push 1 f φ)
    (hx : x.host = X) (g : Levels) :
    φ (x.rnd g) = (φ x).rnd g := by
  have hr : (x.rnd g).host = X := hx
  refine (eq_at Y (p.host hr) ?_).mpr ?_
  · exact p.host hx
  rw [p.valAt hr, valAt_rnd hx, valAt_rnd (p.host hx), p.valAt hx]
  simp only [Rounding.rnd, Rounding.center]
  rw [p.embed.toPush.pushF_shift, ← p.embed.toPush.pushF_round, p.embed.len_pushF, one_mul]

end Sheet.NFlag

namespace Coh
open Beacon OAI.NumberTheory.HeckeWeil.Information

variable {W : Coh} [W.Metric]

lemma FreeF.rnd [BackAPI]
    {A : W.C.Ob} {x} (h : W.FreeF A x) (g : Levels) :
    W.TestF A (x.rnd g) where
  simple := x.simple_rnd _
  host := h.host
  free t := by
    rcases x.cut_rnd g t with hh|hh|⟨u,hh⟩
    · rw [hh]; exact h.neutral.free_bot
    · rw [hh,h.host]; exact h.neutral.free_full
    · rw [hh]; exact h.free u

namespace Book.Enc
variable {K : W.Book} {α γ α' γ' : Type}

/-- Reading scaled to beacon units. -/
def scaled (e : K.Enc α) (q : Param) (r : α → γ) : W.G.Back.NFlag :=
  (β q)⁻¹ • e.read r

variable [Laws K] (e : K.Enc α) (e' : K.Enc α') (q : Param)
  {r : α → γ} {s : α → γ'} {r' : α' → γ'}

@[wt] lemma host_scaled (r : α → γ) :
    (e.scaled q r).host = W.H e.box := by unfold scaled; wt

lemma mean_scaled (hr : Uniform r) :
    (e.scaled q r).mean = 0 := by
  rw [scaled, NFlag.mean_smul (inv_nonneg.mpr (β_pos q).le), e.mean_read hr, mul_zero]

lemma freeF_scaled (hr : Uniform r) :
    W.FreeF e.box (e.scaled q r) where
  host := e.host_scaled q r
  free t := by
    rw [scaled, NFlag.cut_smul _ (inv_pos.mpr (β_pos q))]
    exact (e.freeF_read hr).free _

lemma size_scaled (hr : Uniform r) :
    (e.scaled q r).size = (β q)⁻¹ * √(log (Nat.card γ)) := by
  rw [scaled, NFlag.size_smul _ (inv_nonneg.mpr (β_pos q).le), e.size_read hr]

lemma d₂_scaled (r : α → γ) (s : α → γ') :
    (e.scaled q r).d₂ (e.scaled q s) = (β q)⁻¹ * (e.read r).d₂ (e.read s) := by
  exact NFlag.d₂_smul (by wt) (inv_nonneg.mpr (β_pos q).le)

lemma law_scaled (hr : Uniform r) :
    (e.scaled q r).law =
      gaussianReal 0 ((β q)⁻¹ ^ 2 * log (Nat.card γ)).toNNReal := by
  rw [scaled, NFlag.law_smul _ (inv_nonneg.mpr (β_pos q).le), e.law_read hr,
    gaussianReal_map_const_mul, mul_zero, toNNReal_mul (sq_nonneg _)]
  congr
  exact (max_eq_left (sq_nonneg _)).symm

lemma displ_scaled (hr : Uniform r) (hs : Uniform s) :
    (e.scaled q r).displ (e.scaled q s) =
      gaussianReal 0 ((e.scaled q r).d₂ (e.scaled q s) ^ 2).toNNReal := by
  rw [d₂_scaled, scaled, scaled, NFlag.displ_smul (by wt) (inv_nonneg.mpr (β_pos q).le),
    e.displ_read hr hs, gaussianReal_map_const_mul, mul_zero, mul_pow,
    toNNReal_mul (sq_nonneg _)]
  congr
  exact (max_eq_left (sq_nonneg _)).symm

lemma act_scaled [BackAPI] (g : α ≃ α') (hr : Uniform r') :
    (W.Harr (e.arrow e' g)).act (e'.scaled q r') = e.scaled q (r' ∘ g) := by
  have i : (W.Harr (e.arrow e' g)).Iso := by wt
  rw [scaled, scaled, i.push.smul (by wt), e.act_read _ g hr]

lemma scaled_prod (hr : Uniform r) (hr' : Uniform r') :
    (e.prod e').scaled q (fun z => (r z.1, r' z.2)) =
      e.scaled q r * e'.scaled q r' := by
  rw [scaled, e.read_prod _ hr hr', NFlag.smul_mul]
  rfl

lemma scaled_joint (hrs : Uniform (fun a => (r a, s a))) :
    e.scaled q (fun a => (r a, s a)) = e.scaled q r + e.scaled q s := by
  rw [scaled, e.read_joint hrs, NFlag.smul_add _ (by wt)]
  rfl

lemma scaled_fst (hr : Uniform r) :
    (e.prod e').scaled q (fun z => r z.1) = (e.scaled q r).rr (W.H e'.box) := by
  rw [scaled, e.read_fst _ hr, scaled, (NFlag.push_rr _ _).smul rfl]

lemma scaled_snd (hr : Uniform r') :
    (e.prod e').scaled q (fun z => r' z.2) = (e'.scaled q r').ll (W.H e.box) := by
  rw [scaled, e.read_snd _ hr, scaled, (NFlag.push_ll _ _).smul rfl]

lemma scaled_map (hr : Uniform r) (g : γ ≃ γ') :
    e.scaled q (fun a => g (r a)) = e.scaled q r := by
  rw [scaled, e.read_map hr g]; rfl

lemma scaled_subsingleton [Subsingleton γ] (r : α → γ) :
    e.scaled q r = (W.H e.box).anchor 0 := by
  rw [scaled, e.read_subsingleton, NFlag.smul_anchor _ (inv_nonneg.mpr (β_pos q).le), mul_zero]

lemma box_rk_pos [BackAPI] : 0 < (W.H e.box).rk := by
  rw [rk_H]; exact e.register.pos

lemma scaled_pos [BackAPI] (r : α → γ) :
    0 < (e.scaled q r).host.rk := by
  rw [host_scaled]; exact e.box_rk_pos

lemma compl_scaled (hr : Uniform r) :
    ∃ Y : ℝ → W.G.Back.Cut, Monotone Y ∧ ∀ t, W.Free e.box (Y t) ∧
      Disjoint ((e.scaled q r).cut t) (Y t) ∧
      (e.scaled q r).cut t ⊔ Y t = (W.H e.box).full := by
  obtain ⟨Y,hY,h⟩ := e.compl_read hr
  have hb := inv_pos.mpr (β_pos q)
  refine ⟨fun t => Y (t / (β q)⁻¹), fun _ _ ht =>
    hY (div_le_div_of_nonneg_right ht hb.le), fun t => ?_⟩
  rw [scaled, NFlag.cut_smul _ hb]
  exact h _

end Book.Enc
end Coh
end OAI.NumberTheory.BSD.RADCOM
