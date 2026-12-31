module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SubstitutionCriterionForShades
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthRateTheorem

/-!
# Movement across a hole

A hole contributes just two factors to the damped sums. They are uniformly
tiny by design. All other ingredients (after reindexing) can be frozen
using any one index as a witness. We keep the two as variables on the
unit bidisc, along with a possible radius factor.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace VorticityPreparation.LaunchDepth.Hole

open Set Analysis.AsymptoticField Asymptotic.Wind Classical
open scoped FastCol

variable [Scale]
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {o : Hole I} {a : Hyper ℕ} {s : Single}

namespace Spectral
variable {sh : Shade I}

theorem size_inv_ins (spec : o.Spectral s sh) (h : o.Valid s.m) (ha : s.fits a) :
    sh.fit (fun i => (s.size (o.ins i a))⁻¹) 0 := by
  rcases lt_or_ge a o.s with e | e
  · simp_rw [o.ins_low _ e]
    exact sh.const _
  · simp_rw [o.ins_high _ e, s.size_add ha (h.fits_gap _), mul_inv]
    exact sh.const_mul _ spec.size_inv

open Memory in
theorem scale_fit {M : Memory} (spec : o.Spectral M.s sh) (h : o.Valid M.s.m) (ha : M.s.fits a)
    (base l) :
    sh.fit (fun i => M.scale base (o.ins i a) l) (colWeight (o.deep a) l) ∧
    sh.fit (fun i => (M.scale base (o.ins i a) l)⁻¹) (-colWeight (o.deep a) l : ℤ) := by
  rcases lt_or_ge a o.s with e | e
  · simp only [o.ins_low _ e, deep, decide_eq_false (not_le.mpr e), colWeight,
      Bool.false_eq_true, ↓reduceIte, neg_zero]
    exact ⟨sh.const _, sh.const _⟩
  have fact (i) : M.scale base (o.ins i a) l =
      M.scale base a l * M.s.size (o.gap i) *
        (if l = 2 then M.s.len (o.gap i) else M.s.wid (o.gap i)) := by
    simp only [scale, Memory.h, o.ins_high _ e, M.s.size_add ha (h.fits_gap i),
      M.s.len_add ha (h.fits_gap i), M.s.wid_add]
    split <;> ac_rfl
  simp only [fact, mul_inv, deep, decide_eq_true e, colWeight, ↓reduceIte]
  constructor
  · refine sh.mul_le (sh.const_mul _ spec.size) ?_ (zero_add _).le
    split
    · exact spec.len
    · exact spec.wid
  · refine sh.mul_le (sh.const_mul _ spec.size_inv) ?_ (zero_add _).le
    split
    · exact spec.len_inv
    · exact spec.wid_inv

theorem lenCore (spec : o.Spectral s sh) (h : o.Valid s.m) :
    sh.Core (fun i => (s.len (o.gap i))⁻¹) := by
  obtain ⟨q, hq, hi⟩ := h.large
  refine ⟨sh.mono spec.len_inv (by decide), q⁻¹, inv_lt_one_of_one_lt₀ hq, fun i => ?_⟩
  rw [norm_inv]
  exact inv_anti₀ (zero_lt_one.trans hq) (hi i)

theorem widCore (spec : o.Spectral s sh) (h : o.Valid s.m) :
    sh.Core (fun i => s.wid (o.gap i)) := by
  obtain ⟨q, hq, hi⟩ := (spec.lenCore h).small
  refine ⟨sh.mono spec.wid (by decide), Real.sqrt q, (Real.sqrt_lt' zero_lt_one).mpr (by simpa),
    fun i => Real.le_sqrt_of_sq_le ?_⟩
  rw [eq_inv_of_mul_eq_one_left (s.balance (h.fits_gap i)), ← norm_inv]
  exact hi i

end Spectral
end VorticityPreparation.LaunchDepth.Hole

/-! ## Gap movement -/

namespace VorticityPreparation.LaunchDepth.Memory

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

variable {M : Memory} {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {sh : Shade I} {o : Hole I}

section
variable (val : o.Valid M.s.m)
variable (spec : o.Spectral M.s sh)
include val spec

private theorem gap_len : Moves sh ⊤ (fun i => (M.s.len (o.gap i))⁻¹) := by
  have h := M.s.ni_len.comp val.ni fun i _ => val.fits_gap i
  exact Moves.tiny (h.inv fun i _ => (M.s.len_pos (val.fits_gap i)).ne') (spec.lenCore val)

private theorem gap_wid : Moves sh ⊤ (fun i => M.s.wid (o.gap i)) := by
  have h := M.s.ni_wid.after val.ni
  exact Moves.tiny h (spec.widCore val)

end

open Classical in
/-- Modify a damping or scale factor across the gap. -/
private def tune (o : Hole I) (k : Hyper ℕ) (D : Lyre) (x : 𝓡) (t : Hyper ℕ) : 𝓡 :=
  if o.s ≤ k ∧ t < o.s then D t * x else D t

section
variable {k : Hyper ℕ}

private theorem tune_ni {D} (hn : NearlyInternal D) {J : Type} {J₀ : ℕ → Type} [Model J J₀]
    {x : J → 𝓡} (hx : NearlyInternal x) :
    ArrayNI (fun i => tune o k D (x i)) univ := by
  exact ((NearlyInternalOn.cut_le (NearlyInternalOn.const _) (.const _)).and
    (NearlyInternalOn.cut_lt NearlyInternalOn.id.snd (.const _))).ni_ite .mv
    ((hn.after NearlyInternalOn.id.snd).mul (hx.after NearlyInternalOn.id.fst))
      (hn.after NearlyInternalOn.id.snd)

private theorem tune_disc {D} (hb : ∀ t, ‖D t‖ ≤ 1)
    {x : 𝓡 → 𝓡} (hx : BDisc x 1) (t) : BDisc (fun z => tune o k D (x z) t) 1 := by
  unfold tune
  split
  · exact disc_mul (.const' (hb t)) hx
  · exact .const' (hb t)

private theorem tune_fixed {D} (hn : NearlyInternal D) (x) : NearlyInternal (tune o k D x) :=
  (tune_ni hn (.const x) (o := o) (k := k) (J := 𝓡)).comp ((NearlyInternalOn.const 0).prod .id)
    (fun _ _ => ⟨trivial, trivial⟩)

variable (val : o.Valid M.s.m)
include val

private theorem tune_eq (fit : M.s.fits k) (i) {t} (lt : t < k) :
    tune o k (M.fade k) (M.s.wid (o.gap i)) t =
      M.fade (o.ins i k) (o.ins i t) ∧
    tune o k (M.pitch k) (M.s.len (o.gap i))⁻¹ t =
      M.pitch (o.ins i k) (o.ins i t) := by
  have e : ∀ b d : Hyper ℕ, b - 1 - d = b - d - 1 := by transfer n; omega
  unfold tune fade pitch
  simp only [e _ t, e _ (o.ins i t)]
  rw [o.ins_sub]
  split
  · rw [show k - t + o.gap i - 1 = k - t - 1 + o.gap i by transfer n [lt]; omega,
      M.s.wid_add,
      M.s.len_add (fit.sub _) (val.fits_gap i), mul_inv]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

variable (spec : o.Spectral M.s sh)
include spec

private theorem wid_sub_moves (t) :
    Moves sh ⊤ (fun i => M.s.wid (o.ins i k - o.ins i t)) := by
  have base : Moves sh ⊤ (fun _ => M.s.wid (k - t)) := Moves.const _ (M.s.norm_wid_le _)
  simp_rw [o.wid_sub]
  apply base.mul
  split
  · exact gap_wid val spec
  · exact .const _ norm_one.le

private theorem wid_moves :
    Moves sh ⊤ (fun i => M.s.wid (o.ins i k)) := by
  simpa using wid_sub_moves val spec (k := k) 0

end

variable {μ : I → Mask} {v : I → Visit} {a : Hyper ℕ}

namespace Take
variable (take : M.Take o μ v a)
variable (val : o.Valid M.s.m) (spec : o.Spectral M.s sh)
include val spec

private theorem tuned_moves (T) (m : Mask) {k} (fit : M.s.fits k)
    {θ φ : Lyre} (hn : NearlyInternal θ) (hp : NearlyInternal φ)
    {ρ} (hr : Moves sh ⊤ ρ) {τ} (ht : ‖τ‖ ≤ 1) :
    Moves sh ⊤ (fun i => M.chorus T m k θ φ
      (tune o k (M.fade k) (M.s.wid (o.gap i)))
      (tune o k (M.pitch k) (M.s.len (o.gap i))⁻¹)
      (ρ i) τ) := by
  have cn := M.fade_fixed k
  have dn := M.pitch_fixed fit
  refine ((gap_wid val spec).pair ((gap_len val spec).pair hr)).map
    (fun p => M.chorus T m k θ φ
      (tune o k (M.fade k) p.1) (tune o k (M.pitch k) p.2.1) p.2.2 τ)
    (M.chorus_ni T (.const _) (.const _) (fun _ _ => fit)
      (array_const hn) (array_const hp) (tune_ni cn NearlyInternalOn.id.fst)
      (tune_ni dn NearlyInternalOn.id.snd.fst) NearlyInternalOn.id.snd.snd (.const _)) ?_
  intro p h
  exact M.chorus_disc T fit
    (fun _ _ => ⟨hn, hp, tune_fixed cn _, tune_fixed dn _⟩)
    (fun _ _ _ => ⟨.const _ zero_le_one, .const _ zero_le_one⟩)
    (tune_disc (M.norm_fade k) h.fst)
    (tune_disc (M.norm_pitch fit) h.snd.fst) h.snd.snd (.const' ht)

include take

private theorem gap_song (w : I) (T) {k} (le : k ≤ a)
    {φ} (hp : o.Fixed φ a)
    {ρ} (hr : Moves sh ⊤ ρ) {τ} (ht : ‖τ‖ ≤ 1) :
    Moves sh ⊤ (fun i =>
      M.song T (μ i) (o.ins i k) (v i).angle (φ i) (ρ i) τ) := by
  have fits i : M.s.fits (o.ins i k) :=
    (take.fit i).mono (by rwa [take.depth, o.ins_le_ins])
  have fit := (fits w).mono (o.le_ins w)
  have hn := o.ni_ins_right w
  -- Freeze data at index w, precomposed with insertion (in particular `m`
  -- below is the resulting mask). Then the sum with variable gap at index i
  -- equals the original-length sum on frozen inputs with the factors modified in
  -- `tune_eq`: the gap itself contributes zero by suppression.
  obtain ⟨m, hm⟩ := NearlyInternalOn.hyper_extension
    (NearlyInternalOn.happ (NearlyInternalOn.const (μ w)) hn)
  refine (tuned_moves val spec T m fit ((take.ni w).after hn) ((hp.ni w).after hn) hr ht).congr
    fun i => ?_
  have fit' := fits i
  have card := fit.small.poly.card_range
  refine Eq.trans (Hyper.sum_congr card ?_) (o.sum_insert i card fit'.small.poly.card_range
    (by simp [Hyper.mem_range])
    (M.song_term_ni T _ fit' (take.ni i) (hp.ni i) _ _) ?_).symm
  · intro t ht
    have lt := Hyper.mem_range.mp ht
    have em : m t = μ i (o.ins i t) := (hm trivial).trans (take.masked.ins w i t)
    obtain ⟨ef, ep⟩ := tune_eq val fit i lt
    dsimp only
    rw [em, ef, ep, take.angle w i t (lt.le.trans le)]
    exact M.note_congr T (fun _ => ⟨by simp, hp.angle w i t (lt.trans_le le)⟩) ..
  · intro t ht h₁ h₂
    have ge := (o.s_le_of_le_ins i (h₁.trans (Hyper.mem_range.mp ht).le)).trans le
    exact M.note_zero T (take.masked.gap ge i t h₁ h₂) ..

private theorem ride (w : I) : M.Ride sh ⊤ μ v := by
  have hp : o.Fixed (fun _ _ => 0) a := ⟨fun _ => NearlyInternalOn.const _, by simp⟩
  refine ⟨⟨_, fun i => take.time i w⟩, ?_, ?_, ?_⟩
  · simp_rw [take.depth]
    exact wid_moves val spec
  · intro T
    simp_rw [take.depth]
    exact take.gap_song val spec w T le_rfl hp (.const _ (by simp)) (by simp)
  · simp_rw [take.depth]
    rw [funext (fun i => take.angle i w a le_rfl)]
    exact Strums.const _ fun _ _ h => sh.congr (sh.const _) (fun i => h.eq w i)

end Take

theorem Good.gap_samples [Nonempty I] (hM : M.Good) (val : o.Valid M.s.m)
    (spec : o.Spectral M.s sh) (take : M.Take o μ v a) :
    M.VarSamples sh o μ v a where
  toTags := (take.ride val spec (Classical.arbitrary I)).tags hM
  kernel bro obs src j hf b r d hj _ hp y h τ ht k l := by
    let w := Classical.arbitrary I
    have ja (i) : (j i).b = o.ins i b := by rw [hj]
    have jr (i) : (j i).r = r := by rw [hj]
    have jd (i) : (j i).d = d := by rw [hj]
    have le : b ≤ a := (o.ins_le_ins w).mp (by rw [← take.depth, ← ja]; exact (hf w).le)
    have hr : ‖r‖ ≤ 1 := by rw [← jr w]; exact (hf w).r_le
    have hd : ‖d‖ = 1 := by rw [← jd w]; exact (hf w).d_norm hM.profile
    have hτ := span_le hM ht
    refine (take.ride val spec w).kernel_fit hM bro obs src jr jd hr hd hτ ?_ ?_ ?_ ?_ y h k l
    · simp_rw [ja]
      exact wid_moves val spec
    · simp_rw [ja, take.depth]
      exact wid_sub_moves val spec _
    · simp_rw [ja]
      exact take.gap_song val spec w _ le hp (.const _ (by simp)) (by simp)
    · simp_rw [take.depth]
      exact fun rho => take.gap_song val spec w _ le_rfl hp rho hτ

end VorticityPreparation.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
