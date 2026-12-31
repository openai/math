module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Arclaw
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.ShellProjectionOperator

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Memory

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

inductive Tone where
  | value
  | slope
  | diff
  | step

section
variable (M : Memory) (T : Tone)

/-- A single contribution before damping/masking.
Arguments: absolute angle z; phase u; rate d (negative power of m);
lens radius ρ and integration parameter τ. -/
def tone (z u d ρ τ : 𝓡) : AsymptoticVector2 :=
  match T with
  | .value => M.s.c z
  | .slope => adh M.s.c z d 0
  | .diff => M.s.c (z + u) - M.s.c z
  | .step => adh M.s.c (z + u) (d * τ) ρ

open Classical in
def note (mute : Hyper Bool) (z u c d ρ τ : 𝓡) : AsymptoticVector2 :=
  if mute = Hyper.std true then 0 else c • M.tone T z u d ρ τ

abbrev Lyre := Hyper ℕ → 𝓡

/-- General memory sum, ending at depth k. Level data: mask μ, angle θ, phase φ,
damping weight C, scale factor D. Also lens radius ρ and angular parameter τ.
Which arguments matter depends on the memory (selected by tone T); see `tone`. -/
def chorus (μ : Mask) (k : Hyper ℕ) (θ φ C D : Lyre) (ρ τ : 𝓡) : AsymptoticVector2 :=
  k.range.sum fun t => M.note T (μ t) (θ t) (φ t) (C t) (D t) ρ τ

def fade (k t : Hyper ℕ) := M.s.wid (k - 1 - t)

def pitch (k t : Hyper ℕ) := (M.s.len (k - t))⁻¹

/-- Memory sum with the usual damping and scale factors. See `chorus`. -/
def song (μ : Mask) (k : Hyper ℕ) (θ φ : Lyre) (ρ τ : 𝓡) : AsymptoticVector2 :=
  M.chorus T μ k θ φ (M.fade k) (M.pitch k) ρ τ

theorem mark_song (μ v y) :
    M.mark μ v y = M.s.wid v.depth • M.P.sat y +
      M.song .value μ v.depth v.angle (fun _ => 0) 0 0 := rfl

theorem slope_song (μ v) :
    M.slope μ v = M.song .slope μ v.depth v.angle (fun _ => 0) 0 0 := rfl

theorem delta_song (μ v j φ h τ) :
    M.delta μ v j φ h τ =
      j.d • (M.s.wid j.b • h + M.song .diff μ j.b v.angle φ 0 0) +
      M.song .step μ v.depth v.angle φ (j.rho M.s v.depth) τ := rfl

theorem tone_congr {z z' u u' : 𝓡}
    (hz : z - z' ∈ cInt) (hu : u - u' ∈ cInt) (d ρ τ) :
    M.tone T z u d ρ τ = M.tone T z' u' d ρ τ := by
  have p := M.s.periodic_c hz
  have q := M.s.periodic_c (cInt.add_mem hz hu)
  have e : z = z' + (z - z') := by rw [add_sub_cancel]
  have f : z + u = z' + u' + ((z - z') + (u - u')) := by
    rw [add_add_add_comm, add_sub_cancel, add_sub_cancel]
  cases T <;> simp only [tone]
  · rw [e, p]
  · rw [e, adh_periodic p]
  · rw [f, q, e, p]
  · rw [f, adh_periodic q]

theorem note_congr {mute : Hyper Bool} {z z' u u' : 𝓡}
    (e : mute ≠ Hyper.std true → z - z' ∈ cInt ∧ u - u' ∈ cInt)
    (c d ρ τ) :
    M.note T mute z u c d ρ τ = M.note T mute z' u' c d ρ τ := by
  unfold note
  split
  · rfl
  · obtain ⟨ez, eu⟩ := e ‹_›
    rw [M.tone_congr T ez eu]

theorem song_congr {μ : Mask} {k} (fit : M.s.fits k)
    {θ θ' φ φ' : Lyre}
    (e : ∀ t < k, ¬(Asymptotic.Hyper.hides μ) t → θ t - θ' t ∈ cInt ∧ φ t - φ' t ∈ cInt)
    (ρ τ) :
    M.song T μ k θ φ ρ τ = M.song T μ k θ' φ' ρ τ :=
  Hyper.sum_congr fit.small.poly.card_range fun _ ht =>
    M.note_congr T (e _ (Hyper.mem_range.mp ht)) ..

theorem tone_disc {z u d ρ τ : 𝓡 → 𝓡}
    (hz : Varies z 1) (hu : Varies u 1) (hd : BDisc d 1) (hr : BDisc ρ 1) (ht : BDisc τ 1) :
    BDisc (fun t => M.tone T (z t) (u t) (d t) (ρ t) (τ t)) 1 := by
  have h := c_arc M.s
  have p : Varies (fun _ => (0 : 𝓡)) 1 := .const _ zero_le_one
  cases T
  · exact h.plot p hz
  · exact h.plot_adh p hz hd (BDisc.const' (by simp))
  · exact (h.plot p (hz.add hu)).sub_same (h.plot p hz)
  · exact h.plot_adh p (hz.add hu) (disc_mul hd ht) hr

theorem note_disc {mute : Hyper Bool} {z u c d ρ τ : 𝓡 → 𝓡}
    (ang : mute ≠ Hyper.std true → Varies z 1 ∧ Varies u 1)
    (hc : BDisc c 1) (hd : BDisc d 1) (hr : BDisc ρ 1) (ht : BDisc τ 1) :
    BDisc (fun t => M.note T mute (z t) (u t) (c t) (d t) (ρ t) (τ t)) 1 := by
  by_cases e : mute = Hyper.std true
  · simp only [note, ite_eq_left e]
    exact BDisc.const' (by simp)
  · simp only [note, ite_eq_right e]
    exact disc_smul hc (M.tone_disc T (ang e).1 (ang e).2 hd hr ht)

theorem norm_note (mute) (z u c : 𝓡) {d ρ τ : 𝓡}
    (hd : ‖d‖ ≤ 1) (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) :
    ‖M.note T mute z u c d ρ τ‖ ≤ ‖c‖ := by
  unfold note
  split
  · simp
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (M.tone_disc T (.const z zero_le_one) (.const u zero_le_one)
        (.const' hd) (.const' hr) (.const' ht)).norm_zero_le

/-! ## Near-internality -/

section
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

theorem tone_ni {z u d ρ τ : I → 𝓡}
    (hz : NearlyInternalOn z S) (hu : NearlyInternalOn u S) (hd : NearlyInternalOn d S)
    (hr : NearlyInternalOn ρ S) (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.tone T (z i) (u i) (d i) (ρ i) (τ i)) S := by
  have h := c_arc M.s
  have p : NearlyInternalOn (fun _ => (0 : 𝓡)) S := .const _
  cases T
  · exact h.ni.after (p.prod hz)
  · exact h.ni_adh.after (p.prod (hz.prod (hd.prod p)))
  · exact (h.ni.after (p.prod (hz.add hu))).sub (h.ni.after (p.prod hz))
  · exact h.ni_adh.after (p.prod ((hz.add hu).prod ((hd.mul ht).prod hr)))

theorem note_ni {mute : I → Hyper Bool} {z u c d ρ τ : I → 𝓡}
    (hm : NearlyInternalOn mute S) (hz : NearlyInternalOn z S) (hu : NearlyInternalOn u S)
    (hc : NearlyInternalOn c S) (hd : NearlyInternalOn d S)
      (hr : NearlyInternalOn ρ S) (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.note T (mute i) (z i) (u i) (c i) (d i) (ρ i) (τ i)) S :=
  (NearlyInternalOn.cut_eq hm (NearlyInternalOn.const _)).ni_ite .mv (.const _)
    ((hc.smul (M.tone_ni T hz hu hd hr ht)).mono fun _ h => h.1)

/-- Joint near-internality of a level-array. -/
abbrev ArrayNI (C : I → Lyre) (S : Set I) :=
  NearlyInternalOn (fun p : I × Hyper ℕ => C p.1 p.2) (S ×ˢ univ)

theorem array_const {c : Lyre} (hc : NearlyInternal c) : ArrayNI (fun _ => c) S :=
  hc.after NearlyInternalOn.id.snd

theorem array_zero : ArrayNI (fun _ _ => 0) S :=
  NearlyInternalOn.const _

theorem chorus_ni
    {μ : I → Mask} {k : I → Hyper ℕ} {θ φ C D : I → Lyre} {ρ τ : I → 𝓡}
    (hm : NearlyInternalOn μ S) (hk : NearlyInternalOn k S) (fit : ∀ i ∈ S, M.s.fits (k i))
    (hn : ArrayNI θ S) (hp : ArrayNI φ S)
    (hc : ArrayNI C S) (hd : ArrayNI D S)
    (hr : NearlyInternalOn ρ S) (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.chorus T (μ i) (k i) (θ i) (φ i) (C i) (D i) (ρ i) (τ i)) S := by
  refine NearlyInternalOn.hyperSum_var (by ni_hyper; exact hk)
    (fun i hi => (fit i hi).small.poly.card_range) ?_
  have fst : MapsTo Prod.fst (S ×ˢ (univ : Set (Hyper ℕ))) S := fun _ h => h.1
  exact (M.note_ni T (NearlyInternalOn.happ
    (hm.comp NearlyInternalOn.id.fst fst) NearlyInternalOn.id.snd)
    hn hp hc hd (hr.comp NearlyInternalOn.id.fst fst)
      (ht.comp NearlyInternalOn.id.fst fst)).mono fun _ h => ⟨h.1, trivial⟩

end

theorem norm_fade (k) (t) : ‖M.fade k t‖ ≤ 1 :=
  M.s.norm_wid_le _

theorem norm_pitch {k} (fit : M.s.fits k) (t) : ‖M.pitch k t‖ ≤ 1 :=
  (norm_inv _).trans_le (inv_le_one_of_one_le₀ (M.s.norm_len_ge (fit.sub t)))

section
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}
  {k : I → Hyper ℕ} {q : I → Hyper ℕ}

theorem fade_ni (hk : NearlyInternalOn k S) (hq : NearlyInternalOn q S) :
    NearlyInternalOn (fun i => M.fade (k i) (q i)) S :=
  M.s.ni_wid.after (by ni_hyper <;> assumption)

theorem pitch_ni (hk : NearlyInternalOn k S) (fit : ∀ i ∈ S, M.s.fits (k i))
    (hq : NearlyInternalOn q S) : NearlyInternalOn (fun i => M.pitch (k i) (q i)) S :=
  (M.s.ni_len.comp (by ni_hyper <;> assumption)
    (fun _ hi => (fit _ hi).sub _)).inv
      fun _ hi => (M.s.len_pos ((fit _ hi).sub _)).ne'

theorem song_ni
    {μ : I → Mask} {θ φ : I → Lyre} {ρ τ : I → 𝓡}
    (hm : NearlyInternalOn μ S) (hk : NearlyInternalOn k S) (fit : ∀ i ∈ S, M.s.fits (k i))
    (hn : ArrayNI θ S) (hp : ArrayNI φ S)
    (hr : NearlyInternalOn ρ S) (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.song T (μ i) (k i) (θ i) (φ i) (ρ i) (τ i)) S := by
  have hk' : NearlyInternalOn (fun p : I × Hyper ℕ => k p.1) (S ×ˢ univ) :=
    hk.comp NearlyInternalOn.id.fst (fun _ h => h.1)
  exact M.chorus_ni T hm hk fit hn hp
    (M.fade_ni hk' NearlyInternalOn.id.snd)
    (M.pitch_ni hk' (fun _ h => fit _ h.1) NearlyInternalOn.id.snd) hr ht

end

theorem note_array_ni (μ : Mask) {θ φ C D : Lyre}
    (hn : NearlyInternal θ) (hp : NearlyInternal φ)
      (hc : NearlyInternal C) (hd : NearlyInternal D) (ρ τ) :
    NearlyInternal (fun t => M.note T (μ t) (θ t) (φ t) (C t) (D t) ρ τ) :=
  M.note_ni T (NearlyInternalOn.happ (NearlyInternalOn.const μ) .id) hn hp hc hd (.const _) (.const _)

/-! ## Plot -/

theorem chorus_disc {μ : Mask} {k} (fit : M.s.fits k)
    {θ φ C D : 𝓡 → Lyre} {ρ τ : 𝓡 → 𝓡}
    (ni : ∀ z, ‖z‖ < 1 → NearlyInternal (θ z) ∧ NearlyInternal
      (φ z) ∧ NearlyInternal (C z) ∧ NearlyInternal (D z))
    (ang : ∀ t < k, ¬(Asymptotic.Hyper.hides μ) t →
      Varies (fun z => θ z t) 1 ∧ Varies (fun z => φ z t) 1)
    (hc : ∀ t, BDisc (fun z => C z t) 1)
    (hd : ∀ t, BDisc (fun z => D z t) 1)
    (hr : BDisc ρ 1) (ht : BDisc τ 1) :
    BDisc (fun z => M.chorus T μ k (θ z) (φ z) (C z) (D z) (ρ z) (τ z)) 1 := by
  refine BDisc.hyperSum_small (by rw [Hyper.card_range]; exact fit.small)
    zero_le_one (fun _ h => M.note_disc T (ang _ (Hyper.mem_range.mp h)) (hc _) (hd _) hr ht) ?_
  intro z hz
  obtain ⟨hn, hp, hc, hd⟩ := ni z hz
  exact (M.note_array_ni T μ hn hp hc hd _ _).mono (subset_univ _)

theorem fade_fixed (k) : NearlyInternal (M.fade k) :=
  M.fade_ni (.const _) .id

theorem pitch_fixed {k} (fit : M.s.fits k) : NearlyInternal (M.pitch k) :=
  M.pitch_ni (.const _) (fun _ _ => fit) .id

theorem song_disc {μ : Mask} {k} (fit : M.s.fits k)
    {θ φ : 𝓡 → Lyre} {ρ τ : 𝓡 → 𝓡}
    (ni : ∀ z, ‖z‖ < 1 → NearlyInternal (θ z) ∧ NearlyInternal (φ z))
    (ang : ∀ t < k, ¬(Asymptotic.Hyper.hides μ) t →
      Varies (fun z => θ z t) 1 ∧ Varies (fun z => φ z t) 1)
    (hr : BDisc ρ 1) (ht : BDisc τ 1) :
    BDisc (fun z => M.song T μ k (θ z) (φ z) (ρ z) (τ z)) 1 :=
  M.chorus_disc T fit (fun z hz =>
    ⟨(ni z hz).1, (ni z hz).2, M.fade_fixed _, M.pitch_fixed fit⟩)
    ang (fun t => .const' (M.norm_fade _ t)) (fun t => .const' (M.norm_pitch fit t)) hr ht

theorem norm_song (μ : Mask) {k} (fit : M.s.fits k)
    {θ φ : Lyre} {ρ τ : 𝓡} (hn : NearlyInternal θ) (hp : NearlyInternal φ)
    (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) :
    ‖M.song T μ k θ φ ρ τ‖ ≤ 1 :=
  (M.song_disc T (μ := μ) fit (fun _ _ => ⟨hn, hp⟩)
    (fun _ _ _ => ⟨.const _ zero_le_one, .const _ zero_le_one⟩)
    (.const' hr) (.const' ht)).norm_zero_le

/-! ## Old and recent parts -/

def older (μ : Mask) (u : Hyper ℕ) : Mask :=
  ⌜fun t => if t < ↧u then ↧μ t else true⌝

def recent (μ : Mask) (u k : Hyper ℕ) : Mask :=
  ⌜fun t => if ↧u ≤ t ∧ t < ↧k then ↧μ t else true⌝

section

omit [Scale]

theorem older_hides (μ : Mask) {u t} (h : u ≤ t) : (Asymptotic.Hyper.hides (older μ u)) t := by
  transfer n [h]
  exact ite_eq_right (not_lt.mpr h)

theorem recent_hides (μ : Mask) {u t} (h : t < u) (k) :
    (Asymptotic.Hyper.hides (recent μ u k)) t := by
  transfer n [h]
  exact ite_eq_right (fun f => not_le.mpr h f.1)

theorem recent_eq {μ ν : Mask} {u k}
    (e : ∀ t, u ≤ t → t < k → μ t = ν t) :
    recent μ u k = recent ν u k := by
  transfer n [e]
  funext t
  split
  · exact e _ ‹_ ∧ _›.1 ‹_ ∧ _›.2
  · rfl

end

theorem song_term_ni (μ : Mask) {k} (fit : M.s.fits k)
    {θ φ : Lyre} (hn : NearlyInternal θ) (hp : NearlyInternal φ) (ρ τ) :
    NearlyInternalOn (fun t => M.note T (μ t) (θ t) (φ t) (M.fade k t) (M.pitch k t) ρ τ)
      k.range.carrier :=
  (M.note_array_ni T μ hn hp (M.fade_fixed _) (M.pitch_fixed fit) ρ τ).mono (subset_univ _)

theorem note_zero {μ : Mask} {t} (h : (Asymptotic.Hyper.hides μ) t) (z u c d ρ τ) :
    M.note T (μ t) z u c d ρ τ = 0 := ite_eq_left h

theorem song_split (μ : Mask) {k} (fit : M.s.fits k)
    (u) {θ φ : Lyre} (hn : NearlyInternal θ) (hp : NearlyInternal φ) (ρ τ) :
    M.song T μ k θ φ ρ τ = M.song T (older μ u) k θ φ ρ τ +
      M.song T (recent μ u k) k θ φ ρ τ := by
  have hk := fit.small.poly.card_range
  refine Eq.trans (Hyper.sum_congr hk ?_) (Hyper.sum_add hk
    (M.song_term_ni T _ fit hn hp ρ τ) (M.song_term_ni T _ fit hn hp ρ τ))
  intro t ht
  have htk := Hyper.mem_range.mp ht
  rcases lt_or_ge t u with h | h
  · have e : older μ u t = μ t := by transfer n [h]; exact ite_eq_left h
    rw [M.note_zero T (recent_hides μ h k), add_zero, e]
  · have e : recent μ u k t = μ t := by transfer n [h, htk]; exact ite_eq_left ⟨h, htk⟩
    rw [M.note_zero T (older_hides μ h), zero_add, e]

/-- Bound for old part of memory sum before depth `u`: full damping from
`u` to endpoint. -/
theorem norm_older (μ : Mask) {k} (fit : M.s.fits k) {u : Hyper ℕ}
    {R : ℝ} (hR : 0 ≤ R) (hu : u = 0 ∨ ‖M.s.wid (k - u)‖ ≤ R)
    {θ φ : Lyre} {ρ τ : 𝓡} (hn : NearlyInternal θ) (hp : NearlyInternal φ)
    (hr : ‖ρ‖ ≤ 1) (ht : ‖τ‖ ≤ 1) :
    ‖M.song T (older μ u) k θ φ ρ τ‖ ≤ R := by
  refine Hyper.Small.norm_sum_le (by rw [Hyper.card_range]; exact fit.small)
    (M.song_term_ni T _ fit hn hp _ _) hR ?_
  intro t _
  rcases lt_or_ge t u with h | h
  · have h0 : 0 < u := by transfer n [h]; omega
    refine (M.norm_note T _ _ _ _ (M.norm_pitch fit t) hr ht).trans ?_
    exact (M.s.norm_wid_anti (by transfer n [h]; omega)).trans
      (hu.resolve_left h0.ne')
  · rw [M.note_zero T (older_hides μ h), norm_zero]
    exact hR

end

/-! ## Basic laws of normalized quantities

For the axis matrix with its explicit column scalings see `Physical`. -/

variable {M : Memory}

section
variable {I : Type} {I₀} [Model I I₀] {S : Set I} {μ : I → Mask} {v : I → Visit}
variable {y : I → AsymptoticVector2}

theorem angle_ni (hv : Visit.Family v S) :
    NearlyInternalOn (fun i => (v i).angle (v i).depth) S :=
  hv.angle.comp (NearlyInternalOn.id.prod hv.depth) (fun _ h => ⟨h, trivial⟩)

theorem mark_ni (hM : M.Good)
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S)
    (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (hy : NearlyInternalOn y S) :
    NearlyInternalOn (fun i => M.mark (μ i) (v i) (y i)) S := by
  simp_rw [mark_song]
  exact ((M.s.ni_wid.after hv.depth).smul (hM.profile.sat_ni.after hy)).add
    (M.song_ni _ hm hv.depth fit hv.angle array_zero (.const _) (.const _))

theorem Good.frame_ni (hM : M.Good)
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S)
    (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (room) (hy : NearlyInternalOn y S) :
    NearlyInternalOn (fun i => M.frame (μ i) (v i) room (y i)) S := by
  refine axes_ni hM _ hv.time (mark_ni hM hm hv fit hy) ?_ (angle_ni hv)
  simp_rw [slope_song]
  exact M.song_ni _ hm hv.depth fit hv.angle array_zero (.const _) (.const _)

/-- NI on an enlarged domain for the sparse-family calculation. -/
theorem Good.kernel_ni (hM : M.Good)
    {j : I → Lens} {φ : I → Lyre} {h : I → AsymptoticVector2} {τ : I → 𝓡}
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S)
    (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (bro obs src) (hj : NearlyInternalOn j S)
    (hq : ∀ i ∈ S, M.s.fits (j i).b ∧ (j i).d ≠ 0)
    (hp : ArrayNI φ S)
    (hy : NearlyInternalOn y S) (hh : NearlyInternalOn h S) (ht : NearlyInternalOn τ S) :
    NearlyInternalOn (fun i => M.kernel (μ i) (v i) bro obs src (j i) (φ i) (y i) (h i) (τ i)) S := by
  have hr := Lens.ni_rho M.s hj hv.depth (fun i hi => (hq i hi).2)
  have fit' := fun i hi => (hq i hi).1
  simp_rw [kernel_eq]
  refine outer_ni hM _ _ _ hj.snd.fst hj.snd.snd hv.time hy hh ht
    (mark_ni hM hm hv fit hy) ?_ hr (angle_ni hv)
  simp_rw [delta_song]
  exact (hj.snd.snd.smul (((M.s.ni_wid.after hj.fst).smul hh).add
    (M.song_ni _ hm hj.fst fit' hv.angle hp (.const _) (.const _)))).add
      (M.song_ni _ hm hv.depth fit hv.angle hp hr ht)

end

private theorem tip_congr {Y : Type} {μ v w} (eqv : Visit.Same μ v w)
    (f : 𝓡 → Y) (per : ∀ t ∈ cInt, Function.Periodic f t) :
    f (v.angle v.depth) = f (w.angle w.depth) := by
  rw [← eqv.depth]
  have e := eqv.angle _ le_rfl (.inl rfl)
  simpa only [add_sub_cancel] using per _ e (w.angle v.depth)

theorem mark_congr {μ v w} (eqv : Visit.Same μ v w)
    (fit : M.s.fits v.depth) (y) :
    M.mark μ v y = M.mark μ w y := by
  rw [mark_song, mark_song, ← eqv.depth]
  exact congrArg (_ + ·) (M.song_congr _ fit (fun _ h n =>
    ⟨eqv.angle _ h.le (.inr n), by simp⟩) _ _)

theorem Good.frame_congr (hM : M.Good) {μ v w} (eqv : Visit.Same μ v w)
    (fit : M.s.fits v.depth) :
    M.frame μ v = M.frame μ w := by
  have e : M.slope μ v = M.slope μ w := by
    rw [slope_song, slope_song, ← eqv.depth]
    exact M.song_congr _ fit (fun _ h n =>
      ⟨eqv.angle _ h.le (.inr n), by simp⟩) _ _
  funext room y
  rw [frame, frame, mark_congr eqv fit, e, eqv.time]
  exact tip_congr eqv _ fun _ => axes_periodic hM _ _ _ _

theorem Good.kernel_congr (hM : M.Good) {μ v w} (eqv : Visit.Same μ v w)
    (fit : M.s.fits v.depth)
    {φ φ' : Lyre} (hp : ∀ t < v.depth, ¬(Asymptotic.Hyper.hides μ) t → φ t - φ' t ∈ cInt)
    (bro obs src) {j : Lens} (le : j.b ≤ v.depth) :
    M.kernel μ v bro obs src j φ = M.kernel μ w bro obs src j φ' := by
  have echo_eq (T : Tone) {k} (hk : k ≤ v.depth) (ρ τ) :
      M.song T μ k v.angle φ ρ τ = M.song T μ k w.angle φ' ρ τ :=
    M.song_congr T (fit.mono hk) (fun _ h n =>
      let h' := h.trans_le hk
      ⟨eqv.angle _ h'.le (.inr n), hp _ h' n⟩) _ _
  funext y h τ
  have e : M.delta μ v j φ h τ = M.delta μ w j φ' h τ := by
    rw [delta_song, delta_song, ← eqv.depth, echo_eq .diff le, echo_eq .step le_rfl]
  rw [kernel_eq, kernel_eq, mark_congr eqv fit, e, eqv.time]
  rw [congrArg (j.rho M.s) eqv.depth]
  exact tip_congr eqv _ fun _ => outer_periodic hM _ _ _ _ _ _ _ _ _ _ _ _

theorem slope_bound {v : Visit} (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) (μ) :
    ‖M.slope μ v‖ ≤ 1 := by
  rw [slope_song]
  exact M.norm_song _ _ fit ni (.const _) (by simp) (by simp)

theorem Good.frame_iso (hM : M.Good)
    {v : Visit} (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) (μ room y x) :
    ‖M.frame μ v room y *ᵥ x‖ = ‖x‖ :=
  axes_iso hM _ _ _ (slope_bound fit ni _) _ _

theorem Good.kernel_bound (hM : M.Good) (μ v bro obs src j φ y h τ) :
    ‖M.kernel μ v bro obs src j φ y h τ‖ ≤ 1 :=
  (hM.profile.weight_disc bro).norm_le (DiscRegion.univ_norm one_pos) trivial

section
variable {v : 𝓡 → Visit} {a : Hyper ℕ}

private theorem tip_plot {w} (hv : Visit.Slide v a w) :
    Varies (fun z => (v z).angle (v z).depth) 1 := by
  refine (hv.angle a le_rfl).congr fun z hz => ?_
  beta_reduce
  rw [hv.depth _ hz, hv.depth 0 (by simp)]

private theorem echo_plot {w} (hv : Visit.Slide v a w)
    (fit : M.s.fits a) (T μ) :
    BDisc (fun z => M.song T μ (v z).depth (v z).angle (fun _ => 0) 0 0) 1 := by
  have H : BDisc (fun z => M.song T μ a (v z).angle (fun _ => 0) 0 0) 1 :=
    M.song_disc T fit
      (fun z hz => ⟨hv.ni _ hz, .const _⟩)
      (fun _ h _ => ⟨hv.angle _ h.le, .const _ zero_le_one⟩)
      (.const' (by simp)) (.const' (by simp))
  exact H.congr fun z hz => by rw [hv.depth _ hz]

private theorem mark_plot (hM : M.Good) (fit : M.s.fits a) {w}
    (hv : Visit.Slide v a w) (μ) {y} (hy : Varies y 1) :
    BDisc (fun z => M.mark μ (v z) (y z)) 1 := by
  have ha : BDisc (fun z => M.s.wid (v z).depth) 1 :=
    (BDisc.const' (M.s.norm_wid_le a)).congr fun z hz => by rw [hv.depth _ hz]
  simp_rw [mark_song]
  exact (disc_smul ha (disc_unit hM.profile.sat_disc hy)).add_same (echo_plot hv fit _ μ)

theorem Good.frame_plot (hM : M.Good) (fit : M.s.fits a)
    (hv : Visit.Slide v a M.b.width) (μ room) {y} (hy : Varies y 1) :
    BDisc (fun z => M.frame μ (v z) room (y z)) 1 := by
  refine axes_disc hM _ hv.time (.of_disc (mark_plot hM fit hv μ hy)) ?_ (tip_plot hv)
  simp_rw [slope_song]
  exact echo_plot hv fit _ _

private theorem small_of_any {h : 𝓡 → AsymptoticVector2} (hh : Varies h 1)
    {z} (hz : ‖z‖ < 1) (le : ‖h z‖ ≤ 1) :
    BDisc h 1 := by
  have hd : ‖h z - h 0‖ ≤ 1 := BDisc.norm_le hh hz
  exact (((BDisc.const' le).sub_same (BDisc.const' hd)).add_same hh).congr
    fun _ _ => by rw [sub_sub_cancel, add_sub_cancel]

theorem Good.kernel_plot (hM : M.Good)
    (fit : M.s.fits a) (hv : Visit.Slide v a M.b.width)
    (μ : Mask) (bro obs src) {j : Lens} (hf : j.Fits M.P bro a)
    {φ : 𝓡 → Lyre} (hn : ∀ z, ‖z‖ < 1 → NearlyInternal (φ z))
    (hp : ∀ t < a, ¬(Asymptotic.Hyper.hides μ) t → Varies (fun z => φ z t) 1)
    {y h : 𝓡 → AsymptoticVector2} (hy : Varies y 1)
    (hh : Varies h 1) {τ : 𝓡 → 𝓡} (ht : BDisc τ 1) :
    BDisc (fun z => M.kernel μ (v z) bro obs src j (φ z) (y z) (h z) (τ z)) 1 := by
  by_cases small : BDisc h 1
  swap
  · refine (BDisc.const' (by simp : ‖(0 : AsymptoticMatrix3)‖ ≤ 1)).congr ?_
    exact fun z hz => (kernel_out hM _ _ _ _ _ _ _ _
      (fun he => small (small_of_any hh hz he)) _).symm
  have hd := (hf.d_norm hM.profile).le
  have hr : BDisc (fun z => j.rho M.s (v z).depth) 1 :=
    (BDisc.const' ((hf.rho_le hM.profile M.s).trans hf.r_le)).congr fun z hz =>
      by rw [hv.depth _ hz]
  simp_rw [kernel_eq]
  refine outer_disc hM _ _ _ hf.r_le hd hv.time hy hh ht
    (mark_plot hM fit hv μ hy) ?_ hr (tip_plot hv)
  simp_rw [delta_song]
  have H (T : Tone) {k} (le : k ≤ a) {r s : 𝓡 → 𝓡} (hr : BDisc r 1) (hs : BDisc s 1) :
      BDisc (fun z => M.song T μ k (v z).angle (φ z) (r z) (s z)) 1 :=
    M.song_disc _ (fit.mono le) (fun z hz => ⟨hv.ni z hz, hn z hz⟩)
      (fun t lt ne =>
        let hta := lt.trans_le le
        ⟨hv.angle _ hta.le, hp _ hta ne⟩) hr hs
  refine (disc_smul (.const' hd)
    ((disc_smul (.const' (M.s.norm_wid_le j.b)) small).add_same
      (H _ hf.le (.const' (by simp)) (.const' (by simp))))).add_same ?_
  exact (H .step le_rfl hr ht).congr fun z hz => by rw [hv.depth _ hz]

end
end VorticityPreparation.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
