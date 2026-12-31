module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs

/-!
# Continuation of guides

API for obtaining relay marks uniformly along paths of split
pins (Xa1.2). For extruding paths, also allow jumps between guides;
this gives càdlàg marks. Cf. Id3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open Set _root_.Filter World Bichar
open scoped Topology Matrix.Norms.Elementwise

class BeaconAPI : Prop where
  hand_mul {P : ℝ} {g : Met} {x y : V 3} (h : Hand P g x y) (hy : Pilot P g y)
      (per : shift P g = g) {n : ℕ} (hn : 0 < n) :
      Hand (n * P) g x y

  transfer {P : ℝ} {g : Met} {x y : V 3} (h : Hand P g x y)
      (setup : Setup g rim stop)
      {ι : Type} {l : Filter ι} {P' : ι → ℝ} {g' : ι → Met} {x' y' : ι → V 3}
      (hP : Tendsto P' l (𝓝 P))
      (hg : TendstoLocallyUniformlyOn g' g l (shell rim stop))
      (hx : Tendsto x' l (𝓝 x)) (hy : Tendsto y' l (𝓝 y)) :
      ∀ᶠ i in l, x' i ∈ annulus → y' i ∈ annulus → Hand (P' i) (g' i) (x' i) (y' i)

  /-- Uniform choice along paths. -/
  buoy_root_compact {T : Type} [TopologicalSpace T] {S : Set T} {g : T → Met}
      {e : T → Phase} {P : ℝ} (hS : IsCompact S)
      (hg : ∀ t ∈ S, TendsCOn 2 (𝓝[S] t) g (g t) (Pin.cage annulus))
      (setup : ∀ t ∈ S, Pin.Setup (g t) P annulus)
      (he : ContinuousOn e S)
      (root : ∀ t ∈ S, Pin.Root (g t) P (interior annulus) (e t))
      (lt : ∀ t ∈ S, mult (g t) 0 (e t) P < 1) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ S,
        Pilot P (g t) (buoy (e t) ε) ∧ Hand P (g t) (e t).1 (buoy (e t) ε)

export BeaconAPI (buoy_root_compact)

namespace Hand
export BeaconAPI (transfer)
end Hand

variable {P : ℝ} {g : Met}

theorem Hand.mul [BeaconAPI] {x y : V 3} (h : Hand P g x y) (hy : Pilot P g y)
    (per : shift P g = g) {n : ℕ} (hn : 0 < n) : Hand (n * P) g x y :=
  BeaconAPI.hand_mul h hy per hn

theorem Pilot.mul [BeaconAPI] {x : V 3} (h : Pilot P g x)
    (per : shift P g = g) {n : ℕ} (hn : 0 < n) : Pilot (n * P) g x :=
  h.hand.mul h per hn

theorem Hand.vary [BeaconAPI] {x y : V 3} (h : Hand P g x y)
    (setup : Setup g rim stop)
    {ι : Type} {l : Filter ι} {x' y' : ι → V 3}
    (hx : Tendsto x' l (𝓝 x)) (hy : Tendsto y' l (𝓝 y)) :
    ∀ᶠ i in l, x' i ∈ annulus → y' i ∈ annulus → Hand P g (x' i) (y' i) :=
  h.transfer setup tendsto_const_nhds
    (fun _ hu _ _ => ⟨_, univ_mem,
      Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩) hx hy

theorem Hand.extend [Lor.PathTheory] {x y : V 3} (h : Hand P g x y)
    (hy : Vertical g y) {Q : ℝ} (hle : P ≤ Q) : Hand Q g x y := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact h
  · exact h.chron.trans (hy.chron hlt)

theorem Hand.from_buoy [BeaconAPI] {e : Phase} {y : V 3} (h : Hand P g e.1 y)
    (setup : Setup g rim stop) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), buoy e ε ∈ annulus → Hand P g (buoy e ε) y := by
  have hx : Tendsto (buoy e) (𝓝[>] 0) (𝓝 e.1) :=
    buoy_zero e ▸ tendsto_buoy tendsto_const_nhds nhdsWithin_le_nhds
  exact (h.vary setup hx tendsto_const_nhds).mono fun _ hs hx => hs hx h.right

theorem buoy_root [BeaconAPI] {e : Phase}
    (setup : Pin.Setup g P annulus) (root : Pin.Root g P (interior annulus) e)
    (lt : mult g 0 e P < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Pilot P g (buoy e ε) ∧ Hand P g e.1 (buoy e ε) :=
  (buoy_root_compact (g := fun _ => g) (e := fun _ => e) (S := {(0 : ℝ)})
    isCompact_singleton (fun _ _ _ hx => (setup.regular _ hx).cd.tendsCAt)
    (fun _ _ => setup) continuousOn_const (fun _ _ => root) (fun _ _ => lt)).mono
      (fun _ h => h 0 rfl)

theorem buoy_compact [BeaconAPI] {T : Type} [TopologicalSpace T] {S : Set T} {g : T → Met}
    {e : T → Phase} (hS : IsCompact S)
    (hg : ∀ t ∈ S, TendsCOn 2 (𝓝[S] t) g (g t) (Pin.cage annulus))
    (setup : ∀ t ∈ S, Pin.Setup (g t) P annulus)
    (he : ContinuousOn e S)
    (split : ∀ t ∈ S, Pin.Split (g t) P annulus (e t)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ S,
      Pilot P (g t) (buoy (e t) ε) ∧ Hand P (g t) (e t).1 (buoy (e t) ε) :=
  buoy_root_compact hS hg setup he
    (fun t ht => ⟨(split t ht).enclosed, (split t ht).fixed⟩)
    (fun t ht => (split t ht).lt)

theorem buoy_split [BeaconAPI] {e : Phase}
    (setup : Pin.Setup g P annulus) (split : Pin.Split g P annulus e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Pilot P g (buoy e ε) ∧ Hand P g e.1 (buoy e ε) :=
  buoy_root setup ⟨split.enclosed, split.fixed⟩ split.lt

theorem continuous_buoy : Continuous (fun p : Phase × ℝ => buoy p.1 p.2) :=
  continuous_iff_continuousAt.mpr
    (fun _ => tendsto_buoy continuous_fst.continuousAt continuous_snd.continuousAt)

/-! ## Marked paths -/

/-- Pilot condition at a path time. -/
structure VoiceAt (P : ℝ) (g : Met) (y : ℝ → V 3) (t : ℝ) : Prop where
  pilot : Pilot P g (y t)
  right : Tendsto y (𝓝[>] t) (𝓝 (y t))
  left : ∃ x, Tendsto y (𝓝[<] t) (𝓝 x) ∧ Pilot P g x ∧ Hand P g x (y t)

namespace VoiceAt

variable {y y' : ℝ → V 3} {t : ℝ}

theorem of_cont (pilot : Pilot P g (y t)) (hy : ContinuousAt y t) :
    VoiceAt P g y t :=
  ⟨pilot, hy.continuousWithinAt,
    y t, hy.continuousWithinAt, pilot, pilot.hand⟩

theorem const {a : V 3} (h : Pilot P g a) : VoiceAt P g (fun _ => a) t :=
  of_cont h continuousAt_const

theorem congr (h : VoiceAt P g y t) (he : y =ᶠ[𝓝 t] y') :
    VoiceAt P g y' t := by
  obtain ⟨x, hx, px, hand⟩ := h.left
  exact ⟨he.eq_of_nhds ▸ h.pilot,
    he.eq_of_nhds ▸ h.right.congr' (he.filter_mono nhdsWithin_le_nhds),
    x, hx.congr' (he.filter_mono nhdsWithin_le_nhds), px, he.eq_of_nhds ▸ hand⟩

theorem comp {f : ℝ → ℝ} (h : VoiceAt P g y (f t))
    (mono : StrictMono f) (cont : ContinuousAt f t) :
    VoiceAt P g (y ∘ f) t := by
  obtain ⟨x, hx, px, hand⟩ := h.left
  exact ⟨h.pilot, h.right.comp
    (cont.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => mono hz)),
    x, hx.comp (cont.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hz => mono hz)), px, hand⟩

theorem jump {a b : V 3} (ha : Pilot P g a) (hb : Pilot P g b)
    (h : Hand P g a b) (s : ℝ) :
    VoiceAt P g (fun r => if r < s then a else b) t := by
  rcases lt_trichotomy t s with lt | rfl | gt
  · exact (const ha).congr
      (eventually_of_mem (gt_mem_nhds lt) fun _ hr => (ite_eq_left hr).symm)
  · refine ⟨by rw [ite_eq_right (lt_irrefl t)]; exact hb, ?_, a, ?_, ha, ?_⟩
    · rw [ite_eq_right (lt_irrefl t)]
      exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
        fun _ hr => (ite_eq_right (not_lt_of_gt hr)).symm)
    · exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
        fun _ hr => (ite_eq_left hr).symm)
    · rw [ite_eq_right (lt_irrefl t)]
      exact h
  · exact (const hb).congr
      (eventually_of_mem (lt_mem_nhds gt) fun _ hr => (ite_eq_right (not_lt_of_gt hr)).symm)

end VoiceAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
