module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Floorplan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Trial.Baton
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Splash
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Timer
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Cash

/-!
# Scanning a row
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {I : ℕ → Type} {J : Type}

abbrev sticker (S : Finset (Place ℚ)) : HP I K := HP.stamp S (HB.natScale^4)

variable (I K J) in
/-- Scanner and row tags. -/
structure Scanner where
  b : Brush I K
  tag : J → Aqp b.teeth

namespace Scanner

variable (s : Scanner K I J)

/-- Reads at a constant seam. -/
structure Scans (R : Rates K) (S : Finset (Place ℚ)) (e : Seam K)
    (f : J → TimeGroup K → ℝ) : Prop where
  etches : s.b.Etches R (HS.const I e) false (sticker S)
  timer : s.b.Reads (fun _ _ z => z.1.toAdd)
  reads (j) : s.b.Reads (fun _ _ => f j)
  sample (j) : (s.tag j).val = s.b.sample (fun _ _ => f j)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma reads_one : s.b.Reads (fun _ _ _ => 1) := by
  exact .of_forall fun n _ => ⟨continuous_const, fun _ _ _ => by
    rw [sub_self, abs_zero]; linarith [blur_pos n]⟩

variable {R : Rates K} {S : Finset (Place ℚ)} {e : Seam K}
    {f : J → TimeGroup K → ℝ}

lemma available (api : SplashAPI R) [Finite J] {l : LieQuotient K}
    (cost : Budget l (HS.const I e) false (sticker S)) (letter : ∀ j, Letter l (f j)) :
    ∃ s : Scanner K I J, s.Scans R S e f := by
  let g : Option J → TimeGroup K → ℝ := fun t => t.elim (fun z => z.1.toAdd) f
  have good (t) : Letter l (g t) := by
    cases t with
    | none => exact Letter.time l
    | some j => exact letter j
  obtain ⟨b,h,read⟩ := api.wall cost good
  exact ⟨⟨b, fun j => ⟨_,rowQP_iff.mp
      (h.sample (f := fun _ _ => f j) (letter j).cash)⟩⟩,
    h, read none, fun j => read (some j), fun _ => rfl⟩

abbrev tooth (n) (i) := (s.b.c n i).I
abbrev key (n i) (t : s.tooth n i) (j) := (s.tag j).val n ⟨i,t⟩

variable [Fintype J]
abbrev trial (n i) (t : s.tooth n i) := Trial.samples s.tag n ⟨i,t⟩

structure Sharp (R : Rates K) (S : Finset (Place ℚ)) (F : Profile K)
    (f : J → TimeGroup K → ℝ) (n : ℕ) (i : I n) : Prop where
  ok : (s.b.c n i).OK R
  fee : Pole.pin K (s.b.c n i).fee = postage S ((n:ℝ)^4)
  side : (s.b.c n i).side = false
  eq : (s.b.c n i).P = F
  thin (t) : ∃ L : ℝ, L < 1/50 ∧ ∃ k : ℝ, ∀ z, 0 < (s.b.c n i).F t z →
    z.1.toAdd ∈ Set.Icc k (k+L)
  good (t) : (s.trial n i t).Good (q n) (Trial.count J n) (s.key n i t)
  reads (t j z) (hz : 0 < (s.b.c n i).F t z) :
    |f j z - s.key n i t j| ≤ 1 / (2 * Trial.count J n)

variable {s}
lemma Scans.sharp (h : s.Scans R S e f) (F : Profile K) (hF : ∀ z, F z = e z) :
    ∀ᶠ n in uf.f, ∀ i, s.Sharp R S F f n i := by
  have fee := h.etches.draw.iff.mp ((HB.draw_natScale.pow 4).stamp S)
  have reads := h.reads
  unfold Brush.Reads at reads
  filter_upwards [fee, h.timer.thin, h.etches.ok, (HS.draw_const (I := I) e).eventually,
    eventually_all.mpr reads, Trial.good s.tag, blur_space' qp_one (Trial.digits J)]
    with n fee thin ok eq reads good cut i
  obtain ⟨ok,P,-,side⟩ := ok i
  refine ⟨ok, fee i, side, ?_, thin i, fun _ => good _, fun t j z hz => ?_⟩
  · ext z; rw [P z,eq i,hF z]
  · rw [key,h.sample]
    refine ((reads j i).2 t z hz).trans ?_
    simpa only [Trial.count_eq, one_div, mul_inv_rev, ← div_eq_mul_inv] using
      div_le_div_of_nonneg_right (show blur n ≤ ((q n:ℝ)^Trial.digits J)⁻¹ by simpa using cut)
        (by norm_num : (0:ℝ) ≤ 2)

end Scanner

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
