module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.ChoirBill
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.SquarePull
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Descend

/-!
# Global solution on a seam modulo the wall

Solve four interpolation problems at once. The desired global element
comes by descent of the four solutions modulo seam kernels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

open Light Slot Filter
open scoped NNReal
variable {x y M : ℕ} {e : Profile K}


def Chorus (g : Turn (d → GaussRat)) (e : Profile K) (D : Costs K)
    (Y : J M → Pulse W.B (J M)) (G : Pulse W.B (J M)) : Prop :=
  G ∈ queue W M D ∧ ∀ v, ∀ᶠ t : ℝ in atTop, ∀ k,
    G - Y k ∈ net R W g M e (D + t • wake K g.x g.y v) k

namespace Scene
variable {R W} (s : Scene R W) [NeZero M] {g : Turn (d → GaussRat)} {τ : ℝ} {D : Costs K}
include s

theorem lineout_pull (xy : x ≠ y) (he : Gentle e) (i j) {t : ℝ} (ht : 0 ≤ t) :
    queue W M D ⊓ lineout R W M x y e (D + t • breeze K x y i j) =
      lineout R W M x y e D := by
  let a (b : Bool) := badge K (if b then j else i) t
  let D' := D + t • breeze K x y i j
  have pull := (s.flick_lit (M := M) xy).pull he (a := a) (fun _ => badge_nonneg K _ ht) D'
  have diff : D' - (flick R W M x y).cut a = D := by
    rw [sub_eq_iff_eq_add]
    unfold D'
    rw [breeze_eq,add_assoc]
    rfl
  rw [diff] at pull
  exact pull

variable [RadAPI]

theorem chorus (du : Duet w g) (hit : Paint χ.weight M g.w) (fair : Fair R e τ)
    (deck : Decked g.x g.y D) (wide : OpenXY w g.x g.y τ D)
    (Y : J M → Pulse W.B (J M)) (hy : ∀ k, Y k ∈ queue W M D) :
    W.E.Force (4 * lyricSurcharge χ g M e) fun m =>
      ∃ G, Chorus R W g e D (fun k => m • Y k) G := by
  let I := Bool × Bool
  let b (ij : I) := breeze K g.x g.y (dock ij.1) (dock ij.2)
  let Q := queue W M
  let N := net R W g M e
  obtain ⟨t,ht,bill⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∀ ij : I,
      let d := D + t • b ij
      (∑ k, W.E.drop (Q d) (N d k)) - W.E.drop (Q d) (⨅ k, N d k) ≤ lyricSurcharge χ g M e :=
    Eventually.exists (Eventually.and (eventually_ge_atTop 0)
      (eventually_all.mpr fun ij => s.choir_bill du hit fair deck (dock ij.1) (dock ij.2)))

  let d (ij : I) := D + t • b ij
  let a i := badge K (dock i) t
  let roof := D + poi g.x (a false) + poi g.x (a true) + poi g.y (a false) + poi g.y (a true)
  have more (ij : I) : roof = d ij + t • b (!ij.1,!ij.2) := by
    unfold roof a d b
    rw [breeze_eq,breeze_eq]
    rcases ij with ⟨_|_,_|_⟩ <;> simp <;> abel_nf

  have mono : Monotone Q := fun _ _ => Budget.slot_mono W.excellent.radial.closed
  have hb ij : 0 ≤ t • b ij := smul_nonneg ht (breeze_nn ..)
  have nn i : 0 ≤ a i := badge_nonneg K _ ht
  let Z := lineout R W M g.x g.y e roof
  have he := fair.1.gentle
  have solve : W.E.Force (Fintype.card I * lyricSurcharge χ g M e) fun m =>
      ∃ G ∈ Q D, ∀ ij k, G - m • Y k ∈ N (d ij) k := by
    refine descend W.E _ (fun ij => Q (d ij)) _ Z (N roof) _
      (fun ij => mono (le_add_of_nonneg_right (hb ij)))
      (fun _ => s.queue_fin _) bill ?_ ?_ ?_ ?_ Y hy
    · apply s.net_detect du hit fair
      rw [more (false,false)]
      exact (deck.raise ..).raise ..
    · intro ij
      rw [more ij]
      exact s.net_mono hit he (le_add_of_nonneg_right (hb _))
    · intro ij k
      unfold Z Q
      rw [more ij]
      unfold b
      rw [s.lineout_pull g.xy he _ _ ht]
      exact le_sup_left
    · unfold d b
      simp_rw [breeze_eq]
      have sep : a false ⊓ a true = 0 := badge_inf K (dock_inj.ne (by decide)) ht ht
      refine square_pull s.mark (s.flick_lit (M := M) g.xy) ?_ ?_ fair.1 sep sep (d := D) wide ?_
      · intro d p hp
        exact mono (le_add_of_nonneg_right (poi_nonneg.mpr hp))
      · intro d p hp
        exact mono (le_add_of_nonneg_right (poi_nonneg.mpr hp))
      · intro j
        exact wide.mono (le_add_of_nonneg_right (poi_nonneg.mpr (nn j)))

  rw [show (Fintype.card I : ℝ) = 4 by norm_num [I]] at solve
  apply solve.imp
  rintro m ⟨G,hG,works⟩
  refine ⟨G,hG,fun v => ?_⟩
  filter_upwards [eventually_ge_atTop t] with u ge k
  have le : d (side v,side v) ≤ D + u • wake K g.x g.y v :=
    add_le_add le_rfl (smul_le_smul_of_nonneg_right ge (wake_nonneg ..))
  exact s.net_mono hit he le k (works _ k)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
