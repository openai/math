module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.Soprano

/-!
# Detectability for seam wall slots

First widen past a joint pin of arbitrary width (anchor or place) and
detect jointly there. Then detect by *all* anchor joints.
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
variable {x y : ℕ} {e : Profile K}

variable (g : Turn (d → GaussRat)) (M : ℕ)

abbrev noteWall (D : Costs K) (k : J M) :=
  (ch2 W g.z g.w M g.x g.y g.u g.v k).slot W.E (J M) D 1

def net (e : Profile K) (D : Costs K) (k : J M) :=
  lineout R W M g.x g.y e D ⊔ noteWall W g M D k

variable {g M}

namespace Scene

variable {R W} (s : Scene R W) [NeZero M]
include s

omit [NeZero M] in
theorem note_wall_sound (hit : Paint χ.weight M g.w) (k : J M) :
    (ch2 W g.z g.w M g.x g.y g.u g.v k).Sound W.E :=
  s.slot.sound g hit.pos (J.into M k)

theorem net_mono (hit : Paint χ.weight M g.w) (he : Gentle e) :
    Monotone (net R W g M e) :=
  fun _ _ le k => sup_le_sup (s.lineout_mono he le)
    ((s.note_wall_sound hit k).toRegular.slot_mono le le_rfl)

theorem net_le (hit : Paint χ.weight M g.w) (he : Gentle e) (D k) :
    net R W g M e D k ≤ queue W M D :=
  sup_le (s.lineout_le he D) ((s.note_wall_sound hit k).toRegular.slot_le_budget _ _)

variable {τ : ℝ} {p : Pole K} {i : Place ℚ} {D : Costs K}

theorem accord_kernel (he : Gentle e) (hp : 0 ≤ p) (g : Turn (d → GaussRat))
    (k : J M) (D) :
    ((concourse R W g M e p).booth W.E (J M) D 1 1).K k =
    joint R W M g.x g.y e p D ⊔ noteWall W g M D k := by
  have h := s.accord_base (M := M) he hp g zero_le_one D 1
  rw [Real.toNNReal_one,one_smul,one_smul] at h
  rw [← h]
  rfl

variable [RadAPI]

theorem joint_detect (du : Duet w g) (hit : Paint χ.weight M g.w)
    (fair : Fair R e τ) (slip : Slip p i) (D₀ : Decked g.x g.y D) :
    ∀ᶠ t : ℝ in atTop,
      let D' := D+t • breeze K g.x g.y i i
      let j := joint R W M g.x g.y e p D'
      (⨅ k, j ⊔ noteWall W g M D' k) ≤ j := by
  filter_upwards [(s.ripe du hit fair slip D₀).detect] with t ok
  rw [Booth.Detect,Port.row,s.accord_base fair.1.gentle slip.nonneg _ zero_le_one,
    Real.toNNReal_one,one_smul,one_smul] at ok
  simp_rw [s.accord_kernel fair.1.gentle slip.nonneg] at ok
  exact ok

theorem net_detect (du : Duet w g) (hit : Paint χ.weight M g.w)
    (fair : Fair R e τ) (D₀ : Decked g.x g.y D) :
    (⨅ k, net R W g M e D k) ≤ lineout R W M g.x g.y e D := by
  intro z hz
  rw [Submodule.mem_iInf] at hz
  have he := fair.1.gentle
  refine (s.flick_marks g.xy).detect (d := D) he (s.net_le hit he D 0 (hz 0)) ?_
  intro a ha
  let i := dock false
  obtain ⟨t,ht,detect⟩ := ((eventually_ge_atTop 0).and
    (s.joint_detect du hit fair (Slip.anchor ha i) D₀)).exists
  have le : D ≤ D+t • breeze K g.x g.y i i :=
    le_add_of_nonneg_right (smul_nonneg ht (breeze_nn ..))
  have h := smul_nonneg ht (Pin.base_nonneg i)
  refine ⟨_,_,h,h,?_⟩
  change z ∈ joint R W M g.x g.y e (Pole.anchor a)
    (D + poi g.x (coin K i t) + poi g.y (coin K i t))
  rw [coin_badge,← breeze_eq]
  apply detect
  rw [Submodule.mem_iInf]
  intro k
  have lift := s.net_mono hit he le k (hz k)
  have edge (d : Costs K) : net R W g M e d k ≤
      joint R W M g.x g.y e (Pole.anchor a) d ⊔ noteWall W g M d k :=
    sup_le_sup_right le_sup_left _
  exact edge _ lift

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
