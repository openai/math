module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Rail
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Run
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
import Mathlib.MeasureTheory.Group.Integral

/-!
# Lag and label masks; price of a single color
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Function Set _root_.MeasureTheory
open TopologicalSpace
open scoped Classical

abbrev ShadeSet := Clopens (AbsGal ℚ)

namespace Rail

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

def voice (U : ShadeSet) (w : Win) : Rail K where
  val := (w.run K).tint U
  nn := Seam.tint_nonneg U (w.run_nonneg K)
  compact := (w.run_compact K).mono fun z h e => h (by
    rw [Seam.tint_apply,e]; split <;> rfl)

variable {K}

theorem voice_apply (U w) (z : TimeGroup K) :
    voice K U w z = if TimeGroup.gal K z ∈ U then w z.1.toAdd else 0 :=
  Seam.tint_apply ..

theorem voice_pos {U w} {z : TimeGroup K} :
    0 < voice K U w z ↔ 0 < w z.1.toAdd ∧ TimeGroup.gal K z ∈ U := by
  rw [voice_apply]; split <;> simp [*]

theorem voice_add (U w v) :
    voice K U (w+v) = voice K U w + voice K U v :=
  eq _ _ fun z => by simp [voice_apply]; split <;> simp

theorem voice_le (U) {w v} (h : w ≤ v) : voice K U w ≤ voice K U v :=
  Seam.tint_mono U (Win.run_mono K h)

variable (K)

@[simp] theorem voice_all (w) : (voice K ⊤ w).val = w.run K :=
  Seam.ext _ _ fun z => by rw [voice_apply,ite_eq_left (by trivial)]; rfl

variable [MeasurableSpace K] [BorelSpace K]

theorem price_move (w) (U V : ShadeSet) (g) (h : ∀ x, x ∈ U ↔ g*x ∈ V) :
    (voice K U w).mass = (voice K V w).mass := by
  obtain ⟨k,hk⟩ := GalCompact.gal_surjective K g
  let a : TimeGroup K := (1,k)
  rw [mass,mass,Seam.mass_def,Seam.mass_def]
  rw [← integral_mul_left_eq_self (voice K V w).val a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [voice_apply,voice_apply,map_mul,show TimeGroup.gal K a = g from hk,← h]
  simp [a]

theorem price_split (U : ShadeSet) {ι : Type} [Fintype ι]
    (f : AbsGal ℚ → ι) (V : ι → ShadeSet)
    (h : ∀ x i, x ∈ V i ↔ x ∈ U ∧ f x = i)
    (i : ι) (move : ∀ j, ∃ g, ∀ x, x ∈ V i ↔ g*x ∈ V j) (w) :
    (voice K (V i) w).mass = (voice K U w).mass / Fintype.card ι := by
  have : Nonempty ι := ⟨i⟩
  apply (eq_div_iff (by positivity : (Fintype.card ι : ℝ) ≠ 0)).mpr
  calc
    _ = ∑ _j : ι, (voice K (V i) w).mass := by simp [mul_comm]
    _ = ∑ j, (voice K (V j) w).mass :=
      Finset.sum_congr rfl (fun j _ => (move j).elim (price_move K w _ _))
    _ = _ := by
      simp only [mass,Seam.mass_def]
      rw [← integral_finsetSum _ (fun _ _ => Seam.integrable _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [voice_apply,h]
      by_cases e : TimeGroup.gal K z ∈ U <;> simp [e]

end Rail

namespace Octave

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

/-- Shading by a set of colors. -/
def shades (s : Set O.G) : ShadeSet :=
  ⟨O.color ⁻¹' s, ⟨isOpen_compl_iff.mp (O.lc sᶜ), O.lc s⟩⟩

@[simp] theorem shades_mem {s x} : x ∈ O.shades s ↔ O.color x ∈ s := Iff.rfl

abbrev single (g) := O.shades {g}

theorem price [MeasurableSpace K] [BorelSpace K] (g w) :
    (Rail.voice K (O.single g) w).mass = w.mass / Fintype.card O.G := by
  rw [Rail.price_split K ⊤ O.color O.single (fun x i =>
    (and_iff_right (show x ∈ (⊤ : ShadeSet) from trivial)).symm) g]
  · simp [Rail.mass]
  intro j
  obtain ⟨a,h⟩ := O.onto (j * g⁻¹)
  refine ⟨a,fun x => ?_⟩
  change O.color x = g ↔ O.color (a*x) = j
  rw [map_mul,h,mul_assoc,mul_eq_left,inv_mul_eq_one,eq_comm]

namespace Trill

variable {O} {ℓ : ℕ} {κ : AbsGal ℚ → ZMod ℓ} (t : O.Trill κ)

def lane (i : ZMod ℓ) : ShadeSet :=
  O.single 1 ⊓ ⟨κ ⁻¹' {i}, ⟨isOpen_compl_iff.mp (t.lc {i}ᶜ),t.lc {i}⟩⟩

theorem lane_mem (i) {x} : x ∈ t.lane i ↔ O.color x = 1 ∧ κ x = i := Iff.rfl

theorem lane_price [MeasurableSpace K] [BorelSpace K] [NeZero ℓ] (i w) :
    (Rail.voice K (t.lane i) w).mass = w.mass / Fintype.card O.G / ℓ := by
  rw [Rail.price_split K (O.single 1) κ t.lane (fun _ _ => Iff.rfl) i, O.price,ZMod.card]
  intro j
  obtain ⟨a,h,e⟩ := t.full (j-i)
  refine ⟨a,fun x => ?_⟩
  rw [lane_mem,lane_mem,map_mul,h,one_mul]
  apply and_congr_right
  intro hx
  rw [t.adds a x h hx,e,sub_add_eq_add_sub, sub_eq_iff_eq_add,add_right_inj]

end Trill
end Octave
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
