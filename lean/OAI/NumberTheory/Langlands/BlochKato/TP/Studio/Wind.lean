module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Plank
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.PaletteOK

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Slices

namespace HP

/-- Nonnegative on anchor coordinate only. -/
def IsAnchor (x : HP I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, 0 ≤ reps x n i ∧ (reps x n i).1 = 0

end HP

namespace Slices

@[scoped ultra_rule] lemma reel_anchor {x : HP I K} {f} (h : Draw x f) :
    (reel h).IsAnchor ↔ ∀ᶠ n in uf.f, ∀ i, 0 ≤ f n i ∧ (f n i).1 = 0 :=
  eventually_congr (h.eventually.mono fun n hn => by simp only [reel, hn])

end Slices

namespace HP

lemma fresh {p : HP I K} (hp : 0 ≤ p) {w : HB I} (hw : 0 ≤ w) :
    ∃ q : HP I K, q.IsAnchor ∧ q ⊓ p = 0 ∧ q.width = w := by
  obtain ⟨f,h⟩ := pick_rows (X := Pole K)
    (p := fun n i a => (0 ≤ a ∧ a.1 = 0) ∧ a ⊓ reps p n i = 0 ∧ Pole.width a = reps w n i)
    (by
      ultra [hp,hw] with n hp hw i
      obtain ⟨T,h⟩ := fresh_bar (hp i)
      have k := h T le_rfl _ (hw i)
      exact ⟨_,⟨k.1,rfl⟩,k.2⟩)
  have fit : PoleFit f := PoleFit.of_nonneg (h.mono fun n hn i => (hn i).1.1)
    (w.qp.congr (h.mono fun n hn i => (hn i).2.2.symm))
  refine ⟨mk f fit, ?_, ?_, ?_⟩
  · ultra [h] with n hn i; exact (hn i).1
  · ultra [h] with n hn i; exact (hn i).2.1
  · ultra [h] with n hn i; exact (hn i).2.2

variable {p q : HP I K}

lemma IsAnchor.nonneg (hp : p.IsAnchor) : 0 ≤ p := by
  ultra [hp] with n h i; exact (h i).1

lemma IsPin.nonneg (hp : p.IsPin) : 0 ≤ p := by
  ultra [hp] with n h i; exact (h i).1

lemma IsPin.add (hp : p.IsPin) (hq : q.IsPin) : (p+q).IsPin := by
  ultra [hp,hq] with n hp hq i
  exact ⟨add_nonneg (hp i).1 (hq i).1, by simp [(hp i).2,(hq i).2]⟩

lemma IsPin.apart (hp : p.IsPin) (hq : q.IsAnchor) : p ⊓ q = 0 := by
  ultra [hp,hq] with n hp hq i
  ext1
  · simpa [(hq i).2] using (hp i).1.1
  · simpa [(hp i).2] using (hq i).1.2

end HP

namespace Packets
variable (P : Packets K)

lemma hbed_ok {b : ℕ → ℝ} (hb : 0 ≤ b) : (P.hbed I b).OK where
  pole_mono := HP.width_mono
  mass_mono := HS.mass_mono
  rug_nonneg _ := le_rfl
  calm := Set.finite_empty.subset fun i h => absurd (by
    change 0 ≤ HB.const I (b i)
    ultra with n j; exact hb i) h
  free := P.h_allows_zero
  cover x := by
    obtain ⟨c,h⟩ := P.h_cheap x 1
    exact ⟨(_,c), ⟨h.nonneg,h.flip.nonneg⟩, h⟩
  fresh p w hp hw := by
    obtain ⟨q,hq,h⟩ := HP.fresh hp hw
    exact ⟨q,hq.nonneg,h⟩

lemma hbar_ok {b : ℕ → ℝ} (hb : 0 ≤ b) : (P.hbar I b).OK where
  bed := P.hbed_ok hb
  rug _ := rfl
  gratis := h_allows_of_null
  exchange {x bill} _ h := by
    change P.HAllows x bill.1 bill.2 at h
    obtain ⟨q,hq,h⟩ := h
    have u (j) : (P.hbar I b).Piece x (harm q j) (q j true) :=
      ⟨hq.nonneg _ _, le_add_of_nonneg_right (hq.nonneg _ _), hq.plus j⟩
    exact ⟨harm q false, harm q true, _, _,
      ⟨hq.arm_nonneg _, hq.arm_nonneg _, hq.arm_mem _, hq.arm_mem _, hq.apart⟩,
      u _, u _, h⟩

def wind (I) (b : ℕ → ℝ) : (P.hbar I b).Wind where
  pin := HP.IsPin
  tiny := HB.tiny I
  cap := 1
  nonneg := zero_le_one
  left x := by
    refine Eventually.frequently (HB.eventually_tiny.mpr ⟨1, fun z _ => ?_⟩)
    obtain ⟨c,h⟩ := P.h_cheap x z
    exact ⟨z.recip_le, (_,c), ⟨h.nonneg,h.flip.nonneg⟩, h, le_rfl⟩
  right x := by
    refine Eventually.frequently (HB.eventually_tiny.mpr ⟨1, fun z _ => ?_⟩)
    obtain ⟨c,h⟩ := P.h_cheap (turn x) z
    have h' := h.flip
    rw [turn_turn] at h'
    exact ⟨z.recip_le, (c,_), ⟨h'.nonneg,h.nonneg⟩, h', le_rfl⟩
  zero := by ultra with n i; exact ⟨le_rfl,rfl⟩
  positive := HP.IsPin.nonneg
  add := HP.IsPin.add
  anchor y hy := by
    obtain ⟨a,ha,-,e⟩ := HP.fresh (p := (0 : HP I K)) le_rfl hy
    exact ⟨a,ha.nonneg,e,fun _ hh => hh.apart ha⟩

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
