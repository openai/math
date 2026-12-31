module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Loose
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Money
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Biting
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Kinetic

/-!
Kinetic probing of a seam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

theorem after_apart {p : Pole K} (h : 0 ≤ p) :
    ∃ t, ∀ X : Anchor K, 0 ≤ X → After X t → Apart (Pole.anchor X) p := by
  obtain ⟨t, ht⟩ := After.apart _ h.2
  exact ⟨t, fun X hx ha => (apart_anchor h (ht X hx ha)).symm⟩

/-- Kinetic estimate even using only tests away from two given poles. -/
def Far (p : Seam K) (u v x y : Pole K) : Prop :=
  Apart x u ∧ Apart y v ∧ p.Grip x y

variable {p : Seam K} {u v : Pole K}
omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem pos_flip (hp : 0 < p) : 0 < p.flip := by
  rw [← map_zero (Seam.flip (G := K)), lt_iff_le_not_ge, Seam.flip_le_flip, Seam.flip_le_flip]
  exact lt_iff_le_not_ge.mp hp

variable [Fine K] [T2Space K] [HaveEdgeGeometry]

theorem fireR (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {test : Pole K → Pole K → Prop} (inc : ∀ x y, Far p u v x y → test y x) :
    Fires test p.flip.mass := by
  refine ⟨Seam.mass_pos (pos_flip hp), fun δ hd dl q hq t ht => ?_⟩
  obtain ⟨b⟩ := bite hp.le (sub_nonneg.mpr dl) (.inr (sub_lt_self _ hd))
  obtain ⟨s,hs⟩ := after_apart hu
  obtain ⟨r,hr⟩ := after_apart (add_nonneg hv hq.nn)
  let d := max s (r + b.d)
  obtain ⟨n,X,eq,apart,info⟩ := needles b.nb b.pos ht d
  let H (x : Pole K) := ∃ y, Left y ∧ mass y = p.flip.mass - δ ∧ Apart y q ∧ test y x
  have tip (A : Anchor K) (ha : After A d) (z) (hz : Nip b.U b.h z A) (gt : d < z.1.toAdd) :
      Spray H (Pole.anchor A) := by
    have gt' := (le_max_right _ _).trans_lt gt
    have m := (b.mint z).nn
    have l := (b.after z).mono (show r ≤ _ by linarith)
    have ap := hr _ m l
    exact .tip (anchor_left hz.nn)
      ⟨_, anchor_left m, (mass_anchor _).trans (b.width z),
        ap.of_right hq.nn (le_add_of_nonneg_left hv),
        inc _ _ ⟨hs _ hz.nn (ha.mono (le_max_left ..)),
          ap.of_right hv (le_add_of_nonneg_right hq.nn), b.grip hz⟩⟩
  have zero : Spray H 0 := by
    rw [← map_zero (Pole.anchor (K := K))]
    exact tip 0 (fun _ h => (lt_irrefl (0:ℝ) h).elim) (.ofAdd (d+1),1)
      ⟨le_rfl, fun _ => b.pos.le, fun _ h => (lt_irrefl (0:ℝ) h).elim⟩ (lt_add_one d)
  have loose : Loose (fun i => Pole.anchor (X i)) :=
    ⟨fun i => anchor_nn (info i).2.2.choose_spec.1.nn, fun _ _ ne => Apart.anchor (apart ne)⟩
  refine ⟨_, ?_, loose.ind zero ?_ (fun _ _ => Spray.pair)⟩
  · simpa only [map_sum, mass_anchor]
  intro i
  obtain ⟨_,ha,z,hz,gt⟩ := info i
  exact tip _ ha z hz gt

theorem fire (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {test : Pole K → Pole K → Prop} (inc : ∀ x y, Far p u v x y → test x y) :
    Fires test p.mass ∧ Fires (Function.swap test) p.flip.mass := by
  refine ⟨?_, fireR hp hu hv inc⟩
  rw [← p.flip_flip]
  exact fireR (pos_flip hp) hv hu (fun _ _ h => inc _ _ ⟨h.2.1,h.1,by simpa using h.2.2.flip⟩)

theorem fire_grip (hp : 0 < p) :
    Fires p.Grip p.mass ∧ Fires (Function.swap p.Grip) p.flip.mass :=
  fire hp le_rfl le_rfl (fun _ _ h => h.2.2)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
