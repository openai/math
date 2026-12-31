module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Dark
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Rider

/-!
# Ray longitude

Pointwise lifting, monotonicity and lattice additivity,
translation normalization; strip width via rider and dark
coefficient.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {s : ℝ} {L : PointLift (legMeasure G p)}
  {x y : F.Generic}

namespace Dawn

variable (k : Dawn R p s L)
include k

variable {A U : ℝ → F}

lemma invariant {σ} (hσ : R.symm σ) (z A) :
    R.rayHt p s z (σ ∘ A) = R.rayHt p s z A := by
  rw [k.height]
  have e (w) (t) := (k.jet.inv_j k.good w).aut hσ F.free.val (A t)
  simp only [val_free,FamSym.scalar] at e
  simp [Design.height,Design.raw,e]

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]

lemma raw (z) (ha : F.Track p s A) :
    Trail s (fun t => R.j p z F.free.val (A t)) 1 (-Design.raw s (R.j p z) A) := by
  obtain ⟨_,h⟩ := (k.film z).track k.pos ha
  rwa [Design.raw, h.second_eq, neg_neg]

lemma raw_meas (ha : F.Track p s A) :
    AEMeasurable (fun z => Design.raw s (R.j p z) A) (legMeasure G p) :=
  k.readable (Eventually.of_forall fun z => k.raw z ha)

lemma cast (ha : F.Track p s A) (z) :
    Tendsto (fun w => Design.raw s (R.j p w) A) (L z) (𝓝 (R.rayHt p s z A)) := by
  obtain ⟨a,b,lo,hi⟩ := ha.bounds
  let f w := Design.raw s (R.j p w) A
  have bd : ∀ w, f w ∈ Set.Icc a b := fun w =>
    ⟨neg_le_neg_iff.mp (Trail.mono k.pos (k.raw w ha) ((k.film w).rail k.pos a)
      (Eventually.of_forall fun t => (R.j p w).anti_right (lo t))),
     neg_le_neg_iff.mp (Trail.mono k.pos ((k.film w).rail k.pos b) (k.raw w ha)
      (Eventually.of_forall fun t => (R.j p w).anti_right (hi t)))⟩
  obtain ⟨h,_,hh⟩ := (@isCompact_Icc _ _ _ _ a b).ultrafilter_le_nhds
    (Ultrafilter.map f (L z)) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall bd)
  rw [Ultrafilter.coe_map] at hh
  have t : Tendsto f (L z) (𝓝 h) := hh
  rw [k.height, Design.height, t.limUnder_eq]
  exact t

lemma height_ae (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p, Design.raw s (R.j p z) A = R.rayHt p s z A :=
  (L.ae_tendsto (k.raw_meas ha)).mono fun z hz =>
    tendsto_nhds_unique hz (k.cast ha z)

lemma meas (ha : F.Track p s A) :
    AEMeasurable (fun z => R.rayHt p s z A) (legMeasure G p) :=
  (k.raw_meas ha).congr (k.height_ae ha)

lemma pure_height (ha : F.Track p s A) (z) :
    Tendsto (fun w => R.rayHt p s w A) (L z) (𝓝 (R.rayHt p s z A)) :=
  (k.cast ha z).congr' ((k.height_ae ha).filter_mono (L.le_ae z))

lemma height_trail (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p,
      Trail s (fun t => R.j p z F.free.val (A t)) 1 (-R.rayHt p s z A) := by
  filter_upwards [k.height_ae ha] with z hz
  rw [← hz]; exact k.raw z ha

variable (z : PhasePair G p)

lemma mono (ha : F.Track p s A) (hu : F.Track p s U) (le : A ≤ U) :
    R.rayHt p s z A ≤ R.rayHt p s z U :=
  le_of_tendsto_of_tendsto' (k.cast ha z) (k.cast hu z) (fun w =>
    neg_le_neg_iff.mp (Trail.mono k.pos (k.raw w hu) (k.raw w ha)
      (Eventually.of_forall fun t => (R.j p w).anti_right (le t))))

omit k [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] in
private lemma valuation (g : Gap F) {a b c : F} (ha : a ≤ c) (hb : b ≤ c) :
    g c (a ⊔ b) + g c (a ⊓ b) = g c a + g c b := by
  rw [← g.add ha inf_le_left, g.inf, ← g.sup a b, add_left_comm,
    g.add (sup_le ha hb) le_sup_right]

lemma modular (ha : F.Track p s A) (hu : F.Track p s U) :
    R.rayHt p s z (A ⊔ U) + R.rayHt p s z (A ⊓ U) = R.rayHt p s z A + R.rayHt p s z U := by
  refine tendsto_nhds_unique ((k.cast (ha.sup hu) z).add (k.cast (ha.inf hu) z))
    (((k.cast ha z).add (k.cast hu z)).congr fun w => ?_)
  rw [← neg_inj, neg_add, neg_add]
  exact ((k.raw w ha).add (k.raw w hu)).unique
    (((k.raw w (ha.sup hu)).add (k.raw w (ha.inf hu))).transfer (Eventually.of_forall fun t =>
      (valuation _ (track_le ha t) (track_le hu t)).symm))

lemma roll_height (ha : F.Track p s A) (a) :
    R.rayHt p s z (roll A a) = R.rayHt p s z A + a := by
  refine tendsto_nhds_unique (k.cast (ha.roll a) z) (((k.cast ha z).add_const a).congr fun w => ?_)
  rw [← neg_inj, neg_add]
  exact Trail.unique (by simpa [roll, sub_eq_add_neg] using (k.raw w ha).shift (-a))
    (k.raw w (ha.roll a))

lemma rail_height (a) : R.rayHt p s z (F.rail p s a) = a :=
  tendsto_nhds_unique (k.cast (F.track_rail p s _) z) (tendsto_const_nhds.congr fun w =>
    neg_inj.mp (((k.film w).rail k.pos a).unique (k.raw w (F.track_rail p s a))))

lemma strip_height {a b} (h : a ≤ b) (hx : F.Regular x) :
    R.rayHt p s z (F.rider (F.rail p s a) (F.rail p s b) x) = a + (b-a)*rk x := by
  have hb := F.track_rail p s b
  have ha := F.track_rail p s a
  have hd := ha.rider hb x
  refine tendsto_nhds_unique (k.cast hd z) (tendsto_const_nhds.congr' ?_)
  refine (L.le_ae z) ?_
  filter_upwards [k.rail_trail hx a,k.rail_trail hx b] with w lo hi
  have eq := ((k.raw w hd).add lo).unique
    (((hi.add ((k.film w).rail k.pos a)).cast (add_comm ..) rfl).transfer
      (Eventually.of_forall (rider_loss (R.j p w) (F.rail_mono p s h) hb x)))
  linarith only [eq]

end Dawn
end OAI.NumberTheory.Langlands.BlochKato.Transverse
