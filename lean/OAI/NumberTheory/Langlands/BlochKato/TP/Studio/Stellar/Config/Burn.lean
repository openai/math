module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Boundary
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomLeaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.Raise
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stellar.High

/-!
# Star propagation proof

Connects the geometric results to `Pin`. The marker may be chosen
to make the pin open by paying for a climb to high. Then proves that at a star with an
extra button marker, the degree-one relation is an isograph, by
induction on leaves. Combines this with the open pins.

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

namespace Stellar

open Fabric CX Function

namespace Config

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Point} {I : Batch} {U P X : Hull E I K} {m : Dock U P X}
  {ι τ : Type} [Fintype ι]
  {k : Rack ι τ m} {p : Panel K} {x y : ℕ} {W : HB I} {r : HP I K}
  {s : Finset ℕ} {J : Set (HD I K)} {d : HD I K}
  {a : HB I} {v w : Place ℚ}
  (c : Config k p x y W r)
include c

lemma gauge : Gauge W := ⟨c.one,c.laid⟩

lemma orbit {T Y} (hs : Spindle (hRoad I K) T Y J) (hy : y ∉ T)
    (hj : Spread I.all J) (ld : Laid I.all d) : k.Track J d := by
  have go {H : Hull E I K} (use : p.Use H.F) (A) (ha : k.allowed A) :
      H.F.Monic J (k.cut A) := by
    rw [c.cut]
    obtain ⟨π,hA⟩ := c.pencil ha
    exact hs.monic_leaf use.loom c.ne hy hA.nonneg hA.short.turn
  exact ⟨hj,ld, go c.pUse, go c.xUse⟩

private lemma fresh (f : Fanout p x y s J) : y ∉ insert x s := by
  rw [Finset.mem_insert]
  exact not_or.mpr ⟨c.ne.symm,f.not_y⟩

lemma track (f : Fanout p x y s J) (ld : Laid I.all d) : k.Track J d :=
  c.orbit (f.tree.root (Finset.mem_insert_self x s)) (c.fresh f) f.spread ld

lemma plaque (f : Fanout p x y s J) (ha : Length W a) (ld : Laid I.all d) :
    k.Track (insert (button x w a) J) d :=
  c.orbit (f.tree.mark_at (Finset.mem_insert_self x s)
    (HP.tag_nonneg _ ha.nonneg)) (c.fresh f)
    (Spread.insert ha.button_laid f.spread) ld

lemma paint (f : Fanout p x y s J) {A} (h : k.allowed A) :
    LoomTree (hRoad I K) (insert y (insert x s)) (insert (k.cut A) J) := by
  rw [c.cut]
  obtain ⟨π,hA⟩ := c.pencil h
  exact f.planted c.ne hA.nonneg hA.short

lemma pin (f : Fanout p x y s J) (ld : Laid I.all d) (w : Place ℚ) (ha : Length W a) :
    Pin k J (button x w a) d (d + button x w a) := by
  have plain {H : Hull E I K} (use : p.Use H.F) : H.F.Monic J (button x w a) :=
    f.tree.monic_mark use.loom _ (HP.tag_nonneg _ ha.nonneg)
  have plus {H : Hull E I K} (use : p.Use H.F) (A) (h : k.allowed A) :
      H.F.Monic (insert (k.cut A) J) (button x w a) :=
    (c.paint f h).monic_mark use.loom _ (HP.tag_nonneg _ ha.nonneg)
  have le : Laid I.all (d + button x w a) := ld.add ha.button_laid
  exact ⟨rfl, c.track f ld, c.track f le, c.plaque f ha le,
    plain c.pUse, plain c.xUse, plus c.u, plus c.pUse, plus c.xUse⟩

lemma unlock (f : Fanout p x y s J) (ld : Laid I.all d)
    {δ : HD I K} (high : Vanishes k J (d+δ))
    (cover : (line k J (d+δ) 1).Cover)
    (pay : Charge p x J W w δ a) :
    (c.pin f ld w pay.bill).Opens := by
  have ratio {H : Hull E I K} (use : p.Use H.F) : H.F.Ratio J δ (button x w a) := by
    have t := pay.advance use f.tree (Set.Subset.refl _)
    exact ⟨t.monic,t.guard⟩
  have plus {H : Hull E I K} (use : p.Use H.F) (A) (h : k.allowed A) :
      H.F.Ratio (insert (k.cut A) J) δ (button x w a) := by
    have t := pay.advance use (c.paint f h) (Set.subset_insert ..)
    exact ⟨t.monic,t.guard⟩
  exact (c.pin f ld w pay.bill).via _ high cover (c.track f (ld.add pay.laid))
    pay.laid rfl (ratio c.pUse) (ratio c.xUse) (plus c.u)
    (fun A h => (plus c.pUse A h).monic)
    (fun A h => (plus c.xUse A h).monic)

/-- Critical leaf gives isomorphic relations. -/
lemma critical (ha : Length W a) {z : ℕ} {B : HS I K}
    (ed : EdgeCase p x y s J z B W d) :
    (line k (insert (button x w a) J) d 1).Iso ↔
    (line k (insert (button x w a) (insert (seam x z B) J)) d 1).Iso := by
  have ht : 0 ≤ (HP.tag (fun _ _ => w) a : HP I K) :=
    HP.tag_nonneg _ ha.nonneg
  refine (restrict (c.plaque ed.fan ha ed.angle.laid)
    (c.plaque ed.extended ha ed.angle.laid)
    (Set.insert_subset_insert (Set.subset_insert _ _)) 1).iff ?_
    (ed.target c.ok c.ne ht c.pUse _) (ed.target c.ok c.ne ht c.xUse _)
  intro A a
  obtain ⟨π,hA⟩ := c.pencil a
  change Surjective ((U.F.res _ (d - k.r + k.cut A)).H _)
  rw [c.fee, c.cut]
  exact (ed.source c.ne ht c.u hA.nonneg hA.short _ _).2

/-- Change at another place gives isomorphic relations. -/
lemma adjustOther (ne : w ≠ v) (ha : Length W a)
    (f : Fanout p x y s J) (ld : Laid I.all d)
    {δ b} (pay : Charge p x J W v δ b) :
    (line k (insert (button x w a) J) d 1).Iso ↔
    (line k (insert (button x w a) J) (d+δ) 1).Iso :=
  cross (c.plaque f ha ld) (c.plaque f ha (ld.add pay.laid)) pay.nonneg
    (pay.waive ha ne c.pUse f.tree) (pay.waive ha ne c.xUse f.tree)
    (pay.waive ha ne c.u f.tree) _

variable [ForestTheorem] [PaletteAPI K]

lemma lofty (f : Fanout p x y s J) :
    ∃ t, 1 ≤ t ∧ t ≪ₙ W ∧
    ∀ {e}, Angle p x y W s e → High p x s t e →
      Vanishes k J e ∧ (line k J e 1).Cover := by
  obtain ⟨t,h1,tb,h⟩ := peak f c.ne c.cost
  refine ⟨t,h1,tb.trans (.of_le c.one c.gauge.nonneg), ?_⟩
  intro e ae hi
  have pp := h ae hi c.pUse
  have xp := h ae hi c.xUse
  constructor
  · refine ⟨pp.target,xp.target,?_⟩
    intro A a
    rw [c.fee,c.cut]
    obtain ⟨π,hA⟩ := c.pencil a
    exact (h ae hi c.u).source hA
  · have vr := c.rect (hi.vertex (zero_le_one.trans h1) ae) (h1.trans hi.root)
    have cable := restrict (c.track .nil ae.laid) (c.track f ae.laid)
      (Set.empty_subset J) 1
    exact cable.edge.cover (cable.onto pp.epic xp.epic) (iso.mpr vr).2

lemma findPin (era : Pixel.EraAPI K) (w : Place ℚ)
    (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    ∃ a, ∃ ha : Length W a, (c.pin f ad.laid w ha).Opens := by
  obtain ⟨t,_,tb,loft⟩ := c.lofty f
  obtain ⟨_,a,pay,ang,hi⟩ := raise era f c.gauge c.ne w ad tb
  obtain ⟨van,cover⟩ := loft ang hi
  exact ⟨a,pay.bill,c.unlock f ad.laid van cover pay⟩

variable (era : Pixel.EraAPI K)
include era

lemma origin (ne : w ≠ v) (ha : Length W a) (ad : Angle p x y W ∅ d) :
    (line k (insert (button x w a) ∅) d 1).Iso := by
  obtain ⟨t,h1,tb,loft⟩ := c.lofty .nil
  -- Start at d minus button
  have an : Angle p x y W ∅ (d + button x w (-a)) :=
    adjust ad (Finset.mem_insert_self ..) c.ne.symm ha.laid.neg
      (by rw [abs_neg]; exact ha.abs)
  obtain ⟨δ,b,pay,high,hi⟩ := raise era .nil c.gauge c.ne v an tb
  apply (c.adjustOther ne ha .nil ad.laid pay).mpr
  have eqn : d + button x w (-a) + δ + button x w a = d + δ := by
    rw [add_right_comm _ δ, add_assoc d, ← button_add,
      neg_add_cancel, button_zero, add_zero]
  rw [← eqn]
  obtain ⟨van,cover⟩ := loft high hi
  refine (c.pin .nil high.laid w ha).attach van cover
    (iso.mpr (c.rect (ha.center c.ne high) ?_))
  rw [width_button]
  exact (h1.trans hi.root).trans (le_add_of_nonneg_right ha.nonneg)

/-- Marked degree-one isograph, adjusting each leaf to critical width. -/
lemma marked (ne : w ≠ v) (ha : Length W a)
    (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    (line k (insert (button x w a) J) d 1).Iso := by
  induction f generalizing d with
  | nil => exact c.origin era ne ha ad
  | @leaf s J z B f hx hy hz hl hf ih =>
    have mass := mass_length c.gauge hl hf
    have mem : z ∈ insert x (insert z s) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    obtain ⟨e,b,g,ae,we,hb,hg,eqn⟩ := setWidth v c.gauge ad mem hy mass
    have ed : EdgeCase p x y s J z B W e :=
      ⟨f,hx,hy,hz,hl,hf,ae.drop (by rw [we]; exact mass.nonneg),we⟩
    obtain ⟨_,pb⟩ := charge era ed.extended c.gauge v mem hb
    obtain ⟨_,pg⟩ := charge era ed.extended c.gauge v mem hg
    apply (c.adjustOther ne ha ed.extended ad.laid pb).mpr
    rw [eqn]
    exact (c.adjustOther ne ha ed.extended ae.laid pg).mp
      ((c.critical ha ed).mp (ih ed.angle))

theorem burn (ne : w ≠ v) (f : Fanout p x y s J) (ad : Angle p x y W s d) :
    k.Connect J d 2 ∧ k.Ports J d 2 := by
  obtain ⟨a,ha,oa⟩ := c.findPin era w f ad
  have ae : Angle p x y W s (d + button x w a) := ha.center c.ne ad
  obtain ⟨b,hb,ob⟩ := c.findPin era w f ae
  refine iso.mp ((c.pin f ad.laid w ha).solve (c.pin f ae.laid w hb)
    ?_ oa ob (c.marked era ne ha f ae) ?_)
  · rw [add_assoc, ← button_add]
    exact c.pin f ad.laid w (ha.add hb)
  · rw [add_assoc, ← button_add]
    exact c.marked era ne (ha.add hb) f ((ha.add hb).center c.ne ad)

end Config
end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
