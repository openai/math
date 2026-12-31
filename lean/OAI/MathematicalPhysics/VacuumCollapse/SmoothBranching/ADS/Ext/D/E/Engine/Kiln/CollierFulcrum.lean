module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Sums of codec transactions

A few more linear consequences of the latch laws. In a fixed pod and
label we have an actual linear space of packed transactions, also
closed under (liftable) table summation. Combined with the reading
lemmas this lets us *roll* booth profiles through table sums too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section
open ZoomCalc Ultra
open Place Aurora
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

variable {o : Office b} {p : Pod o.toJar} (L : Latch o p.age)
variable {l : Label b.page} {f g : Packet b.page}
include L

theorem Packs.zero : Packs o p l 0 where
  cabin := L.zero
  tt := tt_zero o
  tone := PureTone.zero
  supp _ h := (h (by simp)).elim

theorem Packs.add (hf : Packs o p l f) (hg : Packs o p l g) : Packs o p l (f + g) where
  cabin := L.add hf.cabin hg.cabin
  tt := by rw [(linear_tt o).map_add, hf.tt, hg.tt]
  tone := PureTone.add hf.tone hg.tone
  supp {d l'} hc h := by
    rw [linear_seats.map_add, Pi.add_apply, Pi.add_apply] at h
    by_cases hz : f.seats d l' = 0
    · rw [hz, zero_add] at h
      exact hg.supp hc h
    · exact hf.supp hc hz

theorem Packs.smul (hf : Packs o p l f) (c : KC) : Packs o p l (c • f) where
  cabin := L.smul hf.cabin c
  tt := by rw [(linear_tt o).map_smul, hf.tt]
  tone := PureTone.smul hf.tone c
  supp hc h := hf.supp hc (fun hz => h (by
    rw [linear_seats.map_smul, Pi.smul_apply, Pi.smul_apply, hz, smul_zero]))

theorem Packs.neg (hf : Packs o p l f) : Packs o p l (-f) := by
  simpa only [neg_one_smul] using hf.smul L (-1)

theorem Packs.sub (hf : Packs o p l f) (hg : Packs o p l g) : Packs o p l (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add L (hg.neg L)

variable {σ R : Type} [Reps σ R] [Tabular σ]

omit L in
theorem Latch.pure_tab {e : Age} (h : Latch o e)
    {f : σ → Packet b.page} (hf : ∀ i, Cabin o e (f i)) (hl : LiftsPacket f)
    {ζ} (ht : ∀ i, PureTone o (f i) ζ) : PureTone o (packetSum f) ζ := by
  intro l hc hr d t
  rw [h.out_tab hf hl, h.out_tab hf hl]
  simp only [fun i => ht i hc hr d t]
  rw [integralZ_csmul]

theorem Packs.tab {f : σ → Packet b.page}
    (hf : ∀ i, Packs o p l (f i)) (hl : LiftsPacket f) : Packs o p l (packetSum f) := by
  have hc := fun i => (hf i).cabin
  refine ⟨L.tab hc hl, ?_, L.pure_tab hc hl (fun i => (hf i).tone), ?_⟩
  · rw [L.tt_law.tab hc hl, show Kiln.tt o ∘ f = f from funext fun i => (hf i).tt]
  · intro d l' hi hn
    by_contra hs
    have hz (i) : (f i).seats d l' = 0 := by_contra fun h => hs ((hf i).supp hi h)
    exact hn (by rw [L.out_tab hc hl]; simp [hz])

theorem Latch.rollTT_tab {r x} (file : File o p r x) {f : σ → IOU}
    (hf : ∀ i, p.Ready (f i)) (hl : LiftsPacket (fun i => rollTT o p r x (f i))) :
    rollTT o p r x (fun z => ∫ᶻ i, f i z ∂tabZ σ) =
      packetSum (fun i => rollTT o p r x (f i)) := by
  have hp := fun i => file.cover (hf i)
  refine Eq.trans ?_ (file.roll_read (Packs.tab L hp hl))
  refine congrArg _ (funext fun z => ?_)
  rw [L.readTT_tab (fun i => (hp i).cabin) hl]
  simp only [fun i => file.read_roll (hf i)]

theorem Latch.roll_tab {k} (box : Case o p k) {f : σ → Booth → KM}
    (hf : ∀ i, p.Ready (f i)) (hs : ∀ i, BoothSymm (f i))
    (hl : LiftsPacket (fun i => roll o p k (f i))) :
    roll o p k (fun z => ∫ᶻ i, f i z ∂tabZ σ) =
      packetSum (fun i => roll o p k (f i)) := by
  have hp := fun i => box.cover (hf i) (hs i)
  refine Eq.trans ?_ (box.roll_read (Packs.tab L hp hl))
  refine congrArg _ (funext fun z => ?_)
  rw [L.read_tab (fun i => (hp i).cabin) hl]
  simp only [fun i => box.read_roll (hf i) (hs i)]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
