module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Bunting
public import OAI.NumberTheory.Langlands.BlochKato.Site
import OAI.NumberTheory.Langlands.BlochKato.Ambient.Law.StableParallel

/-!
# Far hull stabilization: slicing the bigger water space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open MarkerBridge EN Lab

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

variable [Fam.BasicAPI] {U V : Lab finiteKit}

variable (b i p h R)

/-- The data used to construct the stabilized embedding. -/
structure Crossing : Prop extends Fleets b i p h R where
  air : W.AtmosphereOK h p.val
  horn_eq : (b.small i p).set = b.horn i p
  sails (q) (hq : IsReg q) (a) :
    Moored R ((b.cart h).bar (b.F.farScope i p) q a) ((W.atmosphere h p.val).line q a)
  spring : Pasture.Spring b i p R h
  site : ((b.kit h).farSite i p).Covers (b.small i p)

abbrev portside := (b.kit h).remote.H i p

/-- Coupling the small stabilized space with the bigger stabilized space,
as seen at a placement. -/
def AlignedAt (w : Mark.Place U) (x : State (b.portside i p h) U)
    (y : State (W.outer h p.val) U) : Prop :=
  Moored R ((b.kit h).far i p w x) ((W.atmosphere h p.val).eval w y)

variable {b i p h R}

namespace Crossing

variable (d : Crossing b i p h R)
include d

theorem moored_zero : Moored R 0 0 :=
  ⟨d.horn_eq ▸ d.spring.far.valid.zero_mem, d.spring.zero⟩

private theorem pair_pairing {x y z w} (a : Moored R x z) (u : Moored R y w) :
    pairing z w = pairing x y := by
  rw [pairing, pairing, d.paired_dist a.2 u.2, d.paired_dist a.2 d.moored_zero.2,
    d.paired_dist u.2 d.moored_zero.2]

private theorem level_iff {q} (hq : IsReg q) {x z} (a : Moored R x z) :
    (b.cart h).Level (b.F.farScope i p) q x ↔ (W.atmosphere h p.val).Parallel q z := by
  simp [Cart.Level, Ambient.Parallel, d.pair_pairing a (d.sails q hq _)]

private theorem holds_iff {q x z} (a : Moored R x z) :
    Holds q x ↔ Holds q z := by
  rw [Holds, Holds, d.supports_iff a]
  refine and_congr_right (fun _ => forall_congr' fun g => imp_congr_right fun _ => ?_)
  exact (d.sim.eq_iff (d.moored_circuit g a).2 a.2).symm

theorem water_eq : b.water i p R = b.Pond i p R := by
  unfold water Pond
  rw [d.horn_eq]
  rfl

private theorem pond_proj (z) :
    IsGeoProj (b.Pond i p R) z (geoProj (b.Pond i p R) z) := by
  rw [← d.water_eq]
  exact d.spring.isGeoProj _

private theorem holds_proj {s z} (hz : Holds s z) :
    Holds s (geoProj (b.Pond i p R) z) := by
  have k := d.pond_proj z
  constructor
  · intro g hg
    exact k.fixed (g • ·) (d.pond_sym g k.mem) (by
      simpa only [hz.1 g hg] using (Yard.dist_smul g z (geoProj (b.Pond i p R) z)).le)
  · intro g hg
    exact k.fixed (g • ·) (d.pond_circuit g k.mem) (by
      simpa only [hz.2 g hg] using (Yard.dist_circuit g z (geoProj (b.Pond i p R) z)).le)

private theorem parallel_proj {s z} (hs : IsReg s)
    (hz : (W.atmosphere h p.val).Parallel s z) :
    (W.atmosphere h p.val).Parallel s (geoProj (b.Pond i p R) z) := by
  apply d.air.law.parallel_of_sq_le hs hz 0
  intro a
  have j (t) := (d.pond_proj z).obtuse _ (show (W.atmosphere h p.val).line s t ∈ _ from
    ⟨_,d.sails s hs t⟩)
  linarith [j a, j (-a), sq_nonneg (dist z (geoProj (b.Pond i p R) z))]

variable [StabilizeAPI]

theorem spec : (W.atmosphere h p.val).StabSpec := d.air.law.stabSpec

theorem aligned_left (w : Mark.Place U) (x) : ∃ y, b.AlignedAt i p h R w x y := by
  have hx : (b.kit h).far i p w x ∈ b.horn i p := by
    rw [← d.horn_eq]
    exact d.site.mem w x
  obtain ⟨z,a⟩ := d.paired hx
  have a' := show Moored R _ z from ⟨hx,a⟩
  have k := d.site.on w x
  obtain ⟨y,rfl⟩ := d.spec.surj U w z
    ((d.holds_iff a').mp k.2)
    ((d.level_iff k.1 a').mp (d.site.level w x))
  exact ⟨y,a'⟩

theorem projected_right (w : Mark.Place U) (y) :
    ∃ x, Moored R ((b.kit h).far i p w x)
        (geoProj (b.water i p R) ((W.atmosphere h p.val).eval w y)) := by
  rw [d.water_eq]
  have k := d.spec.on w y
  obtain ⟨v,a⟩ := (d.pond_proj ((W.atmosphere h p.val).eval w y)).mem
  obtain ⟨x,rfl⟩ := d.site.surj w (d.horn_eq.symm ▸ a.1)
    ((d.holds_iff a).mpr (d.holds_proj k.2))
    ((d.level_iff k.1 a).mpr (d.parallel_proj k.1 (d.spec.parallel w y)))
  exact ⟨x,a⟩

private theorem aligned_any {w : Mark.Place U} {x y}
    (ax : b.AlignedAt i p h R w x y) (q : Mark.Place U) :
    b.AlignedAt i p h R q x y := by
  obtain ⟨c,f⟩ := w.exists_sends q
  have e := d.moored_circuit c ax
  unfold Kit.far at e
  rw [d.site.sends f, d.spec.sends f] at e
  exact e

theorem aligned_dist {w : Mark.Place U} {x y x' y'}
    (ax : b.AlignedAt i p h R w x y)
    (bx : b.AlignedAt i p h R w x' y') :
    dist y y' = dist x x' :=
  (d.spec.dist_eval w _ _).symm.trans
    ((d.paired_dist ax.2 bx.2).trans (d.site.dist w _ _))

theorem exists_aligned (x : State (b.portside i p h) U) :
    ∃ y, ∀ w, b.AlignedAt i p h R w x y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (Mark.Place U))
  obtain ⟨y,h⟩ := d.aligned_left w x
  exact ⟨y,d.aligned_any h⟩

def shuttle (x : State (b.portside i p h) U) : State (W.outer h p.val) U :=
  (d.exists_aligned x).choose

theorem aligned (w : Mark.Place U) (x) :
    b.AlignedAt i p h R w x (d.shuttle x) :=
  (d.exists_aligned x).choose_spec w

theorem shuttle_eq (w : Mark.Place U) {x y}
    (a : b.AlignedAt i p h R w x y) : d.shuttle x = y :=
  dist_eq_zero.mp ((d.aligned_dist (d.aligned w x) a).trans (dist_self x))

end Crossing

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
