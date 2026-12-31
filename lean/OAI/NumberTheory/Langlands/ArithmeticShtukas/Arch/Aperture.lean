module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.GateOps

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory SSP Galley Press Probe

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} [Serre.Available.{0}]
  {I : Type} {U : UFrame I}
  {x : Brine K Ω U} {z : Bow x} {F : Face} {L : Layout Ω}
  {m : Ω.Move} {ι : Type} {d : ι → ℕ}

theorem coil_wr (f : Shelf x.W) (v) :
    x.Ws.A.wr (coil x f) v = action x.W f (x.t (tUnit _ ⊗ₒ v)) := by
  have h : (Gate.pull x.W x.t).send (coil x f) = f := by
    change x.W.F.map x.t.unit.hom ≫ₐ
      (x.W.F.map x.t.unit.inv ≫ₐ f ≫ₐ x.W.F.map x.t.unit.hom) ≫ₐ
      x.W.F.map x.t.unit.inv = f
    rw [← Mor.seq_assoc, ← Mor.seq_assoc, ← x.W.F.map_seq, Mor.seq_assoc,
      Mor.seq_assoc f, ← x.W.F.map_seq]
    simp
  calc
    _ = action x.Ws (coil x f) (tUnit _ ⊗ₒ v) := by rw [← wr_action, action_unit]
    _ = _ := (Gate.map_action (Gate.pull x.W x.t) _ _).trans (by rw [h]; rfl)

theorem bell_stroke [Ω.Pulls] [Rollout.Tools]
    (a : Aperture z F d) (hm : Snug L m) (f : Shelf x.W)
    {i} (h : a.Fits (∅ : z.Y F L) i) :
    a.stroke m ((Parcel.pack hm.symm.le (coil x f)).arrow ∅) i =
      action x.W f (x.t (a.row (L := L) ⟨∅, tUnit _⟩ i)) := by
  refine Eq.trans ?_ (coil_wr _ _)
  apply x.Ws.stored.move_injective (U.std m)
  exact (a.stroke_parcel hm.le ∅ (Parcel.pack hm.symm.le (coil x f)) h).trans
    ((congrArg (fun k => x.Ws.A.wr k _) (Parcel.arr_pack _ _)).trans
      (x.Ws.stored.move_wr _ _ _).symm)

variable [Db.Law] [Fintype ι] {b : Dock z F L}
    {a : Aperture z F d} (h : a.Inked b m)

/-- The ink gauge uses the slot compression. -/
@[instance_reducible, expose] def gauge : Gauge d b where
  test := a.lamp b m
  page t := x.t (tUnit _ ⊗ₒ a.page (∅ : z.Y F L) (bundle d t))
  tag := ⟨fun t => a.ink b m ∅ (tUnit _) (bundle d t),
    (show ∀ᶠ t in atTop, a.Sees (∅ : z.Y F L) (bundle d t) from h.opens.high ∅).mono
      (fun _ => h.iso _ _ _)⟩

theorem gauge_live [Ω.Pulls] [Rollout.Tools] (hm : Snug L m) : (gauge h).Live hm := by
  intro f
  filter_upwards [show ∀ᶠ t in atTop, a.Sees (∅ : z.Y F L) (bundle d t)
    from h.opens.high ∅] with t ht
  exact Eq.trans
    (congrArg (fun f => ((stain x.W).probed d).dye f ≫ (gauge h).tag.ink t)
      (bell_stroke a hm f (Aperture.fits_live h.opens ht)).symm)
    (h.send _ _ ht ht)

theorem gauge_range [PricingAPI] [U.CI] [InkLaw] {w} (hw : w ∈ (Lab.orthant F).tube) :
    (gauge h).Range (b.price w) := by
  obtain ⟨v,hv,rfl⟩ := h.opens.cover hw
  exact ⟨v, x.good.complete, hv, fun u =>
    (((h.shines hv hw).shows x.good).mass u).trans (one_mul _)⟩

variable [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [Ω.Pulls] [Rollout.Tools]

/-- Canonical shelf play realized by the packed parcel. -/
theorem chime_parcel (o : b.Open) (hm : Snug L m) (f) :
    chime b hm f = b.parcel ∅ (x.Ws.stored.move (U.std m) (coil x f)) :=
  (o.realized ∅ (Parcel.pack hm.symm.le (coil x f))).trans
    (congrArg (b.parcel ∅) (Parcel.arr_pack _ _))

/-- With the shelf stepped from an annual active play this is exactly
the cell speech year by year at spool unit. -/
theorem chime_raw (o : b.Open) (hm : Snug L m) (f) :
    chime b hm (raw x f) = b.send ((wrap x hm f).arrow ∅) := by
  rw [chime_parcel o, o.realized, arr_wrap]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
