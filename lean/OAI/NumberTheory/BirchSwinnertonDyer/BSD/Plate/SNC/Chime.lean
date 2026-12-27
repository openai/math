module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Echo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Slice

/-!
# Log basis on a plaque
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open MHS Stage

variable (p : K.D.Plaque)

abbrev bells : K.D.I → K.U.space.pt r → ℂ :=
  fun i y => p.eqn i (K.sky r y)

theorem replete (hp : p.Based ⟨r,x⟩) :
    Replete (K.rise r) x p.active (fun i z => p.eqn i ⟨r,z⟩) := by
  obtain ⟨e,_,hx,_,h,he⟩ := hp.exists_map
  refine MHS.replete (K.rise_open r).isEmbedding e p.slot p.slot.injective hx
    (fun _ => hp.eqn_zero) (.of_forall he) ?_
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  rw [K.rise_range, p.mem_inner_iff (x:=⟨r,z⟩) (h z hz)]
  simp_rw [← p.eqn_slot]
  exact Subtype.forall

theorem climb (hp : ⟨r,x⟩ ∈ p.c.region) (T) :
    ∀ᶠ y in K.skyline r x, (K.air r).Climb T (K.bells r p) y := by
  have h : ∀ᶠ y in K.skyline r x, ∀ i,
      (K.air r).HolAt (Salon ℂ) (K.bells r p i) y ∧ K.bells r p i y ≠ 0 :=
    eventually_all.mpr fun i =>
      (K.sky_hol r (p.clears hp i).algAt).and (K.sky_nz r (p.clears hp i))
  exact h.mono fun y hy => ⟨fun i _ => (hy i).1.smooth,fun i _ => (hy i).2⟩

variable [LinearOrder K.D.I]

private theorem echo [Fintype K.D.I] (hp : p.Based ⟨r,x⟩) :
    (K.air r).Echo (K.rise r) x p.active (K.bells r p) :=
  Stage.echo (K.climb r p hp.mem _) (K.replete r p hp)

theorem glide_log (hp : ⟨r,x⟩ ∈ p.c.region) (T) :
    K.Twins r x (K.glide r (p.log T)) ((K.air r).logs (K.bells r p) T) := by
  induction T using Finset.induction_on_min with
  | empty => rw [p.log_empty, map_one, logs_empty]; exact Twins.refl _
  | insert i T lt ih =>
    rw [p.log_insert lt, map_mul, logs_insert lt]
    exact (K.glide_dLog r (.of_algAt (p.clears hp i).algAt)).mul ih

abbrev note (x) (s : Petals p.active) : (K.J r).stalk x :=
  K.spark r x (K.glide r (p.log s.val))

variable (hp : p.Based ⟨r,x⟩)

theorem note_deg (s : Petals p.active) :
    ((K.J r).stalk x).Deg s.val.card (K.note r p x s) :=
  (K.glide_deg r (p.deg_log s.val)).spark _ _

include hp

theorem note_cycle (s) :
    ((K.J r).stalk x).Cycle (K.note r p x s) := by
  let := Fintype.ofFinite K.D.I
  rw [note,spark,(K.glide_log r p hp.mem s.val).spark]
  exact (K.echo r p hp).cycle s

omit hp in
def chime (h : p.Based ⟨r,x⟩) (s : Petals p.active) : ((K.J r).stalk x).H :=
  ((K.J r).stalk x).cl _ (K.note_cycle r p h s)

private theorem chime_eq [Fintype K.D.I] :
    K.chime r p hp = (K.echo r p hp).cl :=
  funext fun s => DG.cl_congr (K.glide_log r p hp.mem s.val).spark

theorem frames_chime : Frames ℂ (K.chime r p hp) := by
  let := Fintype.ofFinite K.D.I
  rw [K.chime_eq r p hp]
  exact (K.echo r p hp).frames

theorem bar_chime (s : Petals p.active) :
    (K.jBar r x).H (K.chime r p hp s) = logsSign s.val • K.chime r p hp s := by
  let := Fintype.ofFinite K.D.I
  rw [K.chime_eq r p hp]
  exact (K.echo r p hp).bar_cl s

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
