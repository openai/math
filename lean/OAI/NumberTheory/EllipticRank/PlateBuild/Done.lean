module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Distance
public import OAI.NumberTheory.EllipticRank.PlateBuild.Generic
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}
attribute [local implicit_reducible] pipes motor

/-- Test the generic output for membership. -/
def signal {r : Sensor (port A)} (hr : Valid p r) :=
  unit (check hr (d := 0) (by trop) (generic p A))

lemma sol_signal (l : Line R) {r : Sensor (port A)} (hr : Valid p r) :
    sol l (signal hr) = (scan l (generic p A)).preimage (body p A r) := by
  rw [signal,sol_unit,test_eq _ _ (generic p A) rfl]

/-- Also use that output for the card. This realizes the desired cut: membership forced,
full coverage by identity scan. -/
def assign {r : Sensor (port A)} (hr : Valid p r) : Pass p A :=
  ⟨_,_,(signal hr).prop,(generic p A).prop⟩

@[legal] lemma legal_assign : Legal (@assign D G kx C h X p) := by
  unfold assign signal unit check; legal

lemma flag_assign {r : Sensor (port A)} (hr : Valid p r) :
    flag (assign hr) = body p A r := by
  change scope (signal hr) (generic p A) = _
  apply le_antisymm
  · rw [scope, reach, sol_signal, Hom.image_le]
  · refine le_trans ?_ (reach_le (selfLine A))
    rw [reach, sol_signal, scan_generic]
    rw [Obj.Sub.le_iff]
    exact fun x s => Hom.mem_image.mpr ⟨x,Hom.mem_preimage.mpr (by simpa),by simp⟩

/-- Legal lifting from tight cuts to cards on probes. -/
lemma exhibit_family {P : Probe} (A : P → Wire D)
    {U : ∀ i, (on h X (A i)).Sub} (t : ∀ i, p.Tight (U i))
    (ha : Legal A := by legal) (hu : Legal U := by legal) :
    ∃ E : ∀ i, Pass p (A i), Legal E ∧ ∀ i, flag (E i) = U i := by
  obtain ⟨r,_,hr,e⟩ := encode p A t
  exact ⟨fun i => assign (hr i), by legal, fun i => (flag_assign _).trans (e i)⟩

lemma exhibit {U : (on h X A).Sub} (t : p.Tight U) : ∃ E : Pass p A, flag E = U := by
  obtain ⟨_,_,e⟩ := exhibit_family (fun _ : Probe.solo => A) (fun _ => t)
  exact ⟨_,e (std .unit)⟩

open scoped Classical

/-- Map tight cuts to zones (arbitrary default on non-tight input). -/
def exportZone (p : Plate h X) {A : Wire D} (U : (on h X A).Sub) :=
  if t : p.Tight U then (motor p).zone (exhibit t).choose
  else (motor p).zone (assign (valid_eye p A))

lemma export_flag (E : Pass p A) : exportZone p (flag E) = (motor p).zone E := by
  rw [exportZone,dite_eq_left (tight_flag E)]
  exact zone_eq (exhibit (tight_flag E)).choose_spec

/-- The strictification. -/
def strict (p : Plate h X) : p.Strict where
  K := (motor p).model
  pass := exportZone p
  legal_pass := by
    legal_intro P A hA U hU t ht
    obtain ⟨E,hE,e⟩ := exhibit_family A t
    have : (fun i => exportZone p (U i)) = fun i => (motor p).zone (E i) :=
      funext fun i => by rw [←e,export_flag]
    rw [this]; legal
  dim_pass t := by
    obtain ⟨_,rfl⟩ := exhibit t
    rw [export_flag,dim_zone]
  pass_inf t v := by
    obtain ⟨_,rfl⟩ := exhibit t
    obtain ⟨_,rfl⟩ := exhibit v
    obtain ⟨_,e⟩ := exhibit (p.tight_inf t v)
    rw [←e,export_flag,export_flag,export_flag,zone_inf e]
  pass_image f _ t := by
    obtain ⟨_,rfl⟩ := exhibit t
    rw [←flag_image, export_flag, export_flag, Motor.image_zone]
  onto ha _ hv := by
    obtain ⟨E,hE,rfl⟩ := (motor p).present_zone hv
    exact ⟨fun i => flag (E i),by legal,fun i => tight_flag _,fun i => export_flag _⟩

/-- Plate strictification, unconditionally. -/
theorem build : Plate.Theorem := fun p => ⟨strict p⟩

end OAI.NumberTheory.EllipticRank.PlateBuild
