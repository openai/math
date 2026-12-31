module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit

/-!
# Booking lookups and packing cargo

* Which house and which port in the manifest for each rider.
* Using these, which site, booking and pod.
* Packing game cargo by port (`Boarding`).
* Endpoint vocabulary (`Helm.Cargo`).

Positions before applying a group pose; no journey-specific geometric estimates here.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField CapsuleExposure PacketTravel MemoryGeometry
open ResponseSwitch (Phase)

variable {p : Phase} {k : Crew}

/-- House of a crew on this route. -/
def house : Phase → Crew → House
  | .late, k => some k.side
  | .early, _ => none

/-- Port injection of a crew. -/
def board (d : Dim) (r : Crew.carries p k) (j : d.cell k) : d.Port p :=
  if h : k = Crew.busy p then .inl (h ▸ j)
  else .inr ⟨⟨k, r, h⟩, j⟩

section
variable (d : Dim)

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma board_busy (j : d.cell (Crew.busy p)) :
    board d (Crew.carries_busy p) j = .inl j := by simp [board]

lemma board_other (r : Crew.carries p k) (n : k ≠ Crew.busy p) (j : d.cell k) :
    board d r j = .inr ⟨⟨k, r, n⟩, j⟩ := dite_eq_right n

@[simp] lemma portCrew_board (r : Crew.carries p k) (j : d.cell k) :
    d.portCrew (board d r j) = k := by
  by_cases h : k = Crew.busy p
  · subst k; rw [board_busy]; rfl
  · rw [board_other _ r h]; rfl

lemma box_port (j : d.Port p) : d.box j = house p (d.portCrew j) := by cases p <;> rfl

@[simp] lemma box_board (r : Crew.carries p k) (j : d.cell k) :
    d.box (board d r j) = house p k := by rw [box_port, portCrew_board]

lemma board_injective (r : Crew.carries p k) : Function.Injective (board d r) := by
  intro i j e
  by_cases h : k = Crew.busy p
  · subst k
    rw [board_busy, board_busy] at e
    exact Sum.inl.inj e
  · rw [board_other _ r h, board_other _ r h] at e
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2

lemma board_covers (j : d.Port p) :
    ∃ k, ∃ r : Crew.carries p k, ∃ i, board d r i = j := by
  rcases j with i | ⟨⟨c, r, h⟩, i⟩
  · exact ⟨_, _, _, board_busy _ i⟩
  · exact ⟨_, _, _, board_other _ r h i⟩
end

lemma opens (l : Leg) (k : Crew) : l.opens (house (route l) k) := by
  cases l <;> simp [Leg.opens, house]

lemma opens_box (d : Dim) (l : Leg) (j : d.Port (route l)) :
    l.opens (d.box j) := by rw [box_port]; exact opens _ _

abbrev port [Width] (r : Crew.carries p k) {i} : Idx k i → Cell p i :=
  board (Width.table i) r

abbrev uport [Width] (r : Crew.carries p k) : Ultra (Idx k) → Ultra (Cell p) :=
  Ultra.map (fun _ => port r)

namespace Raw
def site [Width] [Roster] (r : Crew.carries p k) {i} (j : Idx k i) : R3 :=
  (Roster.manifest i).label p (port r j)
end Raw

variable [Scale]

def site [Width] [Roster] (r : Crew.carries p k) (j : Ultra (Idx k)) : AsymptoticVector3 :=
  Classical.epsilon fun s => VRep (fun i => Raw.site r (reprSeq j i)) s

variable [Params]

section
variable [Width] [Roster] [Roster.Sound] [Census]

omit [Census] in
lemma Raw.ok_site (r : Crew.carries p k) (j : ∀ i, Idx k i) :
    Ev i, (Root.system i).Site (house p k) (Raw.site r (j i)) := by
  filter_upwards [Roster.Sound.booked] with i hi
  rw [← box_board (Width.table i) r (j i)]
  exact hi.site _ _

private lemma exists_site (r : Crew.carries p k) (j : ∀ i, Idx k i) :
    ∃ z ∈ abroad (house p k), VRep (fun i => Raw.site r (j i)) z :=
  Census.site _ _ (Raw.ok_site r j)

lemma site_represents (r : Crew.carries p k) {j₀} {j : Ultra (Idx k)} (hj : Represents j₀ j) :
    VRep (fun i => Raw.site r (j₀ i)) (site r j) := by
  obtain ⟨s, _, hs⟩ := exists_site r (reprSeq j)
  have h : VRep (fun i => Raw.site r (reprSeq j i)) (site r j) :=
    Classical.epsilon_spec ⟨s, hs⟩
  exact h.congr ((Ultra.ev_eq (represents_reprSeq j) hj).mono fun i e => by simp only [e])

lemma site_abroad (r : Crew.carries p k) (j : Ultra (Idx k)) : site r j ∈ abroad (house p k) := by
  obtain ⟨s, h, hs⟩ := exists_site r (reprSeq j)
  exact ((site_represents r (represents_reprSeq j)).eq hs).symm ▸ h

end

/-- Booking lookup for this leg; other entries ignored. -/
structure Atlas (l : Leg) where
  entry : House → Entry

namespace Atlas

variable {l : Leg}

/-- Booking geometry on the relevant houses. -/
def Ok (a : Atlas l) := ∀ h, l.opens h → (a.entry h).Ok l h

def early [PacketTravel.Direct] : Atlas .toMain :=
  ⟨fun _ => Direct.ticket⟩

def late [PacketTravel.Direct] [Reservation] (l : Leg) : Atlas l :=
  ⟨fun h => if l = .toMain then Direct.ticket
    else h.elim Direct.ticket (Reservation.tickets.side l)⟩

lemma early_ok [PacketTravel.Direct] [DirectOk] : early.Ok := by
  intro h hh
  rw [hh.mp rfl]
  exact DirectOk.ok

section
variable [PacketTravel.Direct] [Reservation]

omit [Params] in
lemma late_eq {h} (oh : l.opens h) :
    (late l).entry h = h.elim Direct.ticket (Reservation.tickets.side l) := by
  by_cases e : l = .toMain
  · subst l; rw [oh.mp rfl]; rfl
  · exact ite_eq_right e

lemma late_ok [DirectOk] [Secure] (l) : (late l).Ok := by
  by_cases e : l = .toMain
  · subst l; exact early_ok
  · intro h oh
    rw [late_eq oh]
    rcases h with _ | i
    · exact (e (oh.mpr rfl)).elim
    · exact Secure.ok.ok _ _ e

end

variable [Width] [Roster]

/-- Unposed chart of any rider. -/
def pod (a : Atlas l) (i) (j : Cell (route l) i) : Pod :=
  let h := (Width.table i).box j
  (a.entry h).pod i h ((Roster.manifest i).label _ j)

omit [Params] in
lemma pod_port (a : Atlas l) (r : rides l k) {i} (j : Idx k i) :
    a.pod i (port r j) = (a.entry (house (route l) k)).pod i (house (route l) k) (Raw.site r j) := by
  unfold pod port
  rw [box_board]
  rfl

lemma sound [Roster.Sound] [PodLaw] {a : Atlas l} (ha : a.Ok) :
    Ev i, ∀ j, (a.pod i j).Sound (Root.system i) l := by
  have s : Ev i, ∀ h : House, l.opens h → ∀ x, (Root.system i).Site h x →
      ((a.entry h).pod i h x).Sound (Root.system i) l :=
    Filter.eventually_all.mpr fun h => Filter.eventually_all.mpr fun oh =>
      PodLaw.sound (ha h oh)
  filter_upwards [Roster.Sound.booked, s] with i hi hs
  exact fun j => hs _ (opens_box _ _ _) _ (hi.site _ j)

end Atlas

end StableCascade.CascadeTransport

/-! ## Assigning cargo by port -/

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure
open ResponseSwitch (Phase)

variable [Scale] [Params] [Width]

/-- Packed game cargo of a whole leg. -/
@[implicit_reducible] def Boarding (p : Phase) (d : Dock) : VS :=
  match p with
  | .late => SideQ d
  | .early => Direct d

namespace Boarding
open Arrow.RawVS

section
set_option synthInstance.maxSize 2048

instance (p d i) : SeminormedAddCommGroup ((Boarding p d).raw i) :=
  match p with
  | .late => (inferInstance : SeminormedAddCommGroup ((SideQ d).raw i))
  | .early => (inferInstance : SeminormedAddCommGroup ((Direct d).raw i))

instance (p d i) : NormedSpace ℝ ((Boarding p d).raw i) :=
  match p with
  | .late => (inferInstance : NormedSpace ℝ ((SideQ d).raw i))
  | .early => (inferInstance : NormedSpace ℝ ((Direct d).raw i))

instance (p d) : ModelNorm (Boarding p d).X (Boarding p d).raw :=
  match p with
  | .late => (inferInstance : ModelNorm (SideQ d).X (SideQ d).raw)
  | .early => (inferInstance : ModelNorm (Direct d).X (Direct d).raw)
end

omit [Scale] [Params] [Width] in
lemma forall_late {P : ∀ k, Crew.carries .late k → Prop} :
    (∀ k h, P k h) ↔
      (((P (.bank .late) trivial ∧ (P (.bank .early) trivial ∧ P .data trivial)) ∧
        (P .mic trivial ∧ P .sign trivial)) ∧ P .queue trivial) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · repeat' first | apply h | constructor
  · rcases h with ⟨⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩, _⟩
    rintro ((_ | _) | _ | _ | _ | _ | _ | _) v <;> first | assumption | exact False.elim v

omit [Scale] [Params] [Width] in
lemma forall_early {P : ∀ k, Crew.carries .early k → Prop} :
    (∀ k h, P k h) ↔
      ((P (.bank .early) trivial ∧ P .data trivial) ∧
       (P .analog trivial ∧ P .seed trivial)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · repeat' first | apply h | constructor
  · rcases h with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rintro ((_ | _) | _ | _ | _ | _ | _ | _) v <;> first | assumption | exact False.elim v

variable {p : Phase} {d : Dock} {i : ℕ}

/-- Which slot of the payload goes to each crew, in both the model and raw types. -/
def slot (k : Crew) (h : Crew.carries p k) :
    ((Boarding p d).X → (Batch d k).X) ×
      (∀ i, (Boarding p d).raw i → (Batch d k).raw i) :=
  match p, k with
  | .late, (.bank .late) => (fun x => x.1.1.1, fun _ x => x.1.1.1)
  | .late, (.bank .early) => (fun x => x.1.1.2.1, fun _ x => x.1.1.2.1)
  | .late, .data => (fun x => x.1.1.2.2, fun _ x => x.1.1.2.2)
  | .late, .mic => (fun x => x.1.2.1, fun _ x => x.1.2.1)
  | .late, .sign => (fun x => x.1.2.2, fun _ x => x.1.2.2)
  | .late, .queue => (fun x => x.2, fun _ x => x.2)
  | .early, (.bank .early) => (fun x => x.1.1, fun _ x => x.1.1)
  | .early, .data => (fun x => x.1.2, fun _ x => x.1.2)
  | .early, .analog => (fun x => x.2.1, fun _ x => x.2.1)
  | .early, .seed => (fun x => x.2.2, fun _ x => x.2.2)
  | .late, .seed | .late, .analog | .early, .bank .late | .early, .mic
  | .early, .sign | .early, .queue => False.elim h

def crew (k : Crew) (h : Crew.carries p k) : (Boarding p d).X → (Batch d k).X :=
  (slot k h).1

def rawCrew (k : Crew) (h : Crew.carries p k) :
    (Boarding p d).raw i → (Batch d k).raw i := (slot k h).2 i

lemma represents_iff {x} {y : (Boarding p d).X} : Represents x y ↔
    ∀ k h, Represents (fun i => rawCrew k h (x i)) (crew k h y) := by
  cases p
  · rw [forall_late]; rfl
  · rw [forall_early]; rfl

lemma norm_le_iff {x : (Boarding p d).X} {M : ℝ} :
    ‖x‖ ≤ M ↔ ∀ k h, ‖crew k h x‖ ≤ M := by
  cases p <;> simp only [forall_late, forall_early, ← max_le_iff] <;> rfl

private lemma raw_norm_le_iff {x : (Boarding p d).raw i} {M : ℝ} :
    ‖x‖ ≤ M ↔ ∀ k h, ‖rawCrew k h x‖ ≤ M := by
  cases p <;> simp only [forall_late, forall_early, ← max_le_iff] <;> rfl

def pack (f : ∀ k, Crew.carries p k → (Batch d k).raw i) : (Boarding p d).raw i :=
  match p with
  | .late =>
    (((f (.bank .late) trivial, (f (.bank .early) trivial, f .data trivial)),
      (f .mic trivial, f .sign trivial)), f .queue trivial)
  | .early =>
    ((f (.bank .early) trivial, f .data trivial), (f .analog trivial, f .seed trivial))

def load (x : Cell p i → capsule d i) : (Boarding p d).raw i :=
  pack fun _ h j => x (port h j)

def unload (x : (Boarding p d).raw i) : Cell p i → capsule d i
  | .inl j => rawCrew _ (Crew.carries_busy p) x j
  | .inr ⟨⟨k, h, _⟩, j⟩ => rawCrew k h x j

private lemma unload_port (x : (Boarding p d).raw i) (k) (h : Crew.carries p k) (j : Idx k i) :
    unload x (port h j) = rawCrew k h x j := by
  unfold port
  by_cases e : k = Crew.busy p
  · subst k; rw [board_busy]; rfl
  · rw [board_other _ _ e]; rfl

private lemma rawCrew_load (x : Cell p i → capsule d i) :
    ∀ k h, rawCrew k h (load x) = fun j => x (port h j) := by
  cases p
  · rw [forall_late]; repeat' constructor
  · rw [forall_early]; repeat' constructor

lemma norm_load (x : Cell p i → capsule d i) : ‖load x‖ = ‖x‖ := by
  apply eq_of_forall_ge_iff
  intro M
  rw [raw_norm_le_iff, pi_norm_le_iff_of_nonempty]
  simp only [rawCrew_load, pi_norm_le_iff_of_nonempty]
  exact ⟨fun h j => by obtain ⟨k, r, j, rfl⟩ := board_covers _ j; exact h k r j, fun h k r j => h _⟩

/-- Packing/unpacking raw cell data by crew is an isometry. -/
def ship (p d i) : (Cell p i → capsule d i) ≃ₗᵢ[ℝ] (Boarding p d).raw i where
  toFun := load
  invFun := unload
  left_inv x := by
    funext j
    obtain ⟨k, h, j, e⟩ := board_covers _ j
    change port _ _ = _ at e
    rw [← e, unload_port, rawCrew_load]
  right_inv x := by
    have e : pack (fun k h => rawCrew k h x) = x := by cases p <;> rfl
    refine (congrArg pack ?_).trans e
    funext k h j
    exact unload_port ..
  map_add' x y := by cases p <;> rfl
  map_smul' x y := by cases p <;> rfl
  norm_map' := norm_load

@[simp] lemma rawCrew_ship (x : Cell p i → capsule d i) (k) (h : Crew.carries p k) :
    rawCrew k h (ship p d i x) = fun j => x (port h j) :=
  rawCrew_load ..

@[simp] lemma ship_symm_port (x : (Boarding p d).raw i)
    (k) (h : Crew.carries p k) (j : Idx k i) :
    (ship p d i).symm x (port h j) = rawCrew k h x j :=
  unload_port ..

lemma crew_sub (x y : (Boarding p d).X) :
    ∀ k h, crew k h (x - y) = crew k h x - crew k h y := by
  cases p
  · rw [forall_late]; repeat' constructor
  · rw [forall_early]; repeat' constructor

end Boarding
end StableCascade.CascadeTransport

/-!
## Cargo receipt names

Slot-space vorticity contributions at raw endpoints from any given batches.
During travel we report the sum of cell contributions, posed as two-forms.
At the encounter this reduces to exactly these isotropically scaled packets;
`landed` uses intrinsic chamber units (including the arrived packet amplitude).
-/

namespace StableCascade.Helm.Cargo

open Analysis.AsymptoticField MemoryGeometry CascadeTransport
open ResponseSwitch (Phase)

/-- Vorticity per cell unit at departure. -/
def unit (x : Root) := x.Em ^ (-3.05 : ℝ) * x.h x.Em

/-- Service (hidden-cargo) weight; definitionally inverse of the packet chamber
cap `Caps.Q` (not `Root.Q`). -/
def dark (x : Root) := (Real.exp (x.M ^ (((10000 : ℕ) : ℝ) / 10000)))⁻¹

def weight (x : Root) (k : Crew) : ℝ := if k = .sign then x.τ else dark x

variable [Scale] [Params] [Width] [Roster]

/-- Scaled cell contribution. -/
def plant (a h : ℝ) (c : R3) (v : R3 → R3) : R3 → R3 :=
  fun y => a • v (h⁻¹ • (y - c))

/-- At arrival to Minus. -/
def accepted (i) (z : (SideQ .accept).raw i) : R3 → R3 :=
  let x := Root.system i
  ∑ j, plant ((x.n ^ 2)⁻¹ * (weight x ((Width.table i).portCrew j) * unit x))
    (x.h x.Ei) ((Roster.manifest i).finish x .late j)
    ((Boarding.ship .late .accept i).symm z j)

def outbound (i) (p : Phase) (z : (Boarding p .send).raw i) : R3 → R3 :=
  let x := Root.system i
  ∑ j, plant (weight x ((Width.table i).portCrew j) * unit x)
    (x.h x.Em) ((Roster.manifest i).start x p j)
    ((Boarding.ship p .send i).symm z j)

/-- Combined on departure from Minus. -/
def sent (i) (z : (SideQ .send).raw i) (w : (Direct .send).raw i) : R3 → R3 :=
  outbound i .late z + outbound i .early w

/-- On entering Main, in intrinsic units. Nothing from the packets continuing. -/
def landed (i) (z : (Direct .pass).raw i) : R3 → R3 :=
  let x := Root.system i
  ∑ j, plant (dark x * unit x) (x.h x.Em) ((Roster.manifest i).finish x .early j)
    ((Boarding.ship .early .pass i).symm z j)

end StableCascade.Helm.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
