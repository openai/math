module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Freight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hinge

/-!
# Three payloads aligned through the wake

* D high and low markers in every grade
* Sold shipment shadows
* Actual endpoint note shadows (EP)

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT Carrier Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Atlas

variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {T : I → Tray} {u t : I → Bead B.N.op}
variable {i : I} {c : Cabin} {e : Bool}

structure Pass (x : Atlas F B U V) (e : Bool) (c : Cabin) where
  arm : x.Arms c
  green : ∀ᶠ i in U.f, x.green i e arm

namespace Depot
variable (z : Depot k n T) (w : Pass x e c)

structure Sail (i : I) (θ : x.Wake i e w.arm) : Prop where
  good : z.good i
  green : x.green i e w.arm
  track : Tracks k (z.fuel i good).store θ

def drift (i : I) : x.Wake i e w.arm := Classical.epsilon (z.Sail w i)

lemma drifts : ∀ᶠ i in U.f, z.Sail w i (z.drift w i) := by
  filter_upwards [z.ae,w.green] with i hi g
  obtain ⟨θ,h⟩ := (z.fuel i hi).ready.tracks _ _ g
  exact Classical.epsilon_spec (p := z.Sail w i) ⟨θ,hi,g,h⟩

abbrev hinge : Hinge x.b x.old.sys (x.glass e w.arm) where
  raw := z.drift w
  valid := (z.drifts w).mono fun _ h => h.track.valid

/-! payloads for the unfocused hinge -/

def tone (b : Bool) (i : I) (g) : (x.old.sys i).pred (x.room (T i) g) :=
  open Classical in
  if h : z.good i then
    if b then (z.fuel i h).toLoft.src.hi (x.now i) g
    else (z.fuel i h).toLoft.src.lo (x.now i) g
  else ⊥

abbrev hue (c : Cabin) (b : Bool) (j : J) (g) :
    (x.active c j).pred (x.room (T (x.b.base j)) g) :=
  if b then (hang (z.caps c j)).hi (x.weight j) g
  else (hang (z.caps c j)).lo (x.weight j) g

theorem stains (b : Bool) (g : I → Grade) :
    (z.hinge w).Lifts (fun i => x.room (T i) (g i))
      (fun i => z.tone b i (g i)) (fun j =>
        (x.wash e w.arm j).sp (z.hue c b j (g (x.b.base j)))) := by
  let y : Focal x.b (x.glass e w.arm) (fun i => x.room (T i) (g i)) :=
    fun i j h => (x.wash e w.arm j).sp
      (if b then ((z.bridge c i).dst j h).hi (x.weight j) (g i)
        else ((z.bridge c i).dst j h).lo (x.weight j) (g i))
  apply Hinge.Plays.lifts (q := y) _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [z.drifts w] with i hi
  have k := locker (z.fuel i hi.good).ready
    (z.fuel i hi.good).toLoft (z.bridge c i) hi.track
  rw [tone, dite_eq_left hi.good]
  cases b
  · exact k.2 (g i)
  · exact k.1 (g i)

variable (f : Sale x u t)

abbrev loads (x : Atlas F B U V) (T : I → Tray) (u t : I → Bead B.N.op) (i : I) :=
  load x.g.costumer (T i) (u i) (t i)

def flag (i : I) : (x.old.sys i).pred (loads x T u t i) :=
  open Classical in
  if h : z.good i then (z.fuel i h).toLoft.src.flag (x.now i) (f i) else ⊥

abbrev report {Y : B.N.op} {j} {X} (p : (x.actor c j).Msg X Y) :
    (x.glass e w.arm j).pred Y :=
  (x.glass e w.arm j).map bip.snd
    ((x.wash e w.arm j).sp ((x.actor c j).range (x.weight j) (duo _ (aid _) p)))

theorem sells [Horizon] (hb : ∀ᶠ i in U.f, Paid f i)
    (m : Target n T u t c) (sm : z.Sold f m) :
    (z.hinge w).Lifts (loads x T u t) (z.flag f)
      (fun j => report w (m j).mail) := by
  let y : Focal x.b (x.glass e w.arm) (loads x T u t) :=
    fun _ j h => report w (tie m j h).mail
  apply Hinge.Plays.lifts (q := y) _ (Eventually.of_forall fun _ => rfl)
  have hm := (row.eventually_iff x.b
    (P := fun _ j h => ∃ g b, z.Wins f g b h (tie m j h))).mpr sm
  filter_upwards [z.drifts w,hb,hm] with i hi b h
  rw [flag, dite_eq_left hi.good]
  have hh := (z.seller f hi.good b).anchors
    (c := c) ((z.bridge c i).tgt)
    (fun j => (tie m _ (x.base i j)).mail)
    (fun tr => locker (z.fuel i hi.good).ready
      (z.fuel i hi.good).toLoft (z.bridge c i) tr)
    (h.mono (by rintro j ⟨_,_,v⟩; exact v)) hi.green hi.track
  exact hh

/-! Actual year payload -/

variable (rack : CoatRack (x.finish e) (T ∘ x.b.base))
variable (tray : ∀ j, (x.pages e j).tray = T (x.b.base j))

abbrev lockEnd (i : I) (tray : ∀ j, (x.pages e j).tray = T (x.b.base j)) :
    LoftEnd x e i (T i) where
  tray j h := (tray j).trans (congrArg T h)
  coat j h := h ▸ rack j

include tray in
theorem ends (ep : ∀ j, RX.Endpoint (w.arm j))
    (hv : (k e).Valid)
    {p g} (h : (k e).Loads u t (fun _ => aid _) f p g) :
    (z.hinge w).Lifts (loads x T u t) (z.flag f) (fun j =>
      (x.steam e w.arm j).spec.sp
        (((x.finish e).actor j).range (x.weight j)
          (ParcelNote.echo (rack j) (p j) (g j)).mail)) := by
  let p' := x.b.slice (fun i j => ((x.finish e).rod j).peg (u i)) p
  let g' := x.b.slice (fun i j => ((x.finish e).rod j).entry (u i) (t i)) g
  let y : Focal x.b (x.glass e w.arm) (loads x T u t) :=
    fun i j e' => (x.steam e w.arm j).spec.sp (Knot.cut _
      ((lockEnd rack i tray).round _ e' (p' i j) (g' i j)))
  apply Hinge.Plays.lifts (q := y)
  · filter_upwards [z.drifts w,hv.blow,h] with i hi v hh
    rw [(z.fuel i hi.good).tray] at hh
    have dispatch : Dispatch k e i (T i) (f i) (p' i) (g' i) := hh
    rw [flag, dite_eq_left hi.good]
    exact knot (z.fuel i hi.good).toLoft (lockEnd rack i tray) v hi.track ep dispatch
  · apply Eventually.of_forall
    intro j
    dsimp only [y,p',g']
    rw [x.b.slice_base,x.b.slice_base]
    rfl

end Depot
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
