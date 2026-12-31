module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
public import OAI.Analysis.AsymptoticField.HyperfiniteArray
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages ResponseSwitch
open scoped FastCol

/-! ### Tape layout and coefficient addressing -/

abbrev Color (m : Dim) := Fin 3 × m.J

/-- Address of coefficient for the given output and input of the controller. -/
def slot (m : Dim) (z : m.U × m.Cell) : m.Entry .late :=
  z.2.2.elim (.ctrlY z.2.1 z.1) (.ctrlU z.2.1 z.1)

/-! ### Col payloads -/

variable [Scale] (d : ℕ → Dim)

abbrev Y := VS.of (ArrR fun i => (d i).Y)
abbrev U := VS.of (ArrR fun i => (d i).U)
abbrev Z := VS.of (ArrR fun i => (d i).Z)
abbrev Sign := VS.of (ArrR fun i => Color (d i))
abbrev Tape := VS.of (ArrR fun i => (d i).Cell)
abbrev Meter := VS.of (MatR (fun i => (d i).Z) (fun i => (d i).U))
abbrev Late := VS.of (Lit .late d)
abbrev Early := VS.of (Lit .early d)

/-! ### Option and intervention flags -/
/-- `none` = literal; otherwise select menu entries. -/
abbrev Knobs := Option (Selection .late d)

/-- `none` = literal; otherwise overwrite z. -/
abbrev Override := Option (Z d).X

/-! ### Layout operations -/

def tune (c : Fin 3) : (Late d).X →L[𝓡] (Y d).X :=
  cpull fun _ => .tune c

def pigment : (Late d).X →L[𝓡] (Sign d).X :=
  cpull fun _ p => .emit p.1 p.2

def static : (Late d).X →L[𝓡] (U d).X :=
  cpull fun _ => .static

def bias : (Early d).X →L[𝓡] (Z d).X :=
  cpull fun _ => .bias

def grid : (Early d).X →L[𝓡] (Meter d).X :=
  cpull fun _ p => .matrix p.1 p.2

abbrev Bank := VS.of (MatR (fun i => (d i).U) (fun i => (d i).Cell))

def ctrl : (Late d).X →L[𝓡] (Bank d).X :=
  cpull fun i => slot (d i)

/-- Input tape of the controller, given current y and q. -/
def head : ((Y d).X × (Tape d).X) →L[𝓡] (Tape d).X :=
  cLin _ _ fun i x => Dim.head (d i) x.1 x.2

/-- Queue sends. -/
def shift : ((Y d).X × (U d).X × (Tape d).X) →L[𝓡] (Tape d).X :=
  cLin _ _ fun i x => Dim.shift (d i) x.1 x.2.1 x.2.2

/-! ### Algebra (including physical readings) -/

def hear (dr r : (Y d).X) : (Y d).X :=
  (1/100 : 𝓡) • chad dr r

def sound (l : (Late d).X) (dr r : (Y d).X) : (Y d).X :=
  hear d dr r + ∑ c : Fin 3, tune d c l

def thrust (l : (Late d).X) (dv : (U d).X) (s : 𝓡) (u : (U d).X) :=
  chad dv u + s • static d l

section
variable [p : Params]

abbrev fullStatic : 𝓡 := cpowN (-(Expo.visc * p.B 936 / 2))
abbrev controlGain : 𝓡 := cpowN (Expo.visc * p.B 939)
abbrev launchGain : 𝓡 := cpowN (p.B 910)

def light (l : (Early d).X) (a : (U d).X) : (Z d).X :=
  launchGain • cmat (grid d l) a + (2 : 𝓡) • bias d l

def response (l : (Early d).X) (g : (U d).X) : (Meter d).X :=
  launchGain • colScale (grid d l) g

def command (l : (Late d).X) (y : (Y d).X) (q : (Tape d).X) : (U d).X :=
  controlGain • cmat (ctrl d l) (head d (y, q))

end

/-! ### Play arrows -/

/-- Choice of late coefficients. -/
def choose (k : Knobs d) : VS.of (Table .late d) ×ₚ Late d ⇝ Late d where
  Ok _ := True
  out x := k.elim x.2 fun s => select s x.1
  push _ v := k.elim v.2 fun s => select s v.1

def emit : Late d ⇝ Sign d := Arrow.clm (pigment d)

section
variable [p : Params]

/-- Input `late lit chosen, dr gain, mic reading`. Output y. -/
def sense : Late d ×ₚ Y d ×ₚ Y d ⇝ Y d where
  Ok x := ‖x‖ ≤ Budget.fee 929.34
  out x := sound d x.1 x.2.1 x.2.2
  push x v := hear d x.2.1 v.2.2 + hear d v.2.1 x.2.2 +
    ∑ c : Fin 3, tune d c v.1

/-- Inputs `late lit chosen, dv gain, static factor, u`. Output v. -/
def drive : Late d ×ₚ U d ×ₚ VS.r ×ₚ U d ⇝ U d where
  Ok x := ‖x‖ ≤ Budget.fee 929.34
  out x := thrust d x.1 x.2.1 x.2.2.1 x.2.2.2
  push x v := chad x.2.1 v.2.2.2 + chad v.2.1 x.2.2.2 +
    (x.2.2.1 • static d v.1 + v.2.2.1 • static d x.1)

/-- Inputs `early lit, analog pilot reading, v`. Output z. -/
def launch (j : Override d) : Early d ×ₚ U d ×ₚ U d ⇝ Z d where
  Ok x := ‖x‖ ≤ Budget.fee 929.36
  out x := j.getD (light d x.1 (chad x.2.1 x.2.2))
  push x v := j.elim (
    launchGain • (cmat (grid d x.1) (chad x.2.1 v.2.2 + chad v.2.1 x.2.2)
      + cmat (grid d v.1) (chad x.2.1 x.2.2))
      + (2 : 𝓡) • bias d v.1
    ) (fun _ => 0)

/-- Inputs `early lit, analog pilot reading, dv gain`. Measure near-static response. -/
def meter : Early d ×ₚ U d ×ₚ U d ⇝ Meter d where
  Ok x := ‖x‖ ≤ Budget.fee 929.34
  out x := response d x.1 (chad x.2.1 x.2.2)
  push x v := launchGain • (
    colScale (grid d x.1) (chad x.2.1 v.2.2 + chad v.2.1 x.2.2)
    + colScale (grid d v.1) (chad x.2.1 x.2.2))

/-- Inputs `late lit chosen, y, queue reading`. Controller output u (not in open game). -/
def control : Late d ×ₚ Y d ×ₚ Tape d ⇝ U d where
  Ok x := ‖x‖ ≤ Budget.fee 929.9
  out x := command d x.1 x.2.1 x.2.2
  push x v := controlGain •
    (cmat (ctrl d x.1) (head d v.2) + cmat (ctrl d v.1) (head d x.2))

/-! ### Launch-derivative identity

Used in sharp probes: u enters with exactly the metered response.
-/

/-- At base u=0 and static switch off, indeed v=0. -/
lemma quiet_drive
    (l : Dot (Late d).X) (dv : Dot (U d).X) (s : Dot 𝓡) (u v : Dot (U d).X)
    (h : (drive d).At ⦗l, dv, s, u⦘ v) (hu : u.val = 0) (hs : s.val = 0) :
    v.val = 0 := by
  rw [← h.2]
  change chad _ u.val + s.val • _ = _
  rw [hu, map_zero, hs, zero_smul, add_zero]

lemma quiet_deriv (hw : PolyCard (fun i => (d i).U))
    (l : Dot (Late d).X) (dv : Dot (U d).X) (s : Dot 𝓡) (u v : Dot (U d).X)
    (f : Dot (Early d).X) (a : Dot (U d).X) (z : Dot (Z d).X) (m : Dot (Meter d).X)
    (hd : (drive d).At ⦗l, dv, s, u⦘ v)
    (hz : (launch d none).At ⦗f, a, v⦘ z) (hm : (meter d).At ⦗f, a, dv⦘ m)
    (hu : u.val = 0) (hs : s.val = 0) (hs' : s.vel = 0) :
    z.vel = (2 : 𝓡) • bias d f.vel + cmat m.val u.vel := by
  have hv := quiet_drive d l dv s u v hd hu hs
  have hv' : v.vel = chad dv.val u.vel := by
    rw [← hd.2]
    change _ + chad _ u.val + (s.val • _ + s.vel • _) = _
    simp only [hu, hs, hs', map_zero, zero_smul, add_zero]
    rfl
  have mh : m.val = launchGain • colScale (grid d f.val) (chad a.val dv.val) :=
    congrArg Prod.fst hm.2.symm
  rw [← hz.2]
  change launchGain • (cmat (grid d f.val) (chad a.val v.vel + chad a.vel v.val)
    + cmat (grid d f.vel) (chad a.val v.val)) + (2 : 𝓡) • bias d f.vel = _
  simp only [hv, hv', map_zero, add_zero, mh, map_smul, smul_apply, cmat_colScale hw, chad_assoc]
  exact add_comm ..

lemma launch_light (f : (Early d).X) (a : (U d).X) :
    (launch d none).out (f, a, cones) = light d f a :=
  congrArg (light d f) (chad_cones a)

lemma light_zero (l) : light d l 0 = (2 : 𝓡) • bias d l := by
  rw [light, map_zero, smul_zero, zero_add]

lemma launch_zero {l a v} (h : v = 0) :
    (launch d none).out (l, a, v) = (2 : 𝓡) • bias d l :=
  (congrArg (light d l) (by rw [h, map_zero])).trans (light_zero ..)

/-! ### Price certificate of the signal handling -/

structure Rated : Prop where
  choice (k) : (choose d k).Reg 1
  emits : (emit d).Reg 1
  senses : (sense d).Reg (Budget.fee 929.39)
  sound {x} : (sense d).Ok x → ‖(sense d).out x‖ ≤ Budget.fee 929.35
  drives : (drive d).Reg (Budget.fee 929.39)
  lights (j) : (launch d j).Reg (Budget.fee 929.39)
  meters : (meter d).Reg (Budget.fee 929.39)
  controls : (control d).Reg (Budget.fee 939.1)

end

/-! ### Recognition on representatives -/

lemma tune_desc (c) :
    LinDesc (tune d c) (fun _ l r => l (.tune c r)) := cpull_desc _

lemma pigment_desc :
    LinDesc (pigment d) (fun _ l r => l (.emit r.1 r.2)) := cpull_desc _

lemma static_desc :
    LinDesc (static d) (fun _ l r => l (.static r)) := cpull_desc _

lemma bias_desc :
    LinDesc (bias d) (fun _ l r => l (.bias r)) := cpull_desc _

lemma grid_desc :
    LinDesc (grid d) (fun _ l r => l (.matrix r.1 r.2)) := cpull_desc _

lemma ctrl_desc :
    LinDesc (ctrl d) (fun _ l k => l (slot _ k)) := cpull_desc _

lemma head_desc :
    LinDesc (head d) (fun _ x => Dim.head _ x.1 x.2) := by
  apply LinDesc.contract
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> cases k using Fin.cases <;> rfl)
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> cases k using Fin.cases <;> rfl)
  intro i z
  apply (pi_norm_le_iff_of_nonempty _).mpr
  rintro ⟨k, r | r⟩
  · cases k using Fin.cases with
    | zero => exact (norm_le_pi_norm z.1 r).trans (le_max_left _ _)
    | succ j => exact (norm_le_pi_norm z.2 (j.castSucc, .inl r)).trans (le_max_right _ _)
  · exact (norm_le_pi_norm z.2 (k, .inr r)).trans (le_max_right _ _)

lemma shift_desc :
    LinDesc (shift d) (fun _ x => Dim.shift _ x.1 x.2.1 x.2.2) := by
  apply LinDesc.contract
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> cases k using Fin.cases <;> rfl)
  · exact fun _ _ _ => funext (by rintro ⟨k, r | r⟩ <;> cases k using Fin.cases <;> rfl)
  intro i z
  apply (pi_norm_le_iff_of_nonempty _).mpr
  rw [Prod.norm_def, Prod.norm_def]
  rintro ⟨k, r⟩
  cases k using Fin.cases with
  | zero =>
    cases r with
    | inl r => exact (norm_le_pi_norm z.1 r).trans (le_max_left _ _)
    | inr r => exact (norm_le_pi_norm z.2.1 r).trans ((le_max_left _ _).trans (le_max_right _ _))
  | succ j =>
    exact (norm_le_pi_norm z.2.2 (j.castSucc, r)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

variable {d}

lemma sound_represents {l : (Late d).X} {dr r : (Y d).X}
    {l₀ dr₀ r₀} (hl : Represents l₀ l) (hd : Represents dr₀ dr) (hr : Represents r₀ r) :
    Represents (fun i j => (1/100) * (dr₀ i j * r₀ i j) + ∑ c, l₀ i (.tune c j))
      (sound d l dr r) := by
  unfold sound hear
  simp only [Fin.sum_univ_three]
  have h (c) := (tune_desc d c).rep hl
  exact ((Represents.one.div (Represents.natCast 100) (by norm_num)).smul (hd.chad hr)).add
    (((h _).add (h _)).add (h _))

lemma thrust_represents {l : (Late d).X} {dv u : (U d).X} {s : 𝓡}
    {l₀ dv₀ u₀ s₀} (hl : Represents l₀ l) (hd : Represents dv₀ dv)
      (hs : Represents s₀ s) (hu : Represents u₀ u) :
    Represents (fun i j => dv₀ i j * u₀ i j + s₀ i * l₀ i (.static j)) (thrust d l dv s u) :=
  (hd.chad hu).add (hs.smul ((static_desc _).rep hl))

variable [p : Params]

lemma light_represents (hw : PolyCard (fun i => (d i).U)) {l : (Early d).X} {a : (U d).X}
    {l₀ a₀} (hl : Represents l₀ l) (ha : Represents a₀ a) :
    Represents (fun i j => scalePower (p.B 910) i * (∑ k, l₀ i (.matrix j k) * a₀ i k)
      + 2 * l₀ i (.bias j)) (light d l a) :=
  ((represents_cpowN _).smul (((grid_desc _).rep hl).cmat ha hw)).add
    ((Represents.natCast 2).smul ((bias_desc _).rep hl))

lemma command_represents (hw : PolyCard (fun i => (d i).Cell)) {l : (Late d).X}
    {y : (Y d).X} {q : (Tape d).X} {l₀ y₀ q₀}
    (hl : Represents l₀ l) (hy : Represents y₀ y) (hq : Represents q₀ q) :
    Represents (fun i j =>
      let r := Dim.head _ (y₀ i) (q₀ i)
      scalePower (Expo.visc * p.B 939) i *
        ((∑ k, ∑ a, l₀ i (.ctrlY k j a) * r (k, .inl a))
         + ∑ k, ∑ a, l₀ i (.ctrlU k j a) * r (k, .inr a))) (command d l y q) := by
  refine ((represents_cpowN _).smul (((ctrl_desc _).rep hl).cmat
    ((head_desc _).rep (hy.prod hq)) hw)).congr (holds_of_all fun i => funext fun j => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

end StableCascade.ControllerOperation

/-! Wiring: depth layout and rating at our dimensions. -/

namespace StableCascade
open Analysis.AsymptoticField

class Width.Delayed [Params] [Width] : Prop where
  delay i : (Width.panel i).d = Budget.depth

namespace ControllerOperation

class HookRating [Params] [Scale] [Width] : Prop where
  bill : Rated Width.panel
  u : PolyCard (fun i => (Width.panel i).U)
  tape : PolyCard (fun i => (Width.panel i).Cell)

end ControllerOperation
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
