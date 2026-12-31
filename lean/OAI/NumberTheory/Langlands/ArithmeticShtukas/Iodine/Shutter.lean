module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.IodineAngle

/-!
# Shooting a pose

For a native-slot pose there is still a formal identity-op recore in
the definition of the probe. Check it has no effect on relevant
specializations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Supply Display

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin} {e : Bool}


abbrev emulsion (w : x.ways c) (j : J) := (x.pose w).probe j
abbrev optic (w : x.ways c) (j : J) := (emulsion w j).test (x.weight j)
abbrev film (w : x.ways c) (j : J) := (emulsion w j).film (x.weight j)

abbrev clove (e : Bool) (p : x.pack c) : x.Arms c :=
  fun j => .slot ((p j).shoot x.t x.valid (x.z j) e)

structure Shutter (e : Bool) (w : x.ways c) where
  pass : Pass x e c
  port (j) : Porthole (optic w j)
  into (j) : (x.glass e pass.arm j).Emb (port j).sys
  tint (j) {X} (p : (x.active c j).pred X) :
    into j ((x.wash e pass.arm j).sp p) =
      (port j).tag ((film w j).wash ((x.actor c j).wire X) p)
  width (j) : (port j).W = (emulsion w j).readout.scale

namespace Shutter

variable {w : x.ways c} (s : Shutter e w)

abbrev sight : Sight s.pass where
  canvas j := ⟨_, _, s.port j⟩
  into := s.into

abbrev image (j) :
    Image (x := x.actor c j) (x.weight j) (x.dye c j) (s.sight.canvas j) where
  σ := Depot.washD s.sight j
  film := film w j
  seat _ := .refl _
  wash p := (s.tint j p).symm.trans (Mor.aid_push _).symm
  passive f := (Mor.seq_aid _).trans
    (((emulsion w j).map_test (x.weight j) f).trans (Mor.aid_seq _).symm)

end Shutter

abbrev epSlip (e : Bool) (g : x.spin c) : Atlas.Slip x e c where
  z := (x.rise c).turns e g
  green := .of_forall fun _ => .of_forall fun j =>
    RX.Mark.allows_ep _ _ _ (.of_forall fun i => ⟨g j i,rfl⟩)

abbrev summer (e : Bool) (g : x.spin c) : Shutter e (x.epi e g) :=
  let h := epSlip e g
  ⟨h.pass, (x.vessel e h.pass.arm :), (x.assay e h.pass.arm :),
    (x.assay_wash e h.pass.arm :), (x.vessel_W e h.pass.arm :)⟩

section
open Place Timbral Yard

variable {p : Nat.Primes} {m : Actual B p} {t : Timbral m}
    {a : Band (chart p)} {v : t.Valid}
variable {L : Lens} (s : t.Probe v a c L) {w : Height}
variable {X : (t.root a c).armor.B.N}

lemma wash_id (y : Sb (((t.root a c).armor.eye w).eval X)) :
    ((s.before (.id _)).film w).wash X y = (s.film w).wash X y := by
  obtain ⟨f, hf, rfl⟩ := t.bright_ker v a c w X y
  have ok : (t.medium v a c w).ok f :=
    Dye.pays.ok (D := t.dye v a c) hf
  have mat : (t.recoreEmb a c c (.id _)).mat f = f :=
    (congrArg (t.actor a c).W.mop
      ((v.valid a).incl_id ((t.actor a c).W.munop f)) :)
  have eq : ((s.before (.id _)).film w).sp f = (s.film w).sp f :=
    (s.before_sp _ ok).trans (congrArg _ mat)
  exact ((s.before (.id _)).ker hf).symm.trans
    ((congrArg Mor.ker eq).trans (s.ker hf))

end

section
variable (e) {p : x.pack c}

lemma clove_green (h : x.Cool p) :
    ∀ᶠ i in U.f, x.green i e (clove e p) := by
  apply x.b.eventually_iff.mp
  filter_upwards [h.2] with j bound
  refine ⟨.of_forall fun i => ⟨(p j).spin i,rfl⟩,
    fun _ => .of_forall fun i => ?_⟩
  change (p j).time i ≤ _
  have c : (1 : ℝ) ≤ ((p j).copies i).val := by
    exact_mod_cast ((p j).copies i).property
  exact (div_le_self (p j).pos.le c).trans bound

abbrev autumn (h : x.Cool p) : Shutter e (x.slot e p) where
  pass := ⟨clove e p, clove_green e h⟩
  port := (x.vessel e (clove e p) :)
  into := (x.assay e (clove e p) :)
  tint j X y := by
    refine (x.assay_wash e (clove e p) j y).trans ?_
    exact (wash_id (X := (x.actor c j).wire X) (w := x.weight j) (x.scent e (clove e p) j) y).symm
  width j :=
    ((x.vessel_W e (clove e p) j).trans
      ((x.scent e (clove e p) j).before_scale (.id _)).symm :)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
