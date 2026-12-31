module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex
public import OAI.NumberTheory.Langlands.Propagation

/-!
# Recore and slot probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes}
variable {m : Actual B p} (t : Timbral m)
variable (v : t.Valid)
variable (a : Band (chart p)) (c : Cabin)

variable (k : Cabin) (r : k.Reindex c)

@[instance_reducible] def recoreEmb :
    (t.actor a c).op.Emb (t.actor a k).op :=
  ((t.slide a).incl r).op

lemma recore_ok {w : ℝ} {X Y : (t.actor a c).op.N} {f : (t.actor a c).op.W.Mat X Y}
    (hf : (t.dye v a c).ok w f) :
    (t.dye v a k).ok w ((t.recoreEmb a c k r).mat f) := by
  let g := (t.actor a c).W.munop f
  apply (t.ok_iff _ _ _ (((t.slide a).incl r).mat g)).mpr
  rw [← Emb.arr_coeff]
  exact (v.valid a).displayed_incl r ((t.ok_iff v a c g).mp hf)

lemma recore_pays {w : ℝ} {X Y : (t.actor a c).op.N} {f : (t.actor a c).op.W.Mat X Y}
    (hf : (t.dye v a c).pays w f) :
    (t.dye v a k).pays w ((t.recoreEmb a c k r).mat f) := by
  let g := (t.actor a c).W.munop f
  apply (t.pays_iff _ _ _ (((t.slide a).incl r).mat g)).mpr
  rw [← Emb.arr_coeff]
  exact (v.valid a).robust_incl r ((t.pays_iff v a c g).mp hf)


section
variable {t v a c k} {L : Lens}

@[instance_reducible]
def Probe.before (s : t.Probe v a k L) : t.Probe v a c L where
  F := _
  readout := (t.recoreEmb a c k r).spree.seq s.readout
  shines := by
    constructor
    · intro w X Y f h
      apply ((t.recoreEmb a c k r).rel_arr _).then_print_iff.mpr
      rw [Emb.arr_coeff]
      exact s.shines.print (t.recore_ok v a c k r h)
    · intro w X Y f h
      let ψ := t.recoreEmb a c k r
      apply ((ψ.rel_arr _).then_covers_iff (ψ.covers _)).mpr
      rw [Emb.arr_coeff]
      exact s.shines.covers (t.recore_pays v a c k r h)
  scalar := ((v.valid a).incl_central r).op.spree_scalar.seq s.scalar

lemma Probe.before_scale (s : t.Probe v a k L) :
    (s.before r).readout.scale = s.readout.scale :=
  mul_one _

lemma Probe.before_sp [QLinear B.N] (s : t.Probe v a k L) {w : Height}
    {X Y : (t.root a c).armor.B.N} {f : (t.root a c).armor.B.Arr X Y}
    (hf : (t.medium v a c w).ok f) :
    ((s.before r).film w).sp f = (s.film w).sp ((t.recoreEmb a c k r).mat f) := by
  apply spot_eq
  apply ((t.recoreEmb a c k r).rel_arr _).then_spree
  erw [Emb.arr_coeff]
  exact s.rel (t.recore_ok v a c k r hf)

end

variable [QLinear B.N]
abbrev epLens (m : Actual B p) (c : Cabin) : Lens where
  A := (c.V.brew fun _ => m.A).op
  qLinear := cabin_minusQ m c


@[instance_reducible]
def epProbe (z : a.Ends c.J) : t.Probe v a c (epLens m c) where
  F := .id _
  readout := (t.dye v a c).test z
  shines := (t.dye v a c).tested z
  scalar := (((v.valid a).holds c.V).ep_scalar z).op

lemma epProbe_scale (z : a.Ends c.J) :
    (t.epProbe v a c z).readout.scale = 1 :=
  ((v.valid a).holds c.V).ep_scale z

abbrev epFilm (z : a.Ends c.J) := (t.epProbe v a c z).film

abbrev poolRaw := c.V.brew fun _ => t.V.brew fun _ => m.A

abbrev slotLens : Lens where
  A := (t.poolRaw c).op
  qLinear := by
    let e := m.emb.seq (t.V.bconst m.A)
    let : QLinear (t.poolRaw c).N :=
      (e.seq (c.V.bconst (t.V.brew fun _ => m.A))).qLinear_codomain
    let := (t.poolRaw c).qLinear
    exact inferInstanceAs (QLinear (t.poolRaw c).C.op)

abbrev Pad := c.J → (t.V.brew fun _ => m.A).N
abbrev Exposure (K : t.Pad c) := Shot t.slots a c.V K

@[instance_reducible]
def nativeProbe {K : t.Pad c} (x : t.Exposure a c K) : t.Probe v a c (t.slotLens c) where
  F := _
  readout := (((t.slide a).rig c.V).slot x).op (((v.valid a).holds c.V).slot_scalar x)
  scalar := (((v.valid a).holds c.V).slot_scalar x).op
  shines := by
    have s := ((v.valid a).holds c.V).slot_scalar x
    have d := (v.valid a).receives_slot x
    constructor
    · intro w X Y f h
      exact (Spree.op_print_op_iff s).mpr
        (d.print ((t.ok_iff v a c ((t.actor a c).W.munop f)).mp h))
    · intro w X Y f h
      exact (Spree.op_covers_op_iff s).mpr
        (d.covers ((t.pays_iff v a c ((t.actor a c).W.munop f)).mp h))

abbrev slotProbe {K : t.Pad k} (x : t.Exposure a k K) : t.Probe v a c (t.slotLens k) :=
  (t.nativeProbe v a k x).before r

lemma slotProbe_scale {K : t.Pad k} (x : t.Exposure a k K) :
    (t.slotProbe v a c k r x).readout.scale = x.scale :=
  (Probe.before_scale ..).trans (((v.valid a).holds k.V).slot_scale x)

abbrev slotBook (K : t.Pad k) :=
  Probe.book (t.slotProbe v a c k r (K := K))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
