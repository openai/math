module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chord
public import OAI.NumberTheory.Langlands.ShowroomMinus
public import OAI.NumberTheory.Langlands.Cloud.Emb.Clear.CenterEmb
import OAI.NumberTheory.Langlands.Low.Cylinder
import OAI.NumberTheory.Langlands.Spigot.SpigotMap

/-!
# Transferring voucher credentials (D width drop and reindexing)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open CategoryTheory.Langlands
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Showroom Low Palet
variable [Wires.ExtensionKit.{0,0}] {d c : ℝ}
    {A : Cloud} [A.Central]

section
variable (T : Stage A)

abbrev Credential (hd : 0 < d) {Y : A.N} (F : A.N)
    (u : T.Cut d (Y ⊗ₒ F)) (x : Spin Y) : Prop :=
  Tenant (g := rawGear T hd) (shelf T hd) (cell F) u x

variable {X Y F : A.N}
lemma band_down (hc : 0 < c) (hd : 0 < d) (le : c ≤ d)
    (b : T.Cut d Y) (F : A.N) :
    band T hc ((down _ le).push b) F = (down _ le).push (band T hd b F) :=
  cyl_push T.F hd hc le F b


lemma carry_down (hc : 0 < c) (hd : 0 < d) (le : c ≤ d) (p : Mid A X Y) :
    carry T hc p ⊤ = (down _ le).push (carry T hd p ⊤) := by
  let f := T.door.recenter.map p
  change ((win c).map f).push ⊤ = (down _ le).push (((win d).map f).push ⊤)
  rw [← Mor.seq_push, ← down_nat, Mor.seq_push, Mor.push_top (down _ le), (epic_down _ le).range]

lemma credential_down (hc : 0 < c) {hd : 0 < d} (le : c ≤ d)
    {u : T.Cut d (Y ⊗ₒ F)} {x} (h : Credential T hd F u x) :
    Credential T hc F ((down _ le).push u) x := by
  have on : T.door.On hd u := h.sal
  refine ⟨on.down_push hc le, h.rank, ?_⟩
  obtain ⟨D,P,r,p,_,e,w⟩ := h.voucher
  refine ⟨D,P,r,p,.inl trivial,?_,w⟩
  exact (carry_down (X := A.decenter P) (Y := (Y ⊗ₒ F) ⊗ₒ A.decenter D)
    T hc hd le p).trans ((congrArg ((down _ le).push) e).trans
      (band_down T hc hd le u (A.decenter D)).symm)

end

lemma carry_wash {B : Cloud} [B.Central] {T : Stage A} {R : Stage B}
    (t : Door.Tunnel T.door R.door)
    {hd : 0 < d} {X Y : A.N} (f : Mid A X Y)
    {u : T.Cut d X} (hu : T.door.On hd u) :
    t.wash hd (carry T hd f u) =
      carry R hd (t.clear.centerTF.map f) (t.wash hd u) := by
  apply ((t.pair (T.door.center.push f hu.pair)).eq
    (R.door.center.push (t.clear.centerTF.map f) (t.pair hu.pair))).mp
  rw [t.clear.arr_centerTF]
  exact t.e.sub_push _ _


namespace Carry
open Display

variable [Serre.Available.{0}] [Brew] [Blend]
    {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {T : Theater L R} [U.CI] [W.CI]
    (k : T.Back) (v : L.Valid P) (r : W.Reindex U)
    {hd : 0 < d}

abbrev eve (L : Slide S a) (U : UFrame I) [U.CI] := (L.rig U).actor.op
abbrev N (L : Slide S a) (U : UFrame I) [U.CI] := (eve L U).center.N
abbrev st (k : T.Back) (U : UFrame I) [U.CI] := (k.scene U).act.minus
abbrev φ := (k.incl v r).e.F
abbrev Ψ := (k.incl v r).clear.centerTF

lemma φ_mul (X Y : (eve L U).N) :
    ((φ k v r).mul X Y).hom = aid _ :=
  rfl

lemma mul (X Y : N L U) : ((Ψ k v r).mul X Y).hom = aid _ :=
  ((k.incl v r).clear.mul_centerTF X Y).trans (by rw [φ_mul]; exact AF.map_aid ..)

def spin {X : (eve L U).N} (x : Spin X) : Spin (φ k v r X) :=
  ⟨Ψ k v r x.carrier, (Ψ k v r).map x.val⟩

lemma assoc (X Y Z : N L U) :
    (Ψ k v r).map (tAssoc X Y Z).hom =
      (tAssoc (Ψ k v r X) (Ψ k v r Y) (Ψ k v r Z)).hom := by
  have h := (Ψ k v r).assoc X Y Z
  rw [mul, mul, mul, mul] at h
  erw [tMap_aid,tMap_aid,Mor.aid_seq,Mor.aid_seq,Mor.aid_seq,Mor.seq_aid] at h
  exact h


lemma assoc_inv (X Y Z : N L U) :
    (Ψ k v r).map (tAssoc X Y Z).inv =
      (tAssoc (Ψ k v r X) (Ψ k v r Y) (Ψ k v r Z)).inv :=
  congrArg IsoA.inv (show (Ψ k v r).iso (tAssoc X Y Z) =
    tAssoc (Ψ k v r X) (Ψ k v r Y) (Ψ k v r Z) from IsoA.ext (assoc ..))

variable {X Y F : (eve L U).N}

lemma tm {X Y Z D : N L U} (f : Mor X Y) (g : Mor Z D) :
    (Ψ k v r).map (f ⊗ₐ g) = (Ψ k v r).map f ⊗ₐ (Ψ k v r).map g := by
  have h := (Ψ k v r).mul_nat f g
  rw [mul,mul] at h
  erw [Mor.seq_aid,Mor.aid_seq] at h
  exact h.symm

private lemma mul_inv (X Y : N L U) : ((Ψ k v r).mul X Y).inv = aid _ :=
  congrArg IsoA.inv (show _ = IsoA.refl _ from IsoA.ext (mul k v r X Y))


lemma rk (hd : 0 < d) (P : N L U) :
    (rawGear (st k W) hd).c.rank (Ψ k v r P) =
      (rawGear (st k U) hd).c.rank P :=
  let X := (eve L U).decenter P
  (rank_raw (st k W) hd (φ k v r X)).trans
    (((k.incl v r).e.rank_on X).trans (rank_raw (st k U) hd X).symm)

private lemma rotor {x : Spin X}
    (h : x.Rotor (rawGear (st k U) hd).c.rank) :
    (spin k v r x).Rotor (rawGear (st k W) hd).c.rank := by
  have e : spin k v r x = x.map (Ψ k v r).toSTFun := by
    unfold spin Spigot.map
    rw [mul_inv]
    erw [Mor.seq_aid]
    rfl
  rw [e]
  exact h.map _ (rk k v r hd)

set_option backward.isDefEq.respectTransparency.types false in
private lemma reads {p : Mid (eve L U) X (Y ⊗ₒ F)} {x : Spin Y}
    (h : (rawGear (st k U) hd).c.Reads (cell F) p x) :
    (rawGear (st k W) hd).c.Reads (cell (φ k v r F)) ((Ψ k v r).map p) (spin k v r x) := by
  obtain ⟨w,g,D,l,i,j,h⟩ := h
  refine ⟨spin k v r (X := X) w, rotor k v r g,
    Ψ k v r D, (rk k v r hd _).trans l, (Ψ k v r).iso i, (Ψ k v r).iso j, ?_⟩
  have h := congrArg (Ψ k v r).map h
  simp only [AF.map_seq, assoc, assoc_inv, tm, AF.map_aid] at h
  exact h

lemma band_wash {u : (st k U).Cut d Y} (on : (st k U).door.On hd u) (F) :
    (k.incl v r).wash hd (band (st k U) hd u F) =
      band (st k W) hd ((k.incl v r).wash hd u) (φ k v r F) := by
  have h := (k.incl v r).soap.cyl on F
  erw [φ_mul, AF.map_aid, Mor.aid_push] at h
  exact h

lemma credential {u : (st k U).Cut d (Y ⊗ₒ F)} {x}
    (h : Credential (st k U) hd F u x) :
    Credential (st k W) hd (φ k v r F) ((k.incl v r).wash hd u) (spin k v r x) := by
  have on : (st k U).door.On hd u := h.sal
  refine ⟨(k.incl v r).soap.on on, (rk k v r hd _).trans h.rank, ?_⟩
  obtain ⟨D,P,l,p,_,e,w⟩ := h.voucher
  let X := (eve L U).decenter P
  let E := (eve L U).decenter D
  refine ⟨Ψ k v r D, Ψ k v r P, (rk k v r hd _).trans l, (Ψ k v r).map p, .inl trivial, ?_, ?_⟩
  · have h := carry_wash (X := X) (Y := (Y ⊗ₒ F) ⊗ₒ E) (k.incl v r) p
      ((st k U).door.top hd _).on
    erw [Door.Tunnel.wash, Door.Tunnel.wash] at h
    erw [(k.incl v r).soap.top hd X] at h
    exact h.symm.trans ((congrArg ((k.incl v r).wash (X := (Y ⊗ₒ F) ⊗ₒ E) hd) e).trans (band_wash k v r on E))
  · have h := reads (X := X) (Y := Y) (F := F ⊗ₒ E) k v r w
    erw [(Ψ k v r).map_seq p (tAssoc ..).hom, assoc k v r (cell Y) (cell F) D] at h
    exact h

end Carry
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
