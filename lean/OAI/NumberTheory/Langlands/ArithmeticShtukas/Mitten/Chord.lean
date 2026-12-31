module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightFee
public import OAI.NumberTheory.Langlands.Low.Door.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Temperature
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight.SightAlgebra
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires

/-!
# Rental through the wash
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open scoped WindowOp
open Display Showroom Palet

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
    {V : UFrame M} {S : Slots B D V} {a : Band D}
    {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
    {R : Stage B} {d : ℝ}

abbrev rawGear {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d) :=
  Low.gear T.door.recenter hd
abbrev shelf {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d) :=
  T.door.center.shelf hd

abbrev cell {A : Cloud} (X : A.N) := A.intoCenter.F X
abbrev Spin {A : Cloud} (X : A.N) := Spigot (cell X)
abbrev tip {A : Cloud} {X : A.N} (x : Spin X) := A.decenter x.carrier

section
variable {A : Rig S a U}
    {T : Stage A.actor.op} {R' : Stage B.op} {r : W.Reindex U}
    {Y F : A.actor.op.N}

abbrev Spun (r : W.Reindex U) (Y : A.actor.op.N) :=
  ∀ j, Spin (room B U (r j) Y)

def Matches (q : Sight T R' r) (d : ℝ) (x : Spin Y) (ys : Spun r Y) : Prop :=
  let e := tip x
  ∃ fs : ViaMid B r e (Y ⊗ₒ e),
    q.MatchesArrow (X := e) (Y := Y ⊗ₒ e) d x.val fs ∧
      ∀ j, ys j = ⟨cell (room B U (r j) e), fs j⟩


abbrev swell {A : Cloud} [A.Central] (T : Stage A) {Y F : A.N} (hd : 0 < d)
    (u : T.Cut d (Y ⊗ₒ F)) (E : A.N) : T.Cut d (Y ⊗ₒ (F ⊗ₒ E)) :=
  (rawGear T hd).c.swell (Y := cell Y) (F := cell F) u (cell E)

def Chord (q : Sight T R' r) (hd : 0 < d) (x : Spin Y) (u : T.Cut d (Y ⊗ₒ F))
    (ys : Spun r Y) : Prop :=
  Matches q d x ys ∧
  (∀ j, B.op.W.rank (tip (ys j)) = 1) ∧
  ∃ E : A.actor.op.N, A.actor.op.W.rank E = 1 ∧
    (∀ j, B.op.W.rank (room B U (r j) E) = 1) ∧
    ∃ us, q.Matches hd (swell T hd u E) us ∧
      ∀ j, Tenant (g := rawGear R' hd) (shelf R' hd)
        (cell (room B U (r j) (F ⊗ₒ E))) (us j) (ys j)


open Low
variable {q : Sight T R' r} {hd : 0 < d} {X : A.actor.op.N}

lemma match_iso {u : T.Cut d X} {us} (hu : q.Matches hd u us) (f : IsoA X Y) :
    q.Matches hd (((eval T.F d).map f.hom).push u)
      (fun j => ((eval R'.F d).map
        ((room B W j).map ((route B r).map f.hom))).push (us j)) where
  on := hu.on.push _
  eq := by
    rw [q.frame.push, ← hu.eq]
    have hy := hu.on.push f.hom
    apply le_antisymm _ (q.wash.inc _ hu.on hy le_rfl)
    have h := q.wash.inc f.inv hy hu.on (by
      rw [← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push])
    refine le_trans ?_ (Mor.push_mono _ h)
    rw [← Mor.seq_push, ← AF.map_seq, ← AF.map_seq, IsoA.inv_hom, AF.map_aid, AF.map_aid,
      Mor.aid_push]


abbrev carry {A : Cloud} [A.Central] (T : Stage A) {X Y : A.N} (hd : 0 < d)
    (f : Mid A X Y) (u : T.Cut d X) : T.Cut d Y :=
  (rawGear T hd).c.map f u

lemma carry_assoc {E} {u : T.Cut d ((Y ⊗ₒ F) ⊗ₒ E)} {us} (hu : q.Matches hd u us) :
    q.Matches (X := Y ⊗ₒ (F ⊗ₒ E)) hd (carry T hd (tAssoc ..).hom u)
      (fun j => carry R' hd (tAssoc ..).hom (us j)) := by
  have h := match_iso hu (tAssoc Y F E)
  simp only [← Stage.edge_wire] at h
  exact h


lemma swell_match {u : T.Cut d (Y ⊗ₒ F)} {us} (hu : q.Matches hd u us) (E : A.actor.op.N) :
    q.Matches hd (swell T hd u E) (fun j => swell R' hd (us j) (room B U (r j) E)) :=
  carry_assoc (hu.cyl E)


open scoped Topology

abbrev rental {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d)
    {X Y Z : A.N} (x : Spin Y) (u : T.Cut d X) (f : Mid A (X ⊗ₒ Y) Z)
    (v : T.Cut d Z) :=
  (rawGear T hd).c.fee (X := cell X) (Y := cell Y) (Z := cell Z) x u f v

set_option backward.isDefEq.respectTransparency.types false in
lemma Matches.rental {x : Spin Y} {ys} (h : Matches q d x ys)
    {Z : A.actor.op.N} {f : Mid A.actor.op (X ⊗ₒ Y) Z} {fs}
    (hf : q.MatchesArrow d f fs)
    {u : T.Cut d X} {us} {v : T.Cut d Z} {vs}
    (hu : q.Matches hd u us) (hv : q.Matches hd v vs) :
    ∃ t ≤ rental T hd x u f v,
      Tendsto (fun j => rental R' hd (ys j) (us j) (fs j) (vs j)) W.f (𝓝 t) := by
  obtain ⟨p,hp,e⟩ := h
  simp only [e]
  let E := tip x
  have t := ((hp.wl X).seq ((q.wire d (tAssoc X Y E).inv).seq (hf.wr E))).fee
    (hu.cyl E) (hv.cyl E)
  simp only [gap_eq] at t
  exact t


section
omit [Serre.Available] [Brew] [Blend]
lemma rank_raw {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d) (E : A.N) :
    (rawGear T hd).c.rank (cell E) = A.W.rank E :=
  T.door.rank_eq E

abbrev band {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d)
    {Y : A.N} (b : T.Cut d Y) (F : A.N) : T.Cut d (Y ⊗ₒ F) :=
  (rawGear T hd).c.wr (X := cell Y) b (cell F)

lemma swell_band {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d)
    {Y : A.N} (b : T.Cut d Y) (F E) :
    swell T hd (band T hd b F) E = band T hd b (F ⊗ₒ E) :=
  (rawGear T hd).c.assoc (X := cell Y) b (cell F) (cell E)

lemma gap_band {A : Cloud} [A.Central] (T : Stage A) (hd : 0 < d)
    {Y F : A.N} (b : T.Cut d Y) (u : T.Cut d (Y ⊗ₒ F))
    {E : A.N} (r : A.W.rank E = 1) :
    gap (band T hd b (F ⊗ₒ E)) (swell T hd u E) ≤ gap (band T hd b F) u := by
  unfold band swell Palet.swell
  change gap ((rawGear T hd).c.wr (X := cell Y) b (cell F ⊗ₒ cell E)) _ ≤ _
  erw [← Palet.assoc]
  apply (Mor.gap_push _ _ _).trans
  erw [Epic.gap_wr, rank_raw, r, mul_one]

  exact le_rfl
end

structure Stub {A : Cloud} [A.Central] (T : Stage A) (d : ℝ) (Y : A.N) where
  E : A.N
  trim : T.Cut d (Y ⊗ₒ E)

def Stub.Ok {A : Cloud} [A.Central] {T : Stage A} {Y : A.N}
    (s : Stub T d Y) (hd : 0 < d) (x : Spin Y) : Prop :=
  Tenant (g := rawGear T hd) (shelf T hd) (cell s.E) s.trim x

def Stub.debt {A : Cloud} [A.Central] {T : Stage A} {Y : A.N}
    (s : Stub T d Y) (hd : 0 < d) (b : T.Cut d Y) :=
  gap (band T hd b s.E) s.trim

lemma band_match {b : T.Cut d Y} {bs} (hb : q.Matches hd b bs) (F : A.actor.op.N) :
    q.Matches hd (band T hd b F) (fun j => band R' hd (bs j) (room B U (r j) F)) :=
  hb.cyl F

lemma unique_match {b : T.Cut d Y} {bs bs'} (hb : q.Matches hd b bs)
    (hb' : q.Matches hd b bs') :
    Tendsto (fun j => dist (bs j) (bs' j)) W.f (𝓝 0) :=
  (q.frame.eq_iff _ _).mp (hb.eq.symm.trans hb'.eq)

lemma Chord.tender {x : Spin Y} {ys} {u : T.Cut d (Y ⊗ₒ F)}
    (h : Chord q hd x u ys) {b : T.Cut d Y} {bs} (hb : q.Matches hd b bs) :
    ∃ s : ∀ j, Stub R' d (room B U (r j) Y),
      (∀ j, (s j).Ok hd (ys j)) ∧ ∃ t ≤ gap (band T hd b F) u,
        Tendsto (fun j => (s j).debt hd (bs j)) W.f (𝓝 t) := by
  obtain ⟨-,-,E,one,-,us,m,n⟩ := h
  obtain ⟨t,l,v⟩ := (band_match hb (F ⊗ₒ E)).gap_lim m
  exact ⟨fun j => ⟨room B U (r j) (F ⊗ₒ E), us j⟩, n, t, l.trans (gap_band T hd b u one), v⟩


def Stub.loss {A : Cloud} [A.Central] {T : Stage A} {Y : A.N}
    (s : Stub T d Y) (hd : 0 < d) (b : T.Cut d Y) :=
  dist (band T hd b s.E) s.trim

omit [Serre.Available] [Brew] [Blend] in
private lemma dist_shift {A : Cloud} [A.Central] (T : Stage A) (X Y : A.N) (e : X = Y)
    (u v : T.Cut d X) :
    dist u v = dist (e ▸ u : T.Cut d Y) (e ▸ v : T.Cut d Y) := by cases e; rfl

lemma loss_zero {b : T.Cut d Y} {bs} (hb : q.Matches hd b bs) {us}
    (hu : q.Matches hd (band T hd b F) us) :
    Tendsto (fun j =>
      (Stub.mk (Y := room B U (r j) Y) (T := R') (room B U (r j) F) (us j)).loss hd (bs j))
      W.f (𝓝 0) :=
  (unique_match (band_match hb F) hu).congr fun j =>
    dist_shift R' _ (room B U (r j) Y ⊗ₒ room B U (r j) F) rfl _ _

lemma Chord.tender_exact {x : Spin Y} {ys} {b : T.Cut d Y}
    (h : Chord q hd x (band T hd b F) ys)
    {bs} (hb : q.Matches hd b bs) :
    ∃ s : ∀ j, Stub R' d (room B U (r j) Y),
      (∀ j, (s j).Ok hd (ys j)) ∧ Tendsto (fun j => (s j).loss hd (bs j)) W.f (𝓝 0) := by
  obtain ⟨-,-,E,-,-,us,m,n⟩ := h
  rw [swell_band] at m
  exact ⟨fun j => ⟨room B U (r j) (F ⊗ₒ E), us j⟩, n, loss_zero hb m⟩

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
