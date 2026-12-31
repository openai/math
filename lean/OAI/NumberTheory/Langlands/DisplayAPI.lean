module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension

/-!
# Disk Display Kit (statement)

Part of the proof of P5 charge.
This file is a **statement**, not a construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Cloud

/-- Two cuts in a common window. -/
structure Test (A : Cloud) where
  d : ℝ
  X : A.N
  p : Sb (A.W.eval d X)
  q : Sb (A.W.eval d X)

namespace Test

variable {A B : Cloud} (t : A.Test)

/-- Directed gap. -/
def gap : ℝ := (len A.C).sb t.p - (len A.C).sb (t.p ⊓ t.q)

@[instance_reducible]
def sp {F} (s : A.Spree B F) : B.Test := ⟨t.d, F t.X, s.sp t.p, s.sp t.q⟩

@[instance_reducible]
def map [Wires.ExtensionKit.{0,0}] (e : A.Emb B) : B.Test :=
  ⟨t.d, e.F t.X, e.sub t.p, e.sub t.q⟩

end Test
end Cloud

namespace ArithmeticShtukas.Display

open Cloud Wires Filter
open scoped Topology

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable (S : Slots B D V) (a : Band D) (U : UFrame I)


variable {J : Type} (W : UFrame J)

local notation "Sea" => V.brew fun _ => B

/-- A single shifted window rank, used to test gaps. -/
structure Witness (P : Pod B D) where
  X : B.N
  Y : B.N
  f : D.Pt → B.W.Mat X Y
  poly : P.Poly f
  d : ℝ
  pos : 0 < d
  offset : ℝ

namespace Witness

variable {P : Pod B D} (w : Witness P)

def gauss (c : ℝ) : ℝ := w.offset + P.gauss c w.d w.f

def read (z : D.Pt) : ℝ := w.offset + B.W.crk w.d (w.f z)

def slot (T : Slots B D V) (c : ℝ) (z : D.Pt) (t : ℝ) : ℝ :=
  w.offset + (Sea).W.crk w.d (T.eval c (.fixed z) t w.f) / t

end Witness

structure Slide where
  rig {I : Type} (U : UFrame I) [U.CI] : Rig S a U
  idx {I J : Type} {U : UFrame I} {W : UFrame J} [U.CI] [W.CI] (r : W.Reindex U) :
    EmbOver (rig U).actor (rig W).actor (r.brook fun _ => B).F

namespace Slide

variable {S a U W} [U.CI] [W.CI] (Lid : Slide S a)

@[instance_reducible]
def incl (r : W.Reindex U) : Emb (Lid.rig U).actor (Lid.rig W).actor :=
  (Lid.idx r).emb

variable [ExtensionKit.{0,0}]

structure ReindexOk (r : W.Reindex U) : Prop where
  ambient {d : ℝ} {X} (p : Sb ((Lid.rig U).actor.W.eval d X)) :
    (Lid.rig W).ambient.sub ((Lid.incl r).sub p) =
      (r.brook fun _ => a.g.brew fun _ => B).sub ((Lid.rig U).ambient.sub p)
  ep (z : a.Ends I) {d : ℝ} {X} (p : Sb ((Lid.rig U).actor.W.eval d X)) :
    ((Lid.rig W).ep (fun j => z (r j))).sp ((Lid.incl r).sub p) =
      (r.brook fun _ => B).sub (((Lid.rig U).ep z).sp p)
  slot {K} (s : Shot S a U K) {d : ℝ} {X} (p : Sb ((Lid.rig U).actor.W.eval d X)) :
    ((Lid.rig W).slot (s.reindex r)).sp ((Lid.incl r).sub p) =
      (r.brook fun _ => Sea).sub (((Lid.rig U).slot s).sp p)

/-- One witness sequence tests a gap on every reading after reindexing. -/
structure Certifies {P : Pod B D} (t : (Lid.rig U).actor.Test) (w : I → Witness P) : Prop where
  gauss : Tendsto (fun i => (w i).gauss a.c) U.f (𝓝 t.gap)
  ep {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) (z : a.Ends J) :
    Tendsto (fun j => (w (r j)).read (z j)) W.f
      (𝓝 (((t.map (Lid.incl r)).sp ((Lid.rig W).ep z)).gap))
  slot {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) {K} (s : Shot S a W K) :
    Tendsto (fun j => (w (r j)).slot S a.c (s.z j) (s.t j)) W.f
      (𝓝 (((t.map (Lid.incl r)).sp ((Lid.rig W).slot s)).gap / s.scale))

/-- Candidate raw admissibility predicate. -/
abbrev License (B : Cloud) (D : DiskChart) :=
  ∀ (X : B.N) (d : ℝ), (D.Pt → Sb (B.W.eval d X)) → ℝ → Prop

local notation "Low" => U.brew fun _ => B
local notation "see" => U.pass fun _ => B

abbrev Film (D : DiskChart) (X : (Low).N) (d : ℝ) :=
  ∀ i, D.Pt → Sb (B.W.eval d (see i X))

structure Represents {X : (Low).N} {d : ℝ}
    (p : Sb ((Lid.rig U).actor.W.eval d X)) (f : Film D X d) : Prop where
  ep (z : a.Ends I) :
    ((Lid.rig U).ep z).sp p =
      (U.jar _).sub ((Low).W.eval d X) (fun i => f i (z i))
  ambient :
    (Lid.rig U).ambient.sub p =
      (U.jar _).sub
        ((U.brew fun _ => a.g.brew fun _ => B).W.eval d ((U.tint B a.g).F X))
        (fun i => (a.g.jar _).sub
          ((a.g.brew fun _ => B).W.eval d (a.g.bconst B (see i X))) (f i))

def Licensed (m : License B D) {X : (Low).N} {d : ℝ} (f : Film D X d) : Prop :=
  ∃ ε : I → ℝ, Tendsto ε U.f (𝓝 0) ∧ ∀ᶠ i in U.f, m (see i X) d (f i) (ε i)

/-- A componentwise presentation for ambient and endpoint readings; a
convenient interface for diagonalization across countably many tests. -/
structure Saturated (m : License B D) : Prop where
  of_cut {I : Type} {U : UFrame I} [U.CI] {X : (Lid.rig U).actor.N} {d : ℝ}
      (p : Sb ((Lid.rig U).actor.W.eval d X)) :
    ∃ f, Lid.Represents p f ∧ Licensed m f
  of_film {I : Type} {U : UFrame I} [U.CI] {X : (Lid.rig U).actor.N} {d : ℝ}
      (f : Film D X d) (h : Licensed m f) :
    ∃ p, Lid.Represents p f

variable (S a) in
abbrev Sound (X : (Low).N) (d : ℝ) :=
  ∀ (i : I) (K : (Sea).N) (_z : a.End) (t : ℝ), 0 < t →
    Sb ((Sea).W.eval d ((K ⊗ₒ S.T t) ⊗ₒ V.bconst B (see i X)))

/-- A componentwise slot presentation stable after any reindexing. -/
def Plays {X : (Low).N} {d : ℝ}
    (p : Sb ((Lid.rig U).actor.W.eval d X)) (w : Sound S a X d) : Prop :=
  ∀ {J : Type} {W : UFrame J} [W.CI] (r : W.Reindex U) {K} (s : Shot S a W K),
    ((Lid.rig W).slot s).sp ((Lid.incl r).sub p) =
      (W.jar _).sub
        ((W.brew fun _ => Sea).W.eval d (s.F ((r.brook fun _ => B).F X)))
        (fun j => w (r j) (K j) (s.z j) (s.t j) (s.tpos j))

structure Valid [B.Central] (P : Pod B D) : Prop where
  slots : S.Valid P
  holds {I : Type} (U : UFrame I) [U.CI] : (Lid.rig U).Holds P
  reindex {I J : Type} {U : UFrame I} {W : UFrame J} [U.CI] [W.CI] (r : W.Reindex U) :
    Lid.ReindexOk r
  cert {I : Type} (U : UFrame I) [U.CI] (t : (Lid.rig U).actor.Test) :
    ∃ w : I → Witness P, Lid.Certifies t w
  saturation : ∃ m, Lid.Saturated m
  plays {I : Type} {U : UFrame I} [U.CI] {X : (Lid.rig U).actor.N} {d : ℝ}
      (p : Sb ((Lid.rig U).actor.W.eval d X)) :
    ∃ w, Lid.Plays p w

end Slide

/-- Countable sampling is dense for polynomial ranks. -/
def Separable (P : Pod B D) : Prop :=
  ∃ x : a.Ends ℕ, ∀ z : D.Pt, D.val z ∈ Set.Ioc a.c a.C →
    ∃ W : UFrame ℕ, ∀ {X Y} (f : D.Pt → B.W.Mat X Y), P.Poly f → ∀ d,
      Tendsto (fun n => B.W.crk d (f (x n))) W.f (𝓝 (B.W.crk d (f z)))

variable [ExtensionKit.{0,0}]

class Kit : Prop where
  exists_slide {L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
    (P : Pod B D) (S : Slots B D V) (h : S.Valid P)
    (a : Band D) (sep : Separable a P) :
    ∃ Lid : Slide S a, Lid.Valid P

end ArithmeticShtukas.Display
end OAI.NumberTheory.Langlands
