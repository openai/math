module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.BrewWire
public import OAI.NumberTheory.Langlands.WireSys.UL.ULNest

/-!
# Readings via ambient representatives

On a rig port, an ambient representative of a cut is a two-index
family. This file gives the corresponding wire-system ultralimit
(on any fixed family of wires), and reading formulas including
moves and static coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
open scoped Ac
open Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable (R : Rig S a U)
variable [ExtensionKit.{0,0}]
variable {d : ℝ}

local notation "Lift" => U.bconst B
local notation "Edge" => a.g.bconst B
local notation "Outer" => U.bconst (a.g.brew fun _ => B)
local notation "Extra" => U.brew fun _ => a.g.brew fun _ => B

section

variable {K : Ac.{0}} [Tensor K]

variable (B a U) in
def ambientUL (hd : 0 < d) (G : TFun K B.N) :
    WireSys.UL (U.prod a.g) (fun _ => (B.R.port hd).sys.pull G)
      (((Extra).R.port hd).sys.pull ((G.seq (Edge)).seq (Outer))) :=
  (U.brewUL (a.g.brew fun _ => B) hd (G.seq (Edge))).prod fun _ => a.g.brewUL B hd G

def ambientEmb (hd : 0 < d) (G : TFun K B.N) :
    ((R.actor.R.port hd).sys.pull (G.seq (Lift))).Emb
      (((Extra).R.port hd).sys.pull ((G.seq (Edge)).seq (Outer))) :=
  R.ambient.windowEmb hd (G.seq (Lift))

end

/-- Representation, on a constant wire. -/
def Print {X : B.N} (p : Sb (R.actor.W.eval d ((Lift) X)))
    (x : I × D.Pt → Sb (B.W.eval d X)) : Prop :=
  R.ambient.sub p = U.bsub _ d ((Outer) ((Edge) X))
    (fun i => a.g.bsub _ d ((Edge) X) (fun z => x (i,z)))

theorem print_iff (hd : 0 < d) {K : Ac.{0}} [Tensor K] (G : TFun K B.N) {X}
    (p : ((R.actor.R.port hd).sys.pull (G.seq (Lift))).pred X)
    (x : I × D.Pt → ((B.R.port hd).sys.pull G).pred X) :
    R.Print (X := G X) p x ↔ R.ambientEmb hd G p = (ambientUL B a U hd G).cls x := Iff.rfl

/-- Static coefficient in the actor. -/
def dial {X Y} (f : B.W.Mat X Y) :
    R.actor.W.Mat ((Lift) X) ((Lift) Y) :=
  R.static.mat ((U.bdiag B).mat f)

variable [B.Central] {P : Pod B D}

omit [Blend] [ExtensionKit] in
private theorem pushDiag {H : Type} (W : UFrame H) (A : Cloud) {X Y}
    (f : A.W.Mat X Y) (x : H → Sb (A.W.eval d X)) :
    ((W.brew fun _ => A).W.coeff ((W.bdiag A).mat f) d).push
      (W.bsub _ d (W.bconst A X) x) =
    W.bsub _ d (W.bconst A Y) (fun j => (A.W.coeff f d).push (x j)) := by
  erw [W.bdiag_mat, ← W.bedge_coeff, ← W.bsub_push]
  rfl

namespace Print

variable {R} {X Y : B.N}
variable {p q : Sb (R.actor.W.eval d ((U.bconst B) X))}
variable {x y : I × D.Pt → Sb (B.W.eval d X)}

theorem dial (hx : R.Print p x) (h : R.Holds P) (f : B.W.Mat X Y) :
    R.Print ((R.actor.W.coeff (R.dial f) d).push p)
      (fun j => (B.W.coeff f d).push (x j)) := by
  have hd : R.ambient.mat (R.dial f) =
      (U.bdiag (a.g.brew fun _ => B)).mat ((a.g.bdiag B).mat f) :=
    (h.ambient_static _).trans (U.tint_bmat B a.g ((Lift) X) ((Lift) Y) (fun _ => f))
  unfold Print at hx ⊢
  erw [R.ambient.sub_push, R.ambient.arr_coeff, hd, hx, pushDiag]
  exact congrArg _ (funext fun i => pushDiag a.g B f (fun z => x (i,z)))

theorem move (hx : R.Print p x) (h : R.Holds P) (m : I → B.S.Move) :
    R.Print (R.actor.R.moveSb (U.bmove (fun _ => B) m) p)
      (fun j => B.R.moveSb (m j.1) (x j)) := by
  unfold Print at hx ⊢
  erw [(h.ambient_move m).sub, hx, ← U.bsub_move]
  exact congrArg _ (funext fun i =>
    (a.g.bsub_move _ d ((Edge) X) (fun z => x (i,z)) (fun _ => m i)).symm)

omit [B.Central] in
theorem unique (hx : R.Print p x) (hy : R.Print q x) : p = q :=
  R.ambient.sub_injective (hx.trans hy.symm)

omit [B.Central] in
theorem change (hx : R.Print p x) (h : x =ᶠ[(U.prod a.g).f] y) : R.Print p y := by
  exact hx.trans (U.bsub_congr_ae _ d _ (U.eventually_prod.mp h |>.mono
    (fun _ hi => a.g.bsub_congr_ae _ d _ hi)))

open Filter in
theorem supports (hx : R.Print p x) (h : R.Holds P) (r : I → B.S.Region)
    (hs : ∀ᶠ j in (U.prod a.g).f, B.R.SupportsSb (r j.1) (x j)) :
    R.actor.R.SupportsSb (U.cls r) p := by
  intro m n e
  obtain ⟨m,rfl⟩ := U.cls_surjective (X := fun _ => B.S.Move) m
  obtain ⟨n,rfl⟩ := U.cls_surjective (X := fun _ => B.S.Move) n
  have ha := (U.store_agree (fun _ => B.S) r m n).mp e
  refine ((hx.move h m).change ?_).unique (hx.move h n)
  filter_upwards [hs, (U.prodFst a.g).tendsto.eventually ha] with j hj hm
  exact hj hm

end Print
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
