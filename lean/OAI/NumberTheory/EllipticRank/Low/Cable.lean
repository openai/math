module
public import OAI.NumberTheory.RankCircuits.HX.Codiag
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

def stdPair : GermKit.D.{1} × GermKit.D.{1} ≃ GermKit.D.{1} := by
  have : Infinite GermKit.D.{1} := Infinite.of_injective
    (fun x : ULift.{1} ℕ => GermKit.D.mk _ x)
    GermKit.dyn_inj
  exact Classical.choice <| Cardinal.eq.mp <|
    Cardinal.mul_eq_self (Cardinal.aleph0_le_mk GermKit.D.{1})

@[internal] def zip (x y : Dyn.{1}) : Dyn.{1} :=
  ★(stdPair (x,y))

private theorem zip_internal {P : Probe} {x y : P → Dyn.{1}} :
    IsInternal (fun p => zip (x p) (y p)) ↔ IsInternal x ∧ IsInternal y := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨⟨★(fun p => (stdPair.symm (f p)).1), funext fun p => ?_⟩,
      ⟨★(fun p => (stdPair.symm (f p)).2), funext fun p => ?_⟩⟩
    all_goals
      have e : zip (x p) (y p) = f p := congrFun h p
      generalize x p = a, y p = b at *
      standardize with e
      simp [← e]
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨★(fun p => stdPair (x p,y p)), funext fun p => ?_⟩
    standardize; rfl

structure Reel where
  G : Scale
  L : Scale
  le : L ≤ G
  K : Sig G
  C : HX G K
  tape : C.Obj

variable {r : Reel}

scoped instance (priority := low) reelSmall {I : NSA.Obj} [h : r.L.Small I] : r.G.Small I := h.mono r.le

structure Cable (r : Reel) where
  w : r.K.Wire
  J : NSA.Obj.{0}
  plug : r.K.Arr (Knobs.pi (fun _ : J => r.tape.wire)) w
  [small : r.L.Small J]

namespace Cable

attribute [instance] small

instance : Law (Cable r) (internalSpace Dyn.{1}) :=
  ⟨fun a => zip (Law.code a.w) <| zip (Law.code a.J) <|
    ibox (A := Dyn.{0}) (Law.code a.plug)⟩

theorem plot_iff {P : Probe} (a : P → Cable r) :
    Plot a ↔ Plot (fun p => (a p).w) ∧ Plot (fun p => (a p).J) ∧
      Plot (fun p => (a p).plug) :=
  zip_internal.trans <| and_congr_right fun _ =>
  zip_internal.trans <| and_congr_right fun _ =>
  plot_internal (A := Dyn.{0}) _

instance : AllLegal (Cable r) :=
  ⟨fun _ P => isInternal_const P (B := Dyn.{1}) _⟩

@[legal] theorem legal_w : Legal (@w r) := legal_fun fun _ _ h => ((plot_iff _).mp h).1
@[legal] theorem legal_J : Legal (@J r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.1
@[legal] theorem legal_plug : Legal (@plug r) := legal_fun fun _ _ h => ((plot_iff _).mp h).2.2

@[legal] theorem legal_mk : Legal (@mk r) := by
  legal_intro T w hw J hJ p hp _s _hs
  rw [plot_iff]
  constructor
  · assumption
  constructor <;> assumption

def edge (a : Cable r) (Z : r.C.Zone r.tape.wire) : r.C.Zone a.w :=
  (Zone.pi (fun _ : a.J => Z)).image a.plug

@[legal] theorem legal_edge : Legal (@edge r) := by unfold edge; legal

theorem edge_mono (a : Cable r) {U V} (h : U ≤ V) : a.edge U ≤ a.edge V :=
  Zone.image_mono _ (Zone.pi_mono fun _ => h)

def tin (r : Reel) : Cable r where
  w := r.tape.wire
  J := fixed Unit
  plug := Knobs.eval _ (std ())

@[simp] theorem tin_edge (Z) : (tin r).edge Z = Z := by
  change (Zone.pi (fun _ : fixed Unit => Z)).image (Knobs.eval _ (std ())) = _
  ext x
  simp (disch := licit) only [Zone.mem_image,Zone.mem_pi,Pin.act_eval]
  refine ⟨?_,?_⟩
  · rintro ⟨y,hy,rfl⟩; exact hy _
  · exact fun hx => ⟨Pin.pi (fun _ => x),by simp (disch := licit) [hx],
      by simp (disch := licit)⟩

end Cable
