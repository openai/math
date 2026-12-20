module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Tray
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Glass
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Codec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

open Dither

@[internal] def every (J : NSA.Obj.{0}) {I : NSA.Obj.{0}} (g : HPerm I) :
    HPerm (J ⟶ᵢ I) :=
  ★(Equiv.arrowCongr (Equiv.refl _) g)

@[simp] theorem every_apply {J I : NSA.Obj.{0}} (g : HPerm I) (x) (j) :
    every J g x j = g (x j) := by standardize; rfl

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {p : G.R} {t : Tilt G} {s : Tray (room Ω pos)}

structure Projector (p : G.R) (s : Tray (room Ω pos)) (t : Tilt G) where
  δ : G.R
  codec : Codec t s.box δ
  tiny : δ ≺ₐ[p] t.M * s.lab.mass

namespace Projector
variable (P : Projector p s t)

/-- Fixed sector, independent of output sample. -/
abbrev screen := P.codec.out

theorem error :
    |P.screen.obj.dim - P.codec.n * s.lab.mass| ≺ₐ[p] P.codec.n * s.lab.mass := by
  have e : |P.screen.obj.dim - P.codec.n * s.lab.mass| ≤ P.δ := P.codec.size
  trop only [P.tiny,P.codec.many,t.M_pos,s.lab.mass_pos,e]

theorem positive : 0 < P.screen.obj.dim := by
  trop only [P.error,t.M_pos,P.codec.many,s.lab.mass_pos]

variable [Testable (t.Hand Ω)]

abbrev lab := room (t.Hand Ω) P.positive

attribute [local legal] Codec.legal_push

def throwCut (a : (room Ω pos).Cut) : P.lab.Cut :=
  ⟨P.codec.push a,by legal⟩

@[legal] theorem legal_throw : Legal P.throwCut := by unfold throwCut; legal

theorem throw_pull (a) (g : HPerm Ω) :
    P.throwCut (a.pull g) = (P.throwCut a).pull (every _ g) := by
  pilot P.lab; exact fun x => P.codec.natural a g x _ (fun i => (every_apply ..).symm)

private theorem leak_mass (D : Lab C) (a b : D.Cut) :
    D.mass * a.leak b = ravg (fun w => (a w).leak (b w)) := by
  unfold Cut.leak mean; field_simp [D.mass_pos.ne']

theorem upper (a b) :
    P.lab.mass * (P.throwCut a).leak (P.throwCut b) ≤
      P.codec.n * ((room Ω pos).mass * a.leak b) := by
  rw [leak_mass, leak_mass]; exact P.codec.upper a.legal b.legal

theorem lower (a b : s.lab.Cut) :
    P.codec.n * ((room Ω pos).mass * (s.up a).leak (s.up b)) ≤
      P.lab.mass * (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) + P.δ := by
  rw [leak_mass,leak_mass]
  exact P.codec.lower (s.up a).legal (s.up b).legal
    (fun w => ⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)
    (fun w => ⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)

theorem leak (a b : s.lab.Cut) :
    (P.throwCut (s.up a)).leak (P.throwCut (s.up b)) =ₐ[p] a.leak b := by
  have k : a.leak b ≤ 1 := by trop only [a.leak_def b,a.unit]
  have l := P.lower a b; have u := P.upper (s.up a) (s.up b)
  rw [room_mass (pos := P.positive),s.leak_up] at l u
  unfold Tray.share at l u
  xtrop only [l,u,P.tiny,t.M_pos,P.codec.many,s.lab.mass_pos,(room Ω pos).mass_pos,P.error,k]

def glass : Glass s.lab P.lab p where
  showCut a := P.throwCut (s.up a)
  legal := by legal
  mono := by
    intro a b e
    exact P.codec.mono (s.up a).legal (s.up b).legal (fun w => (s.box w).up_le_up.mpr (e w))
  leak := P.leak

theorem throw_mono {a b : (room Ω pos).Cut} (e : a.leak b ≺ₐ[p] s.share) :
    wall p (P.throwCut a) ≤ wall p (P.throwCut b) := by
  rw [wall_le]
  have u := P.upper a b; rw [room_mass (pos := P.positive)] at u
  unfold Tray.share at e
  trop only [u,e,P.error,(room Ω pos).mass_pos,s.lab.mass_pos,t.M_pos,P.codec.many]

end Projector

namespace Cut

def gap (a b : E.Cut) := a.leak b + b.leak a

@[trop_trigger gap] theorem gap_nonneg (a b : E.Cut) : 0 ≤ a.gap b := by unfold gap; trop

theorem gap_inf (a b c d : E.Cut) :
    (a ⊓ b).gap (c ⊓ d) ≤ a.gap c + b.gap d := by
  unfold gap; trop only [a.leak_inf b c d,c.leak_inf d a b]

theorem gap_sup (a b c d : E.Cut) :
    (a ⊔ b).gap (c ⊔ d) ≤ a.gap c + b.gap d := by
  unfold gap; trop only [a.leak_sup b c d,c.leak_sup d a b]

theorem gap_wall {a b : E.Cut} : a.gap b ≺ₐ[p] 1 ↔ wall p a = wall p b := by
  rw [wall_eq]; unfold gap; constructor <;> intro <;> trop

end Cut

theorem wall_pull {a b : (room Ω pos).Cut} (e : wall p a = wall p b) (g : HPerm Ω) :
    wall p (a.pull g) = wall p (b.pull g) := by
  rw [← Cut.gap_wall, Cut.gap,Cut.pull_leak,Cut.pull_leak]; exact Cut.gap_wall.mpr e

/-- Literal matching after returning to raw cuts on the two inputs.
The normalization matters: raw leak can be small just from small layer mass. -/
def Tray.Follows (s : Tray (room Ω pos)) (p : G.R) (g : HPerm Ω) (X Y : s.lab.Ray) :=
  ∀ i : ℤˢ, ((s.up (X.cut i)).pull g).gap (s.up (Y.cut i)) ≺ₐ[p] s.share

theorem Projector.follow [Testable (t.Hand Ω)] (P : Projector p s t)
    {X Y} {g} {U W : P.lab.Ray} (x : P.glass.cable.Wire X U) (y : P.glass.cable.Wire Y W)
    (h : s.Follows p g X Y) :
    U.pull (every _ g) ≈ᵣ[p] W := by
  apply Ray.near_of_high (x.dst.pull _) y.dst; intro i
  have a : wall p (P.throwCut (s.up (X.cut i))) = wall p (U.cut i) := x.cut _
  have b : wall p (P.throwCut (s.up (Y.cut i))) = wall p (W.cut i) := y.cut _
  rw [Ray.high,Ray.high,Ray.cut_pull,← wall_pull a,← b,← P.throw_pull]
  have e := h i; unfold Cut.gap at e
  apply le_antisymm <;> apply P.throw_mono <;> trop

theorem Tray.Wide.follows {X Y : (room Ω pos).Ray} {g}
    (wide : s.Wide p) (lo : wall p (s.lo.pull g) = wall p s.lo)
    (hi : wall p (s.hi.pull g) = wall p s.hi)
    (x : X.Whole p) (y : Y.Whole p) (e : X.pull g ≈ᵣ[p] Y) :
    s.Follows p g (s.see X) (s.see Y) := by
  intro i
  rw [see_cut,see_cut,up_down,up_down]
  have eq : wall p ((X.cut i ⊓ s.hi ⊔ s.lo).pull g) =
      wall p (Y.cut i ⊓ s.hi ⊔ s.lo) :=
    congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊓ ·) (e.high (x.pull g).integral y.integral i) hi) lo
  trop only [Cut.gap_wall.mpr eq,wide]

end OAI.NumberTheory.RankCircuits.XTR.Lab
