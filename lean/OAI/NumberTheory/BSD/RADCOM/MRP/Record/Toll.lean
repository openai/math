module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Ride
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TransportFlag
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Displacement toll and cheap dividers

The toll is unnormalized (to be divided by score scale and square root
of rank). It prices each action by displacement of the extended flag.

A divider splits the test layers by two compatible projector families
on the pairs. It is cheap if the four kinds of sign masks have small toll.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

variable [C.Tensor]

namespace Sheet.Weave
variable [C.Rectangle] [C.Length] [C.Complete] [Fintype J] {Λ : Type} [Finite Λ]

def toll (V : C.Weave (J × Bool)) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
    (F : X.total.Flag) (x : J → J → C.Arr) : ℝ :=
  dist ((V.obj univ).rFlag X.total F)
    ((V.action V X π x).pushFlag (V.obj univ * X.total) ((V.obj univ).rFlag X.total F))

end Sheet.Weave

namespace MRP

structure Divider (t : Test C J) where
  p : J → J → C.Arr
  q : J → J → C.Arr
  proj_p (i j) : (p i j).ProjOn (t.pack.obj i j) (t.K i j)
  proj_q (i j) : (q i j).ProjOn (t.pack.obj i j) (t.T i j)
  chain (i j) : p i j ⊚ q i j = p i j

namespace Divider
variable {t : Test C J} (a : Divider t)

/-- false = first projector. -/
def pr (k : Bool) := if k then a.q else a.p

theorem pr_proj (k i j) : (a.pr k i j).Proj (t.pack.obj i j) := by
  cases k
  · exact (a.proj_p i j).toProj
  · exact (a.proj_q i j).toProj

def side (s : Bool) (i j : J) := if s then j else i

/-- false = left site mask. -/
def mask (k s : Bool) (u : J → ZMod 2) (i j : J) : C.Arr :=
  if u (side s i j) ≠ 0 then (a.pr k i j).sign
  else (t.pack.obj i j).id

theorem mask_on (k s u) : t.V.PairOn t.V (a.mask k s u) := by
  intro i j
  unfold mask
  split
  · exact (a.pr_proj ..).toOn.sign
  · exact ⟨rfl,rfl⟩

theorem mask_iso (k s u i j) : (a.mask k s u i j).Iso := by
  unfold mask
  split
  · exact (a.pr_proj ..).iso_sign
  · exact Ob.iso_id _

variable [C.Rectangle] [C.Length] [C.Complete] [Fintype J] {Λ : Type} [Finite Λ]

def Cheap (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (F : X.total.Flag) (δ : ℝ) : Prop :=
  ∀ k s u, t.V.toll X π F (a.mask k s u) ≤ δ / 8 * Real.sqrt (t.Z.rk * X.total.rk)

end Divider
end MRP
end OAI.NumberTheory.BSD.RADCOM
