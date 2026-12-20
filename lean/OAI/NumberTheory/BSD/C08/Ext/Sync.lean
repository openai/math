module

public import OAI.NumberTheory.BSD.C12.Diag.ZSeq
public import OAI.NumberTheory.BSD.C12.Diag.Rate
public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C08.Pose.Root

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G)
variable {I : Type} {u : Ultrafilter I} (r : BareRate u) (f : Facet)

/-- In the vertical facet `U` is a family of codes and their rotations, bare at rate
`r` (including ambient rank bound); in the horizontal facet it is just a family of
clear cuts, with trivial rotations.

Note: all conditions except `bare` and `bound` are pointwise in `I`. We can for
example build `Sync` by extending a sequence of codes approximated by clear.
-/
structure Sync (B : I → D.A.Bundle) (U : ∀ i, f.Param G → (B i).Cut) : Prop where
  code (i) (z) : D.Code (B i) (U i z)
  tr (i) (z y) : D.tr (B i) (U i z) (f.label y) = U i (z * y)
  clear (h : f = .hor) (i) (z) : (B i).Clear (U i z)
  bound (h : f = .ver) : r.Bounded (fun i => (B i).rank)
  bare : ∃ V : ∀ i, (B i).Cut, ∃ e : I → ℝ, (∀ i, (B i).Clear (V i)) ∧ r.Tiny e ∧
    ∀ i z, dist (U i z) (V i) ≤ e i

/-- Synchronisation of endpoints, with intervals that can accordingly rotate.
We do not require canonical choices of interval carriers! For instance this
lets us form tensor products with carriers definitionally the tensor products. -/
structure SyncPose {B : I → D.A.Bundle} {X : I → f.Param G → D.A.Bundle}
    (P : ∀ i z, (B i).Pose (X i z)) : Prop where
  lo : D.Sync r f B (fun i z => (P i z).lo)
  hi : D.Sync r f B (fun i z => (P i z).hi)

variable {B : I → D.A.Bundle} {X : I → f.Param G → D.A.Bundle}

/-- Synchronization through poses. A convenience alias; operations on these
also assume `SyncPose` as needed. -/
abbrev SyncPre (P : ∀ i z, (B i).Pose (X i z))
    (U : ∀ i z, (X i z).Cut) : Prop :=
  D.Sync r f B (fun i z => (P i z).pre (U i z))

/-- Ambient sequence conditions. -/
structure SyncBase (B : I → D.A.Bundle) : Prop where
  neutral (i) : (B i).Neutral
  bound (h : f = .ver) : r.Bounded (fun i => (B i).rank)

variable {D r f} {P : ∀ i z, (B i).Pose (X i z)}

theorem Sync.rot {U : ∀ i, f.Param G → (B i).Cut}
    (h : D.Sync r f B U) (a : I → f.Param G) :
    D.Sync r f B (fun i z => U i (a i * z)) where
  code i z := h.code ..
  tr i z y := by rw [h.tr, mul_assoc]
  clear hf i z := h.clear hf ..
  bound := h.bound
  bare := by
    obtain ⟨V, e, c, t, b⟩ := h.bare
    exact ⟨V, e, c, t, fun _ _ => b ..⟩

theorem SyncPose.rot (h : D.SyncPose r f P) (a : I → f.Param G) :
    D.SyncPose r f (fun i z => P i (a i * z)) :=
  ⟨h.lo.rot a, h.hi.rot a⟩

theorem SyncPre.sync {U} (h : D.SyncPre r f P U) :
    D.Sync r f B (fun i z => (P i z).pre (U i z)) := h

theorem SyncPose.pre_bot (h : D.SyncPose r f P) :
    D.SyncPre r f P (fun _ _ => ⊥) := h.lo

theorem SyncPose.pre_top (h : D.SyncPose r f P) :
    D.SyncPre r f P (fun _ _ => ⊤) := h.hi

namespace Sync

variable {U : ∀ i, f.Param G → (B i).Cut}

theorem neutral (h : D.Sync r f B U) (i) : (B i).Neutral :=
  D.code_neutral (h.code i 1)

theorem good (h : D.Sync r f B U) (i) (z) : (B i).Good (U i z) :=
  D.code_good (h.code i z)

theorem base (h : D.Sync r f B U) : D.SyncBase r f B :=
  ⟨h.neutral, h.bound⟩

theorem congr {V} (h : D.Sync r f B U) (e : ∀ i z, U i z = V i z) :
    D.Sync r f B V :=
  (funext fun i => funext (e i) : U = V) ▸ h

theorem tr_base (h : D.Sync r f B U) (i) (z) :
    D.tr (B i) (U i 1) (f.label z) = U i z := by rw [h.tr, one_mul]

theorem of_clear {V : ∀ i, (B i).Cut}
    (c : ∀ i, (B i).Clear (V i))
    (b : f = .ver → r.Bounded (fun i => (B i).rank)) :
    D.Sync r f B (fun i _ => V i) where
  code i _ := D.code_clear (c i)
  tr i _ _ := D.tr_clear (c i) _
  clear _ i _ := c i
  bound := b
  bare := ⟨V, _, c, r.tiny_zero, fun _ _ => (dist_self _).le⟩

theorem hor_iff {V : ∀ i, Facet.hor.Param G → (B i).Cut} :
    D.Sync r .hor B V ↔ ∀ i, (B i).Clear (V i 1) :=
  ⟨fun h i => h.clear rfl i _, fun c => of_clear c (by simp)⟩

end Sync

theorem SyncPose.base (h : D.SyncPose r f P) : D.SyncBase r f B :=
  h.lo.base

theorem SyncBase.bot (h : D.SyncBase r f B) : D.Sync r f B (fun _ _ => ⊥) :=
  .of_clear (fun i => D.clear_of_fixed (D.code_bot (h.neutral i))
    (D.tr_bot (h.neutral i))) h.bound

theorem SyncBase.top (h : D.SyncBase r f B) : D.Sync r f B (fun _ _ => ⊤) :=
  .of_clear (fun i => D.clear_of_fixed (D.code_top (h.neutral i))
    (D.tr_top (h.neutral i))) h.bound

theorem SyncBase.full (h : D.SyncBase r f B) :
    D.SyncPose r f (fun i _ => AC.Bundle.Pose.full (B i)) where
  lo := by simpa using h.bot
  hi := by simpa using h.top

end OAI.NumberTheory.BSD.Deck
