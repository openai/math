module

public import OAI.NumberTheory.BSD.C08.Ext.Sync
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Lattice and arrow operations for synchronization

The bare approximation condition is stable by PP operations because
rotation is isometric, clear cuts are fixed points and PP is Lipschitz.
In particular, it suffices to check approximation at the identity.

For posed intervals, `SyncPre.map` uses a descent of an ambient arrow.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} {D : Deck G}
variable {I : Type} {u : Ultrafilter I} {r : BareRate u} {f : Facet}
variable {B C E : I → D.A.Bundle}

namespace Sync

variable {U : ∀ i, f.Param G → (B i).Cut}

/-- Clear approximants at tiny distance, at the identity. -/
theorem approx (h : D.Sync r f B U) :
    ∃ V : ∀ i, (B i).Cut,
      (∀ i, (B i).Clear (V i)) ∧ r.Tiny (fun i => dist (U i 1) (V i)) := by
  obtain ⟨V, _, hc, ht, he⟩ := h.bare
  exact ⟨V, hc, ht.of_le' (fun _ => dist_nonneg) (fun i => he i 1)⟩

theorem mk'
    (bd : f = .ver → r.Bounded (fun i => (B i).rank))
    (c : ∀ i, D.Code (B i) (U i 1))
    (t : ∀ i z, D.tr (B i) (U i 1) (f.label z) = U i z)
    (k : f = .hor → ∀ i, (B i).Clear (U i 1))
    (a : f = .ver → ∃ V : ∀ i, (B i).Cut,
      (∀ i, (B i).Clear (V i)) ∧ r.Tiny (fun i => dist (U i 1) (V i))) :
    D.Sync r f B U where
  code i z := t i z ▸ D.code_tr (c i) _
  tr i z y := by rw [← t i z, ← t i (z*y), D.tr_tr (c i), f.label_mul]
  clear hf i _ := by subst f; exact k rfl i
  bound := bd
  bare := by
    cases f with
    | hor => exact ⟨fun i => U i 1, _, k rfl, r.tiny_zero, fun _ _ => (dist_self _).le⟩
    | ver =>
      obtain ⟨V, hc, ht⟩ := a rfl
      refine ⟨V, _, hc, ht, fun i z => ?_⟩
      apply le_of_eq
      simpa only [t, D.tr_clear (hc i)] using
        D.dist_tr (c i) (D.code_clear (hc i)) (Facet.ver.label z)

theorem ver
    {W : ∀ i, Z G → (B i).Cut}
    (bd : r.Bounded (fun i => (B i).rank))
    (c : ∀ i, D.Code (B i) (W i 1))
    (t : ∀ i z, D.tr (B i) (W i 1) z = W i z)
    (a : ∃ V : ∀ i, (B i).Cut,
      (∀ i, (B i).Clear (V i)) ∧ r.Tiny (fun i => dist (W i 1) (V i))) :
    D.Sync r .ver B W :=
  mk' (fun _ => bd) c t (by simp) (fun _ => a)

/-- Binary operations compatible with codes and rotations (e.g. inf, sup,
tensor product) preserve synchronization, so long as the target ambient has
the rank bound and tiny distances remain tiny. -/
theorem op₂ {V : ∀ i, f.Param G → (C i).Cut}
    (h : D.Sync r f B U) (g : D.Sync r f C V)
    (op : ∀ i, (B i).Cut → (C i).Cut → (E i).Cut)
    (bd : f = .ver → r.Bounded (fun i => (E i).rank))
    (c : ∀ i x y, D.Code (B i) x → D.Code (C i) y → D.Code (E i) (op i x y))
    (t : ∀ i x y, D.Code (B i) x → D.Code (C i) y → ∀ z,
      D.tr (E i) (op i x y) z = op i (D.tr (B i) x z) (D.tr (C i) y z))
    (a : f = .ver → ∀ (x : ∀ i, (B i).Cut) (y : ∀ i, (C i).Cut),
      r.Tiny (fun i => dist (U i 1) (x i)) → r.Tiny (fun i => dist (V i 1) (y i)) →
      r.Tiny (fun i => dist (op i (U i 1) (V i 1)) (op i (x i) (y i)))) :
    D.Sync r f E (fun i z => op i (U i z) (V i z)) := by
  have clr i x y (hx : (B i).Clear x) (hy : (C i).Clear y) : (E i).Clear (op i x y) := by
    refine D.clear_of_fixed (c i _ _ (D.code_clear hx) (D.code_clear hy)) ?_
    intro z
    rw [t i _ _ (D.code_clear hx) (D.code_clear hy), D.tr_clear hx, D.tr_clear hy]
  refine mk' bd (fun i => c i _ _ (h.code i 1) (g.code i 1)) ?_ ?_ ?_
  · intro i z
    rw [t i _ _ (h.code i 1) (g.code i 1), h.tr_base, g.tr_base]
  · exact fun hf i => clr i _ _ (h.clear hf _ _) (g.clear hf _ _)
  · intro hf
    obtain ⟨x, hx, ex⟩ := h.approx
    obtain ⟨y, hy, ey⟩ := g.approx
    exact ⟨_, fun i => clr i _ _ (hx i) (hy i), a hf x y ex ey⟩

theorem op
    (h : D.Sync r f B U)
    (op : ∀ i, (B i).Cut → (C i).Cut)
    (bd : f = .ver → r.Bounded (fun i => (C i).rank))
    (c : ∀ i x, D.Code (B i) x → D.Code (C i) (op i x))
    (t : ∀ i x, D.Code (B i) x → ∀ z, D.tr (C i) (op i x) z = op i (D.tr (B i) x z))
    (a : f = .ver → ∀ x : ∀ i, (B i).Cut,
      r.Tiny (fun i => dist (U i 1) (x i)) →
      r.Tiny (fun i => dist (op i (U i 1)) (op i (x i)))) :
    D.Sync r f C (fun i z => op i (U i z)) :=
  h.op₂ h (fun i x _ => op i x) bd (fun i x _ hx _ => c i x hx)
    (fun i x _ hx _ => t i x hx) (fun hf x _ hx _ => a hf x hx)

variable {V : ∀ i, f.Param G → (B i).Cut}

theorem dist_eq (h : D.Sync r f B U) (g : D.Sync r f B V)
    (i) (z) : dist (U i z) (V i z) = dist (U i 1) (V i 1) := by
  rw [← h.tr_base i z, ← g.tr_base i z]
  exact D.dist_tr (h.code ..) (g.code ..) _

theorem gap_eq (h : D.Sync r f B U) (g : D.Sync r f B V)
    (i) (z) : gap (U i z) (V i z) = gap (U i 1) (V i 1) := by
  rw [← h.tr_base i z, ← g.tr_base i z]
  exact D.gap_tr (h.code ..) (g.code ..) _

theorem inf (h : D.Sync r f B U) (g : D.Sync r f B V) :
    D.Sync r f B (fun i z => U i z ⊓ V i z) :=
  h.op₂ g (fun _ => (· ⊓ ·)) h.bound (fun _ _ _ => D.code_inf) (fun _ _ _ => D.tr_inf) <|
    fun _ _ _ hx hy => (hx.add hy).of_le' (fun _ => dist_nonneg) (fun _ => dist_inf_le ..)

theorem sup (h : D.Sync r f B U) (g : D.Sync r f B V) :
    D.Sync r f B (fun i z => U i z ⊔ V i z) :=
  h.op₂ g (fun _ => (· ⊔ ·)) h.bound (fun _ _ _ => D.code_sup) (fun _ _ _ => D.tr_sup) <|
    fun _ _ _ hx hy => (hx.add hy).of_le' (fun _ => dist_nonneg) (fun _ => dist_sup_le ..)

theorem map (h : D.Sync r f B U) (hc : D.SyncBase r f C)
    (l : ∀ i, B i ⟶ᵦ C i) :
    D.Sync r f C (fun i z => (l i).fiber.map (U i z)) :=
  h.op (fun i => (l i).fiber.map) hc.bound
    (fun i _ hx => D.code_map _ hx (hc.neutral i))
    (fun i _ hx => D.tr_map _ hx (hc.neutral i))
    (fun _ _ hx => hx.of_le' (fun _ => dist_nonneg) (fun i => (l i).fiber.dist_map_le ..))

theorem comap (h : D.Sync r f B U) (hc : D.SyncBase r f C)
    (l : ∀ i, C i ⟶ᵦ B i) :
    D.Sync r f C (fun i z => (l i).fiber.comap (U i z)) :=
  h.op (fun i => (l i).fiber.comap) hc.bound
    (fun i _ hx => D.code_comap _ hx (hc.neutral i))
    (fun i _ hx => D.tr_comap _ hx (hc.neutral i))
    (fun _ _ hx => hx.of_le' (fun _ => dist_nonneg) (fun i => (l i).fiber.dist_comap_le ..))

end Sync

variable {X Y : I → f.Param G → D.A.Bundle}
variable {P : ∀ i z, (B i).Pose (X i z)} {Q : ∀ i z, (C i).Pose (Y i z)}

namespace SyncPre

variable {U V : ∀ i z, (X i z).Cut}

theorem congr (h : D.SyncPre r f P U) (e : ∀ i z, U i z = V i z) :
    D.SyncPre r f P V := (funext fun i => funext (e i) : U = V) ▸ h

theorem dist_eq (h : D.SyncPre r f P U) (g : D.SyncPre r f P V) (i) (z) :
    dist (U i z) (V i z) = dist (U i 1) (V i 1) := by
  rw [← (P i z).dist_pre, ← (P i 1).dist_pre]
  exact h.sync.dist_eq g.sync i z

theorem gap_eq (h : D.SyncPre r f P U) (g : D.SyncPre r f P V) (i) (z) :
    gap (U i z) (V i z) = gap (U i 1) (V i 1) := by
  rw [← (P i z).gap_pre, ← (P i 1).gap_pre]
  exact h.sync.gap_eq g.sync i z

theorem inf (h : D.SyncPre r f P U) (g : D.SyncPre r f P V) :
    D.SyncPre r f P (fun i z => U i z ⊓ V i z) :=
  (h.sync.inf g.sync).congr fun _ _ => (AC.Bundle.Pose.pre_inf ..).symm

theorem sup (h : D.SyncPre r f P U) (g : D.SyncPre r f P V) :
    D.SyncPre r f P (fun i z => U i z ⊔ V i z) :=
  (h.sync.sup g.sync).congr fun _ _ => (AC.Bundle.Pose.pre_sup ..).symm

/-- Image in posed intervals via a descent of ambient maps. The ambient map may
depend on the index `i` but not the translation parameter `z`. -/
theorem map (h : D.SyncPre r f P U) (hQ : D.SyncPose r f Q)
    (l : ∀ i, B i ⟶ᵦ C i) {g : ∀ i z, X i z ⟶ᵦ Y i z}
    (d : ∀ i z, (P i z).Desc (Q i z) (l i) (g i z)) :
    D.SyncPre r f Q (fun i z => (g i z).fiber.map (U i z)) :=
  (hQ.lo.sup (h.sync.map hQ.base l)).congr fun i z => ((d i z).pre_map _).symm

/-- Preimage in posed intervals via a descent. -/
theorem comap (h : D.SyncPre r f P U) (hQ : D.SyncPose r f Q)
    (l : ∀ i, C i ⟶ᵦ B i) {g : ∀ i z, Y i z ⟶ᵦ X i z}
    (d : ∀ i z, (Q i z).Desc (P i z) (l i) (g i z)) :
    D.SyncPre r f Q (fun i z => (g i z).fiber.comap (U i z)) :=
  (hQ.hi.inf (h.sync.comap hQ.base l)).congr fun i z => ((d i z).pre_comap _).symm

end SyncPre

theorem SyncPose.ker (hP : D.SyncPose r f P) (hQ : D.SyncPose r f Q)
    (l : ∀ i, B i ⟶ᵦ C i) {g : ∀ i z, X i z ⟶ᵦ Y i z}
    (d : ∀ i z, (P i z).Desc (Q i z) (l i) (g i z)) :
    D.SyncPre r f P (fun i z => (g i z).fiber.ker) :=
  hQ.pre_bot.comap hP l d

theorem SyncPose.range (hP : D.SyncPose r f P) (hQ : D.SyncPose r f Q)
    (l : ∀ i, B i ⟶ᵦ C i) {g : ∀ i z, X i z ⟶ᵦ Y i z}
    (d : ∀ i z, (P i z).Desc (Q i z) (l i) (g i z)) :
    D.SyncPre r f Q (fun i z => (g i z).fiber.range) :=
  hP.pre_top.map hQ l d

theorem Sync.part {U} (h : D.Sync r f B U) (hP : D.SyncPose r f P) :
    D.SyncPre r f P (fun i z => (P i z).part (U i z)) :=
  (hP.hi.inf (hP.lo.sup h)).congr fun _ _ => (AC.Bundle.Pose.pre_part ..).symm

theorem SyncPose.push (hP : D.SyncPose r f P) (e : ∀ i z, X i z ≅ᵦ Y i z) :
    D.SyncPose r f (fun i z => (P i z).push (e i z)) :=
  ⟨by simpa using hP.lo, by simpa using hP.hi⟩

theorem SyncPose.pull (hP : D.SyncPose r f P) (hc : D.SyncBase r f C)
    (e : ∀ i, C i ≅ᵦ B i) :
    D.SyncPose r f (fun i z => (P i z).pull (e i)) :=
  ⟨hP.lo.comap hc (fun i => (e i).hom), hP.hi.comap hc (fun i => (e i).hom)⟩

end OAI.NumberTheory.BSD.Deck
