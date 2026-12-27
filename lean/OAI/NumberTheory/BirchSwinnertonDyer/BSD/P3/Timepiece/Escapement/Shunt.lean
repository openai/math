module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Edges
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.ReelFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Profile

/-!
# Insertion and exit arrows, preserving synchronized ideals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open Cast Ramp BSDSpec.Timepiece.Comb
open scoped Classical

namespace Trio

def Small (e : I ↪ J) : Prop := Function.Surjective e ∨ ∃ j, Spare e j

theorem off_iff {e : I ↪ J} {j} (h : Spare e j) (k l : Cell J) :
    Off e k l ↔ k j = l j :=
  ⟨fun q => q j h.fresh, fun q i hi => by rw [not_imp_comm.mp (h.exhaust i) hi]; exact q⟩

end Trio

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable (A : Drama R z c p n) (B : Block z I) (D : Block z J)
variable (w : J → Wet R p) (e : I ↪ J) (s : J → Seg) (k : Cell J)

/-- Put in, read out, one spectator slice. -/
structure Shunt where
  send : A.sheet B (w ∘ e) (s ∘ e) ⟶ A.sheet D w s
  take : A.sheet D w s ⟶ A.sheet B (w ∘ e) (s ∘ e)
  send_read j : send ≫ A.read D w s j =
    if Off e k j then A.read B (w ∘ e) (s ∘ e) (j ∘ e) else 0
  take_read j : Off e k j →
    take ≫ A.read B (w ∘ e) (s ∘ e) (j ∘ e) = A.read D w s j
  send_sync i j X Y f :
    (A.sync B i j X Y f (State.canvas (w ∘ e) (s ∘ e))).push send ≤
      A.sync D (e i) (e j) X Y f (State.canvas w s)
  take_sync i j X Y f :
    (A.sync D (e i) (e j) X Y f (State.canvas w s)).push take ≤
      A.sync B i j X Y f (State.canvas (w ∘ e) (s ∘ e))

variable {B D e} (h : B.Sub e D)
include h

theorem shunt_onto (surj : Function.Surjective e) : Nonempty (A.Shunt B D w e s k) := by
  have pad : Pad e passive (screen (s ∘ e)) (screen s) :=
    ⟨fun _ => rfl, fun j hj => (hj (surj j)).elim⟩
  let g : A.sheet B (w ∘ e) (s ∘ e) ≅ A.sheet D w s :=
    A.grow e h (mount_wider e w pad)
  have eq (j) : g.hom ≫ A.read D w s j = A.read B (w ∘ e) (s ∘ e) (j ∘ e) :=
    (A.enlarge e h w).read_onto surj s j pad
  refine ⟨⟨g.hom, g.inv, fun j => ?_, fun j _ => ?_, fun i j X Y f => ?_, fun i j X Y f => ?_⟩⟩
  · rw [ite_eq_left (show Off e k j from fun a ha => (ha (surj a)).elim), eq]
  · rw [← eq, Iso.inv_hom_id_assoc]
  · exact (A.sync_wider e h (mount_wider e w pad) i j X Y f).le
  · exact (A.sync_narrower e h (mount_wider e w pad) i j X Y f).le

theorem shunt (small : Trio.Small e) (cov : ∀ a ∉ Set.range e, (s a).covers (k a)) :
    Nonempty (A.Shunt B D w e s k) := by
  rcases small with surj | ⟨a, sp⟩
  · exact A.shunt_onto w s k h surj
  obtain ⟨y, f, p, q⟩ := sp.lane (C := Cinema R) s (k a)
  obtain ⟨y', f', p', q'⟩ := sp.exit (C := Cinema R) s (k a)
  let g := A.grow e h (mount_wider e w p)
  let g' := A.grow e h (mount_wider e w p')
  refine ⟨⟨g.hom ≫ (A.production D w).fire f,
    (A.production D w).fire f' ≫ g'.inv,
    fun j => ?_, fun j off => ?_, fun i j X Y t => ?_, fun i j X Y t => ?_⟩⟩
  · rw [Category.assoc]
    simp only [Trio.off_iff sp]
    exact (A.enlarge e h w).lane_read sp p j _ q (cov a sp.fresh)
  · rw [Category.assoc]
    rw [off a sp.fresh] at q'
    exact (A.enlarge e h w).exit_read sp p' _ g'.inv_hom_id j q'
  · rw [Subobject.push_comp]
    exact (Subobject.push_mono _ (A.sync_wider e h (mount_wider e w p) i j X Y t).le).trans
      (A.sync_lone D X Y t w (sp.ne i).symm (sp.ne j).symm q)
  · rw [Subobject.push_comp]
    exact (Subobject.push_mono _ (A.sync_lone D X Y t w (sp.ne i).symm (sp.ne j).symm q')).trans
      (A.sync_narrower e h (mount_wider e w p') i j X Y t).le

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
