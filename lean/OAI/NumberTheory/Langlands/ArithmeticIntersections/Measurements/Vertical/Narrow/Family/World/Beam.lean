module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Bandwidth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Fork
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Cut

/-!
# Gluing two-price splits with common budgets, and the center strip
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World

open Oscillator Literal Assembly Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {A : Family p N κ} {v w : A.World}
variable {x y : Raw p Ls} {l u d : ℝ} {a : Apt N} {h : Price}

def Tracks (w : A.World) (x : Raw p Ls) (l u d : ℝ) : Prop :=
  ∀ r, (w.via r).Rails x l u d

def CanFork (A : Family p N κ) (a : Apt N) (l u d : ℝ) (h : Price) (s : ℝ) : Prop :=
  ∀ (w : A.World) (x : Raw p Ls), w.Tracks x l u d →
    ∃ v, w.Bandwidth v s ∧ ∃ y, ∀ r, (v.via r).Fork a x l u d h y

variable [Engine] [Nontrivial N] {s t : ℝ}

lemma Tracks.extend (hx : w.Tracks x l u d) (k : w ≤ v) :
    v.Tracks x l u d :=
  fun r => (hx r).extend (via_le k r)

lemma plus_law (D : Stage p N κ) : PlusLaw D where
  read_add := Law.read_add (d := D.rawData)
  conditional := Law.conditional (d := D.rawData)
  copy := Law.copy (d := D.rawData)

lemma CanFork.glue {e} (he : l ≤ e) (he' : e ≤ u) (hne : e ≠ 0)
    (hl : CanFork A a l e d h s) (hu : CanFork A a e u d h t) :
    CanFork A a l u d h (s+t) := by
  intro w x hx
  obtain ⟨m,hm,y,c⟩ := cut (fun r => (hx r).val) hne
  have k : m.Tracks y l e d := fun r => ⟨by
    simpa using (hx.extend hm.le r).left.sub ((c r).left.mono le_rfl he), (c r).right⟩
  have k' : m.Tracks (x-y) e u d := fun r =>
    ⟨(c r).left,(hx.extend hm.le r).right.sub ((c r).right.mono le_rfl he')⟩
  obtain ⟨n,hn,z,j⟩ := hl _ _ k
  obtain ⟨v,hv,z',j'⟩ := hu _ _ (k'.extend hn.le)
  refine ⟨v,(hm.trans (hn.trans hv)).mono (by simp),z+z',fun r => ?_⟩
  have := plus_law (A.stage r)
  simpa using Vertical.World.Fork.glue he he'
    (k.extend (hn.le.trans hv.le) r) (k'.extend (hn.le.trans hv.le) r)
    ((j r).extend (k.extend hn.le r) (via_le hv.le r)) (j' r)

lemma CanFork.center (hh : 0 < h.2) (ht : toll l u (-h) ≤ s) :
    CanFork A a l u d h s := by
  intro w x hx
  obtain ⟨m,hm,p⟩ := splice_room (S := fun i => A.step (a.site (-h).1) x (d + (-h).2) (fine i))
    (fun _ r => (hx r).buy_step (h := -h) (.inr (neg_neg_of_pos hh)) a _)
  obtain ⟨r⟩ := (inferInstance : Nonempty A.Route)
  obtain ⟨v,hv,k⟩ := p.buy (((hx r).live 0).isOpen.mono fun n op i =>
    Program.step (c := A.scene n i) _ op _ _)
  refine ⟨v,hv.mono ht,0,fun r => ⟨Vertical.World.sight_zero,
    ⟨fun _ _ => Data.val_zero,fun _ _ => Data.val_zero⟩,Vertical.World.read_zero,?_⟩⟩
  have hf : (v.via r).Has ((A.stage r).varStep (a.site (-h).1) x (d + (-h).2) m) :=
    Vertical.World.Afford.of_stock (.of_forall k)
  simpa [Vertical.World.Secured,Data.Secured,vert] using
    (hf.varStep_firm ((hx.extend hv.le r).live 0).isOpen hm).read

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World
