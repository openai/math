module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Reprint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Side

/-!
Two-price split across general strips at small cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Oscillator Literal _root_.MeasureTheory Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {x y : Raw p Ls} {l u d : ℝ}

/-- y witnesses the two-price split of x, from depth d, with literal rail and
visibility guarantees needed to pass to rays by diagonal. -/
structure Fork (w : World D) (a : Apt N) (x : Raw p Ls)
    (l u d : ℝ) (h : Price) (y : Raw p Ls) : Prop where
  sight : w.Sight Set.univ y
  rails : w.Rails y l u d
  first : w.Secured a y (vert 0 d + h)
  second : w.Secured a (x-y) (vert 0 d + -h)

/-- Over any world and signal with the given rails, one can fork. -/
def CanFork (D : Stage p N κ) (a : Apt N) (l u d : ℝ) (h : Price) (r : ℝ) : Prop :=
  ∀ (w : World D) (x : Raw p Ls), w.Rails x l u d →
    ∃ v, w.Cost v r ∧ w.Prints v ∧ ∃ y, v.Fork a x l u d h y

variable [CoreLaw D.rawData] {a : Apt N} {h : Price} {r s : ℝ}

lemma Fork.extend (hx : w.Rails x l u d) (k : w.Fork a x l u d h y) (hs : w ≤ v) :
    v.Fork a x l u d h y where
  sight := k.sight.extend hs
  rails := k.rails.extend hs
  first := k.first.extend (k.rails.live 0) hs
  second := k.second.extend ((hx.sub k.rails).live 0) hs

variable [PlusLaw D]

lemma Fork.glue {e x' y'} (he : l ≤ e) (he' : e ≤ u)
    (hx : w.Rails x l e d) (hx' : w.Rails x' e u d)
    (k : w.Fork a x l e d h y) (k' : w.Fork a x' e u d h y') :
    w.Fork a (x+x') l u d h (y+y') where
  sight := k.sight.add k'.sight
  rails := (k.rails.mono le_rfl he' le_rfl).add (k'.rails.mono he le_rfl le_rfl)
  first := PlusLaw.read_add k.rails.compact k'.rails.compact k.first k'.first
  second := by
    rw [add_sub_add_comm]
    exact PlusLaw.read_add (hx.sub k.rails).compact (hx'.sub k'.rails).compact k.second k'.second

section

variable [Process] [Helpers] [Nontrivial N] [GateAPI]

lemma CanFork.glue {e} (he : l ≤ e) (he' : e ≤ u) (hne : e ≠ 0)
    (hl : CanFork D a l e d h r) (hu : CanFork D a e u d h s) :
    CanFork D a l u d h (r+s) := by
  intro w x hx
  obtain ⟨m,hm,pm,y,c⟩ := prints_cut hx.left.val hne
  have k : m.Rails y l e d := ⟨by
    simpa using (hx.left.extend hm.le).sub (c.left.mono le_rfl he), c.right⟩
  have k' : m.Rails (x-y) e u d :=
    ⟨c.left,(hx.right.extend hm.le).sub (c.right.mono le_rfl he')⟩
  obtain ⟨n,hn,pn,z,j⟩ := hl _ _ k
  obtain ⟨v,hv,pv,z',j'⟩ := hu _ _ (k'.extend hn.le)
  refine ⟨v,by simpa using Cost.trans hm (hn.trans hv),pm.trans (pn.trans pv),z+z',?_⟩
  simpa using Fork.glue he he' ((k.extend hn.le).extend hv.le) ((k'.extend hn.le).extend hv.le)
    (j.extend (k.extend hn.le) hv.le) j'

end

variable [Process] [Helpers] [IncrementAPI] [Bose.NuAPI]

omit [PlusLaw D] in
lemma CanFork.center (hh : 0 < h.2) (ht : toll l u (-h) ≤ r) :
    CanFork D a l u d h r := by
  intro w x hx
  obtain ⟨v,hv,k⟩ := hx.buy (h := -h) (.inr (neg_neg_of_pos hh)) a
  obtain ⟨v,hv,pv,k⟩ := reprint hv (hx.live 0).isOpen k
  exact ⟨v,hv.mono ht,pv,0,sight_zero,
    ⟨fun _ _ => Data.val_zero,fun _ _ => Data.val_zero⟩,read_zero,
    by rwa [sub_zero]⟩

variable [Nontrivial N] [Pad.Law] [GateAPI] [StripAPI]

lemma CanFork.side (hlt : l < u) (hout : 0 < l ∨ u < 0) :
    CanFork D a l u d h 0 := by
  intro w x hx
  let f : Loom Unit := ⟨fun _ => l,fun _ => u,fun _ => d⟩
  obtain ⟨C⟩ := Cloth.nonempty (f := f) w ⟨fun _ => hlt,fun _ => hout⟩
  obtain ⟨v,hv,pv,s,b,p,q⟩ := C.side a h hx
  exact ⟨v,hv,pv,_,s,b,p,q⟩

open Topology
lemma CanFork.any (hl : l < 0) (hu : 0 < u) (hh : 0 < h.2) (hr : 0 < r) :
    CanFork D a l u d h r := by
  have hn : (-h).2 < 0 := neg_neg_of_pos hh
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have ht : ∀ᶠ e in 𝓝 (0:ℝ), e < -l ∧ e < u ∧ toll (-e) e (-h) ≤ r :=
    (eventually_lt_nhds (neg_pos.mpr hl)).and
      ((eventually_lt_nhds hu).and ((toll_thin hn).eventually (ge_mem_nhds hr)))
  obtain ⟨e,ep,h₁,h₂,h₃⟩ := (he.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  have en := neg_neg_of_pos ep
  have he : l < -e := by linarith
  rw [show r = (0+r)+0 by simp]
  exact .glue (hl.trans ep).le h₂.le ep.ne'
    (.glue he.le (en.trans ep).le en.ne (.side he (.inr en)) (.center hh h₃))
    (.side h₂ (.inl ep))

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
