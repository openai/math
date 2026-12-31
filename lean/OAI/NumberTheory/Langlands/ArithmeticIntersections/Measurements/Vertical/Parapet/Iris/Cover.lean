module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename

/-!
# Representatives and replay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Iris

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}
variable {u : World D}

/-- x represented after free extension by X. -/
structure Cover (x : M.A w t) (v : World D) (X : Raw p Ls) : Prop where
  free : w.Free v
  live : v.Live t X
  eq : M.map free.le x = M.val v t X

namespace Cover

variable [Engine] [Nontrivial N] [Good M]

lemma exists_cover (x : M.A w t) : ∃ v X, Cover x v X :=
  let ⟨_,k,_,l,e⟩ := Good.represent x
  ⟨_,_,k,l,e⟩

lemma refl (hx : w.Live t X) : Cover (M.val w t X) w X :=
  ⟨.refl,hx,Good.map_refl _⟩

lemma extend (h : Cover x u X) (k : u.Free v) : Cover x v X :=
  ⟨h.free.trans k,h.live.extend k.le,
    by rw [← Good.map_trans h.free.le k.le, h.eq, Good.map_val _ h.live]⟩

lemma trans (k : w.Free u) (h : Cover (M.map k.le x) v X) : Cover x v X :=
  ⟨k.trans h.free,h.live,(Good.map_trans k.le h.free.le x).symm.trans h.eq⟩

lemma add (h : Cover x v X) (k : Cover y v Y) : Cover (x+y) v (X+Y) :=
  ⟨h.free,BaseLaw.live_add (d := D.rawData) h.live k.live,
    by rw [map_add,h.eq,k.eq,Good.val_add h.live k.live]⟩

lemma replay (h : Cover x u X) (k : w ≤ v) :
    ∃ e z, u.rename e ≤ z ∧ Cover (M.map k x) z (Raw.rename e X) := by
  obtain ⟨e,z,f,m,n⟩ := h.free.replay k
  have r : w ≤ u.rename e :=
    (Law.fixes_le (d := D.rawData) f).trans (Law.rename_le _ h.free.le)
  have l := h.live.rename e
  refine ⟨_,_,m,n,l.extend m,?_⟩
  rw [Good.map_trans,← Good.map_trans r m,
    Invariance.rename_rep h.free.le h.live h.eq f r,Good.map_val m l]

lemma pair (h : Cover x u X) (k : Cover x v Y) :
    ∃ e z, u.rename e ≤ z ∧ v.Free z ∧ M.val z t (Raw.rename e X) = M.val z t Y := by
  obtain ⟨_,_,m,r⟩ := h.replay k.free.le
  exact ⟨_,_,m,r.free,by rw [← r.eq,← Good.map_val r.free.le k.live,← k.eq]⟩

end Cover

end Iris

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
