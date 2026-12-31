module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Iris.Cover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.RawBase

/-!
# Robust cost bounds on upgrades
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

/-- The upgrade at b costs at most d. -/
def Budget (x : M.A w t) (b d : ℝ) : Prop :=
  ∃ v X, Cover x v X ∧ v.Afford (D.full (0,t) X b) d

variable {d e : ℝ}
variable [Engine] [Nontrivial N] [Good M]

lemma afford_add (hx : w.Live t X) (hy : w.Live t Y)
    (f : w.Afford (D.full (0,t) X b) d) (g : w.Afford (D.full (0,t) Y b) e) :
    w.Afford (D.full (0,t) (X+Y) b) (d+e) := by
  have h := (f.union g).add
  have k := World.has_add (f.union g).legal
  have l : w.Live t (X+Y) := BaseLaw.live_add (d := D.rawData) hx hy
  exact h.afford l.isOpen.legal_full
    (World.has_full_add (k.subset le_sup_left) (k.subset le_sup_right)
      (hx.extend h.le).liveAt (hy.extend h.le).liveAt)

lemma afford_of_eq (hx : w.Live t X) (hy : w.Live t Y) (k : M.val w t X = M.val w t Y)
    (f : w.Afford (D.full (0,t) X b) d) :
    w.Afford (D.full (0,t) Y b) d := by
  have h : w.Val t (Y-X) (b+1) := (null_sub hy hx).mpr k.symm _
  simpa using afford_add hx h.live f (h.full b (by linarith))

lemma budget_upgrade (hc : ¬C.IsCentral) (x : M.A w t) (a : Apt N) (b : ℝ) :
    Budget ((M.cuts w t a).proj C x) b (fee a x (fun _ => b) C) := by
  obtain ⟨v,X,h⟩ := Cover.exists_cover ((M.cuts w t a).proj C x)
  refine ⟨_,_,h,?_⟩
  have k := upgrade hc (M.map h.free.le x) h.live
    (h.eq.symm.trans (Good.map_cuts ..)) b
  simpa only [fee,level_free h.free a x] using k

lemma Budget.of_free (k : w.Free v) (f : Budget (M.map k.le x) b d) :
    Budget x b d := by
  obtain ⟨_,_,h,r⟩ := f
  exact ⟨_,_,h.trans k,r⟩

/-- Robust cost bound independent of representative. -/
theorem Cover.budget (h : Cover x v X) :
    Budget x b d ↔ v.Afford (D.full (0,t) X b) d := by
  refine ⟨?_,fun f => ⟨_,_,h,f⟩⟩
  rintro ⟨_,_,g,f⟩
  obtain ⟨ρ,_,k,l,e⟩ := g.pair h
  have r := afford_of_eq ((g.live.rename ρ).extend k) (h.live.extend l.le) e
    ((f.rename_full ρ).extend k)
  exact (r.reflect l h.live.isOpen.legal_full).mono (by simp)


lemma Budget.map (f : Budget x b d) (k : w ≤ v) : Budget (M.map k x) b d := by
  obtain ⟨_,_,h,f⟩ := f
  obtain ⟨ρ,_,l,r⟩ := h.replay k
  exact ⟨_,_,r,(f.rename_full ρ).extend l⟩

lemma Budget.add (f : Budget x b d) (g : Budget y b e) : Budget (x+y) b (d+e) := by
  obtain ⟨_,_,h,f⟩ := f
  obtain ⟨_,_,k,g⟩ := g.map h.free.le
  exact ⟨_,_,(h.extend k.free).add (k.trans h.free),
    afford_add (h.extend k.free).live k.live (f.extend k.free.le) g⟩

end Iris

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
