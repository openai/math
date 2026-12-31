module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Ordinary.LeafAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Touch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RayWire

/-!
# Verify ordinary shear tests with local invariance
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal

namespace Ordinary

variable {T : PlaceTower} {o : OrdFrame} {p : Nat.Primes} {A B : Lab o.kit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {D : o.replica} {U V : OShell p (fun n => D.seq n)}

open First

variable [VerticalSystem]
variable {l : Look T o.U p} {t : PosReal} {w : Preview (album o T sch E).tailor l t}

lemma fixed (g : Gate A A) (f : ∀ n, A.seq n ≃ A.seq n)
    (rep : A.Reps A g (fun n => f n))
    {x : w.X A} {α} (h : w.Printed x α)
    (k : ∀ᶠ j in l.f, ∀ᶠ s in haze.f, ∀ d, (α j d s).pull (f j.n) = α j d s) :
    w.dist A (w.P.push g x) x ^ 2 = t.val * 0 := by
  let β : Photo p A := fun j d => pull (fun _ => f j.n) (α j d)
  have soft : Soft o.U β := h.soft.mono fun _ hj d => (hj d).pull _
  have sent : Sent l g β α :=
    ⟨_,rep,.of_forall fun j => ⟨⟨f j.n,trivial⟩,fun _ => rfl,fun _ => rfl⟩⟩
  have other := h.like soft (touch _ soft h.soft l.sky k).symm
  exact (other.gate sent h.soft).score h .refl

lemma shear (D : o.replica) (g : Map A D.obj.lab) (f : ∀ n, A.seq n → D.seq n)
    (rep : ∀ x, g (A.cls x) = D.cls (fun i => f i (x i)))
    {x : w.X A} {α} {y : w.X D.obj.lab} {β} (hx : w.Printed x α) (hy : w.Printed y β)
    (k : ∀ᶠ j in l.f, ∀ᶠ s in haze.f, ∀ d,
      ((pair α β) j d s).pull (adds (f j.n)) = (pair α β) j d s) :

    w.dist _ (w.P.push (EN.shear D.obj g) (w.P.tens x y)) (w.P.tens x y) ^ 2 = t.val * 0 := by
  apply fixed _ (fun i => adds (f i)) ?_ (hx.prod hy) k
  intro z
  refine Prod.ext rfl ?_
  change D.cls (fun i => (z i).2) + g (A.cls (fun i => (z i).1)) = _
  rw [rep]
  exact (D.cls_add _ _).symm

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
