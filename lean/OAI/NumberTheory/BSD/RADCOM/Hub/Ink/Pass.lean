module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Language
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Certificate
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin

/-!
# Consequences of passing tests

A pass preserves the primitive cut operations on marks, and also
regularity, degree (by pinning), displays and optimality.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {X : Type 1} {W V : Coh} {R : Page W X} {S : Page V X}
variable {x y : Host X} {a b c : Label X} {n : ℕ}

namespace Pass
variable (p : Pass R S)
include p

theorem holds (d) : R.Holds d → S.Holds d := fun h => p h

theorem gap_eq (x a b) :
    gap (S.mark x a) (S.mark x b) = gap (R.mark x a) (R.mark x b) :=
  p.holds (.gap x a b _) rfl

theorem sup : R.mark x a ⊔ R.mark x b = R.mark x c →
    S.mark x a ⊔ S.mark x b = S.mark x c :=
  p.holds (.sup x a b c)

theorem inf : R.mark x a ⊓ R.mark x b = R.mark x c →
    S.mark x a ⊓ S.mark x b = S.mark x c :=
  p.holds (.inf x a b c)

theorem map (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    (R.A.arr f).map (R.mark x a) = R.mark y b →
      (S.A.arr f).map (S.mark x a) = S.mark y b := by
  induction f using cord_induction with | _ c => exact p.holds (.map c a b)

theorem comap (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) :
    (R.A.arr f).comap (R.mark y b) = R.mark x a →
      (S.A.arr f).comap (S.mark y b) = S.mark x a := by
  induction f using cord_induction with | _ c => exact p.holds (.comap c a b)

theorem right :
    R.mark x a * R.A.top y = R.mark (x*y) b →
      S.mark x a * S.A.top y = S.mark (x*y) b :=
  p.holds (.right x y a b)

theorem pressure (x) {w : Fin n → ℝ} (K) (t)
    (hw : ∀ i, 0 ≤ w i) :
    (V.D (S.A.bun x)).P ⟨w, S.mark x ∘ K⟩ t =
      (W.D (R.A.bun x)).P ⟨w, R.mark x ∘ K⟩ t :=
  (p.holds (.pressure x w K t _) ⟨hw,rfl⟩).2

theorem spect (x y a) (K K' : Fin n → Label X) {r} :
    SpectBound (R.A.host x) (R.A.host y) (R.mark (x*y) a) (R.mark x ∘ K) (R.mark x ∘ K') r →
    SpectBound (S.A.host x) (S.A.host y) (S.mark (x*y) a) (S.mark x ∘ K) (S.mark x ∘ K') r :=
  p.holds (.spect x y a K K' r)

theorem len_eq (x a) : len (S.mark x a) = len (R.mark x a) := by
  simpa [gap] using p.gap_eq x a .bot

theorem dist_eq (x a b) : dist (S.mark x a) (S.mark x b) = dist (R.mark x a) (R.mark x b) :=
  congrArg₂ _ (p.gap_eq ..) (p.gap_eq ..)

theorem eq_iff :
    S.mark x a = S.mark x b ↔ R.mark x a = R.mark x b := by
  rw [← dist_eq_zero, p.dist_eq, dist_eq_zero]

theorem pin (x a) (t : ℝ) (ht : 0 ≤ t) :
    (V.D (S.A.bun x)).pinCost (S.mark x a) t t =
      (W.D (R.A.bun x)).pinCost (R.mark x a) t t := by
  let e := (Fintype.equivFin Unit).symm
  rw [Deg.pinCost, Deg.pinCost, p.len_eq]
  congr 1
  rw [← Deg.P_reindex_equiv (V.D _) _ _ e, ← Deg.P_reindex_equiv (W.D _) _ _ e]
  exact p.pressure x (w := fun _ => t + t) (fun _ => a) _ (fun _ => add_nonneg ht ht)

variable [W.Core] [V.Core]

theorem reg (h : W.Reg (R.A.bun x) (R.mark x a)) :
    V.Reg (S.A.bun x) (S.mark x a) ∧
    V.deg (S.A.bun x) (S.mark x a) = W.deg (R.A.bun x) (R.mark x a) :=
  h.preserve_of_pin (S.A.bundle _) (p.pin x a)

theorem opt (x a) {w : Fin n → ℝ} (K) (t) (hw : ∀ i, 0 ≤ w i)
    (h : (W.D (R.A.bun x)).POpt ⟨w, R.mark x ∘ K⟩ t (R.mark x a)) :
    (V.D (S.A.bun x)).POpt ⟨w, S.mark x ∘ K⟩ t (S.mark x a) := by
  obtain ⟨hr,hd⟩ := p.reg h.1
  refine ⟨hr, ?_⟩
  rw [p.pressure x K t hw, ← h.2, Deg.pObj, Deg.pObj]
  congr 1
  · rw [p.len_eq]
    exact congrArg (· + t * len (R.mark x a)) hd
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (w i * ·) (p.gap_eq x a (K i))

theorem display (x y a b c)
    (d : W.Display (R.A.bun x) (R.A.bun y) (R.mark x a) (R.mark y b) (R.mark (x ⊞ y) c)) :
    V.Display (S.A.bun x) (S.A.bun y) (S.mark x a) (S.mark y b) (S.mark (x ⊞ y) c) := by
  have e : R.A.Probe S.A (fun x u v => ∃ a, R.mark x a = u ∧ S.mark x a = v) :=
    { top := fun x => ⟨.top,R.top x,S.top x⟩
      bot := fun x => ⟨.bot,R.bot x,S.bot x⟩
      map := by rintro _ _ _ _ _ _ f ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩; exact p.map f
      comap := by rintro _ _ _ _ _ _ f ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩; exact p.comap f
      reg := by rintro _ _ _ ⟨_,rfl,rfl⟩ h; exact (p.reg h).1
      deg := by rintro _ _ _ ⟨_,rfl,rfl⟩ h; exact (p.reg h).2.symm }
  exact e.display ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ ⟨c,rfl,rfl⟩ d

end Pass
end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
