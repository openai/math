module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Deliver

/-!
# Sections
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace BSD.P2.Tape
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

theorem sections (F : Level) (X : A.C) [Neutral X] : T.Sections F X := by
  exact K10.Far.deliver T F X

variable {T} {X Y : A.C} [Neutral X] [Neutral Y] {s t : Cut X} {F E : Level}

theorem Core.clear_Γ (hs : T.Core F s) (w : ℝ) : Clear (T.Γ w s) :=
  (T.sections _ X).clear hs.orbit w

theorem Core.size_Γ (hs : T.Core F s) (w : ℝ) :
    size (T.Γ w s) = Hcut s w :=
  (T.sections _ X).size hs.orbit w

theorem Core.passes_iff (hs : T.Core F s) {w} {Z : Cut (T.obj w ⊗ X)} :
    T.Passes F (fun z => T.tr z s) Z ↔ Z ≤ T.Γ w s :=
  (T.sections _ X).passes_iff hs.orbit

theorem Core.size_Γ_inf_kernel (hs : T.Core F s) (w) {m : Profile} (hm : m.Basic) :
    size (T.Γ w s ⊓ H.cylL (T.kernel w m) X) = Hcut s (w - m.mu) :=
  (T.sections _ X).prior_size hs.orbit w hm

theorem Core.Γ_leak (hs : T.Core F s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w z {m p : Profile},
      m.Basic → m.AtLevel F → p.Basic → p.AtLevel F → p.Within F z δ →
      dirDist (T.Γ w s ⊓ H.cylL (T.kernel w m) X)
        (H.cylL (T.kernel w (m + p)) X ⊔ H.cylR _ (T.tr z s)) ≤ p.mu * ε :=
  (T.sections _ X).prior_leak hs.orbit ε hε

theorem Core.Γ_inf (hs : T.Core F s) (ht : T.Core E t) (w) :
    T.Γ w (s ⊓ t) = T.Γ w s ⊓ T.Γ w t := by
  replace hs := hs.mono (le_sup_left (b := E))
  replace ht := ht.mono (le_sup_right (a := F))
  exact (T.sections _ X).inf hs.orbit ht.orbit w

theorem Core.Γ_mono (hs : T.Core F s) (ht : T.Core E t) (h : s ≤ t) (w) :
    T.Γ w s ≤ T.Γ w t := by
  rw [← inf_eq_left, ← hs.Γ_inf ht, inf_eq_left.mpr h]

theorem Core.Γ_cylL (hs : T.Core F s) (w) (Y : A.C) [Neutral Y] :
    T.Γ w (H.cylL s Y) = pushCut (α_ _ _ _).hom (H.cylL (T.Γ w s) Y) :=
  (T.sections _ X).cyl hs.orbit w Y

theorem Core.Γ_pull (hs : T.Core F s) (w) (u : Y ⟶ X) :
    T.Γ w (pullCut u s) = pullCut (_ ◁ u) (T.Γ w s) :=
  (T.sections _ X).pull u hs.orbit w

theorem Core.pull_Γ (hs : T.Core F s) {w v} (u : T.obj w ⟶ T.obj v)
    (hu : ∀ {p : Profile}, p.Basic → p.AtLevel F → pullCut u (T.kernel v p) = T.kernel w p) :
    pullCut (u ▷ X) (T.Γ v s) = T.Γ w s :=
  (T.sections _ X).pull_tape hs.orbit u hu

theorem Core.pull_incl_Γ (hs : T.Core F s) {w v} {P : Pole}
    (hP : 0 ≤ P) (ha : P.IsPin) (hv : v = w + P.width) :
    pullCut (T.incl w v P ▷ X) (T.Γ v s) = T.Γ w s :=
  hs.pull_Γ _ fun hp _ => T.pull_incl_kernel hP ha hv hp.nonneg

theorem Core.pull_radix_Γ (hs : T.Core F s) {w v} (r : Nat.Primes) (h : w ≤ v) :
    pullCut (T.radix r w v ▷ X) (T.Γ v s) = T.Γ w s :=
  hs.pull_Γ _ fun hp _ => T.pull_radix_kernel r h hp.nonneg

variable (T)

theorem Γ_of_clear (hs : Clear s) (w) : T.Γ w s = cylR _ s :=
  (T.sections Classical.ofNonempty X).of_clear hs w

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
