module

public import OAI.Geometry.Langlands.EF.Page
public import OAI.Geometry.Langlands.EF.TagDefs
public import OAI.Geometry.Langlands.EF.XorCore
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assembly contract

Provides workers with rail pins and an outer connecting shell, able to
reconstitute Page tensors by simple setting tensors.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly

variable (s : Scale) (k : ℕ) (α β : Type)

/-- External rail pins (per lane). -/
abbrev Rail := (Fin k × Bool) → BitVec (s.e / s.H)

abbrev Setting := BitVec (s.tiny 10 / s.H)

abbrev Workers := s.Lane × s.Core

/-- `β` non-rail worker pins. -/
abbrev In := ((Fin k × Bool) → BitVec s.r) × β

/-- Position-wise dependence (only rail-to-rail within-axis). -/
structure Test where
  rail : (Fin k × Bool) → (s.Lane → BitVec (s.e / s.H)) → Workers s → BitVec s.r
  side : Workers s → β
  mask : (Fin k × Bool) → (s.Lane → BitVec (s.e / s.H)) → Prop

section Test
variable {s k β}

def Test.args (t : Test s k β) (r : s.Lane → Rail s k) (w : Workers s) : In s k β :=
  (fun i => t.rail i (fun l => r l i) w, t.side w)

def Test.active (t : Test s k β) (r : s.Lane → Rail s k) : Prop :=
  ∀ i, t.mask i (fun l => r l i)

end Test

/-- A worker and the outer kernel connecting all workers to the exterior. -/
structure Kit [Bits α] [Bits β] where
  small : width β ≤ s.r * s.t
  R : In s k β → ℤ
  tags : HasTag s.h s.h (s.r * s.t^4) (s.r * s.t^4) R
  link : (s.Lane → Setting s) → (s.Lane → Rail s k × α) → (Workers s → In s k β) → ℤ
  xv : XV (s.e * s.t^8 / s.H) (fun x :
        s.Lane → Setting s × (Rail s k × α) × (s.Core → In s k β) =>
      link (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i.1).2.2 i.2))

namespace Kit

variable {s k α β} [Bits α] [Bits β]

def eval (w : Kit s k α β) (a : s.Lane → Setting s) (z : s.Lane → Rail s k × α) : ℤ :=
  ∑ᶠ y, w.link a z y * ∏ᶠ i, w.R (y i)

open scoped Classical in
/-- At this setting, fixing all exterior payload, shell is a short sum of axis-local tests. -/
def Legal (w : Kit s k α β) (m : ℕ) (a : s.Lane → Setting s) : Prop :=
  ∀ p : s.Lane → α,
    ∃ (ι : Type) (_ : Finite ι) (_ : Nat.card ι ≤ 2^(s.e / 2^m)) (t : ι → Test s k β),
      ∀ r : s.Lane → Rail s k, ∀ y,
        w.link a (fun l => (r l, p l)) y =
          ∑ᶠ i, if (t i).active r ∧ y = (t i).args r then 1 else 0

open scoped Classical in
structure Good (w : Kit s k α β) (layout : Page.Layout s (Rail s k × α))
    (m : ℕ) : Prop where
  identity : ∃ a, w.Legal m a ∧ ∀ z, w.eval a z =
    if (∀ i l, (z l).1 (i,false) = (z l).1 (i,true)) then 1 else 0
  simulation (d : Page.Dict s) :
    ∃ f, TC (s.tiny 8) f ∧ ∀ g : Page.Desc s,
      g.Valid layout.count (s.e / 2^(m+8)) →
        w.Legal m (f g) ∧ ∀ z, w.eval (f g) z = layout.eval d g z

end Kit

def At (m : ℕ) : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.tiny 3 / s.H → s.T^20 ∣ width α →
  ∀ layout : Page.Layout s (Rail s k × α),
    ∃ (β : Type) (_ : Bits β) (w : Kit s k α β), w.Good layout m

open Filter

def Claim : Prop :=
  ∀ (k L m : ℕ), 1 ≤ k → 100 ≤ L → ∀ᶠ n in atTop, At ⟨L, n⟩ k m

end OAI.Geometry.Langlands.EF.Assembly
