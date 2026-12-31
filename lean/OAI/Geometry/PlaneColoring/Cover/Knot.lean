module

public import OAI.Geometry.PlaneColoring.ClosedCircularArc
public import OAI.Geometry.PlaneColoring.Cover.Crown
import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Knot definitions

`Knot` is a narrow arc at a crown. Its neighbors `nbr false` and `nbr true` are
knots at the start and end, respectively. In this file all definitions are
intrinsic to a cover (no auxiliary samples or choices of orientation).
Here and through the subsequent argument angles increase positively, so
for instance the sector-order chain rules refer to that orientation.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover
variable (H : Cover)

/-- One of the two endpoints tests for a wide diagonal (the noncrown case). -/
def WideWitness (x y : ℂ) (d : Palette) : Prop :=
  ¬H.Crown y ∧ H.Live y d ∧
    ∃ t : ℝ, x + ray t = y ∧ ¬(∀ᶠ s in 𝓝 t, d ⊆ H.M (x + ray s))

/-- The other test (the crown case), using absence of heat at either offset. -/
def ColdWitness (x y : ℂ) (d : Palette) : Prop :=
  H.Crown y ∧ H.Blocker y d ∧
    ∃ t : ℝ, x + ray t = y ∧
      ∀ s : ℝ, s = t+1 ∨ s = t-1 → ∀ p, H.Blocker x p →
        Disjoint p (H.M y) → ¬(∃ᶠ u in 𝓝 s, H.Reading x u p)

def WideTest (x : ℂ) (d : Palette) : Prop :=
  ∃ y, H.WideWitness x y d ∨ H.ColdWitness x y d

/-- Wide, narrow and outside pairs, defined everywhere (the first two intended at crowns). -/
def wide (x : ℂ) : Palette :=
  Classical.epsilon fun d => H.Blocker x d ∧ H.WideTest x d
def narrow (x : ℂ) : Palette := H.M x \ H.wide x
def outside (x : ℂ) : Palette := (H.M x)ᶜ

/-- A live subset; at a crown, we additionally allow any subset
not containing both wide colors. -/
def Legal (x : ℂ) (p : Palette) : Prop :=
  H.Live x p ∨ (H.Crown x ∧ p ⊆ H.M x ∧ ¬H.wide x ⊆ p)

lemma Legal.restrict {H : Cover} {x : ℂ} {p q : Palette}
    (h : H.Legal x p) (ss : q ⊆ p) : H.Legal x q :=
  h.imp (fun hl => hl.mono ss)
    fun hh => ⟨hh.1, ss.trans hh.2.1, fun w => hh.2.2 (w.trans ss)⟩

structure CTie (x y : ℂ) : Prop where
  leftC : H.Crown x
  rightC : H.Crown y
  dist_eq : dist x y = 1

structure NTie (x y : ℂ) : Prop extends H.CTie x y where
  left_sub : H.narrow x ⊆ H.M y
  right_sub : H.narrow y ⊆ H.M x

structure WTie (x y : ℂ) : Prop extends H.CTie x y where
  left_sub : H.wide x ⊆ H.M y
  right_sub : H.wide y ⊆ H.M x
  card : (H.M x ∩ H.M y).card = 3

structure Shaft (x y : ℂ) : Prop extends H.CTie x y where
  match_eq : H.narrow x = H.wide y

/-- Remaining ties (quiet). -/
structure QTie (x y : ℂ) : Prop extends H.CTie x y where
  left_n : ¬H.narrow x ⊆ H.M y
  left_w : ¬H.wide x ⊆ H.M y
  right_n : ¬H.narrow y ⊆ H.M x
  right_w : ¬H.wide y ⊆ H.M x

def NPos (x y : ℂ) : Prop :=
  ∃ a ∈ H.narrow x ∩ H.narrow y, H.Near x y a

def WPos (x y : ℂ) : Prop :=
  ∃ a ∈ H.wide x ∩ H.wide y, H.Near x y a

/-- A knot is an arc in both narrow colors whose two tips are crowns. Distinct knots may have the
same base point. -/
@[ext]
structure Knot where
  x : ℂ
  arc : ShortArc
  crown : H.Crown x
  covers : ∀ ⦃y⦄, y ∈ arc.trace x → H.narrow x ⊆ H.M y
  tips : ∀ b, H.Crown (arc.tip x b)

def Double (x : ℂ) : Prop :=
  ∃ k l : H.Knot, k.x = x ∧ l.x = x ∧ k ≠ l

namespace Knot

variable {H} (k : H.Knot)

abbrev trace : Set ℂ := k.arc.trace k.x

lemma trace_infinite : k.trace.Infinite :=
  (Set.Icc_infinite k.arc.lt).image (k.arc.injOn_ray k.x)
abbrev body : Set ℂ := k.arc.body k.x
abbrev tip (b : Bool) : ℂ := k.arc.tip k.x b
abbrev P : Palette := H.narrow k.x
abbrev R : Palette := H.wide k.x
abbrev J : Palette := H.outside k.x
abbrev M : Palette := H.M k.x

/-- Every color in the narrow palette occurs along the whole trace. -/
lemma trace_subset_color {l : H.Knot} {a : Color} (ha : a ∈ l.P) : l.trace ⊆ H a :=
  fun _ hx => H.mem_M.mp (l.covers hx ha)

def Adj (l : H.Knot) : Prop :=
  (∃ b, l.x = k.tip b) ∧ ∃ b, k.x = l.tip b

def nbr (b : Bool) : H.Knot :=
  letI : Nonempty H.Knot := ⟨k⟩
  Classical.epsilon fun l => k.Adj l ∧ l.x = k.tip b

variable {k} {l : H.Knot}

theorem Adj.symm (h : k.Adj l) : l.Adj k := ⟨h.2,h.1⟩

theorem Adj.mem (h : k.Adj l) : l.x ∈ k.trace := by
  obtain ⟨b,eq⟩ := h.1
  rw [eq]
  exact k.arc.tip_mem _ _

theorem Adj.dist_eq (h : k.Adj l) : dist k.x l.x = 1 :=
  k.arc.dist_mem h.mem

theorem Adj.ntie (h : k.Adj l) : H.NTie k.x l.x :=
  ⟨⟨k.crown, l.crown, h.dist_eq⟩, k.covers h.mem, l.covers h.symm.mem⟩

theorem not_adj_self (k : H.Knot) : ¬k.Adj k := by
  intro h
  simpa using h.dist_eq

theorem Adj.ne (h : k.Adj l) : k ≠ l := by
  rintro rfl
  exact k.not_adj_self h

end Knot

variable {H} {x y : ℂ}

theorem CTie.symm (h : H.CTie x y) : H.CTie y x :=
  ⟨h.rightC, h.leftC, (dist_comm _ _).trans h.dist_eq⟩
theorem NTie.symm (h : H.NTie x y) : H.NTie y x :=
  ⟨h.toCTie.symm, h.right_sub, h.left_sub⟩
theorem WTie.symm (h : H.WTie x y) : H.WTie y x :=
  ⟨h.toCTie.symm, h.right_sub, h.left_sub, by rw [Finset.inter_comm]; exact h.card⟩
theorem QTie.symm (h : H.QTie x y) : H.QTie y x :=
  ⟨h.toCTie.symm, h.right_n, h.right_w, h.left_n, h.left_w⟩

end OAI.Geometry.PlaneColoring.Cover
