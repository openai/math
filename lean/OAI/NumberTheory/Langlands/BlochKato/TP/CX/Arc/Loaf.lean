module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PowOp

/-!
# A section-length estimate for slots with a small extra pin cut

The extra pin plus a tree resolves all axes involved; thus pins
are measured at cost at most proportional to their width,
uniformly in the depth at that same axis.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio
open scoped DC
open Twist

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

/-- Length of sections in a pinned slot at most stage factor times price width. -/
def Slice (F : Fabric E.R (Paint K)) (k : Set (Paint K)) (x : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ r q : Pin, 0 ≤ q →
    E.length ((F.slot (insert (tack K x q) k) (tack K x r)).H 0)
      ≤ C * ENNReal.ofReal (Pin.width q)

def Loaf (F : Fabric E.R (Paint K)) : Prop :=
  ∃ (t : Bed (Pole K) (Seam K) ℝ) (c : Finset ℕ → ℝ), (∀ s, t.mass s = s.mass) ∧
    ∀ ⦃U x⦄, x ∈ U → ∀ ⦃l : Route _ _⦄, l.Legal (shortRoad K) → l.used ⊆ U → l.pay = U.erase x →
      Slice F l.cuts x (ENNReal.ofReal (c U * l.fee t))

theorem loaf_primed {A : Stage K} (h : A.Primed) (L : Coef) :
    Loaf (A.F L) := by
  refine ⟨A.bed,A.k L,fun _ => rfl,?_⟩
  intro U x hx l hl used pay
  let C := A.k L U * l.fee A.bed
  intro r q hq
  let l' := l.append (.cons (.tag x (Pole.pin K q)) .nil)
  have hl' : l'.Legal (shortRoad K) :=
    hl.append (by simp [hq]) (by simp [pay])

  have pay' : l'.pay = U := by
    simpa [l',pay] using Finset.insert_erase hx
  have all : l'.pay = l'.used := Finset.Subset.antisymm l'.pay_sub_used (by
    simpa [pay',l'] using Finset.insert_subset hx used)
  have cuts : l'.cuts = insert (tack K x q) l.cuts := by simp [l',tack_eq]
  let d := tack K x r
  have hd : d.axes ⊆ l'.pay := by
    rw [pay', axes_subset]
    exact ⟨fun i hi => Finsupp.single_eq_of_ne (show i ≠ x by rintro rfl; contradiction), fun _ _ => rfl⟩
  have hf := hl'.forest
  have fin := h.perfect L hf.finite ((h.loom L).reg hf) d
  have pureZ := (h.boost L).pure_full rfl hl' all (fun i => (h.pos i).le) (h.loom L).ok hd
  have inv := (h.invoice L).full (h.loom L).ok hl' all hd
  rw [DC.euler_of_single 0 pureZ, pay'] at inv
  have eq : (((A.F L).slot l'.cuts d).betti 0).toReal = C * Pin.width q := by
    simpa [C,l',mul_assoc] using inv
  rw [← cuts]
  change ((A.F L).slot l'.cuts d).betti 0 ≤ _
  rw [← ENNReal.ofReal_toReal (fin.finite 0), eq,
    ENNReal.ofReal_mul' (Pin.width_nonneg hq)]


theorem Loaf.pow {F : Fabric E.R (Paint K)} (h : Loaf F)
    (I : Type) [Fintype I] : Loaf (F.pow I) := by
  obtain ⟨t,c,m,l⟩ := h
  refine ⟨t,fun U => Fintype.card I * c U, m,?_⟩
  intro U x hx ll hl used pay
  rw [mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have hb := l hx hl used pay
  intro r q hq
  rw [E.length_equiv ((F.powSpokes I).slotH ..), E.length_pi, mul_assoc]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun (_ : I) _ => hb r q hq)

variable {F : Fabric E.R (Paint K)}

theorem Loaf.slice (h : Loaf F) {U k} (tr : LoomTree (shortRoad K) U k)
    {x} (hx : x ∈ U) : ∃ C, C ≠ ∞ ∧ Slice F k x C := by
  obtain ⟨_,_,_,f⟩ := h
  obtain ⟨l,hl,rfl,used,pay⟩ := tr.root hx
  exact ⟨_, ENNReal.ofReal_ne_top,f hx hl used pay⟩

theorem Loaf.leaf (h : Loaf F) {x y : ℕ} (ne : x ≠ y) :
    ∃ c : ℝ, ∀ a, 0 ≤ a → shortRoad K x y a →
      Slice F {seam x y a} y (ENNReal.ofReal (c * a.mass)) := by
  obtain ⟨_,c,m,f⟩ := h
  refine ⟨c {x,y},?_⟩
  intro a ha road
  have hy : y ∈ ({x,y} : Finset ℕ) := by simp
  have k := f hy (l := .cons (.edge x y a) .nil)
    (by simp [ne,ha,road]) (by simp) (by ext; simp; grind)
  simpa [m] using k


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
