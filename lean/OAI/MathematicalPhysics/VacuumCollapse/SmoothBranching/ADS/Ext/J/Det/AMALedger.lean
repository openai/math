module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMARelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMABlocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave

/-!
# The action ledger

Integrated and pointwise identities behind the interaction
calculation. In particular we can use the gauge Ward identities
right on formal series assembled from hard participants; this is
useful both for plane calculations and for a Ward-adjusted
measurement on the **actual** fields.

* `Content` results: character, symmetry and support.
* `LedgerTheory`: also Euler and Ward. `GaugeTheory`: more
  consequences in low degrees e.g. for the bond calculation.
* The cubic coupling at three balanced legs can itself be
  computed in a combat (or by a leaf-only action).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] {σ : Type} [Finite σ]

/-! ## Labeled inputs -/

/-- A computation with labels. -/
structure Pages (G : Rest) (l : σ → Label) (g : Series σ MF) (lam : Series σ KC) : Prop where
  head : g 0 = G.gc
  wears (m) : Wear (MI.weight l m) (g m)
  params (m) : lam m ≠ 0 → Neutral (MI.weight l m)

/-- Bounded support at degrees involving a particular letter. -/
def Bound (b : σ) (g : Series σ MF) (lam : Series σ KC) : Prop :=
  ∀ m, 0 < m b → Short (g m) ∧ lam m = 0

structure Content (G : Rest) (l : σ → Label) (g : Series σ MF) (lam : Series σ KC) : Prop where
  scrap (m) : Wear (MI.weight l m) (G.scrap lam g m)
  reg (m) : Reg (G.paper lam g m)

  flo (m) : Flo (MI.weight l m) (G.paper lam g m)
  short {b} : Bound b g lam → ∀ {m}, 0 < m b →
    Short (G.scrap lam g m) ∧ Short (G.paper lam g m)

/-! ## Gauge Ward

For the difference of two series at marked orders. Unmarked
coefficients agree. In the marked difference, we arrange a
variation Lie plus scale, varying even the cosmological constant
with the appropriate scaling.
-/

def divProduct (Z : Wind) (f : K4 → KC) : K4 → KC :=
  fun X => ∑ i, Cal.D i (fun Y => f Y * Z Y i) X

structure Dressed (G : Rest) (g : Series σ MF) : Prop where
  head : g 0 = G.gc
  reg (m) : Reg (g m)
  sym (m) : SymF (g m)

/-- Ward result, with `δ = χ * G.lam`. -/
structure Ward (G : Rest) (v w : Duel σ) (Z : Wind) (χ δ : KC) : Prop where
  scrap (m : Code σ) (hm : m none = 0) :
    G.hit v (m+mark) - G.scrap (rates G δ) w (m+mark) =
      EE.Spot.lieDen Z (G.hit v m)
  paper (m : Code σ) (hm : m none = 0) :
    G.bill v (m+mark) - G.paper (rates G δ) w (m+mark) =
      divProduct Z (G.bill v m) + χ • G.bill v m

class LedgerTheory : Prop where
  content [Zoom] {σ : Type} [Finite σ] {G : Rest} (hG : G.Valid)
    {l : σ → Label} {g lam} : Pages G l g lam → Content G l g lam
  L_zero [Zoom] {G : Rest} (hG : G.Valid) : G.L 0 = 0
  action [Zoom] {G : Rest} (hG : G.Valid) : ActionRule G

  ward [Zoom] {σ : Type} [Finite σ] {G : Rest} (hG : G.Valid)
    {v w : Duel σ} (hv : Dressed G v) (hw : Dressed G w)
    {Z : Wind} (hZ : Reg Z) {χ : KC}
    (base : ∀ m : Code σ, m none = 0 → v m = w m)
    (marked : ∀ m : Code σ, m none = 0 →
      v (m+mark) - w (m+mark) = EE.Spot.lieCov Z (v m) + χ • v m) :
    Ward G v w Z χ (χ * G.lam)

/-! ## Gauge consequences -/

def Lie (Z : Wind) (χ : KC) (u : MF) : MF :=
  EE.Spot.lieCov Z u + χ • u

/-- Pairing density as a field. -/
def pairing (u v : MF) : K4 → KC :=
  fun X => EE.pair (u X) (v X)

/-- Derivative in U vanishes. -/
def Horizontal (Z : Wind) : Prop :=
  ∀ i X, Cal.D 1 (fun Y => Z Y i) X = 0

structure LieRules (Z : Wind) : Prop where
  dual {u v : MF} (hu : Reg u) (hv : Reg v) :
    pairing (EE.Spot.lieCov Z u) v + pairing u (EE.Spot.lieDen Z v) =
      divProduct Z (pairing u v)
  light (hz : Horizontal Z) {u : MF} (hu : Reg u) (hl : Light u) :
    Light (EE.Spot.lieCov Z u)
  null (hz : Horizontal Z) {u : MF} (hu : Reg u) (he : keepOff 1 u = 0) :
    keepOff 1 (EE.Spot.lieDen Z u) = 0

  wear {l} (hz : Flo l Z) {m u} (hu : Wear m u) :
    Wear (l+m) (EE.Spot.lieCov Z u)

structure GaugeRules (G : Rest) (Z : Wind) : Prop where
  first (χ : KC) (h : χ * G.lam = 0) {u : MF} (hu : Reg u) (su : SymF u) :
    G.L (Lie Z χ u) + G.D2 (Lie Z χ G.gc) u = EE.Spot.lieDen Z (G.L u)
  killing (hK : EE.Spot.lieCov Z G.gc = 0)
    {u v : MF} (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) :
    G.D2 (EE.Spot.lieCov Z u) v + G.D2 u (EE.Spot.lieCov Z v) =
      EE.Spot.lieDen Z (G.D2 u v)

class GaugeTheory : Prop where
  lie [Zoom] {Z : Wind} : Reg Z → LieRules Z
  gauge [Zoom] {G : Rest} (hG : G.Valid) {Z : Wind} (hz : Reg Z) : GaugeRules G Z

/-! ## Utilities -/

theorem neutral_iff {l : Label} : Neutral l ↔ l.Syn 0 := by simp [Label.Syn, Neutral]

namespace Wear

variable {l m : Label} {u v : MF}

theorem syn (h : Wear l u) (e : l.Syn m) : Wear m u :=
  ⟨h.reg, h.flo.syn e, h.sym⟩

theorem zero : Wear l 0 := ⟨.zero, .zero, .zero⟩

theorem add (h : Wear l u) (k : Wear l v) : Wear l (u+v) :=
  ⟨h.reg.add k.reg, h.flo.add k.flo, h.sym.add k.sym⟩

theorem sub (h : Wear l u) (k : Wear l v) : Wear l (u-v) :=
  ⟨h.reg.sub k.reg, h.flo.sub k.flo, h.sym.sub k.sym⟩

theorem smul (h : Wear l u) (c : KC) : Wear l (c • u) :=
  ⟨h.reg.const_smul c, h.flo.const_smul c, h.sym.const_smul c⟩

theorem neg (h : Wear l u) : Wear l (-u) := by simpa using zero.sub h

end Wear

theorem pairRules : PairRules where
  off h v := (h.couple_keepOff_right v).symm
  zero := couple_zero_right
  symm := couple_comm
  smul _ _ := couple_smul_right _ _
  bar_profile := Profile.bar

theorem flush_pair (head H : MF) (u : σ → Slip) (i j : σ) :
    flush head H u (leg i + leg j) = 0 := by
  apply flush_other
  · simp [leg]
  · intro e
    have := congrArg MI.size e
    simp [leg, mark] at this
  · intro k e
    have := congrArg MI.size e
    simp [leg] at this
  · classical
    intro k e
    have := congrFun e none
    simp [leg, mark, MI.basis_apply] at this

theorem flush_hit_pair [LedgerTheory] {G : Rest} (hG : G.Valid) (H : MF) (u : σ → Slip)
    {i j : σ} (hne : i ≠ j) :
    G.hit (flush G.gc H u) (leg i + leg j) = G.D2 (u i).1 (u j).1 := by
  rw [hG.hit_pair (flush_zero ..) (by simpa), flush_pair, LedgerTheory.L_zero hG, zero_add,
      flush_leg, flush_leg]

/-! ## Cyclic symmetry -/

namespace Third

omit [Zoom] in
theorem sum_leg : leg 0 + leg 1 + leg 2 = (war : Code (Fin 3)) := by
  classical
  apply funext; rintro (_ | i)
  · simp [leg, war, MI.basis_apply]
  · fin_cases i <;> simp [leg, war, MI.basis_apply]

variable [LedgerTheory] {G : Rest} (hG : G.Valid)
include hG

/-- Evaluate the unmarked action for a product of three fields. -/
theorem flush_trio {l m n : Label} {u v w : Slip} (H : MF)
    (hu : Wear l u.1) (hv : Wear m v.1) (hw : Wear n w.1)
    (hs : Short u.1 ∨ Short v.1 ∨ Short w.1)
    (hb : Neutral (l+m+n)) :
    pave (G.bill (flush G.gc H ![u,v,w]) war) = G.trio u.1 v.1 w.1 ∧
      G.trio u.1 v.1 w.1 = G.trio v.1 w.1 u.1 := by
  let ls : Option (Fin 3) → Label := Option.elim' 0 ![l,m,n]
  let z := ![u,v,w]
  let z' : Fin 3 → Slip := fun i => ((z i).1, 0)
  have E := flush_open (LedgerTheory.action hG) pairRules
    (l := ls) (u := z') Wear.zero ?_ (fun _ => Wear.zero) ?_
  have hn : Neutral (MI.weight ls war) := by
    rw [← sum_leg, MI.weight_add, MI.weight_add, MI.weight_basis, MI.weight_basis,
      MI.weight_basis]
    exact hb
  have a : pave (G.bill (flush G.gc 0 z') war) = G.trio u.1 v.1 w.1 := by
    rw [(E 2).1 hn, ← sum_leg, add_tsub_cancel_right, flush_hit_pair hG _ _ (by decide)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [G.bill_congr ?_, a]
    classical
    intro I hI
    have hm : I ≠ mark := by
      rintro rfl
      simpa [mark] using Code.none_eq_zero hI
    have hm' : ∀ i, I ≠ leg i + mark := by
      intro i; rintro rfl
      simpa [leg, mark, MI.basis_apply] using Code.none_eq_zero hI
    simp [flush, hm, hm', z', z]
  · rw [← a, (E 0).1 hn, ← sum_leg, add_assoc, add_tsub_cancel_left,
      flush_hit_pair hG _ _ (by decide)]
    rfl
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · rcases hs with s|s|s
    · exact ⟨0, s, .zero⟩
    · exact ⟨1, s, .zero⟩
    · exact ⟨2, s, .zero⟩

end Third

omit [Zoom] in
theorem combatTheory [LedgerTheory] : CombatTheory where
  action := LedgerTheory.action
  pair := pairRules
  trio {_ _} hG {_ _ _ u v w} hu hv hw hb hs :=
    (Third.flush_trio (u := (u,0)) (v := (v,0)) (w := (w,0)) hG 0 hu hv hw hs hb).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.combatTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
