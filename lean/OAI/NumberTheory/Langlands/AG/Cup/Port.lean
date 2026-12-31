module

public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import Mathlib.Order.FixedPoints

/-!
# Lines admitting recursive cuts

Define the **port** subspace of real equivariant Picard classes: those
classes which, on any test with a generic point, lie in the span of port
classes of lines with a nonzero invariant section. We take this as a
coinductive definition, i.e. the greatest fixed point.

For example, a line is in the port if on each test *some* positive
power has a nonzero invariant section. A useful flexibility: if two
divisors with disjoint supports have the same class modulo port,
their classes are actually both in port.

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

namespace Port

abbrev Family (k : Type) [Field k] :=
  (X : Space k) → (G : GD X) → Set G.lineR

/-- Span of classes in `s` from divisors not vanishing at `x`. -/
def fromStrokes (s : Set G.lineR) (x : X.Pt) : Submodule ℝ G.lineR :=
  Submodule.span ℝ {z | z ∈ s ∧ ∃ D : Stroke G, D.cl = z ∧ x ∉ D.zeros}

lemma fromStrokes_mem (D : Stroke G) {s : Set G.lineR} {x}
    (h : D.cl ∈ s) (hx : x ∉ D.zeros) : D.cl ∈ fromStrokes s x :=
  Submodule.subset_span ⟨h,D,rfl,hx⟩

lemma fromStrokes_mono {s t : Set G.lineR} (h : s ⊆ t) (x) :
    fromStrokes s x ≤ fromStrokes t x :=
  Submodule.span_mono (fun _ hz => ⟨h hz.1,hz.2⟩)

def test (s : Family k) (G : GD X) : Submodule ℝ G.lineR where
  carrier := {z | ∀ ⦃Y : Space k⦄ ⦃H : GD Y⦄ ⦃f : Y ⟶ X⦄ (F : Map H G f),
    Charted Y → ∀ y : Y.Pt, Dense ({y} : Set Y.Pt) →
      linePull F z ∈ fromStrokes (s Y H) y}
  zero_mem' _ _ _ F _ _ _ := by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' hz hw _ _ _ F hy y hd := by
    rw [map_add]
    exact Submodule.add_mem _ (hz F hy y hd) (hw F hy y hd)
  smul_mem' r _ hz _ _ _ F hy y hd := by
    rw [map_smul]
    exact Submodule.smul_mem _ r (hz F hy y hd)

def step : Family k →o Family k where
  toFun s _ G := test s G
  monotone' _ _ h _ _ _ hz Y H _ F hy y hd :=
    fromStrokes_mono (h Y H) y (hz F hy y hd)

end Port
open Port

/-- Real class space admitting recursive cuts. -/
def port (G : GD X) : Submodule ℝ G.lineR :=
  test step.gfp G

lemma port_eq (G : GD X) : (port G : Set G.lineR) = step.gfp X G :=
  congrArg (fun s : Family k => s X G) step.map_gfp

lemma mem_port {z : G.lineR} : z ∈ port G ↔
    ∀ ⦃Y : Space k⦄ ⦃H : GD Y⦄ ⦃f : Y ⟶ X⦄ (F : Map H G f),
      Charted Y → ∀ y : Y.Pt, Dense ({y} : Set Y.Pt) →
        linePull F z ∈ fromStrokes (port H) y := by
  simp only [port_eq]
  rfl

lemma port_pull {z : G.lineR} (hz : z ∈ port G) {f : Y ⟶ X}
    (F : Map H G f) : linePull F z ∈ port H := by
  apply mem_port.mpr
  intro _ _ _ A
  rw [← linePull_trans]
  exact mem_port.mp hz _

lemma port_span (G : GD X) (hx : Charted X) (x : X.Pt) (hd : Dense ({x} : Set X.Pt)) :
    port G ≤ fromStrokes (port G) x := by
  intro z hz
  simpa only [linePull_refl] using mem_port.mp hz (refl G) hx x hd

/-- Criterion: on each test we can cut properly after scaling
and adjusting by a port class. -/
lemma mem_port_of_stroke (z : G.lineR)
    (h : ∀ ⦃Y : Space k⦄ ⦃H : GD Y⦄ ⦃f : Y ⟶ X⦄ (F : Map H G f),
      Charted Y → ∀ y : Y.Pt, Dense ({y} : Set Y.Pt) →
      ∃ (D : Stroke H) (r : ℝ), y ∉ D.zeros ∧ r ≠ 0 ∧
        r • linePull F z - D.cl ∈ port H) :
    z ∈ port G := by
  let span {Y : Space k} (H : GD Y) :=
    Submodule.span ℝ {v : H.lineR | ∃ (f : Y ⟶ X) (F : Map H G f), v = linePull F z}
  let S {Y : Space k} (H : GD Y) := port H ⊔ span H
  let s : Family k := fun _ H => S H
  have sub {Y : Space k} (H : GD Y) : port H ≤ S H := le_sup_left
  have mem {Y : Space k} {H : GD Y} {f} (F : Map H G f) : linePull F z ∈ S H :=
    (le_sup_right : span H ≤ S H) (Submodule.subset_span ⟨_,F,rfl⟩)
  suffices hyp : s ≤ step s by
    change z ∈ (port G : Set G.lineR)
    rw [port_eq, ← linePull_refl z]
    exact step.le_gfp hyp X G (mem _)
  intro Y H
  change port H ⊔ span H ≤ test s H
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · intro v hv _ I _ A hi i hd
    exact fromStrokes_mono (sub I) i (mem_port.mp hv A hi i hd)
  · rintro _ ⟨f,F,rfl⟩ Z I _ A hi i hd
    rw [← linePull_trans]
    obtain ⟨D,r,hiD,hr,hdiff⟩ := h (A.trans F) hi i hd
    have hD : D.cl ∈ S I := by
      simpa using (S I).sub_mem ((S I).smul_mem r (mem (A.trans F))) (sub I hdiff)
    have l : port I ≤ fromStrokes (s Z I) i :=
      (port_span I hi i hd).trans (fromStrokes_mono (sub I) _)
    apply (Submodule.smul_mem_iff _ hr).mp
    simpa using Submodule.add_mem _ (l hdiff) (fromStrokes_mem D hD hiD)

lemma mem_port_of_power (L : ELine G)
    (h : ∀ ⦃Y : Space k⦄ ⦃H : GD Y⦄ ⦃f : Y ⟶ X⦄ (F : Map H G f),
      Charted Y → ∀ y : Y.Pt, Dense ({y} : Set Y.Pt) →
      ∃ n : ℕ, 0 < n ∧ ∃ s, ((L.pull F).pow n).sheaf.InvariantSec s ∧ y ∈ s.nonvanishing) :
    RealCoeff.of L.cls ∈ port G := by
  apply mem_port_of_stroke
  intro Y H f F hy y hd
  obtain ⟨n,hn,s,hs,hys⟩ := h F hy y hd
  let D : Stroke H := ⟨_,s,hs⟩
  refine ⟨D, n, D.notMem_zeros.mpr hys, Nat.cast_ne_zero.mpr hn.ne', ?_⟩
  have e : linePull F (RealCoeff.of L.cls) = RealCoeff.of (L.pull F).cls :=
    linePull_tmul F _ _
  change (n:ℝ) • _ - RealCoeff.of ((L.pull F).pow n).cls ∈ _
  rw [e, ELine.cls_pow, natCast_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul, sub_self]
  exact (port H).zero_mem

lemma Stroke.mem_port (D E : Stroke G) (h : D.cl - E.cl ∈ port G)
    (hne : Disjoint D.zeros E.zeros) :
    D.cl ∈ port G := by
  apply mem_port_of_stroke
  intro Y H f F _ y _
  by_cases hy : ptMap f y ∈ D.zeros
  · refine ⟨E.pull F, 1, ?_, one_ne_zero, ?_⟩
    · rw [E.zeros_pull]
      exact Set.disjoint_left.mp hne hy
    · rw [one_smul, E.cl_pull, ← map_sub]
      exact port_pull h F
  · refine ⟨D.pull F, 1, ?_, one_ne_zero, ?_⟩
    · rw [D.zeros_pull]; exact hy
    · rw [one_smul, D.cl_pull, sub_self]; exact (port H).zero_mem

end Cup
end OAI.NumberTheory.Langlands.AG
