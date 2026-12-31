module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
public import OAI.NumberTheory.Langlands.MP

/-!
# Charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Syntax for a residual packet: the integer-width parent packet cut at
a multi-profile (not required to have positive residual width). -/
@[ext]
structure Chart (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] where
  pack : Pack
  base : MP G ι

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

def Pack.chart (p : Pack) : Chart G ι := ⟨p, 0⟩

@[simp] theorem Pack.pack_chart (p : Pack) : (p.chart : Chart G ι).pack = p := rfl
@[simp] theorem Pack.base_chart (p : Pack) : (p.chart : Chart G ι).base = 0 := rfl

namespace Chart

open Langlands

instance : Inhabited (Chart G ι) := ⟨Pack.chart default⟩

variable (P : Chart G ι) (f h : MP G ι) (g : Sym) {κ : Type} (σ : ι → κ)

def wire : Wire := P.pack.wire
def cut : Chart G ι := ⟨P.pack, P.base + f⟩
def reindex : Chart G κ := ⟨P.pack, P.base.mapDomain σ⟩

@[simp] theorem wire_chart (p : Pack) : (p.chart : Chart G ι).wire = p.wire := rfl
@[simp] theorem pack_cut : (P.cut f).pack = P.pack := rfl
@[simp] theorem wire_cut : (P.cut f).wire = P.wire := rfl
@[simp] theorem base_cut : (P.cut f).base = P.base + f := rfl
@[simp] theorem cut_zero : P.cut 0 = P := Chart.ext rfl (add_zero _)
theorem cut_cut : (P.cut f).cut h = P.cut (f + h) := Chart.ext rfl (add_assoc ..)

@[simp] theorem chart_cut : P.pack.chart.cut P.base = P := Chart.ext rfl (zero_add _)
@[simp] theorem pack_reindex : (P.reindex σ).pack = P.pack := rfl
@[simp] theorem wire_reindex : (P.reindex σ).wire = P.wire := rfl
@[simp] theorem base_reindex : (P.reindex σ).base = P.base.mapDomain σ := rfl

instance : MulAction Sym (Chart G ι) where
  smul g p := ⟨g • p.pack, p.base⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem pack_smul : (g • P).pack = g • P.pack := rfl
@[simp] theorem wire_smul : (g • P).wire = g • P.wire := rfl
@[simp] theorem base_smul : (g • P).base = P.base := rfl
theorem smul_chart (p : Pack) : g • (p.chart : Chart G ι) = (g • p).chart := rfl
theorem smul_cut : g • P.cut f = (g • P).cut f := rfl
theorem smul_reindex : g • P.reindex σ = (g • P).reindex σ := rfl

theorem supports : Supports {P.wire} P := by
  intro g hg
  exact Chart.ext (P.pack.supports g hg) rfl

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Residual width, can be negative. -/
def width : ℝ := P.pack.size - P.base.mass

@[simp] theorem width_smul : (g • P).width = P.width := rfl

end Chart

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
