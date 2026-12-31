module

public import OAI.NumberTheory.Langlands.ED.Diagram.Summand
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClosedSplit

/-!
# Elliptic projector algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}


section
variable {C : Ac} {A B : Diagram d C} {D : Set (Width d)}

theorem Natural.zero : A.Natural B D (fun _ => 0) := by intros _ _ _ _ _; simp

theorem Natural.add {f g} (h : A.Natural B D f) (k : A.Natural B D g) :
    A.Natural B D (fun W => f W + g W) := by
  intro W V w v a
  rw [Mor.seq_add, Mor.add_seq, h w v, k w v]

theorem Natural.sub {f g} (h : A.Natural B D f) (k : A.Natural B D g) :
    A.Natural B D (fun W => f W - g W) := by
  intro W V w v a
  rw [Mor.seq_sub, Mor.sub_seq, h w v, k w v]

end

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}

theorem Determined.ext_gen (dA : A.Determined)
    {f g} (h : A.Natural A Set.univ f) (k : A.Natural A Set.univ g)
    (eq : R.gen.map (f 0) = R.gen.map (g 0)) :
    f = g := dA h k (R.faithful_gen eq)

theorem Projects.gen {f} (h : A.Projects m E f) (hE : MeasurableSet E) :
    R.gen.map (f 0) = m.proj E := by
  apply (Arith.gen_idem.mpr (h.idem 0)).ext (m.proj_idem E)
  · rw [h.range, m.proj_range]
  · rw [h.ker, m.proj_ker hE]

theorem Paints.gen_proj (h : A.Paints m) (hE : MeasurableSet E) :
    R.gen.map (A.proj m E 0) = m.proj E :=
  (h.projects hE).gen hE

theorem Projects.of_gen (dA : A.Determined) (hE : MeasurableSet E)
    {f} (nat : A.Natural A Set.univ f)
    (eq : R.gen.map (f 0) = m.proj E) :
    A.Projects m E f where
  nat := nat
  idem W := by
    refine congrFun (dA.ext_gen (nat.seq nat) nat ?_) W
    rw [R.gen.map_seq, eq, m.proj_idem]
  range := by rw [eq, m.proj_range]
  ker := by rw [eq, m.proj_ker hE]

namespace Paints

variable (h : A.Paints m) (dA : A.Determined)
include h dA

/-- Identify a projector by naturality and its single generic component at the origin. -/
theorem proj_eq (hE : MeasurableSet E) {f} (nat : A.Natural A Set.univ f)
    (eq : R.gen.map (f 0) = m.proj E) (W) :
    A.proj m E W = f W :=
  congrFun (dA.ext_gen (nat_proj _ _) nat ((h.gen_proj hE).trans eq.symm)) W

theorem proj_empty (W) : A.proj m ∅ W = 0 :=
  h.proj_eq dA .empty .zero (by simp [Meter.proj_empty]) W

theorem proj_univ (W) : A.proj m Set.univ W = aid _ :=
  h.proj_eq dA .univ .aid (by simp [Meter.proj_univ]) W

theorem proj_compl (hE : MeasurableSet E) (W) :
    A.proj m Eᶜ W = aid _ - A.proj m E W :=
  h.proj_eq dA hE.compl (.sub .aid (nat_proj m E))
    (by rw [AF.map_sub, AF.map_aid, h.gen_proj hE, m.proj_compl hE]) W

theorem proj_inter (hE : MeasurableSet E) (hF : MeasurableSet F) (W) :
    A.proj m (E ∩ F) W = A.proj m E W ≫ₐ A.proj m F W :=
  h.proj_eq dA (hE.inter hF) (.seq (nat_proj m E) (nat_proj m F))
    (by rw [AF.map_seq, h.gen_proj hE, h.gen_proj hF, m.proj_inter hE hF]) W

theorem proj_union (hE : MeasurableSet E) (hF : MeasurableSet F)
    (disj : Disjoint E F) (W) :
    A.proj m (E ∪ F) W = A.proj m E W + A.proj m F W :=
  h.proj_eq dA (hE.union hF) (.add (nat_proj m E) (nat_proj m F))
    (by rw [AF.map_add, h.gen_proj hE, h.gen_proj hF, m.proj_union hE hF,
      Set.disjoint_iff_inter_eq_empty.mp disj, Meter.proj_empty, sub_zero]) W

omit dA in
theorem map {f : S → T} (hf : Measurable f) : A.Paints (m.map f hf) := by
  intro X hX
  obtain ⟨p,k⟩ := h _ (hf hX)
  exact ⟨p,k.nat,k.idem,by rw [k.range,m.cell_map hX],
    by rw [k.ker,m.cell_map hX.compl]; rfl⟩

theorem proj_map {f : S → T} (hf : Measurable f) {X} (hX : MeasurableSet X) (W) :
    A.proj (m.map f hf) X W = A.proj m (f ⁻¹' X) W :=
  (h.map hf).proj_eq dA hX (nat_proj _ _) (by rw [h.gen_proj (hf hX), m.proj_map hf hX]) W

end Paints

end OAI.NumberTheory.Langlands.ED.Diagram
