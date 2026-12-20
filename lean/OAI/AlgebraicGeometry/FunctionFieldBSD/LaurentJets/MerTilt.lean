module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerAlgebra
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt

/-!
# Functoriality of meromorphic expansion for tilts and thinning
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme Jet

variable {q m : ℕ}

omit [IsAlgClosed k] in
lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Jet.inflate_one {S : Type} (h : m ≤ 1*n) :
    (inflate (k := k) (S := S) 1 h) = Jet.cut (by simpa using h) := by
  apply AlgHom.ext
  intro z
  refine ext_box fun i j hp ↦ ?_
  rw [cf_inflate _ _ hp, cf_cut _ hp]
  simp

namespace Tilt

variable {P} (T : P.Tilt q)

section
omit [IsAlgClosed k]

lemma xR0_map (h : m ≤ q*n) : (T.onD h).r0 (P.xR0 n) = P.xR0 m ^ q := by
  rw [xR0, Scheme.Hom.r0_rawR0, T.onD_raw h T.raw_x, map_pow, xR0]

lemma axisR0_map (h : m ≤ q*n) (b) : (T.onD h).r0 (P.axisR0 b n) = P.axisR0 b m ^ q := by
  rw [axisR0, Scheme.Hom.r0_rawR0, axisD, T.onD_raw h (T.raw_axis b), map_pow, axisR0]

lemma pole_map (h : m ≤ q*n) :
    (T.onD h).r0 ((P.D n).rawR0 (P.pole n)) = (P.D m).rawR0 (P.pole m) ^ q := by
  rw [pole_rawR0, pole_rawR0, map_mul, axisR0_map, axisR0_map, mul_pow]

end

variable [ExpansionLaw] [NeZero q]

lemma inflate_axis (o : T.Over) (h : m ≤ q*n) (b) :
    inflate q h (Jet.axis b : Jet k (Mark d) n) = Jet.axis b ^ q := by
  rw [← P.expn_axisR0, ← P.expn_tilt T o, T.axisR0_map, map_pow, expn_axisR0]

lemma inflate_prodAxis (o : T.Over) (h : m ≤ q*n) :
    inflate q h (prodAxis : Jet k (Mark d) n) = prodAxis ^ q := by
  rw [← P.expn_pole, ← P.expn_tilt T o, T.pole_map, map_pow, expn_pole]

end Tilt

variable [ExpansionLaw] {I : Type} [Fintype I] [DecidableEq I]
  {E : (P.D n).TB I} {z : I → Jet k (Mark d) n}
  {L : (P.D n).Line} {u : Jet k (Mark d) n}

lemma mer_tilt [NeZero q] (T : P.Tilt q) (o : T.Over) (h : m ≤ q*n)
    (hz : z ∈ P.mer E) :
    (fun i ↦ inflate q h (z i)) ∈ P.mer (E.pull (T.onD h)) := by
  obtain ⟨a,r,hr,e⟩ := P.mem_mer_iff.mp hz
  have g := hr.pull (T.onD h)
  rw [TB.pull_twist, map_pow, T.onD_line, ← pow_mul, Nat.mul_left_comm] at g
  refine P.mem_mer_iff.mpr ⟨_, _, g, fun i ↦ ?_⟩
  rw [Function.comp_apply, P.expn_tilt T o, e, map_mul, map_pow,
    T.inflate_prodAxis o, ← pow_mul]

lemma mer_cut (h : m ≤ n) (hz : z ∈ P.mer E) :
    (fun i ↦ Jet.cut h (z i)) ∈ P.mer (E.pull (P.X.thickIncl P.F.x h)) := by
  have := P.mer_tilt (Tilt.id P) (Tilt.id_over P) (m := m) (by simpa) hz
  rw [inflate_one] at this
  exact this

lemma merLine_tilt [NeZero q] (T : P.Tilt q) (o : T.Over) (h : m ≤ q*n)
    (hu : u ∈ P.merLine n L) :
    inflate q h u ∈ P.merLine m ((T.onD h).lineMap L) := by
  have := P.mer_tilt T o h (P.mem_merLine.mp hu)
  rw [TB.pull_twist, TB.pull_one] at this
  exact this

lemma merLine_cut (h : m ≤ n) (hu : u ∈ P.merLine n L) :
    Jet.cut h u ∈ P.merLine m ((P.X.thickIncl P.F.x h).lineMap L) := by
  have := P.mer_cut h (P.mem_merLine.mp hu)
  rw [TB.pull_twist, TB.pull_one] at this
  exact this

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
