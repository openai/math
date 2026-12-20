module

public import OAI.NumberTheory.BSD.C07.Local.Residue.Weighted
import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Multiplicativity of residue weights on rectangles

Let `U`, `V` be predicates on `X`, `Y`, given by kernel tests
`f`, `g`. We want the asymptotic length of the intersection of
the kernels given by `f ⊗ Y`, `X ⊗ g`. Already each of these
kernels has the right product length: by `dens_tens` compute
lengths of source, target and cokernel.

At tick n let `Vₙ` be the actual kernel of `g` reduced. Compare
the desired intersection with kernel of `f ⊗ Vₙ`. This has
asymptotic length the desired product by `Weighted.tens_ker`,
applied to the sequence `Vₙ`. And the comparison is good
because `X ⊗ Vₙ` maps almost isomorphically to the kernel
of reduced `X ⊗ g`, and likewise for the target of `f` in place
of `X`: by `Weighted.tens`, tensoring by a fixed object is
asymptotically exact.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AC.Place.Germ.Test

open ShaFiniteness Stage Obj Function BarePlace

section

variable {D : Stage} (s : D.Slice) [s.Law] {X X' Y Y' : D.Obj}

private theorem ker_mass (hx : s.ok X) (f : X ⟶ₒ X') :
    s.len f.ker = s.wt X - s.len f.range := by
  have e := s.len_map hx f ⊤
  rw [Hom.map_top, s.gap_eq, s.len_top hx, top_inf_eq] at e
  rw [e, sub_sub_cancel]

private theorem compare (hx : s.ok X) (hx' : s.ok X') (hy : s.ok Y)
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} {i : X ⟶ₒ Y} {j : X' ⟶ₒ Y'}
    (sq : g ∘ₒ i = j ∘ₒ f) {W : Y.Cut} (h : i.range ≤ W) :
    s.len f.ker - s.wt X + s.len i.range ≤ s.len (g.ker ⊓ W) ∧
      s.len (g.ker ⊓ W) ≤ s.len f.ker - s.wt X + s.len W + s.len j.ker := by
  have e := s.rank hy g i.range
  rw [← Hom.range_comp, sq, Hom.range_comp,
    s.len_map hx', s.gap_eq, inf_comm i.range] at e
  have hh : g.ker ⊓ i.range ≤ g.ker ⊓ W := inf_le_inf le_rfl h
  rw [ker_mass s hx f]
  constructor
  · linarith only [e, s.len_mono hy hh, s.len_nonneg hx' (f.range ⊓ j.ker)]
  · have u := s.gap_inf_left_le hy g.ker W i.range
    rw [s.gap_of_ge hh, s.gap_of_ge h] at u
    linarith only [e, u, s.len_mono hx' (inf_le_right (a := f.range) (b := j.ker))]

end

variable {A : AC} [A.Tensor] {v : A.BarePlace}
variable {ω : v.Eval} {X X' Y : A.C.Obj}

@[expose] public def right (Y : A.C.Obj) (U : Test ω X) : Test ω (X ⊗ₒ Y) :=
  ⟨_, U.f ⊗ₕ Y.id⟩

@[expose] public def left (X : A.C.Obj) (V : Test ω Y) : Test ω (X ⊗ₒ Y) :=
  ⟨_, X.id ⊗ₕ V.f⟩

variable (V : Test ω Y) [v.IsMonoidal]

private def inc (X : A.C.Obj) (n : ℕ) :
    X ⊗ₒ (V.cut n).sub ⟶ₒ (R v n).obj (X ⊗ₒ Y) :=
  (v.redRight (tick n) X Y).symm.hom ∘ₒ X.id ⊗ₕ (V.cut n).incl

private theorem inc_eq (X : A.C.Obj) (n : ℕ) :
    (v.redRight (tick n) X Y).hom ∘ₒ V.inc X n =
      X.id ⊗ₕ (V.cut n).incl := by
  rw [inc, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

private theorem inc_nat (n : ℕ) (f : X ⟶ₒ X') :
    (R v n).map (f ⊗ₕ Y.id) ∘ₒ V.inc X n =
      V.inc X' n ∘ₒ f ⊗ₕ (V.cut n).sub.id := by
  apply (Hom.cancel_left (v.redRight (tick n) X' Y).bijective.1).mp
  rw [← Hom.assoc, ← Hom.assoc, inc_eq]
  unfold R
  rw [v.redRight_natural, Hom.assoc, inc_eq, AddFun.map_id, Hom.tens_comp_tens,
    Hom.tens_comp_tens]
  rfl

private theorem inc_le (X : A.C.Obj) (n : ℕ) :
    (V.inc X n).range ≤ (V.left X).cut n := by
  change (V.inc X n).range ≤ ((v.red (tick n)).map (X.id ⊗ₕ V.f)).ker
  rw [Hom.range_le_ker]
  have hz : (v.red (tick n)).map V.f ∘ₒ (V.cut n).incl = 0 :=
    Hom.range_le_ker.mp (by rw [Cut.range_incl]; exact le_rfl)
  apply (Hom.cancel_left (v.redRight (tick n) X V.target).bijective.1).mp
  rw [← Hom.assoc, v.redRight_natural, Hom.assoc, inc_eq, Hom.tens_comp_tens, hz]
  simp

variable [EvalGap]

public theorem wt_right (U : Test ω X) (Y : A.C.Obj) :
    (U.right Y).wt = U.wt * dens ω Y := by
  rw [(U.right Y).wt_rexact (U.f.rexact_range.tens_id Y), right, wt]
  dsimp only
  rw [dens_tens, dens_tens, dens_tens, sub_mul, sub_mul]

private theorem wt_left (X : A.C.Obj) :
    (V.left X).wt = dens ω X * V.wt := by
  rw [(V.left X).wt_rexact (V.f.rexact_range.id_tens X), left, wt]
  dsimp only
  rw [dens_tens, dens_tens, dens_tens, mul_sub, mul_sub]

private theorem seq :
    Weighted ω (fun n => (V.cut n).sub) V.wt :=
  (weighted ω Y).sub V.cut V.has_wt

private theorem has_inc (X : A.C.Obj) :
    Has (fun n => ω.slice.len (V.inc X n).range) (dens ω X * V.wt) := by
  have h := weighted ω Y
  have hq := h.quot V.cut V.has_wt
  have t := (h.tens X).sub (hq.tens X)
  rw [mul_sub, sub_sub_cancel] at t
  refine t.congr fun n => ?_
  rw [inc, Hom.range_comp, ω.slice.len_map_of_injective ((h.ok n).tens' _)
    _ (v.redRight (tick n) X Y).symm.bijective.1]
  have he : (V.cut n).incl.RExact (V.cut n).proj :=
    ⟨(Cut.range_incl _).trans (Cut.ker_proj _).symm, Cut.proj_surjective _⟩
  exact (row_len ω.slice ((h.ok n).tens' _) (he.id_tens X)).symm

private theorem has_ker (X : A.C.Obj) :
    Has (fun n => ω.slice.len (V.inc X n).ker) 0 := by
  have t := (V.seq.tens X).sub (V.has_inc X)
  rw [sub_self] at t
  exact t.congr fun n =>
    (ker_mass ω.slice ((V.seq.ok n).tens' _) (V.inc X n)).symm

public theorem wt_rectangle (U : Test ω X) :
    (U.right Y ⊓ V.left X).wt = U.wt * V.wt := by
  have cmp (n : ℕ) := compare ω.slice ((V.seq.ok n).tens' _) ((V.seq.ok n).tens' _)
    (v.isLocal_red _ _) (V.inc_nat n U.f) (V.inc_le X n)
  have t := (V.seq.tens_ker U).sub (V.seq.tens X)
  apply le_antisymm
  · have r := (t.add (V.left X).has_wt).add (V.has_ker U.target)
    rw [add_zero, V.wt_left, sub_add_cancel] at r
    apply (has_wt _).le r
    intro n
    rw [cut_inf]
    exact (cmp n).2
  · have l := t.add (V.has_inc X)
    rw [sub_add_cancel] at l
    apply l.le (has_wt _)
    intro n
    rw [cut_inf]
    exact (cmp n).1

end OAI.NumberTheory.BSD.AC.Place.Germ.Test
