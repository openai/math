module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Transfer
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Graded presentations of chart frames

`GradeScope`: all frames of one chart realized by grading frames of
another, with realizations closed under binary sums.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {C : Sheet} [C.Length] {γ : Type} [Finite γ] {S T : Shell C}
    {f g : C.Fil γ} {A A' : S.F} {B B' : T.F} {U V : C.Cut}

section
variable {R : Type*} [AddCommGroup R] [Module ℝ R]
    (d : Chart S R) (s : γ → R) (c : Chart T R)

structure GradeFrame (f : C.Fil γ) (A : S.F) (B : T.F) : Prop where
  ok_base : S.Ok A
  ok_gr : T.Ok B
  base : f.base = S.η A
  gr : f.gr = T.η B
  filters : (d.D A).Filters f
  same : (c.D B).Same ((d.D A).gradeFil f s)

structure GradeScope (P : C.Fil γ → S.F → T.F → Prop) : Prop where
  frame {f : C.Fil γ} {A : S.F} {B : T.F} : P f A B → d.GradeFrame s c f A B
  plus {f g : C.Fil γ} {A A' : S.F} {B B' : T.F} : P f A B → P g A' B' → P (f ⊞ g) (S.plus A A') (T.plus B B')
  repr {B : T.F} : T.Ok B → ∃ f A, P f A B
  ok {B : T.F} {U : C.Cut} : c.Reg B U → T.Ok B

variable {d s c} (h : d.GradeFrame s c f A B)
include h

theorem GradeFrame.valid : f.Valid := h.filters.valid

theorem GradeFrame.reg :
    c.Reg B U ↔ f.stack.Split U ∧ ∀ i, d.Reg A (f.pull i U) :=
  h.same.iff U

theorem GradeFrame.le (hu : c.Reg B U) : U ≤ (T.η B).full :=
  h.gr ▸ (h.reg.mp hu).1.le_full

theorem GradeFrame.full : c.Reg B (T.η B).full := by
  rw [← h.gr]
  exact (h.same.iff _).mpr (h.filters.reg_full _)

theorem GradeFrame.map {R' : Type*} [AddCommGroup R'] [Module ℝ R']
    (l : R →ₗ[ℝ] R') :
    (d.map l).GradeFrame (fun i => l (s i)) (c.map l) f A B := by
  refine ⟨h.ok_base, h.ok_gr, h.base, h.gr, h.filters.map l, ?_⟩
  have e := h.same.map l
  rw [Deg.map_gradeFil] at e
  exact e

end

variable {d : Chart S ℝ} {s : γ → ℝ} {c : Chart T ℝ}

namespace GradeFrame

variable (h : d.GradeFrame s c f A B) (h' : d.GradeFrame s c g A' B')
include h

theorem law (hd : d.Law) : (c.D B).Law :=
  h.same.symm.law ((hd.law h.ok_base).gradeFil h.filters s)

theorem corr {S' T' : Shell C} {d' : Chart S' ℝ} {c' : Chart T' ℝ}
    {A' : S'.F} {B' : T'.F} (k : d'.GradeFrame s c' g A' B')
    {x y : C.Arr} (hx : d.Corr d' A A' x) (he : f.EquivOver g x y) :
    c.Corr c' B B' y := by
  have hr (U) (hu : U ≤ (T.η B).full) :
      c.Reg B U ↔ c'.Reg B' (y.map U) := by
    change (c.D B).Reg _ ↔ (c'.D B').Reg _
    rw [h.same.iff, k.same.iff]
    exact (he.gradeFil_reg_map_iff s (fun Z hz => (hx.iff (h.base ▸ hz)).symm)
      (h.gr ▸ hu)).symm
  refine ⟨h.ok_gr, k.ok_gr, ?_, he.iso_gr, fun hu => hr _ hu, ?_⟩
  · rw [← h.gr, ← k.gr]
    exact he.gr
  intro U hu
  exact (k.same.eq ((hr U (h.le hu)).mp hu)).trans
    ((he.gradeFil_deg_map h.filters (fun _ => hx.eq) ((h.same.iff U).mp hu)).trans
      (h.same.eq hu).symm)

include h'

theorem reg_box_iff (kp : d.GradeFrame s c (f ⊞ g) (S.plus A A') (T.plus B B'))
    (hd : d.Law) (hu : U ≤ (T.η B).full) (hv : V ≤ (T.η B').full) :
    c.Reg (T.plus B B') ((T.η B).box (T.η B') U V) ↔ c.Reg B U ∧ c.Reg B' V := by
  rw [kp.reg, h.reg, h'.reg, ← h.gr, ← h'.gr,
    h.valid.split_plus_iff h'.valid (h.gr ▸ hu) (h'.gr ▸ hv)]
  conv_rhs => rw [and_and_and_comm, ← forall_and]
  refine and_congr_right' (forall_congr' fun i => ?_)
  rw [h.valid.plus_pull h'.valid, h.base, h'.base]
  exact hd.reg_box_iff h.ok_base h'.ok_base
    (h.base ▸ h.valid.pull_le ..) (h'.base ▸ h'.valid.pull_le ..)

theorem deg_box (kp : d.GradeFrame s c (f ⊞ g) (S.plus A A') (T.plus B B'))
    (hd : d.Law) (hu : c.Reg B U) (hv : c.Reg B' V) :
    c.deg (T.plus B B') ((T.η B).box (T.η B') U V) = c.deg B U + c.deg B' V := by
  have hr := (h.reg_box_iff h' kp hd (h.le hu) (h'.le hv)).mpr ⟨hu,hv⟩
  let := Fintype.ofFinite γ
  unfold deg
  rw [kp.same.eq hr, h.same.eq hu, h'.same.eq hv,
    Deg.gradeFil_deg, Deg.gradeFil_deg, Deg.gradeFil_deg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h.gr, ← h'.gr, h.valid.plus_pull h'.valid, h.valid.plus_lo h'.valid,
      Ob.len_box (h.valid.pull_le ..) (h'.valid.pull_le ..),
      Ob.len_box (h.valid.lo_le _) (h'.valid.lo_le _), h.base, h'.base]
  have e := hd.deg_box ((h.reg.mp hu).2 i) ((h'.reg.mp hv).2 i)
  have e' := hd.deg_box (h.filters.lo i) (h'.filters.lo i)
  unfold Chart.deg at e e'
  rw [e, e']
  conv_rhs => rw [add_add_add_comm, sub_add_sub_comm, ← add_smul, sub_add_sub_comm]

end GradeFrame

omit [C.Length] in
theorem Law.filters_plus (hd : d.Law) (ea : f.base = S.η A) (ea' : g.base = S.η A')
    (hf : (d.D A).Filters f) (hg : (d.D A').Filters g) :
    (d.D (S.plus A A')).Filters (f ⊞ g) where
  valid := hf.valid.plus hg.valid
  lo i := by rw [hf.valid.plus_lo hg.valid, ea, ea']; exact hd.box (hf.lo i) (hg.lo i)
  hi i := by rw [hf.valid.plus_hi hg.valid, ea, ea']; exact hd.box (hf.hi i) (hg.hi i)

end OAI.NumberTheory.BSD.RADCOM.Chart
