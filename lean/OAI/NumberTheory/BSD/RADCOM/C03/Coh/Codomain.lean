module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational

/-!
# Pushforward and codomain

`W.pushForm A f` pushes A along an epi with rational kernel. The
map from A is an integral epimorphism; this characterizes the form.

`W.codomain A B f` is the dual to `W.domain`. Given a rational
map from A to B it is the smallest enlargement of B making f integral.
-/

set_option maxHeartbeats 60000

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

/-- Quotient form, for an epi with rational kernel. -/
def pushForm (A : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.transport (W.post A f.ker) (f.outOf ((W.η.ob A).proj f.ker))

/-- Closure of B and f(A). -/
def codomain (A B : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.pushForm (A ⊞ B) (f.copair (W.η.ob B).id)

variable [W.Strict] {A B C : W.C.Ob} {f g : W.G.Arr}

section
variable (s : f.src = W.η.ob A) (e : f.Epi) (k : W.Reg A f.ker)
include s e k

theorem isom_post_pushForm :
    W.Isom (W.post A f.ker) (W.pushForm A f) (f.outOf ((W.η.ob A).proj f.ker)) :=
  W.transport_isom k.bundle_post (by rwₒ [Arr.src_outOf, Ob.tgt_proj, k.eta_post])
    (Arr.iso_outOf e (by wt) (by wt) (by rwₒ [Ob.ker_proj]))

theorem d_pushForm :
    W.d (W.pushForm A f) = W.d A - W.deg A f.ker := by
  rw [← (W.isom_post_pushForm s e k).d, k.d_post]

private theorem pushForm_spec :
    W.Integral A (W.pushForm A f) f ∧ (W.lift A (W.pushForm A f) f).Epi := by
  let p := (W.η.ob A).proj f.ker
  have eq : f.outOf p ⊚ p = f :=
    Arr.outOf_comp (by unfold p; wt) (by unfold p; wt) (by unfold p; rwₒ [Ob.ker_proj])
  unfold p at eq
  have i := W.isom_post_pushForm s e k
  have I := i.toIntegral
  refine ⟨?_, ?_⟩
  · simpa only [eq] using I.comp k.integral_proj
  · have L := I.lift_comp k.integral_proj
    rw [eq, k.lift_proj] at L
    rw [L]
    exact i.iso_lift.epi.comp (by wt) (by wt)

theorem integral_pushForm : W.Integral A (W.pushForm A f) f :=
  (W.pushForm_spec s e k).1

theorem epi_pushForm : (W.lift A (W.pushForm A f) f).Epi :=
  (W.pushForm_spec s e k).2

end

variable {W}

omit [W.Strict] in
theorem Integral.cancel_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (s : g.src = W.η.ob B) :
    W.Integral A C (g ⊚ f) ↔ W.Integral B C g := by
  rw [← i.eta_lift]
  exact W.integral_cancel_epi i.left i.right (by wt) e s

omit [W.Strict] in
theorem Integral.below_of_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (j : W.Integral A C f) : W.Below B C := by
  constructor
  rw [← i.cancel_epi e (by wt), Arr.id_comp i.on.tgt]
  exact j

theorem Integral.pushForm_below (i : W.Integral A B f) (e : f.Epi) :
    W.Below (W.pushForm A f) B :=
  (W.integral_pushForm i.on.src e i.rational.reg_ker).below_of_epi
    (W.epi_pushForm i.on.src e i.rational.reg_ker) i

theorem Integral.pushForm_eq (i : W.Integral A B f) (e : (W.lift A B f).Epi) :
    W.pushForm A f = B := by
  have p : f.Epi := by rw [← i.eta_lift]; exact W.η.epi_arrT e
  exact (i.pushForm_below p).antisymm
    (i.below_of_epi e (W.integral_pushForm i.on.src p i.rational.reg_ker))

private theorem ker_copair_id {S : Sheet} (f : S.Arr) :
    (f.copair f.tgt.id).ker = (-f).graph := by
  ext
  rwₒ [Arr.mem_ker, Arr.mem_graph, Arr.src_neg, Arr.tgt_neg, Arr.src_copair, Ob.src_id,
    Arr.copair_apply, Arr.neg_apply, Ob.src_id, Ob.id_apply, neg_eq_iff_add_eq_zero]

namespace Rational

variable (h : W.Rational A B f)
include h

omit [W.Strict] in
private theorem epi_copair_id : (f.copair (W.η.ob B).id).Epi :=
  Arr.Epi.copair_right (by wt) h.on.tgt

theorem integral_copair :
    W.Integral (A ⊞ B) (W.codomain A B f) (f.copair (W.η.ob B).id) :=
  have k := h.copair (W.integral_id h.right).rational
  W.integral_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem epi_copair :
    (W.lift (A ⊞ B) (W.codomain A B f) (f.copair (W.η.ob B).id)).Epi :=
  have k := h.copair (W.integral_id h.right).rational
  W.epi_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem d_codomain : W.d (W.codomain A B f) = W.d B + W.pole A B f := by
  have k := h.copair (W.integral_id h.right).rational
  rw [codomain, W.d_pushForm k.on.src h.epi_copair_id k.reg_ker,
    ← h.on.tgt, ker_copair_id, W.d_plus, ← h.pole_neg, pole]
  ring

theorem integral_codomain : W.Integral A (W.codomain A B f) f := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inl h.left h.right)
  rwₒ [Arr.copair_inl] at i
  exact i

theorem below_codomain : W.Below B (W.codomain A B f) := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inr h.left h.right)
  rwₒ [Arr.copair_inr] at i
  exact ⟨i⟩

theorem epi_lift_copair :
    ((W.lift A (W.codomain A B f) f).copair (W.incl B (W.codomain A B f))).Epi := by
  rw [incl, ← h.integral_codomain.lift_copair h.below_codomain.toIntegral]
  exact h.epi_copair

/-- Universal property, dual to integral_comp_iff. -/
theorem integral_postcomp_iff (j : W.Integral B C g) :
    W.Integral A C (g ⊚ f) ↔ W.Integral (W.codomain A B f) C g := by
  refine ⟨fun i => ?_, fun k => k.comp h.integral_codomain⟩
  have hf := h.on
  have hg := j.on
  rwₒ [← h.integral_copair.cancel_epi h.epi_copair (hg.src.trans h.below_codomain.eta),
    Arr.comp_copair, Arr.comp_id]
  exact i.copair j

theorem integral_codomain_iff (k : W.Below B C) :
    W.Integral A C f ↔ W.Below (W.codomain A B f) C :=
  ⟨fun i => h.integral_copair.below_of_epi h.epi_copair (i.copair k.toIntegral),
   h.integral_codomain.grow⟩

end Rational

theorem Integral.codomain_eq (i : W.Integral A B f) : W.codomain A B f = B :=
  ((i.rational.integral_codomain_iff i.right.below).mp i).antisymm
    i.rational.below_codomain

end OAI.NumberTheory.BSD.RADCOM.Coh
