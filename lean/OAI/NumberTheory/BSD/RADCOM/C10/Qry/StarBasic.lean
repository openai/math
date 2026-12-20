module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.QAtom
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.TrayProducts
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops

/-!
# Evaluating and lifting queries
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable (s : Kit) {ι I I' : Type} [Fintype I] [Fintype I']
  {P : Pins I} {P' : Pins I'} {Y : s.N.Ob}

namespace Kit

theorem query_eq (P : Pins I) (v : Ind I) (k : ℕ) :
    s.query P v k = (Term.atom s P (v.atom k)).cast (s.panel_indAtom v k) := by
  rw [query, ← Term.map_cast _ (s.panel_indAtom v k), Term.map_id]

theorem eval_query_joint [s.PPLaw] {c : Ctx P} {v : Ind I} {k : ℕ} {A : Atom c.I}
    (j : c.toDesk.Joint c.incl.anc (v.atom k) A) :
    (s.query P v k).eval c = s.atom c.shade A := by
  rw [query_eq, Term.eval_cast, Term.eval_atom s (v.clean_atom k) j]


theorem eval_query [s.PPLaw] (c : Ctx P) (v : Ind I) (k : ℕ) :
    (s.query P v k).eval c = s.atom c.shade (c.qatom (v.map c.incl.anc) k) :=
  s.eval_query_joint (c.qatomJoint c.incl.anc v k)

theorem eval_session (c : Ctx P) (v : Ind I) (k : ℕ) (Y : s.N.Ob) :
    (s.session P v k Y).eval c = ((c.board s).id * (s.full v k).swap Y).map
      ((s.query P v k).eval c * Y.full) := by
  rw [session, Term.eval_map _ _ (by wt), Term.eval_amp]

theorem eval_constraint [s.PlugLaw] (c : Ctx P) (v : Ind I) (k : ℕ) (l r : ℝ)
    (U : Term s P Y) :
    (s.constraint v k l r U).eval c =
      c.core s * (Y * s.full v k).full ⊓
      ((c.board s).id * Y.id * s.project v k l r).comap
        (U.eval c * (s.window v k l r).full) := by
  rw [constraint, Term.eval_comap _ _ (by wt), Term.eval_amp, mul_assoc]

theorem lift_query [s.PPLaw] (e : PinEmb P P') (v : Ind I) (k : ℕ) :
    (s.query P v k).lift e = (s.query P' (v.map e.anc) k).cast (s.full_map v e.anc k) := by
  apply Term.ext; intro c
  rw [Term.eval_cast, Term.eval_lift, eval_query, eval_query, ← Ind.map_trans]
  rfl


theorem lift_session [s.PPLaw] (e : PinEmb P P') (v : Ind I) (k : ℕ) (Y : s.N.Ob) :
    (s.session P v k Y).lift e =
      (s.session P' (v.map e.anc) k Y).cast (by rw [full_map]) := by
  apply Term.ext; intro c
  rw [Term.eval_cast, Term.eval_lift, eval_session, eval_session, eval_query, eval_query, full_map,
    ← Ind.map_trans]
  rfl

theorem lift_constraint [s.PlugLaw] (e : PinEmb P P') (v : Ind I) (k : ℕ) (l r : ℝ)
    (U : Term s P Y) :
    (s.constraint v k l r U).lift e =
      (s.constraint (v.map e.anc) k l r (U.lift e)).cast (by rw [full_map]) := by
  apply Term.ext; intro c
  rw [Term.eval_cast, Term.eval_lift, eval_constraint, eval_constraint,
    full_map, project_map, window_map]
  rfl

variable [Fintype ι]

variable (v : Ind I) (k : ℕ) (p : Pens ι (Term s P Y)) (lo : ι → ℝ)

theorem star_le_session : s.star v k p lo ≤ s.session P v k Y :=
  inf_le_left

theorem star_le_constraint (i : ι) :
    s.star v k p lo ≤ s.constraint v k (lo i) (lo i + p.w i) (p.tgt i) :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))

theorem le_star_iff (Z : Term s P (Y * s.full v k)) :
    Z ≤ s.star v k p lo ↔ Z ≤ s.session P v k Y ∧
      ∀ i, Z ≤ s.constraint v k (lo i) (lo i + p.w i) (p.tgt i) := by
  simp only [star, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, forall_true_left]

omit [Fintype ι] in
private theorem le_eval_iff (U : Term s P Y) (V : ι → Term s P Y)
    (c : Ctx P) (S : Finset ι) (L : s.N.Cut) :
    L ≤ (U ⊓ S.inf V).eval c ↔ L ≤ U.eval c ∧ ∀ i ∈ S, L ≤ (V i).eval c := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S _ ih =>
    rw [Finset.inf_insert, inf_left_comm, Term.eval_inf, le_inf_iff, ih,
      Finset.forall_mem_insert, and_left_comm]


theorem le_eval_star [s.PlugLaw] (c : Ctx P) (L : s.N.Cut) :
    L ≤ (s.star v k p lo).eval c ↔ L ≤ (s.session P v k Y).eval c ∧
      ∀ i, L ≤ ((c.board s).id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
         ((p.tgt i).eval c * (s.window v k (lo i) (lo i + p.w i)).full) := by
  rw [star, le_eval_iff]
  apply and_congr_right
  intro h
  simp only [Finset.mem_univ, forall_true_left, eval_constraint, le_inf_iff,
    and_iff_right (h.trans (Term.eval_le _ _))]

theorem eval_star [s.PlugLaw] [s.N.Complete] (c : Ctx P) :
    (s.star v k p lo).eval c = meets ((s.session P v k Y).eval c) fun i =>
      ((c.board s).id * Y.id * s.project v k (lo i) (lo i + p.w i)).comap
        ((p.tgt i).eval c * (s.window v k (lo i) (lo i + p.w i)).full) :=
  eq_of_forall_le_iff fun _ => by rw [le_meets_iff, le_eval_star]


theorem lift_star [s.PlugLaw] [s.PPLaw] (e : PinEmb P P') :
    (s.star v k p lo).lift e =
      (s.star (v.map e.anc) k (p.map (·.lift e)) lo).cast (by rw [full_map]) := by
  apply Term.ext; intro c
  apply eq_of_forall_le_iff; intro L
  rw [Term.eval_cast, Term.eval_lift, le_eval_star, le_eval_star,
    ← Term.eval_lift (U := s.session ..), lift_session, Term.eval_cast]
  simp only [window_map, project_map]
  rfl

omit [Fintype ι] in
theorem star_single (U : Term s P Y) (r : ℝ) (lo) :
    s.star v k (.single r U) lo =
      s.session P v k Y ⊓ s.constraint v k (lo ()) (lo () + r) U := by
  rw [star, Finset.univ_unique, Finset.inf_singleton]
  rfl

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
