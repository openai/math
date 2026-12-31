module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Sum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree

/-!
# Pricing a tag

The price on the generic cut lattice is computed on any representative,
restricting to cylinder predicates. That inclusion is sharp, using
exact cut descent.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {R : Arith}


variable {X Y Z W : R.G}

def Routes (p : Sb X) (q : Sb Y) (e : IsoA X Y) : Prop := e.hom.push p = q

namespace Routes

variable {p : Sb X} {q : Sb Y} {e : IsoA X Y}

theorem symm (h : Routes p q e) : Routes q p e.symm := by
  change e.inv.push q = p
  unfold Routes at h
  rw [← h, ← Mor.seq_push, e.hom_inv, Mor.aid_push]

theorem trans (h : Routes p q e) {r : Sb Z} {d} (k : Routes q r d) :
    Routes p r (e.trans d) := by
  change (e.hom ≫ₐ d.hom).push p = r
  unfold Routes at *
  rw [Mor.seq_push, h, k]

theorem tensor (h : Routes p q e) {r : Sb Z} {s : Sb W} {d} (k : Routes r s d) :
    Routes (p.tensor r) (q.tensor s) (e.tensor d) := by
  change (e.hom ⊗ₐ d.hom).push _ = _
  unfold Routes at *
  rw [Sb.push_tensor, h, k]

theorem d (h : Routes p q e) {M N} (l : Fits M N e) : N.d q = M.d p := by
  unfold Routes at h
  unfold Fits at l
  rw [← h, ← l, Form.d_reframe_push]

variable (p q) (r : Sb Z) (s : Sb W)

theorem refl : Routes p p (.refl _) := Mor.aid_push p

theorem braid : Routes (p.tensor q) (q.tensor p) (tBraid _ _) := Sb.braid_push_tensor ..

theorem assoc : Routes ((p.tensor q).tensor r) (p.tensor (q.tensor r))
    (tAssoc _ _ _) := Sb.assoc_push_tensor ..

theorem swap : Routes ((p.tensor q).tensor r) ((p.tensor r).tensor q)
    (spectatorSwap _ _ _) :=
  (assoc ..).trans (((refl p).tensor (braid ..)).trans (assoc ..).symm)

theorem woven : Routes ((p.tensor q).tensor (r.tensor s)) ((p.tensor r).tensor (q.tensor s))
    (weave _ _ _ _) :=
  (assoc ..).symm.trans (((swap ..).tensor (.refl _)).trans (assoc ..))

end Routes

def restrict {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    (D : Degree M) (f : RankHom L M) (h : f.scale = 1) : Degree L where
  toFun p := D (f p)
  bot := by rw [map_bot, D.bot]
  top_ne_bot := by rw [map_top]; exact D.top_ne_bot
  bounded := by obtain ⟨c,t⟩ := D.bounded; exact ⟨c, fun _ => t _⟩
  supermod := by
    intro p q
    beta_reduce
    rw [map_inf, map_sup]
    exact D.supermod ..
  usc := by
    let := Ranked.metricSpace L
    let := Ranked.metricSpace M
    have i : Isometry (fun x => f x) := isometry_iff_dist_eq.mpr fun x y =>
      (f.rdist_apply x y).trans (by rw [h, one_mul]; rfl)
    exact D.usc.comp i.continuous

variable [Coherent R]

namespace Pad

def cyl (H : Pad R) (X : R.G) : RankHom (Sb X) (Sb (X ⊗ₒ H.X)) :=
  (Sb.pair X H.X).leftHom

theorem cyl_eq (H : Pad R) (p : Sb X) : H.cyl X p = p.tensor ⊤ :=
  (p.tensor_top _).symm

theorem scale (H : Pad R) (X : R.G) : (H.cyl X).scale = 1 := by
  rw [cyl, IndepPair.leftHom_scale, Sb.rk_top]
  exact H.rank

end Pad

variable [Input R]

theorem Pad.cost (H : Pad R) (M : Form X) (p : Sb X) :
    (M.tensor H.form).d (p.tensor ⊤) = M.d p := by
  rw [Sb.tensor_top, ← H.eqn, ← M.form_rep, Bundle.tensor_form,
    Bundle.d_form, Bundle.d_form]
  exact Input.cost _ _ H.neutral H.rank _

namespace Tag

variable {A B : R.Bundle} {x : Tag A} {y : Tag B}

theorem exists_fee (x : Tag A) :
    ∃ D : Degree A.Cut, ∀ {H M}, x.Has H M → ∀ p, D p = M.d (p.tensor ⊤) := by
  obtain ⟨H,M,m⟩ := x.rep
  refine ⟨restrict M.rep.degree (H.cyl _) (H.scale _), ?_⟩
  intro K N n p
  change M.d (H.cyl _ p) = _
  rw [Pad.cyl_eq, ← K.cost, ← H.cost N]
  exact ((Routes.swap ..).d (m.link n).fits).symm

def fee (x : Tag A) : Degree A.Cut := x.exists_fee.choose

variable {H : Pad R} {M : Form (A.gen ⊗ₒ H.X)}

theorem Has.fee (m : x.Has H M) (p) : x.fee p = M.d (p.tensor ⊤) :=
  x.exists_fee.choose_spec m p

theorem fee_ne_bot (x : Tag A) (p) : x.fee p ≠ ⊥ ↔ A.d p ≠ ⊥ := by
  obtain ⟨H,M,m⟩ := x.rep
  rw [m.fee, ← Bundle.d_form, ← H.cost A.form, Form.d_ne_bot, Form.d_ne_bot]
  exact Form.rational_iff_of_edist_lt m.near _

theorem fee_base [NeutralTensor R] [FormScales R] (A : R.Bundle) (p) :
    (base A).fee p = A.d p := by
  rw [(has_base A (Pad.unit R)).fee, Pad.cost, Bundle.d_form]

theorem Carries.fee [NeutralTensor R] [FormScales R]
    {e} (h : Carries x y e) (p) : y.fee (e.hom.push p) = x.fee p := by
  obtain ⟨H,M,N,m,n⟩ := common x y
  rw [m.fee, n.fee]
  have t : Routes p _ e := rfl
  exact (t.tensor (.refl _)).d ((carries_iff m n).mp h)

/-- Panel modelling a tag by any of its representatives. -/
def Has.model (m : x.Has H M) : Panel x.fee M.rep.degree where
  emb := H.cyl _
  scale := H.scale _
  cost p := by
    change M.d (H.cyl _ p) = _
    rw [m.fee, Pad.cyl_eq]

theorem Has.sharp (desc : DescendsCuts R) (m : x.Has H M) : m.model.Sharp := by
  let e := spectatorSwap A.gen H.X H.X
  have he : Fits (M.rep.tensor H.obj).form (M.rep.tensor H.obj).form e := by
    rw [← Bundle.tensor_form, M.form_rep, H.eqn]
    exact m.fair.swap
  have k := sharp_pad M.rep H.neutral H.rank
  refine m.model.sharp_of_eq (k.trans (sharp_via (A := M.rep.tensor H.obj)
    (B := M.rep.tensor H.obj) e he)) k ?_
  intro q
  change (∃ p, (tRight H.X).sub p = q) ↔ ReplicaCut (P := A.gen) (H := H.X) q
  refine ⟨?_, desc _ _ H.neutral H.pos _⟩
  rintro ⟨p,rfl⟩
  unfold ReplicaCut
  rw [← Sb.tensor_top, ← Sb.tensor_top]
  exact Routes.swap ..

end Tag

namespace Tag.Has

variable [NeutralTensor R] [FormScales R]
variable {A B : R.Bundle} {x : Tag A} {y : Tag B} {H K : Pad R}
  {M : Form (A.gen ⊗ₒ H.X)} {N : Form (B.gen ⊗ₒ K.X)}
  (m : x.Has H M) (n : y.Has K N)

def prod : Panel (x.tensor y).fee (M.rep.tensor N.rep).degree :=
  (m.tensor n).model.trans (Mirror.via (weave ..).symm (by
    rw [Form.form_rep, ← Bundle.tensor_form, Form.form_rep, Form.form_rep]
    exact (mixing M N).symm))

theorem rect (p : Sb A.gen) (q : Sb B.gen) :
    (m.prod n).emb (p.tensor q) = (m.model.emb p).tensor (n.model.emb q) := by
  change (weave ..).inv.push ((H.tensor K).cyl _ (p.tensor q)) =
    (H.cyl _ p).tensor (K.cyl _ q)
  rw [Pad.cyl_eq, Pad.cyl_eq, Pad.cyl_eq]
  erw [← Sb.top_tensor_top H.X K.X]
  exact (Routes.woven ..).symm

theorem sqL (p : Sb A.gen) :
    (m.prod n).emb ((tRight B.gen).sub p) = (tRight N.rep.gen).sub (m.model.emb p) := by
  rw [← Sb.tensor_top, rect, map_top, Sb.tensor_top]

theorem sqR (q : Sb B.gen) :
    (m.prod n).emb ((tLeft A.gen).sub q) = (tLeft M.rep.gen).sub (n.model.emb q) := by
  rw [← Sb.top_tensor, rect, map_top, Sb.top_tensor]

end Tag.Has

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
