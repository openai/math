module

public import OAI.NumberTheory.Langlands.BlochKato.Foundations
public import OAI.NumberTheory.Langlands.BlochKato.Spines
public import OAI.NumberTheory.Langlands.BlochKato.Section.Gates
public import OAI.NumberTheory.Langlands.BlochKato.Square.CutOp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Grounding lengths in the packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square.Viewer

open Section ArithmeticIntersections.Packet
open scoped Pointwise

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space} {B : Surface G}
variable {A : Slots G ι S} {F : Fam B.D} [Scene F]

variable (V : Viewer A F)

variable {p q : B.D.pr} {P Q : Post G ι} {s : Set Wire}

private def clear (p : B.D.pr) (x : F) :=
  F.cut p (x ⊓ (F.line p.val).val)

omit [Scene F] in
private lemma clear_eq (p : B.D.pr) (x : F) :
    clear p x = F.cut p x ⊓ F.scalar 0 := by
  rw [clear, map_inf, Fam.val_line, F.cut_scalar, add_neg_cancel]

omit [Scene F] in
private lemma integral (p : B.D.pr) (x : F) : clear p x ≤ F.scalar 0 :=
  (clear_eq p x).trans_le inf_le_right

private lemma supp {x : F} (h : Supports s x) (p : B.D.pr) :
    Supports s (clear p x) := by
  rw [clear_eq]
  intro g hg
  rw [smul_eq_ren, map_inf, (F.ren g).scalar, (F.ren g).cut, ← smul_eq_ren, h g hg]

omit [Scene F] in
private lemma clear_cut (le : p ≤ q) (x : F) :
    F.cut (q-p) (clear p x) = clear q x ⊓ F.scalar (q.val - p.val) := by
  rw [clear_eq, clear_eq, map_inf, ← F.cut_add, sub_add_cancel, F.cut_scalar,
    add_zero, inf_assoc, inf_eq_right.mpr (F.scalar_anti (sub_nonneg.mpr le))]
  rfl

private lemma independent (P : Post G ι) (d) : Apart P (F.scalar d) :=
  P.supported.apart fun _ _ => smul_scalar ..

private lemma eval_max (P) (d e) : V.eval P (F.scalar (d ⊔ e)) =
    V.eval P (F.scalar d) ⊔ V.eval P (F.scalar e) := by
  rw [F.scalar_sup]
  exact V.eval_inf (independent ..) (independent ..)

variable (R : Spines B A) (fit : V.Fits R.axis)

include fit in
private lemma eval_ker (P) {d} (h : 0 ≤ d) : V.eval P (F.scalar d) =
    P.compound (A := A) (B.age d, fun i => R.axis (B.side i d)) := by
  have n := B.nonneg_iff.mp h
  have e : d = B.rel (B.age d) ⊔ B.axis false (B.side false d) ⊔
    B.axis true (B.side true d) := by
    apply B.extDiv
    · simp [sup_eq_left.mpr n.1]
    · rintro (_|_) <;> simp [sup_eq_left.mpr (n.2 _), sup_eq_right.mpr (n.2 _)]
  rw [P.compound_eq false]
  nth_rw 1 [e]
  rw [V.eval_max, V.eval_max, V.eval_rel P n.1, fit P false (n.2 false), fit P true (n.2 true)]
  rfl

variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable (h : Payload A B.score)
variable [DivisorTheory] [GeometryTheory]
include fit h

private lemma arrow (fp : Apart P s) (fq : Apart Q s) (hp : 0 ≤ p)
    (w : Q.w = P.w - B.D.deg p) (pos : Q.Pos) :
    ∃ a, Epic A P Q a ∧ Apart a s ∧ a.ker = V.eval P (F.scalar p) := by
  let := h.toScene.divisorAlgebra
  let c : Compound A := (B.age p, fun i => R.axis (B.side i p))
  have n := B.nonneg_iff.mp hp
  have l : B.D.deg p = load c := by
    funext i; rw [B.deg_eq]; exact congrArg _ (R.deg (n.2 i)).symm
  rw [l] at w
  obtain ⟨a,e⟩ := exists_op h (c := c) n.1 ((B.mem_pr _).mp p.prop) w pos
  have k : a.ker = V.eval P (F.scalar p) := (e.ker).trans (V.eval_ker R fit P hp).symm
  obtain ⟨g,f,hg⟩ := a.supported.relocate_fix (fp.symm.prod fq.symm)
  obtain ⟨gp,gq⟩ := Prod.mk.inj hg
  refine ⟨g • a,?_,f,?_⟩
  · rw [← gp,← gq]
    exact e.toEpic.smul h.toSeams g
  · rw [← Cut.smul_ker,k,← V.eval_smul,gp,smul_scalar]

theorem grounded (loc : F.Localized) : V.Grounded where
  supply x y := by
    obtain ⟨s,l,h⟩ := (loc x).prod (loc y)
    exact ⟨s,l,supports_prod.mp h⟩
  fresh hs w := Post.exists_apart G ι w hs.supported
  has _ _ _ := V.has ..
  observe {p P s x y w} hs hx hy fp hw := by
    have ax := fp.of_support hs (supp hx p)
    have ay := fp.of_support hs (supp hy p)
    constructor
    · intro xy
      have k : clear p x ≤ clear p y :=
        (F.cut p).monotone (inf_le_inf xy le_rfl)
      have e := V.eval_inf ax ay
      rw [inf_eq_left.mpr k] at e
      exact sup_eq_left.mp e.symm
    · rw [← F.ell_cut_add _ p, ← hw]
      exact V.ell ax ay (integral ..) (integral ..)
  transition {p q P Q w s} hs fp fq le wp wq pos := by
    have n := sub_nonneg.mpr le
    have d : P.w = Q.w - B.D.deg (q-p : B.D.pr) := by
      change _ = Q.w - B.D.deg (q.val - p.val)
      rw [wp,wq,map_sub]; abel
    obtain ⟨a,e,f,k⟩ := V.arrow R fit h fq fp n d pos
    refine ⟨a,e,f,k, fun x hx => ?_⟩
    have g := ((fq.symm.prod (fp.symm.prod f.symm)).symm).of_support hs (supp hx p)
    change a.rev.image (V.eval P (clear p x)) = _
    rw [← V.eval_cut g (integral ..) n d pos e k, clear_cut le,k]
    exact V.eval_inf (fq.of_support hs (supp hx q)) (independent ..)

end OAI.NumberTheory.Langlands.BlochKato.Square.Viewer
