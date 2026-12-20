module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Seq
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomLaws
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Pure query realizations on Desk frames

The actual queried core `zone` and `shift` satisfy exact laws for

* zero pulse,
* right translation,
* desk sums,
* desk isomorphisms.

The shift for queries on one coordinate also has a singleton formula
(`shift_single`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open Sheet
open scoped Quaternion

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    {d₁ d₂ d : Desk} {I J : Type} [Fintype I] [Fintype J]

theorem pulseCol_apply (p : I → Pulse) (k j) :
    pulseCol p k j = (p k).q := rfl

theorem pulseCol_zero : pulseCol (0 : I → Pulse) = 0 :=
  QMat.ext fun _ _ => rfl

theorem pulseCol_comp (p : J → Pulse) (f : I → J) :
    pulseCol (p ∘ f) = QMat.select f * pulseCol p :=
  QMat.ext fun i j => by rw [QMat.select_mul_apply]; rfl

theorem pulseCol_rt (p : I → Pulse) (z : Z G) :
    pulseCol (fun k => (p k).rt z) = pulseCol p * QMat.scalar z.s :=
  QMat.ext fun i j => by rw [QMat.mul_scalar_apply]; rfl

theorem due_comp (i : NW) (p : J → Pulse) {f : I → J} (hf : Function.Bijective f) :
    r.due i p = r.due i (p ∘ f) :=
  ((Equiv.ofBijective f hf).sum_comp (fun j => r.toll i (p j))).symm

theorem due_split {K : Type} [Fintype K] {f : I ↪ K} {g : J ↪ K} (s : Split f g)
    (i : NW) (p : K → Pulse) :
    r.due i p = r.due i (p ∘ f) + r.due i (p ∘ g) := by
  rw [due, ← s.equiv.sum_comp (fun k => r.toll i (p k)), Fintype.sum_sum_type]
  rfl

theorem shift_sum (s : Desk.Sum d₁ d₂ d)
    (h₁ : d₁.P.base.PosDef) (h₂ : d₂.P.base.PosDef) (i p) :
    r.shift d i p =
      r.shift d₁ i (p ∘ s.left.anc) + r.shift d₂ i (p ∘ s.right.anc) := by
  have t : PinSum s.left.toPinEmb s.right.toPinEmb := ⟨s.anc, s.pin⟩
  have h : d.P.floor = s.anc.block d₁.P.floor d₂.P.floor :=
    HMat.ext <| QMat.inv_eq_of_mul_eq_one (t.base_inv h₁.mul_inv h₂.mul_inv)
  rw [shift, shift, shift, Kit.M, Kit.M, Kit.M, h, Split.block_quad, mul_add,
    pulseCol_comp, pulseCol_comp, r.due_split s.anc]
  exact add_add_add_comm _ _ _ _


theorem shift_iso (e : Desk.Iso d₁ d₂) (h₁ : d₁.P.base.PosDef) (i p) :
    r.shift d₂ i p = r.shift d₁ i (p ∘ e.anc) := by
  have h : d₂.P.floor.select e.anc = d₁.P.floor :=
    (e.seen_eq h₁ (.refl _)).trans (HMat.select_id _)
  have he : (QMat.select e.anc).adj * QMat.select e.anc = 1 := by
    rw [QMat.adj_mul_select (t := Finset.univ) e.anc.injective
      (by rw [e.anc_surj.range_eq, Finset.coe_univ]), QMat.diagId_univ]
  rw [shift, shift, Kit.M, Kit.M, ← h, pulseCol_comp,
    r.due_comp i p (f := e.anc) ⟨e.anc.injective, e.anc_surj⟩]
  hmat [he]

omit [Fintype I] in
private theorem quad_scalar (A : HMat I) (x : QCol I) (q : ℍ) :
    A.quad (x * QMat.scalar q) = Quaternion.normSq q * A.quad x := by
  have h : QMat.scalar q * (QMat.scalar q).adj = Quaternion.normSq q • 1 := by
    rw [QMat.adj_scalar, ← QMat.scalar_mul, Quaternion.self_mul_star, QMat.scalar_real]
  hmat [h]

variable [r.QueryLaw]

theorem zone_le (d : Desk) (i p) :
    r.zone d i p ≤ W.νη.cut (d.core (r.kit i)) := by
  rw [Desk.core_eq]
  exact r.query_le ..

theorem zone_zero (d : Desk) (i) :
    r.zone d i 0 = W.νη.cut (d.core (r.kit i)) := by
  rw [Desk.core_eq]
  exact r.query_zero ..

theorem zone_code (d : Desk) (i p) :
    r.Φ.Code (d.board (r.kit i)).widen (r.zone d i p) :=
  r.query_code ..

theorem zone_tr (d : Desk) (i p) (z : Z G) :
    r.Φ.tr (d.board (r.kit i)).widen (r.zone d i p) z =
      r.zone d i (fun k => (p k).rt z) :=
  r.query_tr ..

theorem zone_iso (e : Desk.Iso d₁ d₂) (i p) :
    r.zone d₂ i p =
      (W.νη.arr (e.retag (r.kit i))).map (r.zone d₁ i (p ∘ e.anc)) := by
  rw [Desk.Iso.retag_boardMap]
  exact r.query_iso _ _ _ _ e.anc_surj e.full_atom

theorem zone_sum (s : Desk.Sum d₁ d₂ d) (i p) :
    r.zone d i p =
      r.zone d₁ i (p ∘ s.left.anc) * r.zone d₂ i (p ∘ s.right.anc) := by
  rw [zone,
    r.query_split _ _ _ s.atomSplit s.left.preserving_atom s.right.preserving_atom,
    s.left.trans_shade, s.right.trans_shade]
  rfl

theorem shift_zero (d : Desk) (i) : r.shift d i 0 = 0 := by
  simp [shift, due, toll_zero, Kit.M, pulseCol_zero]

theorem shift_tr (d : Desk) (i p) (z : Z G) :
    r.shift d i (fun k => (p k).rt z) = z.R * r.shift d i p := by
  have hd : r.due i (fun k => (p k).rt z) = z.R * r.due i p := by
    simp [due, toll_rt, Finset.mul_sum]
  rw [shift, shift, hd, pulseCol_rt, Kit.M, Kit.M, quad_scalar, z.normSq_s]
  ring

theorem shift_single (d : Desk) (i p) (k : d.I)
    (hp : ∀ j ≠ k, p j = 0) :
    r.shift d i p =
      r.toll i (p k) + a * (Quaternion.normSq (p k).q * d.P.floor.diagonal k) := by
  classical
  have hc : pulseCol p = QMat.unitCol k * QMat.scalar (p k).q := by
    refine QMat.ext fun j _ => ?_
    rw [pulseCol_apply, QMat.mul_scalar_apply, QMat.unitCol_apply]
    split
    · subst j
      rw [one_mul]
    · rw [zero_mul, hp _ (by assumption)]
      rfl
  rw [shift, due, Finset.sum_eq_single_of_mem k (Finset.mem_univ k) (by simp +contextual [hp, toll_zero]),
    Kit.M, hc, quad_scalar, HMat.quad_unitCol]
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Room
