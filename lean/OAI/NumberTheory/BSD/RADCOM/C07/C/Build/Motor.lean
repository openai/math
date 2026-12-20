module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.System
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Scale
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Integration
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Eval
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Assembling the variation and Gram inputs

The actual Eulerian test/Gram identities suffice for the
peeling induction. We also specialize the resulting rules to
length at an evaluation on objects killed to a fixed order.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Eul

namespace RankVar
open QMat

private theorem peel_matrix {s : Finset ℕ} {i : ℕ} {k : Fin 4} {e : Edge} {v : QRow ℕ}
    (hi : i ∈ s) (he : Disjoint s e.supp) (hq : e.q = qb k) (hv : v.Cols s) :
    peel i k e.b v * e.matrix s (unitRow i) = v := by
  rw [peel_eq, QMat.sub_mul, Edge.old_mul he hv, QMat.smul_mul, QMat.sub_mul, rot,
    QMat.mul_assoc, Edge.row_old he _ hi, Edge.row_b he, hq, sub_self, smul_zero, sub_zero]

private theorem point_eq (i : ℕ) (e : Edge) (d) (t : ℚ) :
    (ray i e).point d t = d + (t:ℝ) • (unitRow i - unitRow e.a).sq := by
  rw [← neg_sub (unitRow e.a), QMat.sq_neg, Rat.cast_smul_eq_qsmul]
  simp [ray, LinkRay.point, LinkRay.base, LinkRay.test, LinkRay.dir]

variable {T : Tower} [T.Laws] [Pen.Laws] {C : Sheet} [C.Tensor] [C.Ab]
  [C.Linear KB] [C.Compatible KB] {Y : Tests T C} {J : PSys}

private theorem expansion {ℓ : C.LocLen} (hy : Y.Tuned J (fun A => ℓ.Local A.full) ℓ.obj)
    {S D} {e : Edge} (hd : Disjoint S e.supp) (ha : color e.a = .E) (hb : color e.b = .E) :
    Expansion ℓ S D (Y {e}) := by
  have hs : (Y {e}).supp = e.supp := by rw [hy.supp (.singleton e)]; simp
  have fresh {F : Pen T C} (hf : Good ℓ S D F) : Fresh F.supp {e} := by
    rw [hf.supp]
    exact Fresh.singleton.mpr hd
  refine {
    color := ?_
    disjoint := by rwa [hs]
    fine := hy.fine (.singleton e)
    flat := hy.flat (.singleton e)
    joint := fun hf => hy.prod_joint hf.fine (fresh hf)
    sound := fun hf => hy.prod_sound hf.toSound (fresh hf)
    extension := ?_
  }
  · intro i hi
    simp [hs, Edge.supp] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb
  intro F G a hf hg hom
  have hom' : F.Hom G a := by rwa [Pen.Hom, hf.dom, hg.dom, Set.inter_self]
  obtain ⟨hom₂, heq⟩ := Pen.Hom.prodMap hom' (Pen.Iso.refl (Y {e})).toHom
    (hy.ready hf.fine (fresh hf)) (hy.ready hg.fine (fresh hg)) (hf.supp.trans hg.supp.symm) rfl
  rw [Pen.Hom, Pen.prod_dom, Pen.prod_dom, hf.supp, hg.supp, hf.dom, hg.dom, Set.inter_self] at hom₂
  rw [hf.dom, hg.dom, Set.inter_self] at heq
  exact ⟨_, hom₂, fun hu hv => heq hu ⟨hv,hv⟩⟩

variable [GramTheory]

theorem rate {P : C.Ob → Prop} {μ : C.Ob → ℝ} (hy : Y.Tuned J P μ)
    {F : Pen T C} (hf : F.Sound P) {d} (hd : d ∈ F.dom)
    {r : QRow ℕ} (hr : r.Ray .E) (hc : r.Cols F.supp) {k : ℚ} (hk : 0 ≤ k) :
    μ (F.obj (d + k • r.sq)) = μ (F.obj d) + k * (F.gram Y μ d).quad r.adj := by
  have hd' := hf.domain.add_step hd (hc.sq.rat_smul k) ((HMat.Step.sq hr).rat_smul hk)
  rw [← hf.ep_eq hy.additiveOn hd, ← hf.ep_eq hy.additiveOn hd',
    Pen.gram, ← (hy.tensorial hf).gram_ux hy.test (hf.domain.width hd).on (.of_E hr.tint hc),
    hy.ext_empty hf, ← Rat.cast_smul_eq_qsmul ℝ]
  exact ((hf.shell_ep hy.additiveOn).along hr.tint).eval_add_smul ..

private theorem input {ℓ : C.LocLen} (hy : Y.Tuned J (fun A => ℓ.Local A.full) ℓ.obj) :
    Input ℓ Y where
  real F hf d hd v hc hv := by
    have h := rate hy hf hd hv hc (k := 1) zero_le_one
    simp only [one_smul, Rat.cast_one, _root_.one_mul] at h
    rw [h, add_sub_cancel_left]
  expansion := expansion hy
  link F hf k e hd ha _ hq d hp i hi hc v hv := by
    have pos := hy.positive hf (fun _ h => ℓ.nonneg h) hp
    refine ⟨(gram (F.supp ∪ e.supp) ((F.extSys Y ℓ.obj).bind {e}) d).quad (peel i k e.b v).adj,
      fun t => ?_⟩
    rw [point_eq, hy.gram_bind hf (Fresh.singleton.mpr hd), footprint_singleton,
      (hy.tensorial hf).gram_bind_line hy.test pos (hf.domain.width hp).on hd
        (.unit' hi (hc.trans ha.symm)), HMat.add_quad, HMat.smul_quad]
    rw [← HMat.rowPair_self_re (HMat.push ..), HMat.push_rowPair, peel_matrix hi hd hq hv,
      HMat.rowPair_self_re]
    rfl

theorem variation [C.Rectangle] {ℓ : C.LocLen} (hy : Y.Tuned J (fun A => ℓ.Local A.full) ℓ.obj) :
    HasVariation ℓ Y :=
  (input hy).variation hy

end RankVar

namespace Braid

variable [EvalTheory] [EvalFlatTheory]

private theorem scaler {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}
    {X} (hx : v.Flat d X) (ω : v.Ev) :
    Pen.Scaler (v.Killed d) ω.len.obj X (ω.len.obj X / d) where
  closed h := h.mul_left _
  scale h := by rw [hx.len_mul h, div_mul_eq_mul_div]
  ses h _ h' _ :=
    ⟨h.toExact.id_mul_of_epi h.epi _, hx.mono_id_mul h.mono h', h.epi.id_mul _⟩

theorem motor [GramTheory] [Pen.Laws] : MotorTheory := by
  constructor
  intro T _ _ _ W _ _ _ P _ Γ hv
  have hy := hv.good.tuned_eval Γ.ω
  have hk := hv.good.tuned_eval_killed Γ.ω hv.pos.le
  refine ⟨hv, {
    pos := hv.pos
    variation := RankVar.variation hy
    closed := hy.kClosed
    iso := ?_
    slice := ?_
    tensR := ?_
    rate := ?_
  }⟩
  · rintro F G hf hg hs ⟨_,hi⟩ A _ _
    exact hk.gram_iso hf hg hs hi A
  · intro F hf S hs B _ A ha r hc
    rw [hk.gram_slice hf hs ⟨_,ha⟩ ha.1.on, HMat.quad_onSet,
      (QMat.rowsOn_eq_self_coe ..).mpr hc.adj]
  · intro F hf X hx A _ r
    rw [hk.gram_tensR hf (scaler hx _), HMat.smul_quad, mul_comm]
  · intro F hf A ha r hr
    exact fun hc _ => RankVar.rate hk hf ha hr.coeff hc

end Braid
end OAI.NumberTheory.BSD.RADCOM
