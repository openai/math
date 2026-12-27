module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.FG.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.FG.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Fit

/-!
# Exact Laurent realization

On the finite module category. Also computes rank and finite
kernel. Does not require health.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open Vol

variable {T : Probe} [T.Saturated] {W : Lat T} {d : ℕ}

@[expose] public section
namespace Desk

open scoped LP

variable (D : Desk W.A d)

abbrev Tensor := FG.Extension ((actForm W).comp D.eval)

lemma hasTensor : Nonempty D.Tensor := FG.extends_action _

variable (F : D.Tensor)

theorem tensor_principal {P : Ideal (LP d)} (hn : P ≠ ⊥) {p} (h : P = Ideal.span {p}) :
    Nonempty (cokernel (arrow (D.eval p)) ≅ F.E.obj (FG.quot P)) := by
  have ne : p ≠ 0 := fun e => hn (by rw [h, e]; simp)
  have s : IsSES (arrow (D.eval p)) (F.basis.hom ≫ F.E.map (FG.red P)) :=
    (F.principal _ h (D.mono ne)).2
  exact ⟨(cokernelIsCokernel _).coconePointUniqueUpToIso s.isCokernel⟩

def Flat : Prop :=
  PreservesFiniteLimits F.E ∧
    ∀ P : Ideal (LP d), P.IsPrime → ¬P.IsPrincipal → IsZero (F.E.obj (FG.quot P))

private lemma certify (high : ∀ (P : Ideal (LP d)) [P.IsPrime], ¬P.IsPrincipal →
      FG.Good F.E (FG.quot P) ∧ IsZero (F.E.obj (FG.quot P))) :
    D.Flat F := by
  refine ⟨FG.left_of_prime _ (fun P h => ?_), fun P _ np => (high P np).2⟩
  by_cases g : P.IsPrincipal
  · exact F.good_low (fun _ => D.mono) P g
  · exact (high P g).1

private lemma null_prime (hF : D.Flat F) (P : Ideal (LP d)) (hp : P.IsPrime) (h : P ≠ ⊥) :
    sizeT (F.E.obj (FG.quot P)) = 0 := by
  by_cases p : P.IsPrincipal
  · obtain ⟨x, hx⟩ := p
    have ne : x ≠ 0 := fun e => h (by rw [hx, e]; simp)
    have := D.mono ne
    rw [← sizeT.len_iso (D.tensor_principal F h hx).some]
    simpa using sizeT.len_add_len_cokernel (arrow (D.eval x))
  · exact sizeT.len_of_isZero (hF.2 P hp p)

attribute [-simp] End.one_def End.mul_def

open FG hiding arrow

/-- Identify an action on an isomorphic copy of J from
intertwining for generators. -/
private lemma transport (I : Ideal (LP d)) {J : Form T}
    (π : W.form ⟶ J) (e : J ≅ F.E.obj (quot I)) (he : π ≫ e.hom = F.π I)
    (ψ : LP d →+* End J)
    (h : ∀ i : Fin d, π ≫ (ψ (LP.X i)).coeHom = arrow (D.eval (LP.X i)) ≫ π)
    {p} (hp : IsUnit (ψ p)) : IsUnit (F.fiber I p) := by
  let r : End J ≃+* End (F.E.obj (quot I)) :=
    { e.conj with
      map_add' := fun x y => by
        apply End.coeHom_injective
        change e.inv ≫ (x + y).coeHom ≫ e.hom = _
        rw [End.coeHom_add, Preadditive.add_comp, Preadditive.comp_add]
        rfl }
  suffices r.toRingHom.comp ψ = F.fiber I from this ▸ hp.map r.toRingHom
  apply LP.ext
  intro i
  apply End.coeHom_injective
  rw [← cancel_epi (F.π I), F.π_fiber, ← he]
  change _ ≫ e.inv ≫ (ψ (LP.X i)).coeHom ≫ e.hom = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc]; rfl

section

variable (D : Desk W.A (d+1)) (F : D.Tensor) (G : D.tail.Tensor)
  (ih : D.tail.Flat G)

include ih

/-- J sees units throughout the vertical generic fiber,
by the interior lemma over its coefficient field. -/
private lemma vertical_units (Q : Ideal (LP d)) [hQ : Q.IsPrime] (ne : Q ≠ ⊥)
    (i : G.E.obj (quot Q) ≅ F.E.obj (quot (Q.map LP.skip)))
    (hi : G.π Q ≫ i.hom = F.π (Q.map LP.skip))
    {p : LP (d+1)} (hp : p ∉ Q.map LP.skip) :
    IsUnit (F.fiber (Q.map LP.skip) p) := by
  let J := G.E.obj (quot Q)
  have fin : total J ≠ ⊤ := total_ne_top.mpr (D.tail.null_prime G ih Q hQ ne)
  have small (x) (hx : x ∉ Q) : IsUnit (G.fiber Q x) := by
    have : PreservesFiniteLimits G.E := ih.1
    have := scalar_mono Q x hx
    rw [End.isUnit_iff, G.fiber_apply]
    exact total.isIso_of_mono_of_len_le total_faithful _ le_rfl (ENNReal.cancel_of_ne fin)
  obtain ⟨e,ev,ec⟩ := residue_lift Q _ (G.fiber_zero Q) small

  let A := D.col 0
  obtain ⟨t,tv,tc⟩ := G.desc_action ((actForm W).comp A.lane.subtype)
    (fun x y => (D.tail_commute y.property x).map (actForm W)) Q
  let B : Desk (End J) 1 := (A.restrict.map t).desk
  have h : B.Scalar e := by
    rintro x _ _ ⟨y,_,rfl⟩
    exact ec _ (fun z => tc z y) _

  let s := LP.specialize (residue Q)
  refine D.transport F _ _ i hi (h.mix.comp s) ?_ ?_
  · refine Fin.cases ?_ (fun a => ?_)
    · rw [RingHom.comp_apply, LP.specialize_head, h.fit.val_X, D.eval_X]
      exact tv A.restrict.u.val
    · rw [RingHom.comp_apply, ← LP.skip_X, LP.specialize_skip, D.eval_skip]
      change G.π Q ≫ (baseScalar h.mix (residue Q (LP.X a))).coeHom = _
      rw [h.base, ev]
      exact G.π_fiber Q _
  · have sn : s p ≠ 0 := LP.specialize_ne _ (fun x => (residue_eq_zero Q x).mp) hp
    rw [RingHom.comp_apply, End.isUnit_iff]
    exact h.fit.iso (field_prim sn) total total_faithful fin

private lemma step : D.Flat F := by
  refine D.certify F (fun P hp np => ?_)
  let Q := P.comap LP.skip
  have ne : Q ≠ ⊥ := LP.vertical P np
  have le : Q.map LP.skip ≤ P := Ideal.map_comap_le
  have : Good G.E (quot Q) := by
    have := ih.1
    intro _ _ _ _ h
    exact (h.map G.E).mono
  obtain ⟨g, i, hi⟩ := G.bridge F LP.skip (fun x =>
    congrArg (actForm W) (D.eval_skip x)) this
  by_cases h : P ≤ Q.map LP.skip
  · have high : ¬ Q.IsPrincipal := by
      rintro ⟨x,hx⟩
      apply np
      rw [h.antisymm le, hx, Ideal.map_span, Set.image_singleton]
      infer_instance
    rw [h.antisymm le]
    exact ⟨g,(ih.2 Q inferInstance high).of_iso i.symm⟩
  obtain ⟨x,hx,out⟩ := SetLike.not_le_iff_exists.mp h
  exact F.clears g le hx (D.vertical_units F G ih Q ne i hi out)

end

/-- Simultaneous induction: exactness and killing in high codimension. -/
theorem exact_high : D.Flat F := by
  induction d with
  | zero => exact D.certify F fun P _ h => (h (LP.principal_zero P)).elim
  | succ d ih =>
    obtain ⟨G⟩ := D.tail.hasTensor
    exact D.step F G (ih _ _)

theorem tensor_rank (M : FGModuleCat.{0} (LP d)) :
    sizeT (F.E.obj M) = W.arch.dim * FG.dim M := by
  have := (D.exact_high F).1
  refine FG.filtration (fun M => sizeT (F.E.obj M) = W.arch.dim * FG.dim M) ?_ ?_ ?_ M
  · intro X h
    rw [sizeT.len_of_isZero (F.E.map_isZero h), FG.dim_zero h, Nat.cast_zero, mul_zero]
  · intro P hp
    by_cases h : P = ⊥
    · subst P
      have := FG.bot_iso (R := LP d)
      rw [FG.dim_bot, Nat.cast_one, mul_one, ← sizeT_form]
      exact sizeT.len_iso (F.basis ≪≫ F.E.mapIso (asIso (FG.red ⊥))).symm
    rw [FG.dim_quot h, Nat.cast_zero, mul_zero]
    exact D.null_prime F (D.exact_high F) P hp h
  · intro X Y Z i p s l r
    rw [FG.dim_ses s, Nat.cast_add, mul_add, ← l, ← r]
    exact sizeT.len_shortExact (s.map F.E).shortExact

open FG.Extension

private lemma lattice_free (n : ℕ) : Mono (F.E.obj (FG.free (LP d) n)).hom := by
  have test : Mono (F.E.obj (FG.reg (LP d))).hom := by
    have : Mono W.form.hom := by rw [Lat.form_hom]; infer_instance
    exact mono_of_mono_fac (Form.comm F.basis.inv)
  refine Preadditive.mono_of_cancel_zero _ (fun x hx => ?_)
  suffices x ≫ Form.srcMap (F.E.map (𝟙 _)) = 0 from by simpa using this
  rw [← split_free, Functor.map_sum, Form.srcMap_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have z : x ≫ Form.srcMap (F.E.map (proj i)) = 0 := by
    rw [← cancel_mono (F.E.obj _).hom, Category.assoc, ← Form.comm, ← Category.assoc, hx]
    simp
  rw [F.E.map_comp, Form.srcMap_comp, ← Category.assoc, z, zero_comp]

/-- Realized ordinary torsion maps onto the finite kernel,
and is included monically. -/
theorem tensor_kernel (M : FGModuleCat.{0} (LP d)) :
    IsZero (F.E.obj (FG.tor M)).tgt ∧
    Mono (Form.srcMap (F.E.map (FG.torIn M))) ∧
    ExactPair (Form.srcMap (F.E.map (FG.torIn M))) (F.E.obj M).hom := by
  have := (D.exact_high F).1
  have ht : IsZero (F.E.obj (FG.tor M)).tgt := by
    have hz : sizeT (F.E.obj (FG.tor M)) = 0 := by
      rw [D.tensor_rank, FG.dim_tor, Nat.cast_zero, mul_zero]
    exact (F.E.obj (FG.tor M)).toQ.rank_eq_zero.mp hz
  have := FG.mono_tor M
  refine ⟨ht, inferInstance, ?_⟩
  obtain ⟨f, ex⟩ := FG.detect_tor M
  have : Mono (Form.tgtMap (F.E.map f)) :=
    ((ex.map F.E).map (Form.tgtFunctor _)).mono_iff.mpr (ht.eq_of_src _ _)
  have := D.lattice_free F (FG.dim M)
  rw [← exactPair_comp_mono_iff (Form.tgtMap (F.E.map f)), Form.comm, exactPair_comp_mono_iff]
  exact (ex.map F.E).map (Form.srcFunctor _)

end Desk
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible
