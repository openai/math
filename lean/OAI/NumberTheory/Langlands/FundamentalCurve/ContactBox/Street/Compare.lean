module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street

/-!
# From kernels to preimages of downsets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street

open LocalLaw Finset
attribute [local instance 10] Ranked.metricSpace RankMetric.topologicalLattice RankMetric.orderClosedTopology

variable {I : Type} [Fintype I] {B : Street I} {w u : Shape I}

/-- Downset. -/
def Down (B : Street I) {w} (x : (B.b w).L) := ∃ s, x = (B.b w).cube.cut s

private lemma down_induction (P : ∀ w, (B.b w).L → Prop)
    (bot : ∀ w, P w ⊥) (top : ∀ w, P w ⊤)
    (closed : ∀ w, IsClosed {x | P w x})
    (inf : ∀ w x y, P w x → P w y → P w (x ⊓ y))
    (lift : ∀ {u w} (S : u.Slice w), B.lift S ⊤ = ⊤ → ∀ x, P u x → P w (B.lift S x))
    {x : (B.b w).L} (hx : B.Down x) : P w x := by
  classical
  obtain ⟨s,rfl⟩ := hx
  by_cases hs : UpperEvent s
  swap; · rw [(B.b w).cube.cut_invalid hs]; exact bot w
  refine cut_induction _ (closed w) (fun a => ?_) (top w) (inf w) hs
  rw [fan, Grid.cut_iUnion _ (fun i => ray_upper i (a i))]
  simp_rw [Brick.cut, ← Finset.sup_univ_eq_iSup]
  suffices ∀ s : Finset I, ∀ w, P w (s.sup fun i => (B.b w).axis i (a i)) from this _ w
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using bot
  | @insert i s hi ih =>
    intro w
    rw [sup_insert]
    rcases le_or_gt (a i) 0 with ha|ha
    · rw [Frame.axis_bot _ _ ha, bot_sup_eq]; exact ih w
    rcases le_or_gt (w i) (a i) with hb|hb
    · rw [Frame.axis_top _ _ hb, top_sup_eq]; exact top w
    let u := w.set i (w i - a i) (sub_pos.mpr hb)
    let S : u.Slice w := .ofInterval _ _ _ _ ha.le le_rfl hb
    have hb : B.lift S ⊥ = (B.b w).axis i (a i) := (B.fits S).bot
    have ht : B.lift S ⊤ = ⊤ := (B.fits S).top.trans ((B.b w).axis_width i)
    have e (t : Finset I) (hit : i ∉ t) :
        B.lift S (t.sup fun j => (B.b u).axis j (a j)) =
          (B.b w).axis i (a i) ⊔ (t.sup fun j => (B.b w).axis j (a j)) := by
      induction t using Finset.induction_on with
      | empty => simpa
      | @insert j t _ ih =>
        simp only [mem_insert, not_or] at hit
        rw [sup_insert, map_sup, (B.fits S).axis, S.shift_other (Ne.symm hit.1), add_zero,
          ht, inf_top_eq, hb, ih hit.2, sup_sup_sup_comm,sup_idem,sup_insert]
    rw [← e s hi]
    exact lift S ht _ (ih u)

namespace Action

variable (T U : B.Action)

/-- Preorder by preimages on downsets. -/
def Refines : Prop := ∀ ⦃w x⦄, B.Down x → (T.act w).pre x ≤ (U.act w).pre x

lemma continuous_pre (w) : Continuous (T.act w).pre := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_rdist, dist_eq_rdist]
  exact add_le_add ((T.act w).gap_pre_le ..) ((T.act w).gap_pre_le ..)

lemma compare {J : Type*} [Fintype J] (p : J → B.Action)
    (hk : ∀ w, (⨅ j, (p j).ker w) ≤ T.ker w) {x : (B.b w).L} (hx : B.Down x) :
    (⨅ j, ((p j).act w).pre x) ≤ (T.act w).pre x := by
  refine down_induction (B := B)
    (fun u y => (⨅ j, ((p j).act u).pre y) ≤ (T.act u).pre y) hk ?_ ?_ ?_ ?_ hx
  · intro u; exact le_top.trans ((T.act u).le_pre _)
  · intro u
    apply isClosed_le _ (T.continuous_pre _)
    have hh : Continuous (⨅ j, ((p j).act u).pre) := by
      rw [← inf_univ_eq_iInf]
      exact Continuous.finset_inf fun j _ => (p j).continuous_pre u
    simpa only [← iInf_apply] using hh
  · intro u x y h k
    rw [RMap.pre_inf]
    exact le_inf ((iInf_mono fun j => ((p j).act u).pre_mono inf_le_left).trans h)
      ((iInf_mono fun j => ((p j).act u).pre_mono inf_le_right).trans k)
  · intro u v S h x k
    have eq (t : B.Action) : (t.act v).pre (B.lift S x) = B.lift S ((t.act u).pre x) := by
      rw [t.pre,h,top_inf_eq]
    simp_rw [eq]
    apply le_trans _ (OrderHomClass.monotone _ k)
    let f : InfTopHom _ _ := { B.lift S with map_top' := h }
    rw [← inf_univ_eq_iInf, ← inf_univ_eq_iInf]
    exact (map_finset_inf f _ _).ge

lemma refines_iff : T.Refines U ↔ T.kerMark ≤ U.kerMark := by
  constructor
  · intro h w
    exact h (x := (⊥ : (B.b w).L)) ⟨∅,(B.b w).cube.cut_empty.symm⟩
  · intro h w x hx
    simpa using U.compare (fun _ : Unit => T) (fun v => by simpa using h v) hx

variable {T U} {R S : B.Action}

lemma ker_mul_right (h : T.kerMark ≤ U.kerMark) (R : B.Action) :
    (T*R).kerMark ≤ (U*R).kerMark :=
  fun w => (R.act w).pre_mono (h w)

lemma ker_mul (h : T.kerMark ≤ U.kerMark) (k : R.kerMark ≤ S.kerMark)
    (a : Commute R U) (b : Commute S U) :
    (T*R).kerMark ≤ (U*S).kerMark := by
  apply (ker_mul_right h R).trans
  rw [← a.eq, ← b.eq]
  exact ker_mul_right k _

lemma pre_eq (h : T.kerMark = U.kerMark) {x : (B.b w).L}
    (hx : B.Down x) : (T.act w).pre x = (U.act w).pre x :=
  le_antisymm ((T.refines_iff U).mpr h.le hx) ((U.refines_iff T).mpr h.ge hx)

end Action
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street
