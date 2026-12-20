module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.CrossLower
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.CrossUpper

/-!
# Wire boxes

Basic isomorphisms; volume zero. Repetition of a box costs nothing.
Then transfer simple switch bounds and opposite power bounds
to these boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open scoped Classical

namespace QBox

variable {A B E F I J : Type}

/-- Bare wire to center. -/
@[instance_reducible] def coreWire (A : Type) [Fintype A] : QBox A Unit where
  C := A
  s _ := 0
  col c a _ := if a = c then 1 else 0

/-- Bare wire to transverse. -/
@[instance_reducible] def outer (E : Type) : QBox E E where
  C := Unit
  s _ := 0
  col _ a i := if a = i then 1 else 0

@[instance_reducible] def repeatOn (x : QBox A E) (I : Type) [Fintype I] : QBox (I × A) E :=
  stack I (fun _ => x)

/-- Simple bare wire on repeated rows. -/
@[instance_reducible] def band (I E : Type) [Fintype I] : QBox (I × E) E :=
  (outer E).repeatOn I

lemma full_coreWire (A : Type) [Fintype A] : (coreWire A).Full :=
  Lit.full fun a => ⟨_, (coreWire A).column a, (), fun _ => rfl⟩

lemma lit_outer (E : Type) : (outer E).Lit :=
  fun a => ⟨_, (outer E).column (), a, fun _ => rfl⟩

lemma full_outer (E : Type) [Finite E] : (outer E).Full := (lit_outer E).full

lemma iso_outer_prod (A B : Type) :
    (outer (A × B)).Iso ((outer A).prod (outer B)) (.refl _) (.refl _) := by
  refine ⟨(Equiv.prodUnique Unit Unit).symm, fun _ => (add_zero _).symm, ?_⟩
  rintro c ⟨a,b⟩ ⟨a',b'⟩
  by_cases h : b = b' <;> simp [outer, prod, h]

lemma iso_repeat (x : QBox A E) (I : Type) [Fintype I] :
    (x.repeatOn I).Iso ((coreWire I).prod x) (.refl _) (Equiv.uniqueProd E Unit).symm := by
  refine ⟨.sigmaEquivProd _ _, fun _ => (zero_add _).symm, ?_⟩
  simp [repeatOn, stack, coreWire, prod, Equiv.sigmaEquivProd]

lemma Full.repeatOn [Finite A] {x : QBox A E} (hx : x.Full) (I : Type) [Fintype I] :
    (x.repeatOn I).Full :=
  ((full_coreWire _).prod hx).iso (x.iso_repeat I).symm

lemma lit_band (I E : Type) [Fintype I] : (band I E).Lit := by
  rintro ⟨i,e⟩
  refine ⟨_, (band I E).column ⟨i,()⟩, e, ?_⟩
  simp [band, repeatOn, outer, stack, ite_and]

lemma full_band (I E : Type) [Fintype I] [Finite E] : (band I E).Full := (lit_band I E).full

lemma Iso.repeatOn {x : QBox A E} {y : QBox B F} {e j} (h : x.Iso y e j)
    [Fintype I] [Fintype J] (i : I ≃ J) :
    (x.repeatOn I).Iso (y.repeatOn J) (i.prodCongr e) j := by
  obtain ⟨p,hs,hc⟩ := h
  refine ⟨i.sigmaCongr (fun _ => p), fun _ => hs _, ?_⟩
  rintro ⟨k,c⟩
  change ∀ _ _, _ = (y.repeatOn J).col ⟨i k,p c⟩ _ _
  simp [QBox.repeatOn, stack, hc]

variable [Fintype I] [Fintype J]

lemma iso_power_repeat (x : QBox A E) :
    ((x.repeatOn I).power J).Iso ((x.power J).repeatOn (J → I))
      (.arrowProdEquivProdArrow ..) (.refl _) := by
  let e : (J → Σ _ : I, x.C) ≃ (Σ _ : J → I, J → x.C) :=
    { toFun := fun c => ⟨fun j => (c j).1, fun j => (c j).2⟩
      invFun := fun c j => ⟨c.1 j, c.2 j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, fun _ => rfl, ?_⟩
  simp [power, repeatOn, stack, Fintype.prod_ite_zero, e, funext_iff]

lemma iso_power_outer (E : Type) :
    ((outer E).power J).Iso (outer (J → E)) (.refl _) (.refl _) := by
  let e : (J → Unit) ≃ Unit :=
    ⟨fun _ => (), fun _ _ => (), fun _ => rfl, fun _ => rfl⟩
  exact ⟨e, by simp [power, outer], by simp [power, outer, Fintype.prod_ite_zero, funext_iff]⟩

lemma iso_power_band (I E J : Type) [Fintype I] [Fintype J] :
    ((band I E).power J).Iso (band (J → I) (J → E)) (.arrowProdEquivProdArrow ..) (.refl _) :=
  (iso_power_repeat _).trans ((iso_power_outer _).repeatOn (.refl _))

lemma Iso.perm {A' B' : Type} {x : QBox A E} {y : QBox B F} {e i}
    (h : x.Iso y e i) (p : A ≃ A') (q : B ≃ B') {e' : A' ≃ B'} (hp : ∀ a, e' (p a) = q (e a)) :
    (x.perm p).Iso (y.perm q) e' i :=
  (((x.iso_perm p).symm.trans h).trans (y.iso_perm q)).congr
    (p.surjective.forall.mpr (by simp [hp])) (fun _ => rfl)

lemma Iso.shift {x : QBox A E} {y : QBox B F} {e i}
    (h : x.Iso y e i) (s : ℝ) :
    (x.shift s).Iso (y.shift s) e i := by
  obtain ⟨p,hs,hc⟩ := h
  exact ⟨p, by simp [QBox.shift, hs], hc⟩

lemma shift_prod (x : QBox A E) (y : QBox B F) (s : ℝ) :
    (x.prod y).shift s = (x.shift s).prod y := by
  simp [shift, prod]
  ext; exact add_right_comm ..

end QBox

namespace Sep.Fare
open QBox

variable (f : Fare)

lemma w_coreWire [Law.VolRules] (A : Type) [Fintype A] :
    f.w (coreWire A) = 0 := by
  rw [w_def, ← Law.vol_wire (R := A) f.law 1 0]
  refine Law.vol_iso _ _ (e := Equiv.prodUnique A Unit) ⟨?_, fun _ => rfl, ?_⟩
  · exact fun _ _ _ => and_iff_left (fun _ => rfl)
  · simp [plant, coreWire, Gen.wire, Matrix.one_apply]

lemma w_outer [Law.VolRules] (E : Type) [Finite E] :
    f.w (outer E) = 0 := by
  rw [w_def, ← Law.vol_wire (R := E) f.law 1 f.z]
  refine Law.vol_iso _ _ (e := Equiv.uniqueProd E Unit) ⟨?_, fun _ => rfl, ?_⟩
  · exact fun _ _ _ => and_iff_right (fun _ => rfl)
  · simp [plant, outer, Gen.wire, Matrix.one_apply]

variable {A E F : Type} {x : QBox A E}

section
variable [Law.VolRules] [Finite A] [Nonempty A] [Finite E]

lemma w_repeat (hx : x.Full) (I : Type) [Fintype I] [Nonempty I] :
    f.w (x.repeatOn I) = f.w x := by
  rw [f.w_iso (x.iso_repeat _), w_prod _ (full_coreWire _) hx, w_coreWire, zero_add]

lemma w_band (I E : Type) [Fintype I] [Nonempty I] [Finite E] [Nonempty E] :
    f.w (band I E) = 0 :=
  (f.w_repeat (full_outer _) _).trans (f.w_outer _)

lemma gain_repeat [Finite F] (hx : x.Full) (y : QBox A F)
    (I : Type) [Fintype I] [Nonempty I] :
    f.gain (x.repeatOn I) (y.repeatOn I) = f.gain x y := by
  rw [f.gain_iso (x.iso_repeat _) (y.iso_repeat _),
    f.gain_iso (iso_prod_flip ..) (iso_prod_flip ..), f.gain_prod hx _ (full_coreWire _)]

end

/-- Coordinates certifying the tensor of a wire. -/
private structure Lead (x : QBox A E) where
  c : A → x.C
  e : A → E
  col : ∀ a b, x.col (c b) a (e b) = if a = b then 1 else 0
  cover : ∀ c' a i, x.col c' a i ≠ 0 → c' = c a ∧ i = e a

private def pair [Finite E] [Finite F] {y : QBox A F} (l : Lead x) (r : Lead y) :
    Routes ((x.tag y).plant f.z) where
  x
    | false, a => (.inl (l.c a), .inl (l.e a))
    | true, a => (.inr (r.c a), .inr (r.e a))
  col := by
    rintro (_|_)
    · exact l.col
    · exact r.col
  cover := by
    rintro a ⟨c|c,i|i⟩ h
    · obtain ⟨rfl,rfl⟩ := l.cover _ _ _ h
      exact ⟨false,a,rfl⟩
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain ⟨rfl,rfl⟩ := r.cover _ _ _ h
      exact ⟨true,a,rfl⟩
  tag := by
    use 0
    rintro (_|_) _ (_|_) _ h <;> first | rfl | cases h.1 rfl

private abbrev nearLead (A : Type) [Fintype A] : Lead (coreWire A) where
  c := id
  e _ := ()
  col _ _ := rfl
  cover := by simp [coreWire]

private abbrev farLead (A : Type) : Lead (outer A) where
  c _ := ()
  e := id
  col _ _ := rfl
  cover := by simp [outer]

private abbrev shiftLead (l : Lead x) (s : ℝ) : Lead (x.shift s) :=
  ⟨l.c,l.e,l.col,l.cover⟩

section
variable [Price.ScoreRules] [Law.VolRules] [WidthAPI] [StripAPI]

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

lemma gain_near (A : Type) [Fintype A] [Nonempty A] (t : ℝ) {J : ℝ} (hJ : 0 < J) :
    f.gain (coreWire A) ((outer A).shift (-t)) ≤ burst f.h (Real.log (Nat.card A)) J t := by
  rw [gain, w_coreWire, sub_zero]
  refine f.switch_upper (f.pair (nearLead A) (shiftLead (farLead A) _))
    (plant_in ..) (.inl ⟨?_,?_⟩) ?_ hJ
  · ext; simp [Routes.view, pair, plant_rel]
    exact imp_congr_right fun _ => ⟨fun h => Sum.inl.inj h, congrArg _⟩
  · ext; simp [Routes.view, pair, plant_rel]
  · rintro (_|_) _
    · rfl
    · exact zero_add _

lemma gain_far (A : Type) [Fintype A] [Nonempty A] (t : ℝ) {J : ℝ} (hJ : 0 < J) :
    f.gain (outer A) ((coreWire A).shift (-t)) ≤ burst f.h (Real.log (Nat.card A)) J t := by
  rw [gain, w_outer, sub_zero]
  refine f.switch_upper (f.pair (farLead A) (shiftLead (nearLead A) _))
    (plant_in ..) (.inr ⟨?_,?_⟩) ?_ hJ
  · ext; simp [Routes.view, pair, plant_rel]
  · ext; simp [Routes.view, pair, plant_rel]
    exact imp_congr_right fun _ => ⟨fun h => Sum.inr.inj h, congrArg _⟩
  · rintro (_|_) _
    · rfl
    · exact zero_add _

end

private abbrev bandLead (A : Type) [Fintype A] : Lead (band A A) where
  c a := ⟨a.1,()⟩
  e a := a.2
  col := by simp [band, repeatOn, outer, stack, ite_and]
  cover := by
    rintro ⟨c,⟨⟩⟩ a i h
    simp [band, repeatOn, outer, stack] at h
    rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

private abbrev permLead (l : Lead x) (p : A ≃ A) : Lead (x.perm p) where
  c a := l.c (p.symm a)
  e a := l.e (p.symm a)
  col := by simp [perm, l.col]
  cover := fun _ _ _ h => l.cover _ _ _ h

open Filter Real

lemma gain_band_swap [Prism.WireAPI] [Law.VolRules] [Gen.GetsRules] :
    ∀ᶠ t : ℝ in atTop, ∀ (R : Type) [Fintype R] [Nonempty R], log (Nat.card R) = t →
      0.22 * f.h * √t ≤ f.gain (band R R) ((band R R).perm (.prodComm ..)) := by
  filter_upwards [f.cross_lower] with t ht R _ _ h
  rw [gain, w_band, sub_zero, w_tag_flip]
  refine ht h (plant_in ..) (f.pair (permLead (bandLead R) _) (bandLead R))
    (by rintro (_|_) _ <;> rfl) ?_
  rintro (_|_) <;>
    ext p a b <;>
    simp [Routes.view, pair, plant_rel, dest]
  · exact and_comm.trans (and_congr_right' (imp_congr_right fun _ =>
      ⟨fun e => congrArg Sigma.fst (Sum.inl.inj e), by intro e; rw [e]⟩))
  · exact fun _ => imp_congr_right fun _ =>
      ⟨fun e => congrArg Sigma.fst (Sum.inr.inj e), by intro e; rw [e]⟩

lemma gain_big_swap [Prism.WireAPI] [Law.VolRules] [Gen.GetsRules]
    (E R : Type) [Fintype E] [Nonempty E] [Fintype R] [Nonempty R]
    (h : f.h * √(log (Fintype.card E)) = 0.5) :
    let u := (band E E).repeatOn R
    let v := u.perm ((Equiv.refl R).prodCongr (.prodComm E E))
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J], Fintype.card J = m →
      0.11 * √m ≤ f.gain (u.power J) (v.power J) := by
  have hl : 0 < log (Fintype.card E) := by
    by_contra! hle
    rw [sqrt_eq_zero_of_nonpos hle, mul_zero] at h; norm_num at h
  intro u v
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually f.gain_band_swap]
    with m hm J _ e
  let T := J → E
  let b := band T T
  let b' := b.perm (.prodComm ..)
  let i := Equiv.arrowProdEquivProdArrow J (fun _ => R) (fun _ => E × E)
  let j := Equiv.arrowProdEquivProdArrow J (fun _ => E) (fun _ => E)
  let k := i.trans ((Equiv.refl (J → R)).prodCongr j)
  have hu : (u.power J).Iso (b.repeatOn (J → R)) k (.refl _) :=
    (iso_power_repeat _).trans ((iso_power_band E E J).repeatOn (.refl _))
  have hv : (v.power J).Iso (b'.repeatOn (J → R)) k (.refl _) :=
    hu.perm ((Equiv.refl J).arrowCongr ((Equiv.refl R).prodCongr (.prodComm E E)))
      ((Equiv.refl (J → R)).prodCongr (.prodComm T T)) (fun _ => rfl)
  rw [f.gain_iso hu hv, gain_repeat _ (full_band ..)]
  refine le_trans ?_ (hm T (by simp [T, Nat.card_eq_fintype_card, log_pow, e]))
  rw [sqrt_mul (by positivity)]
  apply le_of_eq
  linear_combination -0.22 * √m * h

end Sep.Fare

namespace QBox

variable {A E : Type}

lemma mix_cancel (x : QBox A E) (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) :
    (x.mix g).mix g.symm = x := by simp [mix]; rfl

lemma mix_shift (x : QBox A E) (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) (s : ℝ) :
    (x.shift s).mix g = (x.mix g).shift s := rfl

private lemma pass_outer [Fintype A] (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) :
    ∃ p, (outer A).mix g ≤ (outer A).pass p := by
  let u := (outer A).mix g
  let p : (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun v i => ∑ a, v a * u.col () a i
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨p, le_of_columns ?_⟩
  rintro ⟨⟩
  exact (((outer A).pass p).column ()).like fun a i => by simp [pass, p, u, outer]

end QBox

namespace Sep.Fare
open QBox Real

variable (f : Fare) [Price.ScoreRules]

private lemma gain_outer_mix [Law.VolRules] {A E : Type} [Fintype A] [Nonempty A] [Finite E]
    (x : QBox A E) (g : (A → ℚ) ≃ₗ[ℚ] (A → ℚ)) :
    f.gain (outer A) (x.mix g) ≤ f.gain (outer A) x := by
  rw [← gain_mix _ (full_outer _) _ g.symm, mix_cancel, gain, gain,
    w_mix _ (full_outer _)]
  obtain ⟨p,hp⟩ := pass_outer g.symm
  exact sub_le_sub_right (f.w_tag_pass ((full_outer A).mix _) p .id hp le_rfl) _

lemma gain_gate [WidthAPI] [VolAPI] [StripAPI]
    (I E : Type) [Fintype I] [Nonempty I] [Fintype E] [Nonempty E]
    (g : (I × E → ℚ) ≃ₗ[ℚ] (I × E → ℚ)) (t : ℝ) {J : ℝ} (hJ : 0 < J) :
    f.gain (band I E) (((band I E).mix g).shift (-t)) ≤
      2 * burst f.h (log (Fintype.card I)) J (t/2) := by
  refine (f.gain_triangle (full_band ..) ((full_outer (I × E)).shift (-(t/2))) _).trans ?_
  rw [band, two_mul, ← Nat.card_eq_fintype_card]
  apply add_le_add
  · rw [f.gain_iso ((outer E).iso_repeat I) ((iso_outer_prod ..).shift _),
      shift_prod, gain_prod _ (full_coreWire _) _ (full_outer _)]
    exact f.gain_near I _ hJ
  · rw [show -t = -(t/2)+ -(t/2) by ring, ← shift_shift,
      gain_shift _ (full_outer _), ← mix_shift]
    refine (f.gain_outer_mix ..).trans ?_
    rw [f.gain_iso (iso_outer_prod ..) ((iso_repeat ..).shift _),
      shift_prod, gain_prod _ (full_outer _) _ (full_outer _)]
    exact f.gain_far I _ hJ

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
