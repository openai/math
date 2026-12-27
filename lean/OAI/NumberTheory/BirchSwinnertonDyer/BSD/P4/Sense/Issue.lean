module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Results
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Nimble

/-!
# Issue the sensor transaction stamps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

open Limits Filter Log


/-! ## High comparison domains -/

def Roomy (x : Wrd I) (d : STw p I) : Prop :=
  d.twist.WideWith (-x.bias Letter.lo d.leg)

namespace Roomy

theorem conc {d} (h : Roomy x d) : Concentrated (S.X x) d :=
  (S.frame x d.leg).toInertia.inZero h

omit [R.World] [LinearOrder I] in
theorem high (x : Wrd I) : ∀ᶠ d in S.rays.high, Roomy x d :=
  (LegTwist.high_iff _).mpr (fun l => (atlas _).wideWith_high (-x.bias Letter.lo l))

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

theorem bias_carry (e : I ↪ K) (l : I → Leg) :
    -(x.reaxis e).bias Letter.lo (carry e l) =
      carry e (-x.bias Letter.lo l) := by
  ext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [Pi.neg_apply, WW.bias_reaxis, show carry e l ∘ e = l by ext; simp, carry_in]
    rfl
  · rw [Pi.neg_apply, WW.bias_apply, WW.margin_of_notMem _ _ _ (by rw [WW.axes_reaxis]; exact fun hj => h (Set.image_subset_range e _ hj)), carry_out _ _ h, carry_out _ _ h]
    simp

theorem nn : 0 ≤ mass S.ref :=
  Refinement.refine_ref_nonneg R p

variable {d : STw p I}

theorem grow (h : Roomy x d) (e : I ↪ K) :
    Roomy (x.reaxis e) (LegTwist.inflateTMap S.ref e d) := by
  change (d.twist.inflate S.ref e).WideWith (-(x.reaxis e).bias _ (carry e d.leg))
  rw [bias_carry, Twist.wideWith_inflate_iff]
  refine ⟨?_, fun i hi => by rw [carry_out _ _ hi]; exact nn S⟩
  simpa [Function.comp_def] using! h

theorem stack (h : Roomy x d) {d' : STw p J} (h' : Roomy y d')
    (e : I ↪ K) (f : J ↪ K) (hd : Disjoint (Set.range e) (Set.range f)) :
    Roomy (x.reaxis e * y.reaxis f) (LegTwist.joinMap S.ref e f d d') := by
  change ((d.twist.inflate S.ref e).boxplus S.ref (d'.twist.inflate S.ref f)).WideWith
    (-(_ * _ : Wrd K).bias _ (carry e d.leg + carry f d'.leg))
  rw [WW.bias_mul, neg_add, bias_carry, bias_carry]
  have he (i) := Set.disjoint_left.mp hd (Set.mem_range_self (f := e) i)
  have hf (j) := Set.disjoint_left.mp hd.symm (Set.mem_range_self (f := f) j)
  apply Twist.WideWith.boxplus_inflate e f hd
  · simpa [Function.comp_def, carry_out _ _ (he _)] using! h
  · simpa [Function.comp_def, carry_out _ _ (hf _)] using! h'
  · intro i hi hj
    simpa [carry_out _ _ hi, carry_out _ _ hj] using nn S

end Roomy

theorem scalar_pMat : IsPMat (SBase.rays p I) S.mat := S.fplus.isPMat _

/-! ## Growth -/

section

variable (e : I ↪ J) (h : S.B.Sub e B)

abbrev matGrow :
    Txn (Obj.change (S.enlarge h.subset)) (Twist.inflateMap S.ref e)
      S.mat (S.withB B).mat :=
  S.fplus.grow e h

theorem lamp_grow :
    Lamp S.scalar (S.withB B).scalar e id (S.matGrow e h) :=
  Lamp.of_rel _ _ S.scalar_pMat (S.withB B).scalar_pMat (Twist.inflateMap_rays _ e _)
    (fun _ => Subtype.ext (S.carry_unet ..))
    ((R.refine p).phase_grow S.n e h).act

theorem issue_grow (x) :
    ∃ A : Txn (Obj.change (S.enlarge h.subset)) (LegTwist.inflateTMap S.ref e)
        (S.X x) ((S.withB B).X (x.reaxis e)),
      S.Stamp (S.withB B) e (.refl _) (S.matGrow e h) A := by
  refine S.exists_stamp _ _ _ _ (LegTwist.inflateTMap_rays _ _ _)
    ((Roomy.high S x).mono (fun _ h => (h.grow S e).conc (S.withB B))) ?_
  intro d k hk
  let D := LegTwist.inflateTMap S.ref e d
  have hz : (S.withB B).Pass (x.reaxis e) D (carry e k) := S.carry_grid B e hk
  have he : (S.withB B).price D (carry e k) = Twist.inflateMap S.ref e (S.price d k) := by
    unfold price
    rw [TMap.add, Twist.inflateMap_lin, S.carry_ucost B]
    rfl
  have h₀ := S.lamp_grow e h
  obtain ⟨δ,r⟩ := Lamp.register (ρ := PeriodMap.id S.per) h₀ rfl
    (S.fixed x d.leg) ((S.withB B).fixed (x.reaxis e) (carry e d.leg)) hk hz
    (fun _ => by rw [grid_carry_in]; rfl)
    (carry_in e k) (fun _ hp => ⟨S.grid_carry_out B e hp, carry_out _ _ hp⟩)
    (show _ = S.price d k from rfl) he
  exact ⟨δ,hz,he,r⟩

end

/-! ## Reduction -/

section

variable {n} (h : n ≤ S.n)

abbrev reduction : PeriodMap S.per (S.withN n).per :=
  ⟨S.reduceA h, S.reduceL h, S.reduce_z h, S.reduce_incl h⟩

abbrev matReduce :
    Txn (Obj.change (S.redOver h)) (TMap.id _) S.mat (S.withN n).mat :=
  (R.refine p).redTxn h S.B

theorem lamp_red :
    Lamp S.scalar (S.withN n).scalar (.refl _) (S.reduceA h) (S.matReduce h) :=
  Lamp.of_rel _ _ S.scalar_pMat (S.withN n).scalar_pMat (.id _)
    (fun _ => rfl) ((R.refine p).phase_red h S.B).act_reduce

theorem issue_red (x) :
    ∃ A : Txn (Obj.change (S.redOver h)) (TMap.id _) (S.X x) ((S.withN n).X x),
      S.Stamp (S.withN n) (.refl _) (.refl _) (S.matReduce h) A := by
  refine S.exists_stamp _ _ _ _ (.id _) ((S.withN n).isPMat x).conc_high ?_
  intro d k hk
  unfold Label
  rw [carry_refl]
  have hz : (S.withN n).Pass x d k := S.red_grid h hk
  have he : (S.withN n).price d k = S.price d k := by
    simp [price, unet_cost_rectangle]
  have h₀ := S.lamp_red h
  obtain ⟨δ,r⟩ := Lamp.register (ρ := S.reduction h) h₀ rfl
    (S.fixed x d.leg) ((S.withN n).fixed x d.leg) hk hz
    (fun _ => (S.reduce_grid_inv _ _ _ h).symm) (fun _ => rfl)
    (fun i hi => (hi ⟨i,rfl⟩).elim)
    (show _ = S.price d k from rfl) he
  exact ⟨δ,hz,he,r⟩

end

/-! ## Stacking -/

variable (e : I ↪ K) (f : J ↪ K)
variable (h : S.B.Sub e C) (g : B.Sub f C) (hd : Disjoint S.B.s B.s)

abbrev matStack :
    Stack (S.tensor h g hd).day (Twist.joinMap S.ref e f)
      S.mat (S.withB B).mat (S.withB C).mat :=
  S.fplus.stack e f h g hd

theorem lamp_stack_left :
    Lamp₂ S.scalar (S.withB C).scalar e id (S.matStack e f h g hd) :=
  Lamp₂.of_rel _ _ (Twist.joinMap_left_rays _ _ _ _) (Twist.joinMap_right_rays _ _ _ _)
    (S.withB B).scalar_pMat (S.withB C).scalar_pMat
    (descends_day_left S.scalar (S.withB C).scalar
      (Twist.joinMap_left_rays _ _ _ _) (Twist.joinMap_right_rays _ _ _ _)
      S.scalar_pMat (S.withB B).scalar_pMat (S.withB C).scalar_pMat _
      (fun _ => Subtype.ext (S.carry_unet ..)))
    (fun i a _ c => ((R.refine p).phase_stack_right S.n e f h g hd c).act i a)

theorem lamp_stack_right :
    Lamp₂ (S.withB B).scalar (S.withB C).scalar f id (S.matStack e f h g hd).flip :=
  Lamp₂.of_rel _ _ (Twist.joinMap_right_rays _ _ _ _) (Twist.joinMap_left_rays _ _ _ _)
    S.scalar_pMat (S.withB C).scalar_pMat
    (descends_day_right (S.withB C).scalar
      (Twist.joinMap_left_rays _ _ _ _) (Twist.joinMap_right_rays _ _ _ _)
      S.scalar_pMat (S.withB B).scalar_pMat (S.withB C).scalar_pMat _ (S.withB B).scalar
      (fun _ => Subtype.ext ((S.withB B).carry_unet ..)))
    (fun j a _ c => ((R.refine p).phase_stack_left S.n e f h g hd c).act j a)

omit [R.World] [LinearOrder I] [LinearOrder J] [LinearOrder K] in
theorem price_join (C : AxBlock (Refinement.Axis 0) K)
    (d d' k k') :
    (S.withB C).price (LegTwist.joinMap S.ref e f d d') (carry e k + carry f k') =
      Twist.joinMap S.ref e f (S.price d k) ((S.withB B).price d' k') := by
  change Twist.joinMap S.ref e f d.twist d'.twist + _ = _
  unfold price
  rw [TMap₂.add₁, TMap₂.add₂, Twist.joinMap_lin₁, Twist.joinMap_lin₂,
    S.carry_ucost C, (S.withB B).carry_ucost C, Net.cost_add]
  exact (add_assoc ..).symm.trans (add_right_comm ..)

private theorem issue_joint (θ : x.ι × y.ι ≃ z.ι)
    (grid : ∀ l, (S.withB C).grid z l =
      ((S.withB C).grid (x.reaxis e * y.reaxis f) l).reindex θ)
    (room : ∀ d : STw p K, Roomy (x.reaxis e * y.reaxis f) d → Roomy z d) :
    ∃ A : Stack (S.tensor h g hd).day (LegTwist.joinMap S.ref e f)
        (S.X x) ((S.withB B).X y) ((S.withB C).X z),
      S.Stamp₂ (S.withB B) (S.withB C) e f θ (S.matStack e f h g hd) A := by
  have dis := h.disjoint g hd
  refine S.exists_stamp₂ _ _ _ _ _ _
    (LegTwist.joinMap_left_rays _ _ _ _) (LegTwist.joinMap_right_rays _ _ _ _) ?_ ?_
  · exact (Roomy.high S x).mono (fun d r => (Roomy.high (S.withB B) y).mono (fun d' r' =>
      (room _ (r.stack S r' e f dis)).conc (S.withB C)))
  intro d d' k k' hk hk'
  let D := LegTwist.joinMap S.ref e f d d'
  have hz : (S.withB C).Pass z D (carry e k + carry f k') := by
    unfold Pass
    rw [grid]
    exact (S.join_grid B C e f hk hk').reindex θ
  have he := S.price_join (B := B) e f C d d' k k'
  let G := (S.withB C).grid z D.leg
  let X := (S.withB C).grid (x.reaxis e) (carry e d.leg)
  let Y := (S.withB C).grid (y.reaxis f) (carry f d'.leg)
  have prod : G = (X.tensor Y).reindex θ := by
    rw [show G = (S.withB C).grid z (carry e d.leg + carry f d'.leg) from rfl,
      grid, grid_mul_add]
  have inv (q a b j l) :
      ((G q)⁻¹).val (θ (a,b)) (θ (j,l)) =
        ((X q)⁻¹).val a j * ((Y q)⁻¹).val b l := by
    rw [prod]
    change (((X.tensor Y q)⁻¹).val.submatrix θ.symm θ.symm) _ _ = _
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have xi i : X (e i) = S.grid x d.leg i := S.grid_carry_in C e i
  have yi j : Y (f j) = (S.withB B).grid y d'.leg j := (S.withB B).grid_carry_in C f j
  have xo {q} (hq) : X q = 1 := S.grid_carry_out C e hq
  have yo {q} (hq) : Y q = 1 := (S.withB B).grid_carry_out C f hq
  let := (S.slice_isPMat x d.leg).day_left_lex (S.tensor h g hd) d.twist
  have hl := S.lamp_stack_left e f h g hd
  have hr := S.lamp_stack_right e f h g hd
  refine (Lamp₂.register (ρ := PeriodMap.id S.per) (ρ' := PeriodMap.id S.per)
    hl rfl hr rfl
    (S.fixed x d.leg) ((S.withB B).fixed y d'.leg) ((S.withB C).fixed z D.leg)
    hk hk' hz θ ?_ ?_ ?_ (show _ = S.price d k from rfl)
    (show _ = (S.withB B).price d' k' from rfl) he).imp fun _ r => ⟨hz, he, r⟩
  · have off (i) := Set.disjoint_left.mp dis (Set.mem_range_self (f := e) i)
    constructor
    · intro i
      simp [carry_out _ _ (off i)]
    · intro i a b j l
      rw [inv, xi, yo (off i)]
      simp [Matrix.one_apply, PeriodMap.id]
  · have off (i) := Set.disjoint_left.mp dis.symm (Set.mem_range_self (f := f) i)
    constructor
    · intro i
      simp [carry_out _ _ (off i)]
    · intro i b a l j
      change ((G (f i))⁻¹).val (θ (a,b)) (θ (j,l)) = _
      rw [inv, yi, xo (off i)]
      simp [Matrix.one_apply, PeriodMap.id]
  · intro q hq hq'
    refine ⟨inv_eq_one.mp ?_, by simp [carry_out _ _ hq, carry_out _ _ hq']⟩
    ext a j : 2
    obtain ⟨⟨a,b⟩,rfl⟩ := θ.surjective a
    obtain ⟨⟨j,l⟩,rfl⟩ := θ.surjective j
    rw [inv, xo hq, yo hq']
    by_cases haj : a = j <;> simp [Matrix.one_apply, haj]

theorem issue_stack (x y) :
    ∃ A : Stack (S.tensor h g hd).day (LegTwist.joinMap S.ref e f)
        (S.X x) ((S.withB B).X y) ((S.withB C).X (x.reaxis e * y.reaxis f)),
      S.Stamp₂ (S.withB B) (S.withB C) e f (.refl _) (S.matStack e f h g hd) A := by
  refine S.issue_joint _ _ _ _ _ _ (fun l => ?_) (fun _ => id)
  ext; rfl

theorem issue_square :
    ∃ A : Stack (S.tensor h g hd).day (LegTwist.joinMap S.ref e f)
        (S.X 1) ((S.withB B).X 1) ((S.withB C).X 1),
      S.Stamp₂ (S.withB B) (S.withB C) e f (Equiv.prodPUnit _)
        (S.matStack e f h g hd) A := by
  refine S.issue_joint _ _ _ _ _ _ ?_ ?_
  · intro l
    change (S.withB C).grid 1 l = ((S.withB C).grid (1*1) l).reindex _
    ext i a b
    cases a; cases b
    simp [Grid.val_reindex, grid_val, basis_mul]
  · intro d
    change Roomy (1*1) d → _
    have : (1*1 : Wrd K).bias Letter.lo d.leg = (1 : Wrd K).bias Letter.lo d.leg := by
      ext; simp [WW.bias]
    simp [Roomy, this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
