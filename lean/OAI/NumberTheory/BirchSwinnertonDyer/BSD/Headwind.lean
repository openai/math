module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.NegativeAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Thickness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conjugation

/-!
# Mirror shifted-step calculation for negative letters

The vanishing results are `savings_thick` and `rising_thick`.
The *matrix identities* are the same as for
positive letters (in white coordinates) — transposed.
To exploit that, one might attempt some upgraded reading of shifted
operations as matrices; instead, we descend the unshifted row/column
calculations from thicker slots, just as in `Thickness`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge Leg.Card
open scoped ObjLinear _root_.Matrix

section

open Limits
variable {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [HasZeroMorphisms C] {F G H : T ⥤ C}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Delays.relief_post {f : G ⟶ H} {k : Cut T}
    (hf : Delays f k) {d : T}
    (g : Sat F G d) (hz : g.append f = 0) :
    g.relax (le_add_of_nonneg_right k.prop) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hf
  ext x y h
  have le : y + -k.val ≤ y := add_le_of_nonpos_right (neg_nonpos.mpr k.prop)
  have r : x + d ≤ y + -k.val := by
    apply le_add_neg_iff_add_le.mpr
    rwa [add_assoc]
  have := ha.app_eq (show y + -k.val = _ from rfl)
  rw [Sat.relax_app, Sat.zero_app, ← cancel_mono (a.app _ _ le_rfl), zero_comp,
    ← g.post r (homOfLE le), Category.assoc, a.pre]
  exact congrArg (fun z => z.app _ _ r) hz

end

variable {C : Context}

lemma reverse_exact (W : WX C) (A B E : Primary) {f : A.obj ⟶ B.obj} {g : B.obj ⟶ E.obj}
    (h : Coeff.Designated f g)
    (x : W.I) {c : W.α → ℝ} (hc : Bound.Lin W.b.u c) (hb : W.b.Light) :
    IsSES (W.station.evalX0 (fun i => WOp.mapMinus B E g x (c i)))
      (W.station.evalX0 (fun i => WOp.mapMinus A B f x (c i))) := by
  have ok (V : Primary) : W.Valid (fun i => Wrd.ins (.minus V) x (c i)) :=
    .ins hb W.allows (C.model.mem_alphabet _) _ hc
  have s := C.model.shortWorks W.b W.B
  refine ses_reprint (s.mapMinus _ _ g x hc (ok B) (ok E)) (s.mapMinus _ _ f x hc (ok A) (ok B)) ?_
  exact fun v hv => (C.model.exactWorks W.b W.B).minus A B E h x c v
    ((ok A).mul hv) ((ok B).mul hv) ((ok E).mul hv)

variable {W : WX C} {ps qs : List (Cut W.T)} {x : W.I} {a b c : ℝ} {τ : ℕ}

section

variable (V : Primary) (i : W.I)

/-! ## Refined fees

Same tightening method as positive.
-/

lemma lower_works (light : W.b.Light) (ab : a ≤ b) :
    W.station.Works .glob 0 (fun _ => WOp.cutoff (.minus V) i b a) :=
  Station.Ports.cutoff _ _ _ _ (fun _ => ab)
    (W.negVoice_ok V i b light) (W.negVoice_ok V i a light)

lemma Loose.save_neg (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi) :
    W.station.Works .glob (-(m • (W.bandCut light i ab).val))
      (fun _ => WOp.rollFee (.minus V) i a b m) := by
  refine via_shift (m • W.bandCut light i ab)
    ((lower_works V i light ab).relax (by simp)) (h.reg_band i light ab m)
    ?_ (by simp) (fun _ => WOp.rollFee_avail i weight (.inr ⟨ab, rfl⟩)) (by simp)
  intro j
  rw [WOp.cost_rollFee, Letter.run_minus, map_neg, map_nsmul (W.dial.eval j), eval_bandCut,
    ← Leg.neg_band, smul_neg, map_neg, map_nsmul]

lemma Loose.pay_neg (h : W.Loose (.clear _)) (light : W.b.Light)
    (ab : a ≤ b) (n : ℕ) (weight : V.obj.DRWeights 0 n) :
    W.station.Works .glob (n • (W.bandCut light i ab).val)
      (fun _ => WOp.rollFee (.minus V) i b a n) := by
  have k := W.works_height light (.minus V) i
    (.const _ b) (.const _ a) (.inl (fun _ => ab))
  refine via_shift ((Letter.minus V).height • W.bandCut light i ab)
    (k.relax (le_add_of_nonneg_left (nsmul_nonneg (W.bandCut light i ab).prop _)))
    (h.reg_band i light ab _) ?_ (by simp)
    (fun _ => WOp.rollFee_avail i weight (.inl ⟨ab, rfl⟩)) (by simp)
  intro j
  rw [WOp.cost_rollFee, Letter.run_minus, map_nsmul, map_nsmul, eval_bandCut]

end

/-! ## Negative-column convention

A negative column reads the transpose of a positive row,
a negative row reads the transpose of a positive column.
-/

namespace Ward
variable (h : W.Ward ps x c) (k : W.Chamber ps x a b τ)
variable (p : Nat.Primes) (r : W.Rear) (V : Primary)
open Module Tray

lemma reads_neg_col (l : Dual ℚ_[p] (V.dR p)) :
    Reads (k.action p r) (solo _) (k.neg p r V c)
      ((h.jetNegRear r V p).col l) (Vapor.row V a b τ c l)ᵀ := by
  rw [jetNegRear_eq]
  exact h.arc_col p r V k l

lemma reads_neg_row (v : V.dR p) :
    Reads (k.action p r) (k.neg p r V c) (solo _)
      ((h.jetNegRear r V p).row (Dual.eval ℚ_[p] _ v)) (Vapor.col V a b τ c v)ᵀ := by
  rw [jetNegRear_eq]
  exact h.arc_row p r V k v

variable (h' : W.Ward qs x c) (t : W.station.Restr ps qs)

lemma res_neg_col (l : Dual ℚ_[p] (V.dR p)) :
    (h.jetNegRear r V p).col l ≫
      resF p h'.orderly t (r.negVoice_ok V x c h'.toHolster.light) =
    resF p h'.orderly t r.valid ≫ (h'.jetNegRear r V p).col l := by
  obtain ⟨a, τ, k, k'⟩ := h.common h'
  refine (h.reads_neg_col k p r V l).square (h'.reads_neg_col k' p r V l)
    (k'.berth.reCore p r t) (fun _ => ?_) (fun _ => k.berth.res_π ..)
    (fun _ _ => res_same k p r t k' _)
  exact (Category.id_comp _).trans (Category.comp_id _).symm

lemma res_neg_row (u : V.dR p) :
    (h.jetNegRear r V p).row (Dual.eval ℚ_[p] _ u) ≫ resF p h'.orderly t r.valid =
    resF p h'.orderly t (r.negVoice_ok V x c h'.toHolster.light) ≫
      (h'.jetNegRear r V p).row (Dual.eval ℚ_[p] _ u) := by
  obtain ⟨a, τ, k, k'⟩ := h.common h'
  refine (h.reads_neg_row k p r V u).square (h'.reads_neg_row k' p r V u)
    (k'.berth.reCore p r t) (fun _ => k.berth.res_ι ..) (fun _ => ?_)
    (fun _ _ => res_same k p r t k' _)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Ward

/-! ## The two matrices

Geometric unary maps and free descent (negative) read in white
coordinates by the transposes as well.
-/

namespace Chamber
variable (h : W.Chamber ps x a b τ) (V : Primary) (p : Nat.Primes)

local notation "ρ" => h.action p Rear.solo
local notation "ν" => Vapor.of p a b τ
local notation "tg" => Glass.towerPlus C.R p

lemma reads_neg_geo (A : Primary) (f : Coeff.GeoMap V.obj A.obj) :
    Reads ρ (h.neg p .solo A b) (h.neg p .solo V b)
      (W.evalG0 tg ps (fun _ =>
        (WAtom.coeff (.ins (.minus A) x b) (.ins (.minus V) x b) f.matrixᵀ).op))
      ((Brume.geo p V A b f).map ν)ᵀ :=
  h.reads_dew p _ _ (Brume.dew_geo p V A b f x).transpose
    (Station.Basic.geo (.atom (.minus A) ()) (.atom (.minus V) ()) x
      (Bound.Lin.const _ b) f.dual (W.negVoice_ok A x b h.toHolster.light)
      (W.negVoice_ok V x b h.toHolster.light))

local notation "dn" => W.evalG0 tg ps (fun _ => WOp.cutoff (Letter.minus V) x b a)

lemma reads_neg_cutoff :
    Reads ρ (h.neg p .solo V b) (h.neg p .solo V a) dn
      ((Brume.asc p V a b).map ν)ᵀ := by
  have e := (Brume.dew_asc p V h.le x).transpose
  rw [Matrix.transpose_one] at e
  exact h.reads_dew p _ _ e (lower_works V x h.toHolster.light h.le)

lemma neg_geo (A : Primary) (f : Coeff.GeoMap V.obj A.obj) (u : V.dR p)
    {ι : Type*} [Fintype ι] (z : ι → AlgebraicClosure ℚ) (v : ι → A.dR p)
    (d : f.DRFormula u z v) :
    W.evalG0 tg ps (fun _ =>
        (WAtom.coeff (.ins (.minus A) x b) (.ins (.minus V) x b) f.matrixᵀ).op) ≫
      (h.ward.jetNeg V p).row (Module.Dual.eval ℚ_[p] _ u) =
    ∑ i, (h.ward.jetNeg A p).row (Module.Dual.eval ℚ_[p] _ (v i)) ≫
      (h.mist p (GJet.embed p τ (z i))).coeHom := by
  rw [h.mist_eq]
  refine ((h.reads_neg_geo V p A f).comp (h.ward.reads_neg_row h p .solo V u)).eq
    (Reads.sum Finset.univ (fun i => (h.ward.reads_neg_row h p .solo A (v i)).comp
      (h.reads_drizzle p (GJet.embed p τ (z i))))) ?_
  simp only [Matrix.smul_mul, Matrix.one_mul]
  rw [← Matrix.transpose_mul, Vapor.geo_col V A f le_rfl u z v d]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]

/-! ## Vanishing at the two fees

Mirror of the calculation for positive. For negative, the free
operation is descent. It kills certain columns by matrix test;
this gives also vanishing for descent at improved fee (on the same
thickness but fewer columns), via thickening.
-/

local notation "j" => h.ward.jetNeg V p
local notation "q" => W.bandCut h.toHolster.light x h.le

lemma descent_zero (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - τ), l u = 0) :
    (j).col l ≫ dn = 0 :=
  ((h.ward.reads_neg_col h p .solo V l).comp (h.reads_neg_cutoff V p)).eq
    (Reads.zero ..)
    (by rw [← Matrix.transpose_mul,
      Vapor.row_asc_zero_thick V le_rfl le_rfl h.le l hl, Matrix.transpose_zero])

lemma savings_payback (m : ℕ)
    {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - τ), l u = 0) :
    ((W.evalG tg ps (-(m • (q).val))
      (fun _ => WOp.rollFee (.minus V) x a b m)).prepend ((j).col l)).relax
      (le_add_of_nonneg_right (m • q).prop) = 0 := by
  have down := (W.loose_bounded (.clear _) h.bounded).save_neg V x h.toHolster.light h.le m weight
  have le := neg_nonpos.mpr (m • q).prop
  have f := h.orderly.relaxed tg down (lower_works V x h.toHolster.light h.le) le (by simp)
  have hz := h.descent_zero V p l hl
  unfold evalG0 at hz
  rw [← f] at hz
  ext s t r : 1
  have st : s ≤ t := by simpa using r
  rw [Sat.relax_app, Sat.prepend_app, Sat.zero_app, ← Sat.post _
    (add_le_of_nonpos_right le) (homOfLE st), ← Category.assoc]
  exact (congrArg (fun g => g.app s ≫ _) hz).trans Limits.zero_comp

lemma savings_thick (m : ℕ)
    {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - m - τ), l u = 0) :
    (W.evalG tg ps (-(m • (q).val))
      (fun _ => WOp.rollFee (.minus V) x a b m)).prepend ((j).col l) = 0 := by
  have down := (W.loose_bounded (.clear _) h.bounded).save_neg V x h.toHolster.light h.le m weight
  have w := h.wide (τ + m)
  refine h.relent tg W.one_ok down.tgt rfl (w.savings_payback V p m weight l ?_) _ ?_
  · rwa [Nat.cast_add, add_comm, sub_add_eq_sub_sub]
  · have t := h.from_wide (n := τ + m) rfl
    refine (Sat.descend_prepend_of _ (h.orderly.restrG t down.src tg) _ _ _ _
      (w.ward.res_neg_col p .solo V h.ward t l)).trans ?_
    rw [w.orderly.descend tg down _ _ h.orderly]
    rfl

/-! Paid ascension vanishes against certain rows, since the same row
postcomposed with a delay goes through descent.
-/

local notation "ξ" => ν (Brume.xi p a b)
local notation "ev" => Module.Dual.eval ℚ_[p] _

lemma row_factor (k : ℕ)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ∃ f : W.stage tg ps 1 ⟶ W.stage tg ps 1, Delays f (k • q) ∧ ∃ g,
      (j).row (ev u) ≫ f = dn ≫ g := by
  obtain ⟨M, hM⟩ := Vapor.col_asc_fil (τ := τ) V le_rfl le_rfl h.le k u hu
  refine ⟨_, (h.delays_xi p).pow k, draw ρ (h.neg p .solo V a) (solo _) Mᵀ, ?_⟩
  have l := (h.ward.reads_neg_row h p .solo V u).comp (Reads.act ρ (ξ ^ k))
  rw [map_pow ρ] at l
  refine l.eq ((h.reads_neg_cutoff V p).comp (Reads.draw ..)) ?_
  rw [← Matrix.transpose_mul, hM, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul,
    map_pow]

local notation "up" n => W.evalG tg ps (n • Subtype.val q)
    (fun _ => WOp.rollFee (Letter.minus V) x b a n)

lemma rising_payback (k : ℕ)
    (weight : V.obj.DRWeights 0 τ)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ((up τ).append ((j).row (ev u))).relax
      (le_add_of_nonneg_right (k • q).prop) = 0 := by
  obtain ⟨f, hf, g, e⟩ := h.row_factor V p k u hu
  have le : 0 ≤ τ • (q).val + 0 := by rw [add_zero]; exact (τ • q).prop
  have u' := (W.loose_bounded (.clear _) h.bounded).pay_neg V x h.toHolster.light h.le τ weight
  have trip := h.orderly.trip_back tg u' (lower_works V x h.toHolster.light h.le) le (by simp)
  have kill := restrG tg (h.orderly u'.src) h.restricts _ List.mem_cons_self
  refine hf.relief_post _ ?_
  ext s t r : 1
  rw [Sat.append_app, Sat.append_app, Category.assoc, ← NatTrans.comp_app,
    e, NatTrans.comp_app, ← Category.assoc, Sat.zero_app]
  have z := congrArg (fun f => f.app s t (by rw [add_zero]; exact r)) trip
  rw [Sat.comp_app (y := t) _ _ r (by simp)] at z
  have : (up τ).app s t r ≫ (dn).app t = 0 := z.trans (kill.eq_zero _ r)
  rw [this, Limits.zero_comp]

lemma rising_thick (n : ℕ) (le : τ ≤ n)
    (weight : V.obj.DRWeights 0 n)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (τ - n)) :
    (up n).append ((j).row (ev u)) = 0 := by
  have tx := (W.loose_bounded (.clear _) h.bounded).pay_neg V x h.toHolster.light h.le n weight
  have w := h.wide n
  have e : n = τ + (n - τ) := by omega
  refine h.relent tg tx.src W.one_ok e (w.rising_payback V p (n - τ) weight u ?_) _ ?_
  · rwa [Nat.cast_sub le, neg_sub]
  · have t := h.from_wide e
    refine (Sat.descend_append_of _ _ (h.orderly.restrG t tx.tgt tg) _ _ _
      (w.ward.res_neg_row p .solo V h.ward t u)).trans ?_
    rw [w.orderly.descend tg tx _ _ h.orderly]
    rfl

end Chamber
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
