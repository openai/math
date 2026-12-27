module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Join

/-!
# Action through a scale cut

Consider strip a family's prices through a given background
(`PState.flow`, through-cost). The family can depend affinely on
background scales, provided its zero-future version has background
prices. The recession principle then holds through this cut, by
another description as infimum of corrected prices (see Correction).

Through-costs on stocks are a direct special case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales
namespace PState

variable [Finite Λ] [Nonempty Λ] (S : PState F Λ)

lemma regular : Regular (fun s => price none (S.eval s)) where
  short := S.short.map _
  add s t := (S.join s t).recession _
  smul _ _ := by rw [eval_times, price_dilate]
  lower t := ⟨(S.eval t).lip, fun s => by
    have h := (abs_le.mp ((S.join s t).move none)).1
    linarith⟩

def lin : Scales →ₗ[ℝ≥0] ℝ := S.regular.correction.choose

lemma correction : Correction (fun s => price none (S.eval s)) S.lin :=
  S.regular.correction.choose_spec

def loss : Channel F → ℝ
  | none => 0
  | some u => S.gap u

lemma tends_lin (c : Channel F) :
    Tendsto (fun s => price c (S.eval s) - S.lin s) stream (𝓝 (-S.loss c)) := by
  cases c with
  | none => simpa [loss] using S.correction.tends_zero
  | some u =>
    have h := S.correction.tends_zero.sub (S.tendsto_gap u)
    rw [zero_sub] at h
    exact h.congr (fun s => by rw [deficit]; ring)

/-- Suitable bill for measuring price through background. Adding
background scales combines with a baseline family of the same shape. -/
def Tame (f : Scales → Config F Λ) : Prop :=
  Short f ∧ ∃ z : Scales → Config F Λ,
    (∀ c s, price c (z s) = price c (S.eval s)) ∧
    ∀ s t, Config.Join (f s) (z t) (f (s+t))

def flow (c : Channel F) (f : Scales → Config F Λ) : ℝ :=
  limUnder lex fun s => price c (f s) - price c (S.eval s)

omit [Nonempty Λ] in
lemma tame_eval : S.Tame S.eval :=
  ⟨S.short, _, fun _ _ => rfl, S.join⟩

omit [Nonempty Λ] in
@[simp] lemma flow_eval (c : Channel F) : S.flow c S.eval = 0 := by
  exact Tendsto.limUnder_eq (by simp)

namespace Tame
variable {S} {f g h : Scales → Config F Λ}

lemma bound (hf : S.Tame f) (c : Channel F) (s) :
    |price c (f s) - price c (S.eval s)| ≤ (f 0).lip := by
  obtain ⟨z,e,j⟩ := hf.2
  simpa only [e,zero_add] using (j 0 s).swap.move c

lemma tends (hf : S.Tame f) (c : Channel F) :
    Tendsto (fun s => price c (f s) - price c (S.eval s)) stream (𝓝 (S.flow c f)) :=
  DeskAux.tendsto_bdd lex (.of_forall fun _ => abs_le.mp (hf.bound ..))

lemma tends_lin (hf : S.Tame f) (c : Channel F) :
    Tendsto (fun s => price c (f s) - S.lin s) stream (𝓝 (S.flow c f - S.loss c)) := by
  rw [sub_eq_add_neg]
  simpa only [sub_add_sub_cancel] using (hf.tends c).add (S.tends_lin c)

lemma minimal (hf : S.Tame f) (c : Channel F) (s) :
    S.flow c f - S.loss c ≤ price c (f s) - S.lin s := by
  obtain ⟨z,e,j⟩ := hf.2
  refine S.correction.minimal (hf.1.map (price c)) ?_ (hf.tends_lin c) s
  intro x y
  simpa only [e] using (j x y).recession c

lemma through_le (hf : S.Tame f) (hg : S.Tame g) (hh : S.Tame h) (c : Channel F)
    (le : ∀ s, price c (h (s+s)) ≤ price c (f s) + price none (g s)) :
    S.flow c h ≤ S.flow c f + S.flow none g := by
  have lim := (hf.tends_lin c).add (hg.tends_lin none)
  rw [show S.loss none = 0 from rfl, sub_zero, sub_add_eq_add_sub] at lim
  apply (sub_le_sub_iff_right (S.loss c)).mp
  refine ge_of_tendsto lim (.of_forall fun s => ?_)
  refine (hh.minimal c (s+s)).trans ?_
  rw [map_add, sub_add_sub_comm]
  exact sub_le_sub_right (le s) _

lemma le_global (hf : S.Tame f) (c : Channel F) :
    S.flow c f ≤ S.flow none f := by
  obtain ⟨z,e,j⟩ := hf.2
  simpa using S.tame_eval.through_le hf hf c
    (fun s => by simpa only [e] using (j s s).swap.recession c)

lemma dil_le (hf : S.Tame f) (hg : S.Tame g) (a : ℝ≥0)
    (d : ∀ s, g (a • s) = (f s).dilate a) :
    S.flow none g ≤ a * S.flow none f := by
  have lim := (hf.tends_lin none).const_mul (a:ℝ)
  rw [loss,sub_zero] at lim
  refine ge_of_tendsto lim (.of_forall fun s => ?_)
  simpa [loss,d,NNReal.smul_def,mul_sub] using hg.minimal none (a • s)

lemma dil_eq (hf : S.Tame f) (hg : S.Tame g) {a : ℝ≥0} (ha : a ≠ 0)
    (d : ∀ s, g (a • s) = (f s).dilate a) :
    S.flow none g = a * S.flow none f := by
  refine (hf.dil_le hg _ d).antisymm ?_
  have i := hg.dil_le hf a⁻¹ (fun s => by
    conv_rhs => arg 2; rw [← smul_inv_smul₀ ha s]
    rw [d]; simp [ha])

  rw [NNReal.coe_inv, le_inv_mul_iff₀ (by exact_mod_cast pos_of_ne_zero ha)] at i
  exact i

lemma gap_limit (hf : S.Tame f) (u : Submean F) :
    Tendsto (fun s => deficit u (f s)) stream
      (𝓝 (S.gap u + (S.flow none f - S.flow (some u) f))) :=
  ((S.tendsto_gap u).add ((hf.tends none).sub (hf.tends (some u)))).congr
    (fun s => by unfold deficit; ring)

end Tame
end PState

/-! ## Through-costs -/

namespace Stock

/-- Pay through the stock by adducing observations of its symbol. -/
def plus (X : Stock F A) (W : Config F A) (s : Scales) :=
  X.state.eval s + W.pull X.sym

variable (X : Stock F A)

lemma join_plus {U V W : Config F A} (h : Config.Join U V W) (s t) :
    Config.Join (X.plus U s) (X.plus V t) (X.plus W (s+t)) :=
  (X.state.join ..).add (h.pull _)

lemma zero_plus (c : Channel F) (W : Config F A) (s) :
    price c (X.plus (W.dilate 0) s) = price c (X.state.eval s) :=
  ((X.holds s).spare_pull W).price_eq c

lemma tame (W : Config F A) : X.state.Tame (X.plus W) :=
  ⟨X.state.short.map _, _, fun c => X.zero_plus c W, X.join_plus (.self _)⟩

namespace CoreImpl

lemma tendsto_through (c : Channel F) (W : Config F A) :
    Tendsto (fun s => price c (X.state.eval s + Config.pull X.sym W) - price c (X.state.eval s))
      stream (𝓝 (X.through c W)) :=
  (X.tame W).tends _

lemma through_le_global (c : Channel F) (W : Config F A) :
    X.through c W ≤ X.through none W :=
  (X.tame W).le_global c

lemma through_zero (c : Channel F) : X.through c 0 = 0 :=
  Tendsto.limUnder_eq (by simp)

lemma through_collapse (c : Channel F) (W : Config F A) :
    X.through c (W.dilate 0) = 0 := by
  apply tendsto_nhds_unique (tendsto_through ..)
  exact tendsto_const_nhds.congr (fun s => (sub_eq_zero.mpr (X.zero_plus ..)).symm)

lemma through_map (f : A → B) (c : Channel F) (W : Config F B) :
    (X.map f).through c W = X.through c (Config.pull f W) := by
  unfold through
  simp only [Config.pull_pull]
  rfl

lemma through_dilate (W : Config F A) (t : ℝ≥0) :
    X.through none (W.dilate t) = t * X.through none W := by
  rcases eq_or_ne t 0 with rfl|h
  · simp [through_collapse]
  exact (X.tame W).dil_eq (X.tame _) h (by
    simp [plus, PState.eval_times, Config.dil_pull])

lemma through_join (c : Channel F) {U V W : Config F A}
    (j : Config.Join U V W) :
    X.through c W ≤ X.through c U + X.through none V :=
  (X.tame U).through_le (X.tame V) (X.tame W) c
    (fun s => (X.join_plus j s s).recession c)

lemma tendsto_sub (c : Channel F) (U V : Config F A) :
    Tendsto (fun s => price c (X.plus U s) - price c (X.plus V s)) stream
      (𝓝 (X.through c U - X.through c V)) := by
  simp only [plus]
  simpa only [sub_sub_sub_cancel_right] using
    (tendsto_through X c U).sub (tendsto_through X c V)

lemma through_mono (c : Channel F) {U V : Config F A}
    (le : ∀ s, price c (X.plus U s) ≤ price c (X.plus V s)) :
    X.through c U ≤ X.through c V :=
  le_of_tendsto_of_tendsto' (tendsto_through ..) (tendsto_through ..)
    (fun _ => sub_le_sub_right (le _) _)

lemma through_eq (c : Channel F) {U V : Config F A}
    (e : ∀ s, price c (X.plus U s) = price c (X.plus V s)) :
    X.through c U = X.through c V :=
  (through_mono X c (fun _ => (e _).le)).antisymm (through_mono X c (fun _ => (e _).ge))

lemma through_move (c : Channel F) {U V W : Config F A}
    (j : Config.Join U V W) :
    |X.through c W - X.through c U| ≤ (X.plus V 0).lip := by
  refine le_of_tendsto (tendsto_sub X c W U).abs (.of_forall fun s => ?_)
  simpa using (X.join_plus j s 0).move c

lemma through_zero_extra (c : Channel F) (U V : Config F A) :
    X.through c (U + V.dilate 0) = X.through c U := by
  refine through_eq X c fun s => ?_
  simp only [plus,Config.pull_add_config,← add_assoc]
  exact (((X.holds s).up_left _).spare_pull V).price_eq c

lemma through_add (c : Channel F) (U V : Config F A) :
    X.through c (U+V) ≤ X.through c U + X.through none V := by
  have := through_join X c ((Config.Join.self U).add (Config.Join.self V).swap)
  rwa [through_zero_extra, add_comm (U.dilate 0), through_zero_extra] at this

lemma plus_cons (o : Obs F A) (W : Config F A) (s) :
    X.plus (o ::ₘ W) s = o.pull X.sym ::ₘ X.plus W s := by simp [plus]

lemma through_le_record (c : Channel F) (W : Config F A) (x) (f : A → B) :
    X.through c W ≤ X.through c (.record x f ::ₘ W) :=
  through_mono X c (fun _ => by rw [plus_cons, Obs.pull_record]; exact price_le_record ..)

lemma through_held (c : Channel F) {W : Config F A} {x} {f : A → B}
    (h : ∀ s, (X.plus W s).Holds x (f ∘ X.sym)) :
    X.through c (.record x f ::ₘ W) = X.through c W :=
  through_eq X c (fun s => by rw [plus_cons, Obs.pull_record]; exact (h s).price_record ..)

lemma tendsto_tariff (o : Obs F A) (W : Config F A) (k) :
    Tendsto (fun s => (o.pull X.sym).tariff (X.plus W s) k) stream
      (𝓝 (X.tariff o W k)) := by
  have t := (tendsto_sub X none (o.change k ::ₘ W) (o ::ₘ W)).div_const (o.2.size : ℝ)
  simp only [plus_cons] at t
  exact t

lemma isTariff (o : Obs F A) (W : Config F A) : IsTariff (X.tariff o W) :=
  .limit (d' := fun s => (o.pull X.sym).tariff (X.plus W s))
    (.of_forall fun _ => Obs.isTariff _ _) (fun _ => tendsto_tariff X o W _)

/-! ### Adjoining -/

lemma eval_adjoin_splice (U : Config F A) (s t) :
    (X.adjoin U).state.eval (splice X.bound s t) = X.plus (U.dilate (t X.bound)) s := by
  rw [eval_adjoin, splice_here, splice_left X.supp.dep]
  rfl

lemma tendsto_through_adjoin (U W : Config F A) (c : Channel F) :
    Tendsto (fun t => X.through c (U.dilate t + W) - X.through c (U.dilate t))
      Scales.high (𝓝 ((X.adjoin U).through c W)) := by
  refine tendsto_fresh X.bound (tendsto_through ..) _ (fun t => ?_)
  simp only [eval_adjoin_splice]
  exact (tendsto_sub ..).congr fun s => by
    simp only [plus, Config.pull_add_config, ← add_assoc]
    rfl

lemma gap_limit (u : Submean F) (W : Config F A) :
    Tendsto (fun s => deficit u (X.plus W s)) stream
      (𝓝 (X.state.gap u + (X.through none W - X.through (some u) W))) :=
  (X.tame W).gap_limit u

lemma gap_limit_adjoin (u : Submean F) (W : Config F A) :
    Tendsto (fun t => X.state.gap u +
        (X.through none (W.dilate t) - X.through (some u) (W.dilate t)))
      Scales.high (𝓝 ((X.adjoin W).state.gap u)) := by
  refine tendsto_fresh X.bound ((X.adjoin W).state.tendsto_gap u) _ (fun t => ?_)
  simp only [eval_adjoin_splice]
  exact gap_limit ..

lemma le_gap_adjoin (u : Submean F) (W : Config F A) (t : ℝ≥0) :
    X.through none (W.dilate t) - X.through (some u) (W.dilate t) ≤
      (X.adjoin W).state.gap u - X.state.gap u := by
  rw [le_sub_iff_add_le']
  refine ge_of_tendsto (gap_limit_adjoin ..) ?_
  filter_upwards [(eventually_ge_atTop t).filter_mono Scales.high_le] with s hs
  obtain ⟨s,rfl⟩ := exists_add_of_le hs
  have h := through_join X (some u) (.ray W t s)
  simp only [through_dilate, NNReal.coe_add, add_mul] at h ⊢
  linarith

lemma through_dil_lower (c : Channel F) (W : Config F A) :
    ∃ C : ℝ, ∀ t : ℝ≥0, t * X.through none W ≤ X.through c (W.dilate t) + C := by
  cases c with
  | none => exact ⟨0, by simp [through_dilate]⟩
  | some u =>
    refine ⟨(X.adjoin W).state.gap u - X.state.gap u, fun t => sub_le_iff_le_add'.mp ?_⟩
    simpa [through_dilate] using le_gap_adjoin X u W t

/-! ### Basic entropy bounds -/

lemma through_ent (d : Base) (f : A → B) :
    X.through none {Obs.record d.place f} = (X.map f).entropy d := by
  rw [entropy, through_map]; rfl

lemma entropy_nonneg (d : Base) : 0 ≤ X.entropy d := by
  simpa only [through_zero] using! through_le_record X none 0 d.place id

lemma entropy_add (d d' : Base) :
    X.entropy (d+d') ≤ X.entropy d + X.entropy d' :=
  through_join X none (.singleton (Config.Join.record ..))

lemma entropy_smul {t : ℝ} (ht : 0 ≤ t) (d : Base) :
    X.entropy (t • d) = t * X.entropy d := by
  have h := through_dilate X {Obs.record d.place id} ⟨t,ht⟩
  rw [Config.dil_singleton, Obs.dil_record_base] at h
  exact h

lemma entropy_le (d : Base) :
    X.entropy d ≤ ‖d‖ * Real.log (Nat.card X.values) := by
  refine le_of_tendsto (tendsto_through ..) (.of_forall fun s => ?_)
  rw [Config.pull_singleton, Obs.pull_record, Config.plus_singleton]
  have h := (X.holds s).price_copy none d.place
  have : dist (0 : Point) d.place = ‖d‖ := by
    change dist (Space.ofBase _ 0) (Space.ofBase _ d) = _
    rw [Space.isometry_ofBase.dist_eq, dist_zero_left]
  rw [this] at h
  exact h

lemma entropy_map_le (f : A → B) (d : Base) :
    (X.map f).entropy d ≤ X.entropy d := by
  rw [← through_ent]
  refine through_mono X none fun s => ?_
  simp only [plus,Config.pull_singleton,Obs.pull_record,Config.plus_singleton]
  exact Config.price_det _ _ _ (fun _ _ => congrArg f)

lemma entropy_pair (f : A → B) (g : A → C) (d : Base) :
    (X.map fun a => (f a, g a)).entropy d ≤ (X.map f).entropy d + (X.map g).entropy d := by
  simp only [← through_ent]
  refine (through_mono X none ?_).trans (through_add ..)
  intro s
  simp only [plus,Config.pull_add_config,Config.pull_singleton,Obs.pull_record]
  apply Config.price_weaken _ (by rw [Config.tiny_add]; simp)
  rw [Config.spare_rec]
  intro l l' h
  exact Prod.ext
    (Config.holds_record (f := f ∘ X.sym) (by simp) l l' h)
    (Config.holds_record (f := g ∘ X.sym) (by simp) l l' h)

lemma through_free (f : A → B) (v : Base) (h : (X.map f).entropy v = 0)
    (c : Channel F) (t) (W : Config F A) :
    X.through c (Config.dilate t {Obs.record v.place f} + W) = X.through c W := by
  apply le_antisymm
  · rw [add_comm]
    refine (through_add ..).trans ?_
    rw [through_dilate, through_ent,h,mul_zero,add_zero]
  rw [Config.dil_singleton, Obs.dil_record, Multiset.singleton_add]
  exact through_le_record ..

lemma through_adjoin_free (f : A → B) (v : Base) (h : (X.map f).entropy v = 0) :
    (X.adjoin {Obs.record v.place f}).through = X.through := by
  funext c W
  refine tendsto_nhds_unique (tendsto_through_adjoin ..)
    (tendsto_const_nhds.congr (fun t => ?_))
  have e := through_free X f v h c t 0
  rw [add_zero, through_zero] at e
  rw [through_free X f v h, e, sub_zero]

lemma step_zero {Y : Stock F A} {e : Axis} {p : Y.Label → X.Label}
    (hp : Function.Surjective p) (hy : Y.sym = X.sym ∘ p)
    (le : ∀ s, (X.state.eval s).pull p ≤ Y.state.eval s) :
    X.Step e Y := by
  refine ⟨0,p,0,0,hp,hy,by simp,by simp,fun s => ?_⟩
  simpa [Base.place] using And.intro (le s) (Y.holds s)

lemma continues_adjoin (W : Config F A) (e : Axis) : X.Continues e (X.adjoin W) where
  steps := .single (step_zero X Function.surjective_id rfl (fun s => by
    rw [eval_adjoin,Config.pull_id]
    exact Multiset.le_add_right ..))
  le f d := by
    rw [← through_ent, ← through_ent]
    refine le_of_tendsto (tendsto_through_adjoin ..) (.of_forall fun t => ?_)
    exact sub_le_iff_le_add'.mpr (through_add ..)

lemma ready_map {e : Axis} (he : X.Ready e) (f : A → B) (hf : Set.InjOn f X.values) :
    (X.map f).Ready e := by
  have copy (c : Channel F) (x : Point) (U : Config F A) :
      X.through c (.record x f ::ₘ U) = X.through c (.record x id ::ₘ U) :=
    through_eq X c (fun s => by
      simp only [plus_cons,Obs.pull_record]
      exact Config.price_det_eq _ _ _ (fun _ _ =>
        ⟨hf (X.sym_mem _) (X.sym_mem _), congrArg _⟩))
  constructor
  · obtain ⟨i,h⟩ := he.behind
    exact ⟨i,fun s => (h s).post f⟩

  intro c W t ht
  have E : (X.map f).entropy e.val = X.entropy e.val := by
    rw [← through_ent]
    exact copy none _ 0
  rw [E, through_map, through_map, Config.pull_cons, Obs.pull_record, Function.id_comp,
    copy, Config.pull_shift, he.free_shift _ _ ht]

end CoreImpl
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
