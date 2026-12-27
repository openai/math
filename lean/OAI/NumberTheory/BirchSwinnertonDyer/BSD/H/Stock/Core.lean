module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DeskDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CoreImpl


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

namespace Stock

/-! ### Through-pressure -/
variable (X : Stock F A)

lemma tendsto_through (c : Channel F) (W : Config F A) :
    Tendsto (fun s => price c (X.state.eval s + Config.pull X.sym W) - price c (X.state.eval s))
      Scales.lex (𝓝 (X.through c W)) := by
  exact CoreImpl.tendsto_through X c W

lemma through_le_global (c : Channel F) (W : Config F A) :
    X.through c W ≤ X.through none W := by
  exact CoreImpl.through_le_global X c W

lemma through_dilate (W : Config F A) (t : ℝ≥0) :
    X.through none (W.dilate t) = t * X.through none W := by
  exact CoreImpl.through_dilate X W t

lemma isTariff (o : Obs F A) (W : Config F A) : IsTariff (X.tariff o W) := by
  exact CoreImpl.isTariff X o W

lemma tendsto_through_adjoin (U W : Config F A) (c : Channel F) :
    Tendsto (fun t => X.through c (U.dilate t + W) - X.through c (U.dilate t))
      Scales.high (𝓝 ((X.adjoin U).through c W)) := by
  exact CoreImpl.tendsto_through_adjoin X U W c

lemma through_map (f : A → B) (c : Channel F) (W : Config F B) :
    (X.map f).through c W = X.through c (Config.pull f W) := by
  exact CoreImpl.through_map X f c W

lemma through_zero (c : Channel F) : X.through c 0 = 0 := by
  exact CoreImpl.through_zero X c

/-! ### Entropy -/

lemma entropy_nonneg (d : Base) : 0 ≤ X.entropy d := by
  exact CoreImpl.entropy_nonneg X d

lemma entropy_le (d : Base) :
    X.entropy d ≤ ‖d‖ * Real.log (Nat.card X.values) := by
  exact CoreImpl.entropy_le X d

lemma entropy_add (d d' : Base) :
    X.entropy (d+d') ≤ X.entropy d + X.entropy d' := by
  exact CoreImpl.entropy_add X d d'

lemma entropy_smul {t : ℝ} (ht : 0 ≤ t) (d : Base) :
    X.entropy (t • d) = t * X.entropy d := by
  exact CoreImpl.entropy_smul X ht d

lemma entropy_map_le (f : A → B) (d : Base) :
    (X.map f).entropy d ≤ X.entropy d := by
  exact CoreImpl.entropy_map_le X f d

lemma entropy_pair (f : A → B) (g : A → C) (d : Base) :
    (X.map fun a => (f a, g a)).entropy d ≤ (X.map f).entropy d + (X.map g).entropy d := by
  exact CoreImpl.entropy_pair X f g d

lemma entropy_prod (Y : Stock F B) (d : Base) :
    (X.prod Y).entropy d = X.entropy d + Y.entropy d := by
  exact CoreImpl.entropy_prod X Y d

lemma entropy_pi [Fintype I] {D : I → Type} (Y : (i : I) → Stock F (D i)) (d : Base) :
    (pi Y).entropy d = ∑ i, (Y i).entropy d := by
  exact CoreImpl.entropy_pi Y d

lemma entropy_full [Finite A] [Nonempty A] (d : Base) :
    (full F A).entropy d = ‖d‖ * Real.log (Nat.card A) := by
  exact CoreImpl.entropy_full d

/-! ### Continuations and promotion -/

lemma continues_prod_left (Y : Stock F B) (e : Axis) :
    X.Continues e ((X.prod Y).map Prod.fst) := by
  exact CoreImpl.continues_prod_left X Y e

lemma continues_prod_right (Y : Stock F B) (e : Axis) :
    Y.Continues e ((X.prod Y).map Prod.snd) := by
  exact CoreImpl.continues_prod_right X Y e

lemma continues_pi [Fintype I] {D : I → Type} (Y : (i : I) → Stock F (D i)) (i : I) (e : Axis) :
    (Y i).Continues e ((pi Y).map fun z => z i) := by
  exact CoreImpl.continues_pi Y i e

lemma continues_adjoin (W : Config F A) (e : Axis) : X.Continues e (X.adjoin W) := by
  exact CoreImpl.continues_adjoin X W e

lemma continues_promote (e : Axis) : X.Continues e (X.promote e) := by
  exact CoreImpl.continues_promote X e

lemma ready_promote (e : Axis) : (X.promote e).Ready e := by
  exact CoreImpl.ready_promote X e

lemma entropy_promote (e : Axis) : (X.promote e).entropy e.val = X.entropy e.val := by
  exact CoreImpl.entropy_promote X e

/-- Adding receding copies in already free directions, to enforce
spectral support. All through-costs (hence all entropies) stay unchanged. -/
lemma through_adjoin_free (f : A → B) (v : Base) (h : (X.map f).entropy v = 0) :
    (X.adjoin {Obs.record v.place f}).through = X.through := by
  exact CoreImpl.through_adjoin_free X f v h

lemma ready_map {e : Axis} (he : X.Ready e) (f : A → B) (hf : Set.InjOn f X.values) :
    (X.map f).Ready e := by
  exact CoreImpl.ready_map X he f hf

lemma entropy_zero_of_also {v : Base} (h : X.Also v) : X.entropy v = 0 := by
  exact CoreImpl.entropy_zero_of_also X h

lemma ready_residual {e : Axis} (he : X.Ready e) (f : A → B) :
    (X.adjoin {Obs.record e.val.place f}).Ready e := by
  exact CoreImpl.ready_residual X he f

lemma entropy_residual {e : Axis} (he : X.Ready e) (f : A → B) :
    (X.adjoin {Obs.record e.val.place f}).entropy e.val =
      X.entropy e.val - (X.map f).entropy e.val := by
  exact CoreImpl.entropy_residual X he f

lemma eval_adjoin (W : Config F A) (s : Scales) :
    (X.adjoin W).state.eval s = X.state.eval s + Config.pull X.sym (W.dilate (s X.bound)) := by
  exact CoreImpl.eval_adjoin X W s

/-! ### Height and deficit -/

lemma height_nonneg : 0 ≤ X.height := by
  exact CoreImpl.height_nonneg X

lemma height_map (f : A → B) : (X.map f).height ≤ X.height := by
  exact CoreImpl.height_map X f

lemma height_prod (Y : Stock F B) : (X.prod Y).height ≤ X.height + Y.height := by
  exact CoreImpl.height_prod X Y

lemma height_pi [Fintype I] {D : I → Type} (Y : (i : I) → Stock F (D i)) :
    (pi Y).height ≤ ∑ i, (Y i).height := by
  exact CoreImpl.height_pi Y

lemma height_full [Finite A] [Nonempty A] : (full F A).height = 0 := by
  exact CoreImpl.height_full

lemma height_promote (e : Axis) : (X.promote e).height ≤ X.height := by
  exact CoreImpl.height_promote X e

lemma height_bill (W : Config F A) (s : Finset (FPlace F)) :
    (X.adjoin W).height ≤ X.height + X.bill W -
      ∑ v ∈ s, wf v * ((X.adjoin W).state.gap (.full v) - X.state.gap (.full v)) := by
  exact CoreImpl.height_bill X W s

lemma le_gap_adjoin (u : Submean F) (W : Config F A) (t : ℝ≥0) :
    X.through none (W.dilate t) - X.through (some u) (W.dilate t) ≤
      (X.adjoin W).state.gap u - X.state.gap u := by
  exact CoreImpl.le_gap_adjoin X u W t

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
