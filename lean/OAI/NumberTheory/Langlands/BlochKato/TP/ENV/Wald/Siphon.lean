module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew

/-!
# Changing model from power slots to digit-vector slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

variable (O) (x : ℕ) (a c : ℝ) (m : ℕ) (k : Set (Paint K))

variable (S p I) in
abbrev swivel := (S.wheel p I).gauge ((S.warp p).powSpokes I) k

def tap :
    ((T.patch x a c).F m).Op (S.F (digits p m I)) k (O.due x a c m) :=
  ((swivel p I S k).op m).putL (O.peekAt x a c m k)

def refill :
    (S.F (digits p m I)).Op ((T.patch x a c).F m) k (O.due x a c m) :=
  ((O.probe x a c m).veilAt k).putR
    ((((S.warp p).powSpokes I).gauge (S.wheel p I) k).op m)

lemma tap_cut {k j} (i : k ⊆ j) :
    (tap O x a c m k).cut i = tap O x a c m j := by
  rw [tap, Op.cut_putL]
  unfold swivel Coat.peekAt Probe.peekAt
  rw [Warp.Spokes.gauge_op, Spokes.gauge_cut, Op.cut_cut]
  rfl

lemma tap_restrict {k j} (i : (S.F (digits p m I)).Covers k j) :
    (tap O x a c m k).restrict i = tap O x a c m j := by
  rw [← tap_cut O x a c m (Set.empty_subset k), ← tap_cut O x a c m (Set.empty_subset j)]
  exact Op.restrict_restrict ..

lemma tap_pr (i : I) :
    (S.op (Spools.projection (digit p m) I i) k).putL (tap O x a c m k) =
      ((((S.warp p).F m).powSpokes I).pr k i).putL (O.peekAt x a c m k) := by
  rw [← S.spokes_pr, tap, ← Op.putL_assoc]
  change (((S.wheel p I).sp m).pr k i |>.putL _).putL _ = _
  unfold swivel
  rw [Warp.Spokes.gauge_op, Spokes.pr_gauge]
  rfl

variable {O} (crew : O.Crew ρ D)
include crew

lemma refill_tap :
    (refill O x a c m k).comp (tap O x a c m k) =
    (Op.id _ k).pay (add_nonneg (crew.due_nn ..) (crew.due_nn ..)) := by
  rw [refill, tap, Op.putR_comp, ← Op.putL_assoc]
  unfold swivel
  rw [Warp.Spokes.gauge_op,Warp.Spokes.gauge_op, Spokes.gauge_back, Op.id_putL]
  exact ((crew.ok x a c).good m).vp k

lemma tap_refill :
    (tap O x a c m k).comp (refill O x a c m k) =
    (Op.id _ k).pay (add_nonneg (crew.due_nn ..) (crew.due_nn ..)) := by
  rw [refill, tap, ← Op.putL_comp, ← Op.comp_putR]
  unfold Coat.peekAt swivel
  rw [((crew.ok x a c).good m).pv, Op.pay_putR, Op.putL_pay, Op.putR_zeroFee, Op.id_putL,
    Warp.Spokes.gauge_op, Warp.Spokes.gauge_op, Spokes.gauge_back]

lemma tap_down :
    (T.patch x a c).Sync (S.warps p I) k (fun m => tap O x a c m k) := by
  intro m n h d t i j z
  have down := ((swivel p I S k).map (add_zero t).le).down_f h
  simp only [tap, Op.putL_map, DC.Hom.comp_f, LinearMap.comp_apply]
  exact (down _).trans (congrArg _ ((crew.ok x a c).peekAt k h i j z))

lemma tap_raise {a c a' c'} (g : s.Step a c a' c') :
    ((tap O x a' c' m k).putR (((T.raise x a c a' c').op m).cut (Set.empty_subset k))).Matches
      (tap O x a c m k) := by
  rw [tap,tap,Op.put_assoc]
  have h := (crew.raise x g m).cut (Set.empty_subset k)
  rw [Op.cut_putR] at h
  exact h.putLeft _

end

/-!
## On a monochrome seam
-/

section

open Studio Local Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Spools R (Paint K)} {s : Shader p I}
  {T : Staff (S.warp p) I} {O : Coat s T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

/-- Tap the patch after a move. -/
abbrev tub (O : Coat s T) (x y E a c a' c' fee m) :=
  (tap O x a c m _).comp ((T.move x y E a c a' c' fee).op m)

abbrev wheelP (S : Spools R (Paint K)) (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (m) :=
  ((S.warp p).F m).powSpokes I

/-- The coat comparison as needed on a monochromatic smaller seam. -/
def Etch (O : Coat s T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (D : Finset (Place ℚ)) :=
  ∀ ⦃x y E a c a' c' l h b fee⦄, O.Price D x y E a c a' c' l h b fee →
    ∀ ⦃E'⦄ (nn : 0 ≤ E') (le : E' ≤ E) ⦃m Z⦄,
    (∀ z, E' z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z))) →
    (((O.peekAt x a c m _).comp ((T.move x y E a c a' c' fee).op m)).restrict
      (Armor.edgeCover _ x y nn le)).Matches
    (((wheelP S p I m).zmat (wheelP S p I m) _ Z).putL (O.peekAt y a' c' m _))

private lemma swivel_zmat {m Z} {M : Matrix I I ℤ_[p]} (h : Prints m Z M) (k) :
    ((swivel p I S k).op m).putL ((wheelP S p I m).zmat (wheelP S p I m) k Z) =
    (S.op (digits.mat m M) k).putL ((swivel p I S k).op m) := by
  rw [h.op S k]
  change (((S.spokes (digit p m) I).gauge (wheelP S p I m) k).putL _) =
    Op.putL _ ((S.spokes (digit p m) I).gauge (wheelP S p I m) k)
  rw [← Op.putR_zeroFee _ (Spokes.gauge ..), Spokes.zmat, Spokes.gauge_block,
    Spokes.zmat, Spokes.block_gauge]
  rfl

lemma Etch.tub_matches (etch : Etch O ρ D)
    {x y E a c a' c' l h b fee} (price : O.Price D x y E a c a' c' l h b fee)
    {E'} (nn : 0 ≤ E') (le : E' ≤ E) {m Z τ}
    (spot : Prints m Z (ρ τ)) (all : ∀ z, E' z ≠ 0 → Prints m Z (ρ (TimeGroup.gal K z))) :
    ((tub O x y E a c a' c' fee m).restrict (Armor.edgeCover _ x y nn le)).Matches
      ((S.op (digits.mat m (ρ τ)) _).putL (tap O y a' c' m _)) := by
  rw [tub,tap,← Op.putL_comp,Op.restrict_putL _ _ _ (Armor.edgeCover _ x y nn le)]
  have w : (((swivel p I S {seam x y E}).op m).restrict (Armor.edgeCover _ x y nn le)) =
      (swivel p I S _).op m := Spokes.gauge_restrict ..
  rw [w,tap,← Op.putL_assoc,← swivel_zmat spot,Op.putL_assoc]
  exact (etch price nn le all).putLeft _

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
