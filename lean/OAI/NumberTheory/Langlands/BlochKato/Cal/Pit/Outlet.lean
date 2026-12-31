module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Query

/-!
# Local emission queries

Emit on a target by paying fresh composites instead of resident
commutators; a fresh exchange supplies the conjugacy. Local
inequalities both generic and aperture.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab FinLaw

section Ticket
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (P : Spool B)
  {b a : Band B} (s : Scale) (w : Belt b a)
  {A : Type} [Finite A] [Nonempty A] (x : Node P.Y A)

abbrev take (g : Sky G → Equiv.Perm A) :=
  P.ticket s w x (fun i => regate (g i))

variable {P s w x}

lemma take_conj (r : P.Rates s w x) (g h : Sky G → Equiv.Perm A) (σ : Bool)
    (f : Equiv.Perm A) (e : ∀ i j, knob (h i) σ (f j) = f (g i j)) :
    take P s w x g ≤ take P s w x h + 2 * (cost (clearFog _) x f + s (-100)) := by
  let F : Sky G → Gate (ofFinite A) _ := fun _ => regate f
  let H := fun i => regate (knob (h i) σ)
  have a : take P s w x g ≤ (P.ticket s w x F + P.ticket s w x H) + P.ticket s w x F := by
    rw [show g = fun i => (f.trans (knob (h i) σ)).trans f.symm from
      funext fun _ => Equiv.ext fun _ => by simp [e]]
    exact (r.trans (fun i => (F i).trans (H i)) (fun i => (F i).symm)).trans
      (add_le_add (r.trans ..) (r.symm _).le)
  have l : P.ticket s w x H = take P s w x h := by
    cases σ
    · rfl
    · exact r.symm (fun i => regate (h i))
  have c : P.ticket s w x F ≤ cost (clearFog _) x f + s (-100) :=
    r.generic (cost_nn ..) (fun _ _ => le_rfl)
  linarith only [a,l,c]

end Ticket

namespace Tract

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {P : Spool B}
  {D A : Bus} {I : Type} (T : Tract P D A I)
    {C R : Bus} (v : Bag P.Y C) (z : Bag P.Y R)

abbrev pad := trio T.x v z
abbrev bench : Bus := wire (T.Wire × trioWire T.x v z)
abbrev chair (y : T.Frame) : Node P.Y (T.bench v z) := tandem y (T.pad v z)

def outlet (f : A →+ C) : Equiv.Perm (T.bench v z) :=
  lowerWire fun j => (0,(f j.1,0),0)

lemma outlet_apply (f : A →+ C) (j) :
    T.outlet v z f j = (j.1,j.2.1,(j.2.2.1.1 + f j.1.1, j.2.2.1.2), j.2.2.2) := by
  change (_, _+0, (_, _+0), _+0) = _
  rw [add_zero,add_zero,add_zero]

lemma cost_outlet (d : Fog P.Y) (y : T.Frame) (f : A →+ C) :
    cost d (T.chair v z y) (T.outlet v z f) = (T.bag y).give v d f := by
  rw [Bag.give_feed,cost_shakes]
  exact (d.feed_right y (tandem v.node z.node) T.x.node _).trans (d.feed_left ..)

lemma buzz_outlet (b : Band B) (y : T.Frame) (f : b.Cell → A →+ C) :
    buzz P b (T.chair v z y) (fun i => T.outlet v z (f i)) = hiss P b (T.bag y) v f :=
  loud_congr _ fun _ _ => T.cost_outlet ..

def swivel (t : T.Slot) : Equiv.Perm (T.bench v z) :=
  (Equiv.prodAssoc ..).symm.trans
    (((T.x.flip A t).prodCongr (.refl _)).trans (Equiv.prodAssoc ..))

lemma swivel_apply (t : T.Slot) (j) :
    T.swivel v z t j =
      ((j.1.1,Function.update j.1.2 t j.2.1),j.1.2 t,j.2.2) := rfl

lemma cost_swivel (y : T.Frame) (t : T.Slot) :
    cost (clearFog _) (T.chair v z y) (T.swivel v z t) = T.x.swapCost y t := by
  let b := tandem v.node z.node
  exact (cost_sq _ (tandem (tandem y T.x.node) b) ((T.x.flip A t).prodCongr (.refl _))
    _ _ (Equiv.prodAssoc ..) (push_assoc y T.x.node b) (fun _ => rfl)).trans (cost_pad ..)

private def bias {W : Type} [Neg W] (w : W) : Bool → W
| false => w
| true => -w

private lemma blow_outlet {i} (t m) (c : (T.band i).Cell) (f) (σ) (j) :
    T.blow t m c (T.outlet v z f) σ j =
      (j.1, j.2.1,
        (j.2.2.1.1 + f (bias (m • T.f i c) σ (j.1.2 t).1),j.2.2.1.2),j.2.2.2) := by
  let k := bias (m • T.f i c) σ
  have e : knob ((T.hit i t m c).prodCongr (.refl (trioWire T.x v z))) σ =
      (T.x.tap t k).prodCongr (.refl _) := by
    cases σ
    · rfl
    · dsimp only [k,bias]
      rw [T.x.tap_neg]
      rfl
  erw [blow,twistComm,e,Equiv.trans_apply]
  symm
  apply (Equiv.eq_symm_apply _).mpr
  rw [Equiv.trans_apply,Equiv.trans_apply,T.outlet_apply,T.outlet_apply]
  simp [T.x.tap_apply t k,k,add_right_comm,←add_assoc]

abbrev bridge (f : A →+ C) {i} (m : ℕ) (c : (T.band i).Cell) := f.comp (m • T.f i c)

lemma swivels {i} (t m) (c : (T.band i).Cell) (f : A →+ C) (σ) (j) :
    knob (gliss T.Wire T.x v z (T.bridge f m c)) σ (T.swivel v z t j) =
      T.swivel v z t (T.blow t m c (T.outlet v z f) σ j) := by
  erw [T.blow_outlet,T.swivel_apply,T.swivel_apply]
  cases σ
  · erw [knob,gliss_apply]
    rfl
  · erw [knob,gliss_neg,gliss_apply]
    simp [bias,bridge]

/-- The base cost to pay from fresh, generic. -/
abbrev sundry (f : A →+ C) (i : I) (m : ℕ) :=
  hiss P (T.band i) T.x v (fun c => T.bridge f m c)

lemma noise_outlet (y) (σ i t m) (f) :
    T.noise y (T.pad v z) (T.outlet v z f) σ i t m ≤
      T.sundry v f i m + 2 * T.x.swapCost y t := by
  refine le_trans ?_ (add_le_add (expect_loud ..) le_rfl)
  rw [←(T.band i).p.expect_const (2 * _), ←expect_add]
  refine expect_mono _ fun c _ => ?_
  let d := P.window (T.band i) c
  refine (cost_conj d (T.chair v z y) _ _ _ (T.swivels v z t m c f σ)).trans ?_
  rw [knob_cost]
  exact add_le_add (gliss_cost ..).le
    (mul_le_mul_of_nonneg_left ((cost_clear ..).trans_eq (T.cost_swivel ..)) (by norm_num))

/-- Base cost from fresh, crossed. -/
abbrev duty (y) {b : Band B} (f : b.Cell → A →+ C)
    (i : I) (w : Belt (T.band i) b) (m : ℕ) :=
  take P T.s w (T.chair v z y) (fun j =>
    gliss T.Wire T.x v z (T.bridge (f (w.r j)) m (w.l j)))

lemma bill_outlet {y} {b : Band B} (f : b.Cell → A →+ C)
    (i : I) (w : Belt (T.band i) b) (r : P.Rates T.s w (T.chair v z y)) (σ t m) :
    T.bill y (T.pad v z) i w (fun j => T.outlet v z (f j)) σ t m ≤
      T.duty v z y f i w m + 2 * (T.x.swapCost y t + T.s (-100)) := by
  rw [← T.cost_swivel v z]
  exact take_conj r _ _ σ _ (fun j => T.swivels v z t m (w.l j) (f (w.r j)) σ)

variable {X : Geo finiteKit} (e : P.Y.Embed X) (r : ℝ)

/-- Cap payment for emitting. -/
abbrev due (y : T.Frame) (δ M : ℝ) :=
  T.receive e r v + (M + 2 * (T.swap y δ + T.s (-100))) / δ + T.s (-1)

lemma cost_center (d : Fog P.Y) (f : A →+ C) :
    cost d (T.chair v z T.center) (T.outlet v z f) ≤ T.receive e r v := by
  rw [cost_outlet,give_center]
  exact high_in ..

variable [Fintype I] [Nonempty I] {T v z}
    {w δ : ℝ} {u : ℕ} {y : T.Frame}
    (h : T.Result w u δ y) (p : LightPad P T.s T.x.node)
    (q : LightPad P T.s (T.pad v z))

include h p q

lemma Result.out {M f} (l : ∀ i (m : Burst u), T.sundry v f i m ≤ M) :
    (T.bag y).give v (clearFog _) f ≤ T.due v e r y δ M := by
  rw [← T.cost_outlet v z]
  refine le_trans (h.generic q _ ?_) (add_le_add (add_le_add (T.cost_center ..) le_rfl) le_rfl)
  exact fun σ i => expect_le _ fun t _ => expect_le _ fun m _ =>
    (T.noise_outlet ..).trans (add_le_add (l i m)
      (mul_le_mul_of_nonneg_left
        ((h.swap p t).trans (le_add_of_nonneg_right (T.s.nn _))) (by norm_num)))

lemma Result.out_cross {b : Band B} (hot : b.Hot T.s true) (a : ∀ i, Belt (T.band i) b)
    (ha : ∀ i, (a i).Valid T.s ∧ (a i).low = false)
    {M f} (l : ∀ i (m : Burst u), T.duty v z y f i (a i) m ≤ M) :
    hiss P b (T.bag y) v f ≤ T.due v e r y δ M := by
  rw [← T.buzz_outlet v z]
  refine le_trans (h.crossed q hot a ha _ ?_)
    (add_le_add (add_le_add
      (loud_bound _ (fun _ => cost_nn ..) (fun _ _ => T.cost_center ..)) le_rfl) le_rfl)
  intro σ i t m
  have rate := h.rules.rates (ha i).1 (h.rules.atShot (h.solid.pad q.1 q.2)).fine
  exact (T.bill_outlet v z f i _ rate σ t m).trans (add_le_add (l i m)
    (mul_le_mul_of_nonneg_left (add_le_add (h.swap p t) le_rfl) (by norm_num)))

end Tract

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
