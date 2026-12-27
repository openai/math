module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RankCalc.Ranks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TranslationSteps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck

/-!
# Steps on finite measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma deck
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) : Grid.Deck X := ⟨S.frame, _, S.sheaf⟩

variable {ps qs rs : List (Cut (Twist I P Seam))} {x y z : Twist I P Seam}

def send (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs) :
    S.read ps rp x ⟶ S.read qs rq y :=
  (S.gauge _ rp _).map _ h.sections

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma hom_send
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs : List (Cut T)} {x y : T}
    (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs) :
    (S.send rp rq h).hom = Q.map h.sections := rfl

omit [HasExactColimitsOfShape (Cut ℝ) C] in
@[simp]
lemma send_id
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps : List (Cut T)} {x : T}
    (rp : Regular X ps) (h : Step X x ps x ps) :
    S.send rp rp h = 𝟙 _ := by simp [send]

omit [HasExactColimitsOfShape (Cut ℝ) C] in
@[reassoc (attr := simp)]
lemma send_trans
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs rs : List (Cut T)} {x y z : T}
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs)
    (h : Step X x ps y qs) (k : Step X y qs z rs) :
    S.send rp rq h ≫ S.send rq rr k = S.send rp rr (h.trans k) := by simp [send]

lemma send_iso (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs)
    (k : Step X y qs x ps) : IsIso (S.send rp rq h) :=
  ⟨S.send rq rp k, by simp⟩

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma send_unit
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps : List (Cut T)} {x y : T}
    (rp : Regular X ps) (h : Step X x ps y ps) {d : Cut T}
    (eq : x + d = y) (u : UnitCut (QSlot X ps) d) : IsIso (S.send rp rp h) := by
  have i : IsIso ((Γ (QSlot X ps)).map (homOfLE h.le)) :=
    (u.map (sections I C)).map_iso _ eq
  rw [send, h.sections_map]
  infer_instance

variable [Q.Additive]

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma send_zero
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs : List (Cut T)} {x y : T}
    [Q.Additive]
    (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs)
    {p : Cut T} (hk : Killed (QSlot X qs) p) (le : x+p ≤ y) :
    S.send rp rq h = 0 := by
  rw [send, h.sections_zero hk le, Gauge.map_zero]

omit [HasExactColimitsOfShape (Cut ℝ) C] in
@[reassoc]
lemma send_listen
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs rs : List (Cut T)} {x y : T}
    [Q.Additive]
    (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs)
    (a : TowerEnd X rs) (lp : Live X rs ps) (lq : Live X rs qs) :
    S.send rp rq h ≫ (S.listen _ rq y _ lq a).coeHom =
      (S.listen _ rp x _ lp a).coeHom ≫ S.send rp rq h := by
  simp only [send,listen_coeHom,TowerEnd.gamma_coeHom, Gauge.map_comp_map]
  exact congrArg _ (h.sections_tower a lp lq)

variable [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma send_mono
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs : List (Cut T)} {x y : T}
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs)
    (m : Mono h.sections) : Mono (S.send rp rq h) := Gauge.mono_map ..

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma send_epi
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs : List (Cut T)} {x y : T}
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (rp : Regular X ps) (rq : Regular X qs) (h : Step X x ps y qs)
    (m : Epi h.sections) : Epi (S.send rp rq h) := Gauge.epi_map ..

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma stripe_exact
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs rs : List (Cut T)} {x y : T}
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs) :
    ExactPair (S.send rp rq s.fst.step) (S.send rq rr s.snd.step) :=
  Gauge.exactPair _ _ _ (s.sections_exact rr)

lemma stripe_mono (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs) :
    Mono (S.send rp rq s.fst.step) :=
  S.send_mono rp rq _ (s.sections_mono rr)

omit [HasExactColimitsOfShape (Cut ℝ) C] in
lemma stripe_ses
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps qs rs : List (Cut T)} {x y : T}
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs)
    (hc : Concentrated (QSlot X ps) x) :
    IsSES (S.send rp rq s.fst.step) (S.send rq rr s.snd.step) :=
  Gauge.isSES _ _ _ (s.sections_ses rr hc)

lemma stripe_length (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs)
    (hc : Concentrated (QSlot X ps) x) :
    len (S.read qs rq y) = len (S.read ps rp x) + len (S.read rs rr y) :=
  len_shortExact (S.stripe_ses s rp rq rr hc).shortExact

open RankCalc

variable {us : List (Cut (Twist I P Seam))} {κ : Type*} [Finite κ]

lemma stripe_row (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs)
    (hc : Concentrated (QSlot X ps) x)
    (a : κ → TowerEnd X us)
    (lp : Live X us ps) (lq : Live X us qs) (lr : Live X us rs) :
    row (fun i => (S.listen _ rp x _ lp (a i)).coeHom) +
      row (fun i => (S.listen _ rr y _ lr (a i)).coeHom) ≤
    row (fun i => (S.listen _ rq y _ lq (a i)).coeHom) := by
  have e := S.stripe_ses s rp rq rr hc
  have := e.mono
  have := e.epi
  exact row_filtration _ _ _ _ _ _ _ e.zero
    (fun _ => S.send_listen ..) (fun _ => S.send_listen ..)

lemma stripe_rank (s : Stripe x y ps qs rs)
    (rp : Regular X ps) (rq : Regular X qs) (rr : Regular X rs)
    (hc : Concentrated (QSlot X ps) x)
    (a : TowerEnd X us) (ha : IsIdempotentElem a)
    (lp : Live X us ps) (lq : Live X us qs) (lr : Live X us rs) :
    rk (S.listen _ rq y _ lq a).coeHom =
    rk (S.listen _ rp x _ lp a).coeHom + rk (S.listen _ rr y _ lr a).coeHom :=
  rk_ses _ _ _ (S.stripe_ses s rp rq rr hc)
    (S.send_listen ..) (S.send_listen ..) (ha.map (S.listen ..))

omit [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

open Filter RefinesPole

omit [IsOrderedAddMonoid P] [HasOrdinary P] [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] in
lemma windowPole_pinCut [IsOrderedAddMonoid P] [HasOrdinary P] [Apart P] [Mass P ℝ]
    [Controls P] [RefinesPole P] (p : Nat.Primes) (w : ℝ≥0) :
    windowPole P p w = pinCut P (.finite (ratPlace p))
      ⟨w * Real.log p.val, mul_nonneg w.coe_nonneg (Phase.period_pos p).le⟩ := by
  apply Subtype.ext
  change ordinary P _ = ordinary P _
  rw [Pole.window_eq]

local notation "ray" => Atlas.rays I Seam (atlas P)

include S

omit S [HasExactColimitsOfShape (Cut ℝ) C] in
lemma concentrated_high
    [HasExactColimitsOfShape (Cut ℝ) C] {X : Sh I T C} {Q : C ⥤ A} {c : ℝ}
    (S : Sounder X Q c) {ps : List (Cut T)}
    (hp : Regular X ps) :
    ∀ᶠ x in (ray).high, Concentrated (QSlot X ps) x :=
  hp.concentratedHigh (S.frame.toInertia.concentratedHigh (atlas P))

lemma unit_of_nil {a b : Cut T} (u : UnitCut (QSlot X [b]) a)
    (h : Nil (QSlot X ps) b) :
    UnitCut (QSlot X ps) a := by
  obtain ⟨n,k⟩ := h
  have g : Restr X [n • b] ps := by simpa [Restr]
  refine UnitCut.res ?_ g
  clear k g
  induction n with
  | zero => rw [zero_nsmul]; exact .slot_zero ..
  | succ n ih =>
    rw [succ_nsmul]
    exact UnitCut.slot_add (regular_singleton.mp (S.regular _)) ih u

lemma unit_apart {a b : Cut P} {i : I} (h : apart a.val b.val)
    (nil : Nil (QSlot X ps) (unaryCut i a)) :
    UnitCut (QSlot X ps) (unaryCut i b) :=
  S.unit_of_nil (S.deck.unit_apart (Apart.symm h) (killed _ (by simp))) nil

/-- Pass to a high test by increase off the p-windows. -/
lemma reach (p : Nat.Primes) (x : T) {m : T → Prop} (h : ∀ᶠ y in (ray).high, m y) :
    ∃ u : Cut T, m (x + u.val) ∧ ∀ ps, (∀ i, Nil (QSlot X ps) (window p i 1)) →
      UnitCut (QSlot X ps) u := by
  let c : Chart I := ⟨fun _ => SharedCat.Patch.left⟩
  obtain ⟨w,hw,mw⟩ := ((eventually_ge_atTop 0).and
    ((ray).eventually_high.mp h x c)).exists
  refine ⟨⟨_,map_nonneg _ hw⟩,mw, fun ps n => S.deck.unit_invariant _ ?_ ?_⟩
  · intro i _
    obtain ⟨k,hk⟩ := n i
    rw [← map_nsmul, window_eq_unary] at hk
    refine ⟨_,hk,?_⟩
    have two : (c i).toFinset = {false} := by
      ext; simp [c, SharedCat.Patch.left]
    simp only [Atlas.pole_bump, two, Finset.sum_singleton, atlas_ray, windowPole_pinCut]
    exact apart_pinCut P (by simp [place]) ⟨_,hw⟩ _
  · intro i j _ hne
    exact (hne (by simp)).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
