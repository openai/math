module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Usher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Fob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Inert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Time
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend


@[expose] public noncomputable section

/-! ## Reading towers on folios -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open SharedCat P2 _root_.CategoryTheory CategoryTheory Limits

variable {I T C : Type*} [Finite I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
variable {X : Sh I T C} {ps : List (Cut T)} {x y : Folio T}

namespace SharedCat.TowerEnd
open QSlot

variable (a : TowerEnd X ps) (h : Folio.Sends X x y)
  (hx : Live X ps x.ps) (hy : Live X ps y.ps)
include h

omit [Finite I] in
private lemma via_level (n) (lx : Restr X (level ps n) x.ps) (ly : Restr X (level ps n) y.ps) :
    (res X _ _ lx).app x.d ≫ h.fwd =
      (QSlot X _).map (homOfLE h.le) ≫ (res X _ _ ly).app y.d := by
  rw [← cancel_epi ((π X (level ps n)).app x.d)]
  rw [← Category.assoc, ← NatTrans.comp_app, π_res, h.fac,
    ← NatTrans.naturality_assoc, ← NatTrans.comp_app, π_res]

omit [Finite I] in
@[reassoc]
lemma app_fwd : app x.ps hx x.d a ≫ h.fwd = h.fwd ≫ app y.ps hy y.d a := by
  obtain ⟨m,lx⟩ := hx.exists_level
  obtain ⟨n,ly⟩ := hy.exists_level
  let sx := (Restr.level X ps (le_max_left m n)).trans lx
  let sy := (Restr.level X ps (le_max_right m n)).trans ly
  rw [← cancel_epi ((res X _ _ sx).app x.d), a.res_app_assoc _ _ (.level X ps _) sx,
    via_level h _ sx sy, ← Category.assoc _ h.fwd, via_level h _ sx sy, Category.assoc]
  rw [a.res_app _ _ (.level X ps _) sy, naturality_assoc]

@[reassoc]
lemma gamma_res :
    (gamma x.ps hx x.d a).coeHom ≫ h.res = h.res ≫ (gamma y.ps hy y.d a).coeHom :=
  ((sections I C).map_comp ..).symm.trans
    ((congrArg _ (a.app_fwd h hx hy)).trans ((sections I C).map_comp ..))

end SharedCat.TowerEnd

end BSD

/-! ## Interpolation -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {s t : State p I} {i j : I}
local notation "A" => M.drama n

omit [LinearOrder I] in
lemma ψ_live (h : s.Live i) :
    QSlot.Live ((A).mat B) [expPin p i 1] s.box.pins :=
  live_expPin _ _ _ (QSlot.killed _ (s.box.pin_mem h))

def ψSimple (h : s.Live i) :
    SimpleFunc (Phase p) (WInt p n) →+* End ((A).obj B s) :=
  ((A).ush B s).comp
    ((TowerEnd.gamma _ (M.ψ_live n B h) _).comp ((M.phaseActions n B).act i))

@[reassoc] lemma ψSimple_naturality (f : s ≤ t) (h : s.Live i) (a) :
    M.ψSimple n B h a ≫ (A).arr B f = (A).arr B f ≫ M.ψSimple n B (h.mono f) a :=
  (A).ush_naturality _ _ _ _ (TowerEnd.gamma_res ((M.phaseActions n B).act i a)
    (Folio.sends _ (State.folio_mono f)) (M.ψ_live n B h) (M.ψ_live n B (h.mono f)))

lemma ψSimple_commute (h : s.Live i) (k : s.Live j) (a b) :
    Commute (M.ψSimple n B h a) (M.ψSimple n B k b) := by
  have e := (M.phaseActions n B).act_comm i j a b _ (M.ψ_live n B h) (M.ψ_live n B k)
  exact (e.map ((((evaluation _ _).obj s.tw) ⋙ sections I _).mapEnd _)).map ((A).ush B s)

variable (r q : WeilGroup p)

def payload : AInf p →+* SimpleFunc (Phase p) (WInt p n) :=
  (algebraMap _ _).comp r.hat.toRingHom

def payloadOne : TiltInt p →+* SimpleFunc (Phase p) (WInt p 1) :=
  ((algebraMap _ _).comp (WInt.redEquiv p).symm.toRingHom).comp r.hatTilt.toRingHom

lemma payload_teich (a) : payload 1 r (AInf.teich a) = payloadOne r a := by
  change SimpleFunc.const _ (WInt.map p 1 (r.hat _)) = _
  suffices WInt.map p 1 (r.hat (AInf.teich a)) = (WInt.redEquiv p).symm (r.hatTilt a) by
    rw [this]; rfl
  apply (WInt.redEquiv p).injective
  rw [RingEquiv.apply_symm_apply, WInt.redEquiv_apply, WInt.red_map,
    WeilGroup.red_hat, AInf.red_teich]

lemma payload_turn (a) : payload n (r*q) a = payload n r (q.hat a) := by
  unfold payload; rw [WeilGroup.hat_mul]; rfl

lemma payloadOne_turn (a) : payloadOne (r*q) a = payloadOne r (q.hatTilt a) := by
  unfold payloadOne; rw [WeilGroup.hatTilt_mul]; rfl

/-- Interpolation on the box, chart relabeled by r. -/
def ψW (h : s.Live i) : AInf p →+* End ((A).obj B s) :=
  (M.ψSimple n B h).comp (payload n r)

def ψ (h : s.Live i) : TiltInt p →+* End ((M.drama 1).obj B s) :=
  (M.ψSimple 1 B h).comp (payloadOne r)

lemma ψW_teich (h : s.Live i) (a) :
    M.ψW 1 B r h (AInf.teich a) = M.ψ B r h a :=
  congrArg (M.ψSimple 1 B h) (payload_teich r a)

@[reassoc] lemma ψW_naturality (f : s ≤ t) (h : s.Live i) (a) :
    M.ψW n B r h a ≫ (A).arr B f = (A).arr B f ≫ M.ψW n B r (h.mono f) a :=
  M.ψSimple_naturality _ _ f h _

@[reassoc] lemma ψ_naturality (f : s ≤ t) (h : s.Live i) (a) :
    M.ψ B r h a ≫ (M.drama 1).arr B f = (M.drama 1).arr B f ≫ M.ψ B r (h.mono f) a :=
  M.ψSimple_naturality _ _ f h _

lemma ψW_commute (h : s.Live i) (k : s.Live j) (a b) :
    Commute (M.ψW n B r h a) (M.ψW n B q k b) :=
  M.ψSimple_commute _ _ h k _ _

lemma ψ_commute (h : s.Live i) (k : s.Live j) (a b) :
    Commute (M.ψ B r h a) (M.ψ B q k b) :=
  M.ψSimple_commute _ _ h k _ _

lemma ψW_turn (h : s.Live i) (a) :
    M.ψW n B (r*q) h a = M.ψW n B r h (q.hat a) :=
  congrArg (M.ψSimple n B h) (payload_turn ..)

lemma ψ_turn (h : s.Live i) (a) :
    M.ψ B (r*q) h a = M.ψ B r h (q.hatTilt a) :=
  congrArg (M.ψSimple 1 B h) (payloadOne_turn ..)

end BSD.P3.Refinement

/-! ## From the booth into the cinema -/

namespace BSD.P3.Timepiece.Escapement.Drama
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
  {I : Type} [Fintype I] [LinearOrder I]
  (A : Drama R z c p n) (B : Block z I)
  {s t u : State p I}

def through (f : A.booth B s ⟶ A.booth B t) : A.obj B s ⟶ A.obj B t :=
  ⟨(A.seat B s).inv ≫ (A.cashier B).map f ≫ (A.seat B t).hom⟩

@[reassoc]
lemma through_hom (f : A.booth B s ⟶ A.booth B t) :
    (A.seat B s).hom ≫ (A.through B f).hom = (A.cashier B).map f ≫ (A.seat B t).hom :=
  (A.seat B s).hom_inv_id_assoc _

lemma through_comp (f : A.booth B s ⟶ A.booth B t) (g : A.booth B t ⟶ A.booth B u) :
    A.through B (f ≫ g) = A.through B f ≫ A.through B g := by
  refine ObjectProperty.hom_ext _ ((cancel_epi (A.seat B s).hom).mp ?_)
  change _ = _ ≫ (A.through B f).hom ≫ _
  rw [through_hom, through_hom_assoc, through_hom, Functor.map_comp_assoc]

lemma through_id (s) : A.through B (𝟙 (A.booth B s)) = 𝟙 _ :=
  congrArg End.coeHom (map_one (A.ush B s))

def throughIso (e : A.booth B s ≅ A.booth B t) : A.obj B s ≅ A.obj B t where
  hom := A.through B e.hom
  inv := A.through B e.inv
  hom_inv_id := by rw [← through_comp, e.hom_inv_id, through_id]
  inv_hom_id := by rw [← through_comp, e.inv_hom_id, through_id]

lemma through_res (h : s ≤ t) :
    A.through B (s := s) (t := t) (Folio.restrict _ (State.folio_mono h)) = A.arr B h := by
  refine ObjectProperty.hom_ext _ ((cancel_epi (A.seat B s).hom).mp ?_)
  rw [through_hom, seat_naturality]

end BSD.P3.Timepiece.Escapement.Drama

/-! ## Duration -/

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat
open scoped Cut

attribute [local irreducible] QSlot

section
variable {I T C : Type*} [Finite I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {X : Sh I T C} {ps : List (Cut T)}
  {a : TowerEnd X ps} {d : Cut T} (h : a.Duration d)
include h

-- As in `Current.slot_reads`, descend the map from a level and transfer invertibility to the slot.
omit [Finite I] in
private lemma reads {qs} (l : QSlot.Live X ps qs) :
    Current.Reads (TowerEnd.slot _ l a) d := by
  obtain ⟨n,r⟩ := l.exists_level
  obtain ⟨g,hg,e⟩ := h n
  refine ⟨g.descend r r, ?_, ?_⟩
  · exact Sat.IsInvertible.transfer hg _ (QSlot.res_isQuotient r)
      (QSlot.res_isQuotient r) (g.res_descend r r)
  · rw [← Sat.descend_relax, Sat.nat_descend,e]
    exact TowerEnd.descend_slot a (.level X ps n) r

variable {x y : Folio T} (l : QSlot.Live X ps y.ps)

private lemma dark (g : QSlot.Killed (QSlot X y.ps) d) :
    TowerEnd.gamma _ l y.d a = 0 := by
  refine End.ext ?_
  change End.coeHom _ = _
  rw [TowerEnd.gamma_coeHom, (reads h l).zero g]
  change (sections ..).map 0 = 0
  exact (sections I C).map_zero ..

private lemma postpone (g : x ≤ y) (pins : x.ps = y.ps) (dt : x.d = y.d - d.val) :
    ∃ e : y.val X ≅ x.val X, (TowerEnd.gamma _ l y.d a).coeHom =
      e.hom ≫ Folio.restrict _ g := by
  obtain ⟨_,_⟩ := x
  obtain ⟨ps',D⟩ := y
  dsimp only at pins dt
  subst_vars
  obtain ⟨e,ee⟩ := (reads h l).factor D
  refine ⟨(sections ..).mapIso e, ?_⟩
  rw [TowerEnd.gamma_coeHom, Folio.restrict, (Folio.sends X g).res_of_deg]
  exact (congrArg (sections ..).map ee).trans ((sections ..).map_comp ..)


private lemma anticipate (g : y ≤ x) (pins : x.ps = y.ps) (dt : x.d = y.d + d.val) :
    ∃ e : x.val X ≅ y.val X, (TowerEnd.gamma _ l y.d a).coeHom =
      Folio.restrict _ g ≫ e.hom := by
  obtain ⟨_,_⟩ := x
  obtain ⟨ps',D⟩ := y
  dsimp only at pins dt
  subst_vars
  obtain ⟨f,hf,eq⟩ := reads h l
  have n : (D + d.val) + -d.val = D := add_neg_cancel_right ..
  have := Sat.IsInvertible.app_eq hf n
  refine ⟨(sections ..).mapIso (asIso (f.app _ _ n.le)), ?_⟩
  rw [TowerEnd.gamma_coeHom, Folio.restrict, (Folio.sends X g).res_of_deg, ← eq]
  exact (congrArg (sections ..).map (f.pre _ n.le).symm).trans ((sections ..).map_comp ..)

end

namespace Drama

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
  {I : Type} [Fintype I] [LinearOrder I]
  {A : Drama R z c p n} {B : Block z I} {t : State p I} {i : I}

structure KeepsTime (f : End (A.obj B t)) (i : I) (d : Duration p) : Prop where
  wait {s} (g : s ≤ t) (box : s.box = t.box)
    (step : s.tw = t.tw - Twist.unary i (RefinedPole.ofDuration d)) :
    ∃ e : A.obj B t ≅ A.obj B s, f.coeHom = e.hom ≫ A.arr B g
  early {s} (g : t ≤ s) (box : s.box = t.box)
    (step : s.tw = t.tw + Twist.unary i (RefinedPole.ofDuration d)) :
    ∃ e : A.obj B s ≅ A.obj B t, f.coeHom = A.arr B g ≫ e.hom
  short : (t.rim i).depth ≤ d → f = 0

lemma ush_keepsTime {ps} {a : TowerEnd (A.mat B) ps}
    (l : QSlot.Live (A.mat B) ps t.box.pins) (live : t.Live i) {d}
    (h : a.Duration (durationPin i d)) :
    KeepsTime (A.ush B t (TowerEnd.gamma _ l _ a)) i d.val where
  wait g box step := by
    obtain ⟨e,he⟩ := postpone h l (State.folio_mono g)
      (congrArg (fun b => b.pins) box) step
    refine ⟨A.throughIso B e, ?_⟩
    rw [← through_res]
    exact (congrArg _ he).trans (A.through_comp ..)
  early g box step := by
    obtain ⟨e,he⟩ := anticipate h l (State.folio_mono g)
      (congrArg (fun b => b.pins) box) step
    refine ⟨A.throughIso B e, ?_⟩
    rw [← through_res]
    exact (congrArg _ he).trans (A.through_comp ..)
  short h' := by
    rw [dark h (y:=t.folio) l, map_zero]
    exact (QSlot.killed (A.mat B) (t.box.pin_mem live)).mono
      ((durationPin_le i).mpr h')

end Drama
end BSD.P3.Timepiece.Escapement

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {s t : State p I} {i j : I}

lemma ψSimple_time (h : s.Live i) (a : SimpleFunc (Phase p) (TiltInt p)) (ha : ∀ᵐ q, a q ≠ 0) :
    Drama.KeepsTime (M.ψSimple n B h (a.map (WInt.teich p n))) i (Duration.valuationCut a).val :=
  Drama.ush_keepsTime (M.ψ_live n B h) h ((M.phaseActions n B).duration i a ha)

end BSD.P3.Refinement

/-! ## Deck conversion -/

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {s t : State p I} {i j : I}

variable (r : WeilGroup p) {a : TiltInt p} {d : ℝ}

lemma payload_teich_valuation (ha : Tilt.v a.val = d) :
    (Duration.valuationCut (SimpleFunc.const _ (r.hatTilt a))).val = d • (Fob.rate ⟨0,r⟩) := by
  have e : Fob.mk 0 r = (Fob.base p).shift r := Fob.ext rfl (one_mul r).symm
  rw [e, Fob.rate_shift, ← mul_smul]
  apply Lp.ext
  filter_upwards [Duration.valuationCut_ae (SimpleFunc.const _ (r.hatTilt a)),
    Lp.coeFn_smul (d * ((p:ℝ)^r.deg)⁻¹) (Fob.base p).rate,
    (Fob.base p).rate_ae] with φ e₁ e₂ e₃
  rw [e₁, e₂, Pi.smul_apply, e₃, SimpleFunc.const_apply, Duration.exponentOf,
    r.v_hatTilt ha, zpow_neg, Fob.dot_base]
  rfl

lemma ψW_time (h : s.Live i) (ha : Tilt.v a.val = d) :
    Drama.KeepsTime (M.ψW n B r h (AInf.teich a)) i (d • (Fob.rate ⟨0,r⟩)) := by
  rw [ψW, payload, RingHom.comp_apply, RingHom.comp_apply]
  change Drama.KeepsTime (M.ψSimple n B h ((algebraMap _ _) (r.hat (AInf.teich a)))) _ _
  rw [r.hat_teich, ← payload_teich_valuation r ha]
  refine M.ψSimple_time n B h (SimpleFunc.const _ (r.hatTilt a)) (.of_forall fun φ => ?_)
  exact (map_ne_zero_iff _ r.hatTilt.injective).mpr (by rintro rfl; simp at ha)

lemma ψ_time (h : s.Live i) (ha : Tilt.v a.val = d) :
    Drama.KeepsTime (M.ψ B r h a) i (d • (Fob.rate ⟨0,r⟩)) := by
  rw [← ψW_teich]
  exact M.ψW_time _ _ r h ha

end BSD.P3.Refinement

/-! ## Diagonal factors -/

namespace BSD.P3.Timepiece.Escapement

open Cyc WeilGroup Common.Hodge MeasureTheory Filter Set

structure Atom (p : Nat.Primes) where
  A : Chart p
  σ : inert p
  a : ℤ

variable {p : Nat.Primes}

namespace Atom
variable (b : Atom p)

def y := (TiltInt.phi ^ b.a) b.A.t

def x := gal b.σ.val • b.y

def mass := b.A.wt * (p : ℝ)^b.a

lemma mass_pos : 0 < b.mass := mul_pos b.A.pos (zpow_pos (by exact_mod_cast p.2.pos) _)

/-- For U in inertia: constant density on U of the right coset shape and mass. -/
structure Flake (f : Prof p) (U : Set (WeilGroup p)) : Prop where
  clopen : IsClopen U
  ne : U.Nonempty
  stable : ∀ g ∈ b.A.H, ∀ w, w*g ∈ U ↔ w ∈ U
  shape : ∀ w, outProf f w = U.indicator (fun _ => b.mass / volume.real U) w

def Melting (m : ℕ → Prof p) : Prop :=
  ∀ O, IsOpen O → (∀ g ∈ b.A.H, b.σ.val*g ∈ O) →
    ∀ᶠ n in atTop, ∃ U ⊆ O, b.Flake (m n) U

end Atom
end BSD.P3.Timepiece.Escapement

namespace BSD.P3.Refinement

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {s t : State p I} {i j : I}

variable (r q : WeilGroup p)

/-- Diagonal factor of an atom (mod p). -/
def flake (hx : s.Live i) (hy : s.Live j) (b : Atom p) : End ((M.drama 1).obj B s) :=
  M.ψ B q hy b.y - M.ψ B r hx b.x

@[reassoc]
lemma flake_naturality (f : s ≤ t) (hx : s.Live i) (hy : s.Live j) (b : Atom p) :
    M.flake B r q hx hy b ≫ (M.drama 1).arr B f =
      (M.drama 1).arr B f ≫ M.flake B r q (hx.mono f) (hy.mono f) b := by
  unfold flake
  erw [Preadditive.sub_comp, Preadditive.comp_sub, ψ_naturality, ψ_naturality]

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
