module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Via
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Vintage

/-!
# Finite-prime compatibility

* `delivers`: lattice delivery for the augmentation with the indicated pitch,
  with a uniform comparison for all marks.
* `pitch_read`: the pitch agrees with finite realization on the coefficient
  columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 40000

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
## Deliveries with local augmentation

From a Reduction, get the finite-prime Delivery of lattices to the reduced
complex, after putting back the augmentation at the finite prime. This is a
criterion: it suffices to check that outside the affected degree the
differentials are as reduced. Stability and homotopy on lattices are
insensitive to the change at degree zero since these lattices
vanish in degree zero.
-/

section

open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol P3.Paired Rec SharedCat Landing

section Lattice

open Subobject

variable {C : Type*} [Category C] [Abelian C]
  {Y : CochainComplex C ℤ} {V : ∀ i, Subobject (Y.X i)} {e : Up Y.X}
  (hv : Stable e V) (he : ∀ i, (V i).arrow ≫ Y.d i (i+1) = (V i).arrow ≫ e i)

include hv he

private lemma sub : Y.IsSub V :=
  .mkUp fun i => by rw [mapsTo_iff_factors, he]; exact hv i

private lemma diff (i : ℤ) :
    (sub hv he).complex.d i (i+1) = hv.restrict i := by
  rw [← cancel_mono (V (i+1)).arrow, Stable.restrict_arrow, ← he]
  exact ((sub hv he) _ _).restrict_arrow

omit hv he in
private lemma eq_arrow (blank : V 0 = ⊥)
    (hne : ∀ i, i ≠ 0 → Y.d i (i+1) = e i) (i : ℤ) :
    (V i).arrow ≫ Y.d i (i+1) = (V i).arrow ≫ e i := by
  by_cases h : i = 0
  · subst i
    rw [blank, bot_arrow, zero_comp, zero_comp]
  · rw [hne i h]

variable {X : CochainComplex C ℤ} {U : ∀ i, Subobject (X.X i)} {d : Up X.X}
  (gd : ∀ i, X.d i (i+1) = d i) (hx : X.IsSub U)
  (m : Move d e) (h : m.Restricts U V)

private def restricted : HomotopyEquiv hx.complex (sub hv he).complex :=
  (m.restrict ((Stable.isSub_iff gd).mp hx) hv h).realize _ _ (Stable.isSub_d gd hx)
    (diff hv he)

private lemma restricted_hom (i : ℤ) :
    (restricted hv he gd hx m h).hom.f i ≫ (V i).arrow = (U i).arrow ≫ m.hom i :=
  m.restrict_hom ((Stable.isSub_iff gd).mp hx) hv h i

end Lattice

variable {P : Probe.{0}} [P.Saturated] {p : Nat.Primes}

namespace Seed

variable (p) in
abbrev readout (N : Slots (Seed P)) :=
  (N.image (forget P)).image (Lat.adicFunctor P p)

variable (K : Fleet P p .H) (N : Slots (Seed P)) (b : Blocks (readout p N).lane)

/-- Differential from realization, expressed with depth calibration. -/
def tune : Up (fun i => K.rev.obj ((raised N).term i)) :=
  fun i => (calib K).inv.app (N.term i) ≫ b.d (readout p N).sum i ≫
    (calib K).hom.app (N.term (i+1))

private lemma conj_sq {C : Type*} [Category C] [Preadditive C]
    {X Y : ℤ → C} (i : ∀ j, X j ≅ Y j) {d : Up X} (h : Square d) :
    Square (fun j => (i j).inv ≫ d j ≫ (i (j+1)).hom) := by
  intro j
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (d j), h j, zero_comp, comp_zero]

private lemma tune_sq (hb : IsDiff b) : Square (tune K N b) :=
  conj_sq (fun i => (calib K).app (N.term i)) (hb.d_sq _)

private lemma inter_tune :
    Inter b (Blocks.ofD ((raised N).image K.rev).sum (tune K N b))
      (fun i => (calib K).hom.app (N.lane i)) := by
  let X := readout p N
  let Y := (raised N).image K.rev
  let c := calib K
  have e (i : ℤ) :
      (X.sum i).map (Y.sum i) (c.hom.app (N.lane (i-1))) (c.hom.app (N.lane i)) =
        c.hom.app (N.term i) := ((N.sum i).image_naturality _ _ c.hom).symm
  refine (inter_iff _ _ _ X.sum Y.sum).mpr fun i => ?_
  rw [e, e, Blocks.d_ofD]
  exact c.hom_inv_id_app_assoc _ _

private lemma untwist {A B : Seed P} (f : A ⟶ B) :
    (calib K).inv.app A ≫ (Lat.adicFunctor P p).map ((forget P).map f) ≫
        (calib K).hom.app B = K.rev.map ((plant P).map f) := by
  change _ ≫ (forget P ⋙ Lat.adicFunctor P p).map f ≫ _ = _
  rw [(calib K).hom.naturality]
  exact (calib K).inv_hom_id_app_assoc _ _

private lemma tune_same (r : Blocks (raised N).lane) (hr : IsDiff r) (i : ℤ)
    (h : b.d (readout p N).sum i = (Lat.adicFunctor P p).map
      (((rootPair r hr).map (forget P)).blocks.d (N.image (forget P)).sum i)) :
    tune K N b i = mapUp K.rev (r.d (raised N).sum) i := by
  have e : ((rootPair r hr).map (forget P)).blocks.d (N.image (forget P)).sum i =
      (forget P).map ((root r).d N.sum i) := (Blocks.map_d (x := root r) ..).symm
  unfold tune
  rw [h, e]
  exact (untwist K _).trans (congrArg K.rev.map (plant_root_d r i))

end Seed

namespace Reduction

open Seed

variable {R : Slots (Seed P)} {a : Pre (raised R)}
  {sl : Sleeve R} (k : Reduction a sl) (K : Fleet P p .H)

private theorem delivery (slim) (b : Blocks (readout p k.N).lane)
    (c) (hb) (hc) (st)
    (hne : ∀ i, i ≠ 0 → b.d (readout p k.N).sum i =
      (Lat.adicFunctor P p).map (k.net.blocks.d (k.N.image (forget P)).sum i))
    (M : K.toKeel.Floor (raised R).term) (blank : M 0 = ⊥)
    {Q} (lat : Q = a.lat K M) (stoi : (a.cx K).IsSub Q) :
    ∃ D : Delivery a K ⟨k.net, slim, b, c, hb, hc, st⟩ (sl.thread K) M stoi,
      (∀ (J : Seed P) (f : J.under ⟶ (raised R).term 0)
        (x : J ⟶ k.N.term 0) (_ : (plant P).map x = f ≫ (k.core.seat 0).inl),
        (calib K).hom.app J ≫ K.rev.map f ≫ D.attachment 0 =
        ((forget P).map x).adic p ≫ (D.calibrate (k.N.image (forget P)).sum 0).hom) ∧
      ∀ (J : Seed P) (f : J.under ⟶ a.X.term 1)
        (x : J ⟶ k.N.term 1) (_ : (plant P).map x = f ≫ k.move.hom 1),
        (calib K).hom.app J ≫ K.rev.map f ≫ D.atOne =
        ((forget P).map x).adic p ≫ (D.calibrate (k.N.image (forget P)).sum 1).hom := by
  subst Q
  let G := k.hangar
  let m := k.move.map K.rev
  have gd := G.input_eq K k.start a.d a.sq _ a.d_eq
  have sv := G.exit_stable K k.start a.d a.sq _ a.d_eq k.firm M stoi
  have res := G.exit_restricts K k.start a.d a.sq _ a.isDiff k.fit a.d_eq k.firm M stoi
  have blank := G.exit_blank K k.start M blank
  let Y := CochainComplex.of _ _ (tune_sq K k.N b hb)
  have dif (i : ℤ) (hi : i ≠ 0) :=
    (CochainComplex.of_d _ (tune K k.N b) i : Y.d i (i+1) = tune K k.N b i).trans
      (tune_same K k.N b (G.run.red a.x)
        (G.run.isDiff _ k.S.sum (raised k.N).sum a.isDiff k.fit) i (hne i hi))
  have he := eq_arrow (Y := Y) blank dif
  let D : Delivery a K ⟨k.net, slim, b, c, hb, hc, st⟩ (sl.thread K) M stoi := {
    N := (raised k.N).image K.rev
    d := tune K k.N b
    sq := tune_sq K k.N b hb
    nonneg := fun i hi => K.rev.map_isZero (G.nonneg k.start i hi)
    attachment := fun i => ((k.core.image K.rev).seat i).inl
    attach_zero := G.attach_zero K k.start
    calib := fun n => (calib K).app (k.N.lane n)
    inter := inter_tune K k.N b
    B := fun i => K.wt ((raised k.N).lane i)
    B_eq := fun i => (calib_unit K (k.N.lane i)).symm
    L := G.freight K M
    stable := sub sv he
    blank := blank
    matched := G.exit_matched K k.firm M _ (k.seam K)
    move := restricted sv he gd stoi m res
    atOne := K.rev.map (k.move.hom 1)
    map_one := restricted_hom sv he gd stoi m res 1
  }
  have cal (i : ℤ) :
      (D.calibrate (k.N.image (forget P)).sum i).hom =
      (calib K).hom.app (k.N.term i) :=
    ((k.N.sum i).image_naturality _ _ (calib K).hom).symm
  refine ⟨D, ?_, ?_⟩
  · intro J f x hx
    have att : D.attachment 0 = K.rev.map (k.core.seat 0).inl := by
      change ((k.core.image K.rev).seat 0).inl = _
      rw [← Layers.image_seat]
      rfl
    erw [cal, att, ← K.rev.map_comp, ← hx]
    exact ((calib K).hom.naturality x).symm
  · intro J f x hx
    erw [cal, show D.atOne = K.rev.map (k.move.hom 1) from rfl,
      ← K.rev.map_comp, ← hx]
    exact ((calib K).hom.naturality x).symm

end Reduction

end

/-! ## Finite compatibility for Songbird -/

open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol P3.Paired Rec Landing

private lemma bridge_run {R : P2.Realization} {X Y : Log.Raw R.A} (p : Nat.Primes)
    (f : X.finite p ⟶ Y.finite p) :
    (mount p X).hom ≫ bridgeF p f = Lambda.runF p f ≫ (mount p Y).hom := by
  rw [← cancel_mono (mount p Y).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine Lambda.runF_ext p fun i j => ?_
  rw [Lambda.runF_entry, Category.assoc, Category.assoc]
  exact bridgeF_entry p f i j

namespace Roc.Pack

open Depth

variable {P : Probe.{0}} [P.Saturated]
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} [T.Law] [T.RankComplete] [T.integral.RankComplete] [T.AllObj] [T.AllMap]
  {F : C ⥤ Lat P} [F.Additive] {p : IEmbed T (Lat.tameSys P) F} {S : Stack C}
  {q : Reactor (S.image (RCat.core T .H))} {L : Loft q} {ι : Type} [Fintype ι]
  {W : SCat T .H} {a : Roc ι W L}
  {sl : Sleeve (a.seeds p)} (k : a.Pack p sl) (t : Tune p ι W)
  {ℓ : Nat.Primes} (K : Fleet P ℓ .H)

private theorem sends (pitch : t.chest.out.adic ℓ ≅ (a.hold p).out.adic ℓ)
    {μ : Type*}
    (ink : μ → (t.oil.under ⟶ (a.glider p).X.term 1))
    (spr : μ → (t.oil ⟶ k.N.term 1))
    (h : ∀ m, (Seed.plant P).map (spr m) = ink m ≫ k.move.hom 1)
    (M : K.toKeel.Floor (a.low.image (p.strong .H)).term) (blank : M 0 = ⊥)
    {Z} (lat : Z = (a.glider p).lat K M)
    (st : ((a.glider p).cx K).IsSub Z) :
    ∃ D : Delivery (a.glider p) K ((k.lyric t).send _ pitch) (sl.thread K) M st,
      (Seed.calib K).hom.app (a.hold p) ≫
        ((a.stack.image (p.strong .H ⋙ K.rev)).foot L.start).hom ≫ D.attachment 0 =
          (k.lyric t).seat.hom.adic ℓ ≫ (D.calibrate (k.lyric t).s 0).hom ∧
      ∀ m,
        (Seed.calib K).hom.app t.oil ≫ K.rev.map (ink m) ≫ D.atOne =
          ((Seed.forget P).map (spr m)).adic ℓ ≫ (D.calibrate (k.lyric t).s 1).hom := by
  let x := (k.lyric t).send (Lat.adicFunctor _ ℓ) pitch
  have H := k.delivery K x.slim x.loud x.coda x.loud_ok x.coda_ok x.steps
    ((k.lyric t).sent_ne (Lat.adicFunctor _ ℓ) pitch) M blank lat st
  refine H.imp fun D hD => ⟨?_, fun m => hD.2 _ _ _ (h m)⟩
  erw [← a.stack.map_foot]
  exact hD.1 (a.hold p) ((p.strong .H).map (a.stack.foot L.start).hom)
    k.throne.hom k.throne_map

end Roc.Pack

namespace Quorum

open Nest

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]

theorem pitch_read (Q : Quorum B Y ι) (p : Nat.Primes) (i : ι) :
    ((eggs B ι).col i).adic p ≫ (Q.pitch p).hom =
      Lambda.runF p ((Q.apiece p).col i) := by
  rw [← cancel_mono (head B.R p (B.pool.J Y)).hom, Category.assoc, Q.pitch_col]
  exact bridge_run p ((Q.apiece p).col i)

namespace Call.Load

variable {Q : Quorum B Y ι} {s : Soundings} {S : Finset Nat.Primes}
  {h : Q.Call s S} (k : h.Load) (p : Nat.Primes)

/-- The finite-prime lattice delivery. Compare Lie coordinates (attachment of
the residue lane via the seed throne) and arbitrary marks (the move in degree
one read against reduced notes), using the same calibration. -/
theorem delivers (M : (keel B.R p).Floor h.roc.low.term)
    (blank : M 0 = ⊥) {X} (lat : X = h.pre.lat (flotilla B.R p) M)
    (st : (h.pre.cx (flotilla B.R p)).IsSub X) :
    ∃ D : Delivery h.pre (flotilla B.R p) (k.whistle p)
        (h.sleeve.thread (flotilla B.R p)) M st,
      (head B.R p (B.pool.J Y)).hom ≫
        ((h.roc.stack.image (keel B.R p).rev).foot h.loft.start).hom ≫ D.attachment 0 =
          k.verse.seat.hom.adic p ≫ (D.calibrate k.verse.s 0).hom ∧
      ∀ m : Marking Y,
        (head B.R p (wick B)).hom ≫ (keel B.R p).rev.map (h.color m) ≫ D.atOne =
          (k.note m).adic p ≫ (D.calibrate k.verse.s 1).hom := by
  exact k.sends (tune B ι) (flotilla B.R p) (Q.pitch p)
    (fun m => (ballastR B.R).map (h.color m)) k.seed k.sprout
    M blank lat st

end Call.Load
end Quorum

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
