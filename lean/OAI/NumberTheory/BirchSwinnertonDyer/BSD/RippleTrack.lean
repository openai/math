module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jump
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.TiltAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.SpecModel

/-! # Moving one point at a time -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.EC

open Plate QP Ripple CategoryTheory AlgebraicGeometry Function
open scoped Common.Analytic

variable (E : EC ℚ)

/-- One leg: parameter curve with endpoints; a moving configuration. -/
structure Track (I : Type) where
  R : Type
  [ring : CommRing R]
  a : Qbar →+* R
  ha : a.Smooth
  [curve : (spec a ha).AffCurve]
  π : spec a ha ⟶ E.pond
  op : IsOpenImmersion π.hom.scheme.left
  x : (Sch.spec a).pt (.id Qbar)
  y : (Sch.spec a).pt (.id Qbar)
  line : Notches (E.still (a.comp (algebraMap ℚ _))) I

variable {I : Type}

namespace Track
attribute [instance] ring curve

variable {E} (T : Track E I)

abbrev Z := spec T.a T.ha
abbrev Points := (Sch.spec T.a).pt (.id Qbar)

abbrev stop : Stop E.pond where
  X := T.Z
  x := T.Z.seat T.x
  y := T.Z.seat T.y
  π := T.π
  op := T.op

abbrev halt (x : T.Points) : Notches E.pond I := T.line.bc x.val
end Track

/-- A leg on any affine base admits strictification. -/
lemma lay_track (N M : Notches E.pond I)
    {V : QP Qbar} [V.AffCurve]
    (π : V ⟶ E.pond) (op : IsOpenImmersion π.hom.scheme.left)
    (f : Option I → (V ⟶ E.pond))
    (inj : ∀ {L} [Field L] (b : Qbar →+* L) (z : V.space.pt b),
      Injective (fun i => (f i).hom.app b z))
    (x y : V.space.pt (.id Qbar))
    (hx : ∀ i, (f i).hom.app _ x = E.spot N i)
    (hy : ∀ i, (f i).hom.app _ y = E.spot M i) :
    ∃ T : Track E I, T.halt T.x = N ∧ T.halt T.y = M := by
  obtain ⟨R,_,a,h,_,⟨g⟩⟩ := V.exists_spec_model
  let e := a.comp (algebraMap ℚ _)
  let pin (i) : (E.still e).Seat :=
    ⟨⟨fun b _ => (g.inv ≫ f i).hom.app (b.comp a) ⟨b,rfl⟩, by
      rintro _ _ _ _ b _ j rfl _
      exact (g.inv ≫ f i).hom.naturality (f := b.comp a) j rfl ⟨b,rfl⟩⟩⟩
  have distinguish {L} [Field L] (b : R →+* L) :
      Injective (fun i => (pin i).sign b) :=
    inj (b.comp a) (g.inv.hom.app _ ⟨b,rfl⟩)
  have og : IsOpenImmersion (Notches.sch (g.inv ≫ π)) := by
    rw [← Notches.sch_comp]
    unfold Notches.sch
    infer_instance

  have sign (i) {b : Qbar →+* Qbar} (z : (Sch.spec a).pt b) :
      (pin i).sign z.val = (g.inv ≫ f i).hom.app _ z := by
    obtain ⟨_,rfl⟩ := z
    rfl
  have hit (v : V.space.pt (.id Qbar)) (i) :
      (pin i).sign (g.hom.hom.app _ v).val = (f i).hom.app _ v :=
    (sign ..).trans <| congrArg
      (fun j : V ⟶ E.pond => j.hom.app _ v) (g.hom_inv_id_assoc (f i))
  exact ⟨⟨R,a,h,_,og,g.hom.hom.app _ x,g.hom.hom.app _ y,⟨pin,distinguish,E.still_dim _⟩⟩,
    E.spot_ext (funext fun i => (hit x i).trans (hx i)),
    E.spot_ext (funext fun i => (hit y i).trans (hy i))⟩

variable [Finite I] [Nonempty I]

lemma Step.track {E : EC ℚ} {N M : Notches E.pond I} {r} (h : E.Step N M r) :
    ∃ T : Track E I, T.halt T.x = N ∧ T.halt T.y = M := by
  classical
  let e := Equiv.swap none r
  have er : e none = r := Equiv.swap_apply_left ..
  have other (j : I) : e (some j) ≠ r := fun eq => by cases e.injective (eq.trans er.symm)
  let L : Notches E.pond I :=
    ⟨fun i => N.pins (e i), fun b => (N.distinct b).comp e.injective,N.dim⟩
  have ns : Injective (E.spot N) := N.distinct _
  have ms : Injective (E.spot M) := M.distinct _
  let V := L.gap Set.univ
  have : V.AffCurve := E.gap_curve _ L
  let x : V.space.pt (.id Qbar) :=
    ⟨E.spot N r,(L.clear_field _ _).mpr (fun j _ eq => other j (ns eq.symm))⟩
  let y : V.space.pt (.id Qbar) :=
    ⟨E.spot M r,(L.clear_field _ _).mpr
      (fun j _ eq => other j (ms (eq.trans (h _ (other j))).symm))⟩
  let f (i) : V ⟶ E.pond := if i=r then L.into _ else V.toTrivial ≫ N.pins i
  refine E.lay_track _ _ (L.into _) (L.op _) f ?_ x y ?_ ?_

  · intro _ _ b z i j eq
    have apart s (hs : s ≠ r) : z.val ≠ (N.pins s).sign b := by
      obtain ⟨_|s,rfl⟩ := e.surjective s
      · exact (hs er).elim
      exact L.apart z s (Set.mem_univ _)
    simp only [f] at eq
    split_ifs at eq with a d d
    · exact a.trans d.symm
    · exact (apart j d eq).elim
    · exact (apart i a eq.symm).elim
    exact N.distinct b eq
  · intro i; unfold f; split
    · subst i; rfl
    · rfl
  · intro i; unfold f; split
    · subst i; rfl
    · exact h i ‹_›

section
variable {h : ℕ}

/-- To induce all travels it suffices to transport over Tracks. -/
lemma travels_of_track (B : Board meshAlg) (two : 2 ≤ h)
    (k : ∀ {I : Type} [Finite I] [Nonempty I], ∀ T : Track E I,
      E.Visit B two (T.halt T.x) (T.halt T.y)) :
    E.Travels B two := by
  intro I _ _ N M
  refine E.walks _ _ (fun _ _ _ step => ?_) N M
  obtain ⟨T,rfl,rfl⟩ := step.track
  exact k T

end

end BSD.Common.EC

namespace BSD.Plate.Ripple.Profile
open Wake Common TruncPath

variable {G : Mesh} {h : ℕ} {H : Cord G}
variable {I : Type} (P Q : Profile h H I) {v : G.V}
variable {X : Type} [TopologicalSpace X] {x y : X}

/-- If on genuine paths a transport formula comes from signed moves,
so too on the full augmentation-one hyperplane. -/
lemma span_sign {M : Type} [AddCommGroup M] [Module ℚ M]
    (f : TruncPath.P ℚ h x y →ₗ[ℚ] M) (g : P.steps Q v →ₗ[ℚ] M)
    (k : ∀ q, ∃ s, P.Sign Q 1 some s ∧ g s = f (cls ℚ h q))
    (p) (hp : aug p = (1:ℚ)) :
    ∃ s, P.Sign Q 1 some s ∧ g s = f p := by
  obtain ⟨q⟩ : Nonempty (Arc x y) := by
    by_contra no
    have z : p = 0 := by
      clear hp
      induction p with
      | cls q => exact (no ⟨q⟩).elim
      | _ => simp_all
    simp [z] at hp
  obtain ⟨s,hs,_⟩ := k q
  suffices ∃ t, (∀ n, grade n t = aug p • grade n s) ∧ g t = f p by
    obtain ⟨t,a,b⟩ := this
    exact ⟨t,hs.copy (fun n => by rw [a,hp,one_smul]),b⟩
  clear hp
  induction p with
  | cls r =>
    obtain ⟨t,a,b⟩ := k r
    exact ⟨t,fun n => by rw [aug_cls,one_smul,a.same hs],b⟩

  | zero => exact ⟨0, by simp⟩
  | add _ _ a b =>
    obtain ⟨u,c,d⟩ := a
    obtain ⟨t,e,r⟩ := b
    exact ⟨u+t,fun _ => by rw [map_add,map_add,add_smul,c,e], by rw [map_add,map_add,d,r]⟩
  | smul c _ a =>
    obtain ⟨u,i,j⟩ := a
    exact ⟨c • u, fun _ => by rw [map_smul,map_smul,i,smul_assoc], by rw [map_smul,map_smul,j]⟩

end BSD.Plate.Ripple.Profile

namespace BSD.Plate.Ripple.Coast
open Common TruncPath
open scoped Common.Analytic

variable {Y : QP Qbar} {h : ℕ} {I : Type} [Finite I]
variable (C D : Coast h Y I)

/-- A transport over a stop produces a signed parcel. -/
lemma send_along (S : Stop Y) {f} (hf : (S.path h).V.Pair C.main.raw D.main.L f)
    (track : ∀ v q, ∃ t : C.main.Tow D.main v 1,
      C.Follow D t ∧ ∀ x, f v (cls ℚ h q) x = D.main.p v (t.pull x)) :
    ∃ p : Parcel (board h Y) C.profile D.profile, p.Signed 1 some := by
  let B := board h Y
  let g (v) : C.profile.steps D.profile v →ₗ[ℚ] C.main.raw v →ₗ[ℚ] D.main.L v :=
    { toFun s := s.val ∘ₗ C.main.p v
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

  have lift (v) (p : B.Tape v) :
      ∃ s, C.profile.Sign D.profile 1 some s ∧ g v s = f v (p S).val := by
    refine Profile.span_sign _ _ (f v) _ (fun q => ?_) _ (p S).property
    obtain ⟨t,i,j⟩ := track v q
    exact ⟨t.move, C.sign_follow D i, LinearMap.ext (fun x => (t.desc x).trans (j x).symm)⟩
  choose s hs k using lift
  refine ⟨⟨s,Board.epi C.main.hom C.main.onto ?_⟩,hs⟩
  have e : B.Reads C.main.raw D.main.L (fun v p => f v (p S).val) :=
    (B.index S).post hf.curry
  exact e.congr (fun v p x => DFunLike.congr_fun (k v p).symm x)

end BSD.Plate.Ripple.Coast

namespace BSD.Plate.Ripple
open CategoryTheory QP Common TruncPath
open scoped Common.Analytic

variable {R : Type} [CommRing R]

abbrev Berth (a : Qbar →+* R) := (Sch.spec a).pt (.id Qbar)

structure Belt (Y : QP Qbar) (a : Qbar →+* R) (ha : a.Smooth) where
  family : QP R
  origin : family.Seat
  glance : family.restrict a ha ⟶ Y
  threaded : ∀ e, family.Threaded (.spec a e)
  curve : ∀ x : Berth a, (family.bc x.val).AffCurve
  see : ∀ (x : Berth a) e,
    Function.Injective ((family.fiberRestrict a ha x ≫ glance).pullHOne e)

namespace Belt

variable {Y : QP Qbar} {a : Qbar →+* R} {ha : a.Smooth}
variable {x y : Berth a} {v : meshAlg.V}
variable (T U : Belt Y a ha) {h : ℕ} (two : 2 ≤ h)

abbrev Route (a : Qbar →+* R) (v : meshAlg.V) (x y : Berth a) :=
  PathQ (specTip a placeAlg v x) (specTip a placeAlg v y)

abbrev hull (two : 2 ≤ h) (x : Berth a) : Strait h Y where
  two := two
  X := T.family.bc x.val
  curve := T.curve x
  x := T.origin.bc x.val
  π := T.family.fiberRestrict a ha x ≫ T.glance
  see := T.see x

abbrev observe (v) (b) :
    T.family.pt (Param.spec a (pointOf v) b) ⟶ Y.pt (pointOf v) :=
  TopCat.ofHom ⟨_,(T.glance.pt (pointOf v)).hom.continuous.comp
    (T.family.space.continuous_incl (.spec a (pointOf v)) b)⟩

def tow (q : Route a v x y) : (T.hull two x).Tow (T.hull two y) v 1 where
  loop := (T.threaded (pointOf v)).leanQ T.origin q
  pull := (T.threaded (pointOf v)).tilt T.origin h q
  on_loop := (T.threaded (pointOf v)).tilt_cls T.origin h q
  unit := (T.threaded (pointOf v)).tilt_one T.origin h q
  mul := (T.threaded (pointOf v)).tilt_mul T.origin h q
  scale g := by
    rw [one_smul, ← Strait.bearing_cls, ← Strait.bearing_cls]
    refine LinearMap.ext fun z => ?_
    have k := (T.threaded (pointOf v)).tilt_head T.origin h q (T.observe v)
      (T.glance.pt _).hom.continuous (by omega) (cls ℚ h g) z
    rw [Threaded.tilt_cls] at k
    exact k


abbrev tossed (x : Berth a) (f : T.family ⟶ U.family) (hf : T.origin ≫ f = U.origin) :=
  (T.hull two x).sendLoop (v:=v) (U.hull two x) (f.bc x.val)
    (congrArg (fun g => Hom.bc g x.val) hf)

lemma square (q : Route a v x y) (f : T.family ⟶ U.family) (hf : T.origin ≫ f = U.origin)
    (g) :
    T.tossed U two y f hf ((T.tow two q).loop g) =
      (U.tow two q).loop (T.tossed U two x f hf g) := by
  cases U with
  | mk z r ff th curve see =>
    change T.family ⟶ z at f
    change T.origin ≫ f = r at hf
    subst r
    unfold tossed Strait.sendLoop
    erw [send_rfl, send_rfl]
    exact ((T.threaded (pointOf v)).leanQ_map T.origin q (th _) f g).symm

end Belt

namespace Strait
variable {h : ℕ} {Y : QP Qbar}
variable {a : Qbar →+* R} (ha : a.Smooth) [(spec a ha).Linked]

def Raises (A : Strait h Y) {v} (t : A.Tow A v 1) : Prop :=
  ∀ i p, p ∈ A.S v i → t.pull p - p ∈ A.S v (i+1)

def Reads (A B : Strait h Y) (x y : Berth a)
    (t : ∀ v, Belt.Route a v x y → A.Tow B v 1) : Prop :=
  ∃ u, (specPath a ha placeAlg h x y).Pair A.raw B.L u ∧
    ∀ v q p, u v (cls ℚ h q) p = B.p v ((t v q).pull p)

end Strait

namespace Belt

variable {Y : QP Qbar} {a : Qbar →+* R} {ha : a.Smooth} [(spec a ha).Linked]

lemma readable (T : Belt Y a ha) {h : ℕ} (two : 2 ≤ h) (x y : Berth a)
    (k : ∀ v (q : Route a v y y), (T.hull two y).Raises (T.tow two q)) :
    (T.hull two x).Reads ha (T.hull two y) x y (fun _ => T.tow two) := by
  have (z : Berth a) := T.curve z
  let A := T.hull two y
  exact T.family.tilt_readable T.origin a ha placeAlg T.threaded h
    x y A.L _ A.hom A.S (fun _ => A.S_all) (fun v => (A.tint v).hue.shade_anti)
    (fun _ _ => A.S_end) (fun _ _ _ hp g => A.S_mul g hp)
    (fun v i p hp q => k v q i p hp)

end Belt
end BSD.Plate.Ripple

namespace BSD.Common.EC.Track
open CategoryTheory Plate QP Ripple TruncPath
open scoped Common.Analytic

variable {E : EC ℚ} {I : Type} (T : E.Track I) [Finite I] [Nonempty I]
variable {h : ℕ} (two : 2 ≤ h) {x y : T.Points} {v : meshAlg.V}

abbrev belt : Belt E.pond T.a T.ha where
  family := T.line.gap Set.univ
  origin := T.line.center _
  glance := ⟨⟨fun _ z => z.2.val, fun _ _ _ => rfl⟩⟩
  threaded _ := (T.line.woven (E.still_proj _) Set.univ).threaded _
  curve x := E.gap_curve _ (T.halt x)
  see x e := (T.halt x).into_inj e _

abbrev retain (s : I) : E.Track Unit := { T with line := T.line.solo s }

abbrev bay (two : 2 ≤ h) (x) := E.coast two (T.halt x)

def tow (q : Belt.Route T.a v x y) :
    (T.bay two x).main.Tow (T.bay two y).main v 1 :=
  T.belt.tow two q

lemma follow (q : Belt.Route T.a v x y) :
    (T.bay two x).Follow (T.bay two y) (T.tow two q) := fun s =>
  ⟨(T.retain s).tow two q, T.belt.square (T.retain s).belt two q (T.line.drop s) rfl⟩

lemma rises (q : Belt.Route T.a v x x) :
    (T.bay two x).main.Raises (T.tow two q) :=
  fun _ _ hp => Coast.raises _ (T.follow two q) hp

lemma visit : E.Visit (board h E.pond) two (T.halt T.x) (T.halt T.y) := by
  obtain ⟨_,u,k⟩ : (T.bay two T.x).main.Reads T.ha (T.bay two T.y).main
      T.x T.y (fun _ => T.tow two) :=
    T.belt.readable two _ _ (fun _ => T.rises two)
  exact Coast.send_along (T.bay two T.x) (T.bay two T.y) T.stop u
    (fun v q => ⟨_,T.follow two q,k v q⟩)

end BSD.Common.EC.Track

end OAI.NumberTheory.BirchSwinnertonDyer
