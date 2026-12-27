module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Lite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Pointwise

/-!
# Receiver

For singleton windows. The goal is to lift an arrow at all sensors
to a VP arrow. At chosen representatives, the family gives a signal.
Receivability (arithmeticity on raw matrices) then suffices.

The decoding criterion is applied in this language: two target
arrows, assumed coherent and seeded. We have finitely many integral
linear constraints and it suffices to see uniqueness in one sensor
of exponent one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log

variable {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
variable {U V W : Seen R b B}

abbrev Boxed (U : Seen R b B) := Rig (saw R b B) U

structure Addr (u : Boxed U) where
  vp : House R b B
  rep : RepBy u.rep vp

variable {u : Boxed U} {v : Boxed V} {w : Boxed W}


namespace Addr
variable (r : Addr u) (s : Addr v)

def pt (t : Sonde R b B) : RepBy (U t) (t.change.obj r.vp) :=
  (r.rep.change t.change).pre ((Pi.eval _ t).mapIso u.iso.symm)

abbrev send (g : U ⟶ V) (t : Sonde R b B) :=
  (r.pt t).send (s.pt t) (g t)

abbrev signal (i : α) (g : U ⟶ V) : Signal R (r.vp.raw i) (s.vp.raw i) :=
  fun p n => (RawOver.forget _).map (r.send s g (.mk i p n))


lemma ap_send (f : u.rep ⟶ v.rep) (t : Sonde R b B) :
    r.send s (u.ap v f) t = t.change.map (r.rep.send s.rep f) := by
  apply RepBy.Rel.send
  have h := (r.rep.rel_send s.rep f).change t.change
  let a : (Obj.change t.change).obj u.rep ≅ U t := (Pi.eval _ t).mapIso u.iso
  let b : (Obj.change t.change).obj v.rep ≅ V t := (Pi.eval _ t).mapIso v.iso
  change (a.inv ≫ (Obj.change t.change).map f ≫ b.hom) ≫
    (b.inv ≫ (s.rep.change t.change).iso.hom) =
    (a.inv ≫ (r.rep.change t.change).iso.hom) ≫ _
  simp only [Category.assoc,b.hom_inv_id_assoc,h.hom]

lemma send_nsmul (k : ℕ) (f : u.rep ⟶ v.rep) :
    r.rep.send s.rep (k • f) = k • r.rep.send s.rep f :=
  map_nsmul (r.rep.equiv s.rep) _ _

lemma lite_iff (k : ℕ) (g : U ⟶ V) :
    u.Lite v k g ↔ ∃ f, ∀ t, r.send s g t = t.change.map (k • f) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨r.rep.send s.rep f,fun t => by rw [ap_send,send_nsmul]⟩
  rintro ⟨f,h⟩
  refine ⟨r.rep.back s.rep f,funext (fun t => ?_)⟩
  rw [← (r.pt t).send_inj (s.pt t)]
  change r.send s _ _ = r.send s _ _
  rw [ap_send,h,send_nsmul,r.rep.send_back]

lemma raw_nsmul {X Y : House R b B} (k : ℕ) (f : X ⟶ Y) (i : α) :
    (k • f).raw i = k • f.raw i :=
  Functor.map_nsmul (VP.eval i)

lemma lite_signal_iff [Finite α] (k : ℕ) (g : U ⟶ V) :
    u.Lite v k g ↔ ∀ i, ∃ f, (∀ p n, (red R p n).map (k • f) = signal r s i g p n) ∧
      f.over (R.live (B i).s) := by
  rw [lite_iff r s]
  constructor
  · rintro ⟨f,h⟩ i
    refine ⟨f.raw i,fun p n => ?_,f.over i⟩
    rw [← raw_nsmul]
    exact congrArg (RawOver.forget _ |>.map) (h (.mk i p n)).symm
  · intro h
    choose f hf o using h
    let a : r.vp ⟶ s.vp := ⟨f,o,.finite⟩
    refine ⟨a, fun t => (RawOver.forget _).map_injective ?_⟩
    change _ = (red R t.p t.n).map ((k • a).raw t.i)
    rw [raw_nsmul]
    exact (hf t.i t.p t.n).symm

lemma signal_multiple {g h : U ⟶ V} (t : Sonde R b B) {f : r.vp ⟶ s.vp}
    (v : r.send s g t = t.change.map f) (n : ℕ) (e : g t = n • h t) :
    (red R t.p t.n).map (f.raw t.i) = n • r.signal s t.i h t.p t.n := by
  have k : (r.pt t).send (s.pt t) (n • h t) = n • r.send s h t :=
    map_nsmul ((r.pt t).equiv (s.pt t)) _ _
  change (RawOver.forget _).map (t.change.map f) = n • (RawOver.forget _).map (r.send s h t)
  rw [← v, send, e,k,Functor.map_nsmul]

lemma lift_iff (g : U ⟶ V) :
    u.Lift v g ↔ ∃ f, ∀ t, r.send s g t = t.change.map f := by
  simpa [Rig.lite_one] using lite_iff r s 1 g

lemma lift_signal_iff [Finite α] (g : U ⟶ V) :
    u.Lift v g ↔ ∀ i, ∃ f, (∀ p n, (red R p n).map f = signal r s i g p n) ∧
      f.over (R.live (B i).s) := by
  simpa [Rig.lite_one] using lite_signal_iff r s 1 g

lemma receivable (i : α) {g : U ⟶ V} (h : u.Lift v g) :
    Receivable (signal r s i g) := by
  obtain ⟨f,h⟩ := (lift_iff r s _).mp h
  exact ⟨f.raw i,fun p n => congrArg (RawOver.forget _ |>.map) (h (.mk i p n)).symm⟩

end Addr

lemma addr_exists (hu : u.Represented) : Nonempty (Addr u) :=
  let ⟨_,⟨r⟩⟩ := RepBy.exists_repBy hu
  ⟨⟨_,r⟩⟩


/-- A (liftable) injection into a represented target. -/
def Coverable (u : Boxed U) : Prop :=
  ∃ (V : Seen R b B) (v : Boxed V), v.Represented ∧
    ∃ (j : U ⟶ V), u.Lift v j ∧ ∀ t, Mono (j t)

/-- A receive clause for two unknowns (seen arrows with common source).
Arrows on each side are integral. Criterion on the unknowns: the sum
of the products is integral. For a pair of horizontal reference axes
these clauses will express the edge equations in either direction,
and the scalar projections. -/
structure Clause (v : Boxed V) (w : Boxed W) where
  target : Seen R b B
  rig : Boxed target
  cover : Coverable rig
  a : V ⟶ target
  b : W ⟶ target
  la : v.Lift rig a
  lb : w.Lift rig b

namespace Clause
variable (c : Clause v w)

def Holds (u : Boxed U) (x : U ⟶ V) (y : U ⟶ W) : Prop :=
  u.Lift c.rig (x ≫ c.a + y ≫ c.b)

def Null {t : Sonde R b B} {T : Obj t.sense.P} (f : T ⟶ V t) (g : T ⟶ W t) : Prop :=
  f ≫ c.a t + g ≫ c.b t = 0


end Clause

abbrev seeReps (t : Sonde R b B) :=
  t.change ⋙ reps _

abbrev Addr.enter (r : Addr u) (t : Sonde R b B) :
    (seeReps t).obj r.vp ⟶ U t := (r.pt t).iso.inv

variable (l : Addr u) (r : Addr v) (s : Addr w) (i : α)

private lemma enter_nat {a : l.vp ⟶ r.vp} {f : U ⟶ V} {t : Sonde R b B}
    (h : l.send r f t = t.change.map a) :
    (seeReps t).map a ≫ r.enter t = l.enter t ≫ f t := by
  change (reps _).map _ ≫ _ = _
  rw [← h]
  exact ((l.pt t).rel_send ..).inv

lemma Addr.signal_add (x y : U ⟶ V) :
    signal l r i (x+y) = signal l r i x + signal l r i y := by
  funext p n
  let t : Sonde R b B := .mk i p n
  exact (congrArg (RawOver.forget _ |>.map) (show l.send r (x+y) t = _ from
    (l.pt t).send_add (r.pt t) (x t) (y t))).trans (Functor.map_add _)

lemma Addr.signal_nsmul (x : U ⟶ V) (k : ℕ) :
    signal l r i (k • x) = k • signal l r i x :=
  map_nsmul (AddMonoidHom.mk' _ (signal_add l r i)) _ _

lemma Addr.signal_ap (f : u.rep ⟶ v.rep) (p n) :
    signal l r i (u.ap v f) p n = (red R p n).map ((l.rep.send r.rep f).raw i) :=
  congrArg (RawOver.forget _ |>.map) (ap_send l r f _)

lemma Addr.unscale {x : U ⟶ V} (h : ∀ i, Coherent (signal l r i x)) {k : ℕ} (pos : 0 < k)
    {f : u.rep ⟶ v.rep} (e : k • u.ap v f = k • x) :
    u.ap v f = x := by
  funext t
  refine ((l.pt t).send_inj (r.pt t)).mp ((RawOver.forget _).map_injective ?_)
  change signal l r t.i (u.ap v f) t.p t.n = signal l r t.i x t.p t.n
  rw [signal_ap]
  refine ((h t.i).unscale pos (fun p n => ?_) _ _).symm
  rw [← signal_ap]
  change (k • signal l r t.i x) p n = (k • signal l r t.i (u.ap v f)) p n
  rw [← signal_nsmul,← signal_nsmul,e]

lemma Addr.signal_comp {a : r.vp ⟶ s.vp} {f : V ⟶ W}
    (h : ∀ t, r.send s f t = t.change.map a) (x : U ⟶ V) :
    signal l s i (x ≫ f) = post (signal l r i x) (a.raw i) := by
  funext p n
  change (RawOver.forget _).map ((l.pt (.mk i p n)).send (s.pt _) (x _ ≫ f _)) = _
  rw [RepBy.send_comp _ (r.pt _),Functor.map_comp,show RepBy.send _ _ (f _) = _ from h _]
  rfl


variable {x : U ⟶ V} {y : U ⟶ W}

private lemma to_vp (c : Clause v w) (h : c.Holds u x y) (t : Sonde R b B) :
    ∃ P : House R b B, ∃ a : r.vp ⟶ P, ∃ d : s.vp ⟶ P,
      Receivable (post (l.signal r i x) (a.raw i) + post (l.signal s i y) (d.raw i)) ∧
      ∀ (T) (f : T ⟶ _) (g : T ⟶ _),
        f ≫ (seeReps t).map a + g ≫ (seeReps t).map d = 0 →
          c.Null (f ≫ r.enter t) (g ≫ s.enter t) := by
  obtain ⟨Z,z,hz,j,hj,m⟩ := c.cover
  obtain ⟨e⟩ := addr_exists hz
  obtain ⟨a,ha⟩ := (r.lift_iff e _).mp (c.la.comp hj)
  obtain ⟨d,hd⟩ := (s.lift_iff e _).mp (c.lb.comp hj)
  refine ⟨_,a,d,?_,fun T f g k => ?_⟩
  · rw [← Addr.signal_comp l r e i ha, ← Addr.signal_comp l s e i hd,
      ← Addr.signal_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp]
    exact Addr.receivable _ _ _ (Rig.Lift.comp h hj)
  · unfold Clause.Null
    rw [← cancel_mono (j t),Limits.zero_comp,Preadditive.add_comp]
    simp only [Category.assoc]
    change f ≫ _ ≫ (c.a ≫ j) t + g ≫ _ ≫ (c.b ≫ j) t = _
    rw [← enter_nat r e (ha t), ← enter_nat s e (hd t),
      ← Category.assoc, ← Category.assoc g, ← Preadditive.add_comp,k,Limits.zero_comp]


variable {q p : Nat.Primes}

private lemma mono_eye {A D : House R b B} (f : A ⟶ D)
    (m : Mono ((seeReps (.mk i q 1)).map f)) :
    Mono ((R.eye q 1).map (f.raw i)) := by
  let t : Sonde R b B := .mk i q 1
  have : IsSplitMono (t.change.map f) := (mono_reps_iff _).mp m
  change Mono ((RawOver.forget _ ⋙ Raw.evaluate _).map (t.change.map f))
  infer_instance

/-- Represented and its signal coherent and seeded. -/
def Tuned (v : Boxed V) (x : U ⟶ V) (p : Nat.Primes) :=
  ∃ r : Addr v, Coherent (l.signal r i x) ∧
    Seed (physical (B i).s) p (l.signal r i x)

attribute [local instance] Limits.hasBinaryBiproducts_of_finite_biproducts

lemma listen [Subsingleton α] {K : Type*} [Finite K] (c : K → Clause v w)
    (tx : Tuned l i v x p) (ty : Tuned l i w y p)
    (h : ∀ k, (c k).Holds u x y)
    (test : ∀ {T} (f : T ⟶ V (.mk i q 1)) (g : T ⟶ W (.mk i q 1)),
      (∀ k, (c k).Null f g) → f = 0 ∧ g = 0) :
    u.Lift v x := by
  obtain ⟨r,cx,sx⟩ := tx
  obtain ⟨s,cy,sy⟩ := ty
  let t : Sonde R b B := .mk i q 1
  choose P a d eq ok using fun k => to_vp l r s i (c k) (h k) t

  have k : Receivable (l.signal r i x) := by
    refine demix (VP.eval i) (seeReps t) a d (q := q) (mono_eye i)
      cx cy sx.seeded sy.seeded eq ?_
    intro T f g z
    obtain ⟨hf,hg⟩ := test _ _ (fun k => ok k _ _ _ (z k))
    exact ⟨(cancel_mono (r.enter t)).mp (hf.trans Limits.zero_comp.symm),
      (cancel_mono (s.enter t)).mp (hg.trans Limits.zero_comp.symm)⟩
  obtain ⟨a,e⟩ := k
  refine (Addr.lift_signal_iff l r _).mpr fun j => ?_
  obtain rfl : i = j := Subsingleton.elim ..
  exact ⟨a,e,sx.over a e⟩


lemma Coverable.of_embed (h : ∃ A, ∃ f : u.rep ⟶ (reps _).obj A, Mono f) :
    Coverable u := by
  obtain ⟨A,f,m⟩ := h
  let Z := (reps _).obj A
  let V := (saw R b B).obj Z
  let v : Boxed V := ⟨Z,.refl _⟩
  have : Mono (u.ap v f) := by unfold Rig.ap; infer_instance
  exact ⟨V,v,⟨A,⟨.refl _⟩⟩,_,u.lift_ap v f,fun t => (Pi.eval _ t).map_mono _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
