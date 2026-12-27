module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Local

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Bi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Measured

/-!
# A layer: ambient scalar action on a pair of axes

Setup: PhaseActions with measurement via a finite-length sounder,
and agreement on the Witt constants. Gives an action of the
algebraic ambient tensor (`L.bi`).

Here and throughout Current, we use the tower pinned on the two
axes by exponent one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

abbrev pins (p : Nat.Primes) (x y : I) : List (Cut (Twist I (RefinedPole p) Seam)) :=
  [expPin p x 1, expPin p y 1]

omit [Finite I] [LinearOrder I] in
lemma pinsL : [expPin p x 1] ⊆ pins p x y := fun _ h =>
  (List.mem_singleton.mp h).symm ▸ List.mem_cons_self

omit [Finite I] [LinearOrder I] in
lemma pinsR : [expPin p y 1] ⊆ pins p x y := fun _ h =>
  (List.mem_singleton.mp h).symm ▸ List.mem_cons_of_mem _ List.mem_cons_self

abbrev Ops (X : Sh I T (Obj M)) (x y : I) :=
  TowerEnd X (pins p x y)

structure Layer (n : ℕ) (Q : Obj M ⥤ D) [Q.Additive] (c : ℝ)
    (X : Sh I T (Obj M)) (x y : I) where
  S : Sounder X Q c
  A : PhaseActions p n X
  ne : x ≠ y
  measured : A.toPhaseEvents.Measured Q
  matchW (a : Wk0 p) :
    TowerEnd.widen (pinsL (y := y)) (A.scalar x (algebraMap _ _ a)) =
      TowerEnd.widen pinsR (A.scalar y (algebraMap _ _ a))

open Cyc

open scoped IsMulCommutative in
private lemma lift_pair {R : Type*} [Ring R] (f g : AInf p →+* R)
    (h : ∀ a : Wk0 p, f (algebraMap _ _ a) = g (algebraMap _ _ a))
    (c : ∀ a b, Commute (f a) (g b)) :
    ∃ φ : Bi p →+* R, (∀ a, φ ((amb p).x a) = f a) ∧ (∀ a, φ ((amb p).y a) = g a) := by
  let S := Subring.closure (Set.range f ∪ Set.range g)
  have : IsMulCommutative S := by
    apply Subring.isMulCommutative_closure
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩) _ (⟨b,rfl⟩|⟨b,rfl⟩) -
    · exact (Commute.all a b).map f
    · exact c _ _
    · exact (c _ _).symm
    · exact (Commute.all a b).map g
  let D : Axes p S :=
    ⟨f.codRestrict S (fun a => Subring.subset_closure (Or.inl ⟨_,rfl⟩)),
     g.codRestrict S (fun a => Subring.subset_closure (Or.inr ⟨_,rfl⟩)),
     fun a => Subtype.ext (h a)⟩
  refine ⟨S.subtype.comp D.eval,fun a => ?_,fun a => ?_⟩
  · rw [RingHom.comp_apply, Axes.eval_x]; rfl
  · rw [RingHom.comp_apply, Axes.eval_y]; rfl

abbrev Pair (p : Nat.Primes) := Phase p × Phase p

inductive Side where
 | fst | snd

abbrev Side.axis (i : Side) (x y : I) :=
  match i with
  | .fst => x
  | .snd => y

omit [Finite I] [LinearOrder I] in
lemma Side.sub (i : Side) : [expPin p (i.axis x y) 1] ⊆ pins p x y := by
  cases i
  · exact pinsL
  · exact pinsR

abbrev Side.proj (i : Side) : Pair p → Phase p :=
  match i with
  | .fst => Prod.fst
  | .snd => Prod.snd

@[fun_prop] lemma Side.measurable (i : Side) : Measurable (i.proj (p := p)) := by
  cases i
  · exact measurable_fst
  · exact measurable_snd

abbrev Side.leg (i : Side) : AInf p →+* Bi p :=
  match i with
  | .fst => (amb p).x
  | .snd => (amb p).y

namespace Layer

variable (L : Layer n Q c X x y)

abbrev proj : Events (Pair p) (Ops X x y) := L.A.pair L.ne

def act (i : Side) : SimpleFunc (Phase p) (WInt p n) →+* Ops X x y :=
  (TowerEnd.widen i.sub).comp (L.A.act _)

def scalar (i : Side) : AInf p →+* Ops X x y :=
  (TowerEnd.widen i.sub).comp (L.A.scalar _)

lemma scalar_eq (i a) :
    L.scalar i a = L.act i (SimpleFunc.const _ (WInt.map p n a)) := rfl

lemma proj_ae {s t} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (e : s =ᵐ[volume] t) : L.proj s = L.proj t :=
  L.A.pair_ae _ ms mt e

lemma proj_mul {s t} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (e : s ≤ᵐ[volume] t) : L.proj s * L.proj t = L.proj s := by
  rw [← Events.inter _ ms mt]
  refine L.proj_ae (ms.inter mt) ms (e.mono fun _ h => ?_)
  exact propext ⟨fun a => a.1,fun a => ⟨a,h a⟩⟩

lemma proj_side (i : Side) {s} (ms : MeasurableSet s) :
    L.proj (i.proj ⁻¹' s) = TowerEnd.widen i.sub (L.A.event _ s) := by
  cases i
  · exact L.A.pair_fst _ ms
  · exact L.A.pair_snd _ ms

lemma commute_proj_act (s i b) : Commute (L.proj s) (L.act i b) := by
  apply TowerEnd.ext; intro k
  rw [_root_.map_mul,_root_.map_mul]
  let l := QSlot.Live.level X (pins p x y) k
  exact L.A.pair_act_comm L.ne _ s b _ l (l.subset i.sub)

lemma commute_act (i j a b) : Commute (L.act i a) (L.act j b) := by
  apply TowerEnd.ext; intro k
  rw [_root_.map_mul,_root_.map_mul]
  let l := QSlot.Live.level X (pins p x y) k
  exact L.A.act_comm _ _ a b _ (l.subset i.sub) (l.subset j.sub)

private lemma lift_bi :
    ∃ φ : Bi p →+* Ops X x y,
      (∀ a, φ ((amb p).x a) = L.scalar .fst a) ∧
      (∀ a, φ ((amb p).y a) = L.scalar .snd a) := by
  apply lift_pair _ _ L.matchW
  intro a b
  rw [scalar_eq,scalar_eq]
  exact L.commute_act ..

/-- Ambient scalar action. -/
@[no_expose] def bi := L.lift_bi.choose

lemma bi_x (a) : L.bi ((amb p).x a) = L.scalar .fst a := L.lift_bi.choose_spec.1 _
lemma bi_y (a) : L.bi ((amb p).y a) = L.scalar .snd a := L.lift_bi.choose_spec.2 _

lemma bi_leg (i : Side) (a) : L.bi (i.leg a) = L.scalar i a := by
  cases i
  · exact L.bi_x a
  · exact L.bi_y a

private lemma commutes (z : Ops X x y) (h : ∀ i b, Commute z (L.act i b)) (a) :
    Commute z (L.bi a) := by
  induction a using Bi.induction with
  | h0 => rw [_root_.map_zero]; exact Commute.zero_right _
  | hp => rw [map_mul,bi_x,bi_y,scalar_eq,scalar_eq]; exact (h ..).mul_right (h ..)
  | ha a b ha hb => rw [map_add]; exact ha.add_right hb

lemma proj_bi (s a) : Commute (L.proj s) (L.bi a) :=
  L.commutes _ (L.commute_proj_act s) _

lemma act_bi (i b a) : Commute (L.act i b) (L.bi a) :=
  L.commutes _ (fun _ _ => L.commute_act ..) _

lemma p_pow : L.bi (p ^ n) = 0 := by
  rw [← map_natCast (amb p).x, ← map_pow, bi_x, scalar_eq, map_pow, map_natCast, WInt.p_pow_zero]
  exact _root_.map_zero _

include L in
lemma p_pow' : (p : Ops X x y) ^ n = 0 := by
  rw [← map_natCast L.bi, ← map_pow,L.p_pow]

/-- On a phase-pair event. -/
def crop (s : Set (Pair p)) : Bi p →ₙ+* Ops X x y where
  toFun a := L.bi a * L.proj s
  map_zero' := by rw [_root_.map_zero,zero_mul]
  map_add' _ _ := by rw [map_add,add_mul]
  map_mul' a b := by rw [map_mul,mul_assoc _ (L.proj s), (L.proj_bi s b).left_comm,
    Events.mul_self, mul_assoc]

lemma crop_eq (s a) : L.crop s a = L.bi a * L.proj s := rfl

lemma crop_proj {s t} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (e : t ≤ᵐ[volume] s) (a) : L.crop s a * L.proj t = L.crop t a := by
  rw [crop_eq, crop_eq, mul_assoc, (L.proj.commute s t).eq, L.proj_mul mt ms e]

variable {qs us : List (Cut (Twist I (RefinedPole p) Seam))}

/-- Relations among ambient scalars on a particular slot and event. -/
def relations (l : QSlot.Live X (pins p x y) qs) (s : Set (Pair p)) : Ideal (Bi p) where
  carrier := {a | TowerEnd.slot _ l (L.crop s a) = 0}
  add_mem' {a b} ha hb := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    rw [map_add,map_add,ha,hb,add_zero]
  zero_mem' := by rw [_root_.Set.mem_ofPred,_root_.map_zero,_root_.map_zero]
  smul_mem' a b h := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    rw [smul_eq_mul,map_mul,map_mul,h,mul_zero]

variable (l : QSlot.Live X (pins p x y) qs)

lemma mem_relations (s a) : a ∈ L.relations l s ↔ TowerEnd.slot _ l (L.crop s a) = 0 := Iff.rfl

lemma smaller {s t} (ms : MeasurableSet s) (mt : MeasurableSet t)
    (e : t ≤ᵐ[volume] s) : L.relations l s ≤ L.relations l t := by
  intro a ha
  rw [mem_relations] at *
  rw [← L.crop_proj ms mt e,map_mul,ha,zero_mul]

lemma p_mem (s) : (p : Bi p)^n ∈ L.relations l s := by
  rw [mem_relations,crop_eq,L.p_pow,zero_mul,_root_.map_zero]

omit [Finite I] [LinearOrder I] in
lemma zero_res {a : Ops X x y} (ha : TowerEnd.slot _ l a = 0)
    (r : QSlot.Restr X qs us) : TowerEnd.slot _ (l.res r) a = 0 := by
  apply End.ext
  rw [← cancel_epi (QSlot.res _ _ _ r)]
  have h := a.res_slot _ _ l r
  rw [ha] at h
  exact h.trans ((zero_comp ..).trans (comp_zero ..).symm)

abbrev setting := L.measured.setting

include L in
lemma pins_regular : QSlot.Regular X (pins p x y) :=
  L.measured.regular_pair L.ne

lemma hear (r : QSlot.Regular X qs) (a : Ops X x y) :
    TowerEnd.slot _ l a = 0 ↔ ∀ t, L.S.listen _ r t _ l a = 0 := by
  constructor
  · intro ha t
    rw [Sounder.listen,RingHom.comp_apply,ha,_root_.map_zero]
  · intro ha
    rw [← _root_.map_zero (TowerEnd.slot _ l)]
    refine L.setting.slot_ext_high r (.of_forall fun t => ?_)
    apply End.ext
    rw [_root_.map_zero]
    exact congrArg (fun f : End (L.S.read _ r t) => (End.coeHom f).hom) (ha t)

open scoped ERankMetric

lemma proj_ica :
    letI := TowerEnd.rank Q X (pins p x y)
    L.proj.IsCountablyAdditive :=
  L.measured.pair_countable L.ne

lemma zero_local (r : QSlot.Regular X qs) (a : Ops X x y)
    {s} (ms : MeasurableSet s)
    (h : ∀ᶠ e in L.proj.localFilter, e.s ⊆ s →
      TowerEnd.slot _ l (a * L.proj e.s) = 0) :
    TowerEnd.slot _ l (a * L.proj s) = 0 := by
  rw [← _root_.map_zero (TowerEnd.slot _ l)]
  let := TowerEnd.rank Q X (pins p x y)
  refine L.setting.slot_ext_high r (.of_forall fun t => ?_)
  let f := TowerEnd.probe Q qs l t
  have hi : (L.proj.map f).IsCountablyAdditive :=
    L.proj_ica.map f (L.setting.continuous_probe r l t)
  rw [_root_.map_zero,map_mul]
  change f a * L.proj.map f s = 0
  rw [← zero_mul (L.proj.map f s)]
  apply hi.mul_eq_of_local ms
  filter_upwards [(L.proj.local_map_le f) h] with e he sub
  rw [zero_mul,Events.map_apply,← map_mul]
  exact congrArg (fun g : End (L.S.read _ r t) => g.coeHom.hom)
    ((L.hear l r _).mp (he sub) t)

lemma mem_local (r : QSlot.Regular X qs) (a : Bi p) {s} (ms : MeasurableSet s)
    (h : ∀ᶠ e in L.proj.localFilter, e.s ⊆ s → a ∈ L.relations l e.s) :
    a ∈ L.relations l s :=
  L.zero_local l r (L.bi a) ms h

lemma ae_volume : L.proj.ae ≤ MeasureTheory.ae volume := by
  intro s hs
  obtain ⟨t,su,m,h⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hs)
  apply mem_of_superset _ (show tᶜ ⊆ s from fun _ h => by_contra fun hn => h (su hn))
  rw [L.proj.mem_ae_iff m.compl, ← L.proj.univ]
  apply L.proj_ae m.compl MeasurableSet.univ
  have ht : tᶜ ∈ MeasureTheory.ae volume := mem_ae_iff.mpr (by rwa [compl_compl])
  filter_upwards [ht] with z hz using propext ⟨fun _ => trivial,fun _ => hz⟩

lemma local_cover {s} (ms : MeasurableSet s) {ι : Type*} [Countable ι]
    {v : ι → Set (Pair p)} (mv : ∀ i, MeasurableSet (v i))
    (h : ∀ᵐ z, z ∈ s → ∃ i, z ∈ v i) :
    ∀ᶠ e in L.proj.localFilter, e.s ⊆ s → ∃ i, e.s ⊆ v i := by
  let r : Option ι → Set (Pair p) | none => sᶜ | some i => v i
  apply L.proj.eventually_local (s := r)
  · rintro (_|i)
    · exact ms.compl
    · exact mv i
  · apply L.ae_volume
    filter_upwards [h] with z hz
    rw [Set.mem_iUnion]
    by_cases h : z ∈ s
    · obtain ⟨i,hi⟩ := hz h
      exact ⟨some i,hi⟩
    · exact ⟨none,h⟩
  · rintro (_|i) e h₁ h₂
    · exact (h₁ e.mem (h₂ e.mem)).elim
    · exact ⟨i,h₁⟩

open TopologicalSpace Topology

lemma local_nhds {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {s} (ms : MeasurableSet s) [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Pair p → Y} (mf : Measurable f) {P : Events.Piece (Pair p) → Prop}
    (h : ∀ᵐ z, z ∈ s → ∃ V ∈ 𝓝 (f z), ∀ e, e.s ⊆ s → e.s ⊆ f ⁻¹' V → P e) :
    ∀ᶠ e in L.proj.localFilter, e.s ⊆ s → P e := by
  let Good (V : Set Y) := ∀ e, e.s ⊆ s → e.s ⊆ f ⁻¹' V → P e
  let B := {V : countableBasis Y // Good V.val}
  have m (V : B) : MeasurableSet (f ⁻¹' V.val.val) :=
    ((isBasis_countableBasis Y).isOpen V.val.2).measurableSet.preimage mf
  refine (L.local_cover ms m ?_).mono ?_
  swap
  · intro e he hs
    obtain ⟨V,hV⟩ := he hs
    exact V.2 e hs hV
  · filter_upwards [h] with z hz hs
    obtain ⟨V,hV,g⟩ := hz hs
    obtain ⟨U,hU,u,su⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hV
    exact ⟨⟨⟨U,hU⟩,fun e es eu => g e es (eu.trans (Set.preimage_mono su))⟩,u⟩

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
