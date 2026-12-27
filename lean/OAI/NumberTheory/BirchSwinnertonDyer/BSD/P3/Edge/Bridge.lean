module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.KitSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.TowerTest

/-!
# Bridge to kits from estimates on uniform physical windows

Suppose for a profile we can represent ring elements through finite
precision at any level that covers the density on our event.
Representatives are operators on the two-pin tower, commuting with
phases and unary actions. We need:

* simultaneous representation for two levels related by restriction;
* vanishing of representatives of zero **on the slot** imposing the
  given seam and physical windows.

Together with heavy and leg estimates on windows this gives the kit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Edge

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Patch Patch.Space _root_.MeasureTheory MeasureTheory Filter
open QSlot (Live Restr)
open scoped SharedCat.Cut

universe u v w

abbrev Tw (p : Nat.Primes) (I : Type) := Twist I (RefinedPole p) Seam

variable {I C : Type} [Preorder C] {p : Nat.Primes} {n : ℕ} {x y : I}
variable {D : Type v} [Category.{w} D] [Abelian D]
variable {F : Tw p I ⥤ C ⥤ D}
variable {r : D ⥤ AddCommGrpCat.{u}} [PreservesFiniteLimits r] [PreservesFiniteColimits r]
    [r.Additive]

abbrev pair (p : Nat.Primes) (x y : I) : List (Cut (Tw p I)) :=
  [expPin p x 1, expPin p y 1]

lemma pair₁ : expPin p x 1 ∈ pair p x y := List.mem_cons_self
lemma pair₂ : expPin p y 1 ∈ pair p x y := List.mem_cons_of_mem _ List.mem_cons_self

lemma subPair₁ : [expPin p x 1] ⊆ pair p x y := fun _ h => (List.mem_singleton.mp h).symm ▸ pair₁
lemma subPair₂ : [expPin p y 1] ⊆ pair p x y := fun _ h => (List.mem_singleton.mp h).symm ▸ pair₂

abbrev Tower (F : Tw p I ⥤ C ⥤ D) (x y : I) :=
  TowerEnd F (pair p x y)

abbrev box (p : Nat.Primes) (x y : I) (a b : NNReal) :=
  [physPin p x a, physPin p y b]

/-- Required precision for a representative:
seam, event, physical windows. -/
structure Pass (h : EdgeProfile p) (s : Set (PhasePair p)) where
  m : MeasurableSet s
  seam : Cut Seam
  compact : seam.val.Compact
  covers : h.Covers seam s
  a : NNReal
  b : NNReal

section
variable {h k : EdgeProfile p} {s t : Set (PhasePair p)}

abbrev Pass.cuts (e : Pass h s) (x y : I) :=
  seamCut x y e.seam :: box p x y e.a e.b

lemma live_phys {ps} (x : I) (a : NNReal)
    (h : QSlot.Killed (QSlot F ps) (physPin p x a)) :
    QSlot.Nil (QSlot F ps) (expPin p x 1) :=
  live_expPin _ x (Duration.phys _ _) h _ List.mem_cons_self

lemma live_box (F : Tw p I ⥤ C ⥤ D) (x y a b) :
    Live F (pair p x y) (box p x y a b) := by
  intro c hc
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl
  · exact live_phys x a (QSlot.killed _ (by simp [box]))
  · exact live_phys y b (QSlot.killed _ (by simp [box]))

lemma Pass.live (e : Pass h s) (F : Tw p I ⥤ C ⥤ D) (x y : I) :
    Live F (pair p x y) (e.cuts x y) :=
  (live_box F x y e.a e.b).res (QSlot.killed_of_subset _ (by simp [Pass.cuts]))

lemma exists_phys (x : I) (n : ℕ) :
    ∃ a, n • expPin (S := Seam) p x 1 ≤ physPin p x a := by
  refine ⟨⟨n * Phase.period p, mul_nonneg (by positivity) (Phase.period_pos _).le⟩, ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_one, physPin_apply, expPin_le_durationPin,
    NNReal.coe_natCast]
  exact Duration.exponent_le_const (Nat.cast_nonneg n)

lemma exists_truncated {Y : Space C (Tw p I)} (hn : Y.NilAlong (pair p x y)) :
    ∃ a b, Y.Truncated (box p x y a b) := by
  obtain ⟨n,hn⟩ := hn.truncated
  obtain ⟨a,ha⟩ := exists_phys (p := p) x n
  obtain ⟨b,hb⟩ := exists_phys (p := p) y n
  refine ⟨a,b,fun c hc => ?_⟩
  simp only [box,List.mem_cons,List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl
  · exact shift_zero_larger (hn _ List.mem_cons_self) ha
  · exact shift_zero_larger (hn _ (List.mem_cons_of_mem _ List.mem_cons_self)) hb

section
variable (A : PhaseActions p n F)

def left (x y : I) : PhInt p n →+* Tower F x y :=
  (TowerEnd.widen subPair₁).comp (A.act x)

def right (x y : I) : PhInt p n →+* Tower F x y :=
  (TowerEnd.widen subPair₂).comp (A.act y)

lemma commute_pair_left (hxy : x ≠ y) (s b) :
    Commute (A.pair hxy s) (left A x y b) := by
  apply TowerEnd.ext
  intro n
  rw [map_mul, map_mul]
  let l := QSlot.Live.level F (pair p x y) n
  exact (A.pair_act_comm hxy x s b _ l (l.subset subPair₁)).eq

lemma commute_pair_right (hxy : x ≠ y) (s b) :
    Commute (A.pair hxy s) (right A x y b) := by
  apply TowerEnd.ext
  intro n
  rw [map_mul, map_mul]
  let l := QSlot.Live.level F (pair p x y) n
  exact (A.pair_act_comm hxy y s b _ l (l.subset subPair₂)).eq

lemma commute_left_right (x y b c) :
    Commute (left A x y b) (right A x y c) := by
  apply TowerEnd.ext
  intro n
  rw [map_mul, map_mul]
  let l := QSlot.Live.level F (pair p x y) n
  exact (A.act_comm x y b c _ (l.subset subPair₁) (l.subset subPair₂)).eq

end
end

/-- Through the level specified by a pass, a joint tower operator
representing a ring element. Only relevant on the event itself. -/
structure Representatives (A : PhaseActions p n F) (hxy : x ≠ y) where
  Rep {h : EdgeProfile p} {s} : Pass h s → h.R → Tower F x y → Prop
  add {h s} {e : Pass h s} {a b O P} : Rep e a O → Rep e b P → Rep e (a+b) (O+P)
  mul {h s} {e : Pass h s} {a b O P} : Rep e a O → Rep e b P → Rep e (a*b) (O*P)
  neg {h s} {e : Pass h s} {a O} : Rep e a O → Rep e (-a) (-O)
  le {h s} (e : Pass h s) (a) : Rep e (h.x a) (left A x y (PhInt.const n a))
  ri {h s} (e : Pass h s) (a) : Rep e (h.y a) (right A x y (PhInt.const n a))
  commute {h s} {e : Pass h s} {a O} : Rep e a O →
    (∀ t, Commute (A.pair hxy t) O) ∧ (∀ b, Commute O (left A x y b)) ∧
    (∀ b, Commute O (right A x y b))
  jointly {h k s t} (e : Pass h s) (e' : Pass k t) (hle : k ≤ h)
      (hst : t ≤ᵐ[volume] s) (a : h.R) :
    ∃ O, Rep e a O ∧ Rep e' (h.res k hle a) O
  relation {h s} {e : Pass h s} {O} :
    Rep e 0 O → TowerEnd.slot _ (e.live F x y) (A.pair hxy s * O) = 0

/-- Joint operator on a box at the test. -/
def testBox (r : D ⥤ AddCommGrpCat.{u}) [r.Additive] (a b : NNReal) :
    Tower F x y →+* Map (test (QSlot F (box p x y a b)) r)
      (test (QSlot F (box p x y a b)) r) :=
  (testEnd _ _).comp (TowerEnd.slot _ (live_box F x y a b))

open Common.Hodge

structure BoxRules (A : PhaseActions p n F) (hxy : x ≠ y)
    (r : D ⥤ AddCommGrpCat.{u}) [r.Additive] : Prop where
  heavy (E : Cut Seam) (hc : E.val.Compact) (a b : NNReal) {s} (m : MeasurableSet s)
      (h : ∀ᵐ z : PhasePair p, z ∈ s → HeavyEdge E a b z) :
    testBox r a b (A.pair hxy s) * (test (QSlot F (box p x y a b)) r).shift (seamCut x y E) = 0
  legs (E : Cut Seam) (hc : E.val.Compact) (a b : NNReal) (J H : Finset ℤ) (c k l : ℕ)
      (hk : k + l ≤ c + 1) {s} (m : MeasurableSet s)
      (h : ∀ᵐ z : PhasePair p, z ∈ s → LegsCover E J H c z)
      (v : test (QSlot F (box p x y a b)) r) :
    ∃ v₁ v₂, testBox r a b (A.pair hxy s)
        ((test (QSlot F (box p x y a b)) r).shift (seamCut x y E) v) =
      testBox r a b (left A x y (PhInt.const n (∏ j ∈ J, AInf.xi p j)) ^ k) v₁ +
      testBox r a b (right A x y (PhInt.const n (∏ i ∈ H, AInf.xi p i)) ^ l) v₂

def Propagates (F : Tw p I ⥤ C ⥤ D) (x y : I) (e : Cut (Tw p I)) : Prop :=
  ∀ m : ℕ, QSlot.Nil (QSlot F [m • expPin p x 1, e]) (expPin p y 1)

structure Bridge (A : PhaseActions p n F) (hxy : x ≠ y)
    extends Representatives A hxy where
  propagates (E : Cut Seam) (hc : E.val.Compact) :
    Propagates F x y (seamCut x y E) ∧ Propagates F y x (seamCut x y E)
  rules (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
      [r.Additive] : BoxRules A hxy r

omit [r.Additive] in
lemma Propagates.cofinal {e} (h : Propagates F x y e) :
    ((test F r).slot [e]).Cofinal (expPin p x 1) (expPin p y 1) := by
  intro m
  have hf := ((slot (test F r) [e]).isSlot_π [m • expPin p x 1]).comp
    ((test F r).isSlot_π [e])
  exact (test_nil r (h m)).surj _ ((test_isSlot ..).bijective_compare hf).2

namespace Representatives

variable {A : PhaseActions p n F} {hxy : x ≠ y}
variable (B : Representatives A hxy)
variable {h k : EdgeProfile p} {s t : Set (PhasePair p)}

lemma simultaneous (e e' : Pass h s) (a : h.R) :
    ∃ O, B.Rep e a O ∧ B.Rep e' a O := by
  simpa using B.jointly e e' le_rfl (Eventually.of_forall fun _ => id) a

lemma lift (e : Pass h s) (a : h.R) : ∃ O, B.Rep e a O :=
  (B.simultaneous e e a).imp fun _ => And.left

/-- Joint live slot of test. -/
structure Port (F : Tw p I ⥤ C ⥤ D) (x y : I) (r : D ⥤ AddCommGrpCat.{u}) where
  Y : Space.{u} C (Tw p I)
  cuts : List (Cut (Tw p I))
  into : Map (test F r) Y
  isSlot : IsSlot cuts into
  nil : Y.NilAlong (pair p x y)

variable (U : Port F x y r)

abbrev Port.on : Tower F x y →+* Map U.Y U.Y := towerOn U.isSlot U.nil

omit [Abelian D] [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
lemma Port.pass (hs : Eligible (seamCut x y) U.Y h s) :
    ∃ e : Pass h s, U.Y.Truncated (e.cuts x y) := by
  obtain ⟨a,b,hb⟩ := exists_truncated U.nil
  obtain ⟨m,E,hc,hk,hv⟩ := hs
  refine ⟨⟨m,E,hc,hv,a,b⟩, fun c h => ?_⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact hk
  · exact hb c h

private lemma agree {e : Pass h s} (hU : U.Y.Truncated (e.cuts x y))
    {a O P} (ho : B.Rep e a O) (hp : B.Rep e a P) :
    U.on (A.pair hxy s * O) = U.on (A.pair hxy s * P) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  apply towerOn_zero U.isSlot U.nil (e.live F x y) hU
  apply B.relation
  simpa [sub_eq_add_neg] using B.add ho (B.neg hp)

private lemma action_exists (hs : Eligible (seamCut x y) U.Y h s) (a : h.R) :
    ∃ f, ∀ {e : Pass h s}, U.Y.Truncated (e.cuts x y) →
      ∀ {O}, B.Rep e a O → f = U.on (A.pair hxy s * O) := by
  obtain ⟨e,he⟩ := U.pass hs
  obtain ⟨O,ho⟩ := B.lift e a
  refine ⟨U.on (A.pair hxy s * O), ?_⟩
  intro e' he' P hp
  obtain ⟨_,h₁,h₂⟩ := B.simultaneous e e' a
  exact (B.agree U he ho h₁).trans (B.agree U he' h₂ hp)

@[no_expose] def action (hs : Eligible (seamCut x y) U.Y h s)
    (a : h.R) : Map U.Y U.Y :=
  (B.action_exists U hs a).choose

lemma action_eq (hs : Eligible (seamCut x y) U.Y h s)
    {e : Pass h s} (he : U.Y.Truncated (e.cuts x y)) {a O} (ho : B.Rep e a O) :
    B.action U hs a = U.on (A.pair hxy s * O) :=
  (B.action_exists U hs a).choose_spec he ho

lemma action_x (hs : Eligible (seamCut x y) U.Y h s) (a) :
    B.action U hs (h.x a) = U.on (A.pair hxy s) * U.on (left A x y (PhInt.const n a)) := by
  obtain ⟨e,he⟩ := U.pass hs
  rw [B.action_eq U hs he (B.le e a), map_mul]

def act (hs : Eligible (seamCut x y) U.Y h s) :
    h.R →ₙ+* Map U.Y U.Y where
  toFun := B.action U hs
  map_zero' := by simpa using B.action_x U hs 0
  map_add' a b := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    obtain ⟨P,hp⟩ := B.lift e b
    rw [B.action_eq U hs he (B.add ho hp), B.action_eq U hs he ho, B.action_eq U hs he hp,
      mul_add, map_add]
  map_mul' a b := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    obtain ⟨P,hp⟩ := B.lift e b
    rw [B.action_eq U hs he (B.mul ho hp), B.action_eq U hs he ho, B.action_eq U hs he hp,
      ← map_mul, mul_assoc _ O, ← ((B.commute ho).1 s).left_comm, ← mul_assoc _ (A.pair hxy s), Events.mul_self]

lemma act_res (hs : Eligible (seamCut x y) U.Y h s) (ht : Eligible (seamCut x y) U.Y k t)
    (hle : k ≤ h) (hst : t ≤ᵐ[volume] s) (a : h.R) :
    B.action U ht (h.res k hle a) = U.on (A.pair hxy t) * B.action U hs a := by
  obtain ⟨e,he⟩ := U.pass hs
  obtain ⟨e',he'⟩ := U.pass ht
  obtain ⟨O,ho,hp⟩ := B.jointly e e' hle hst a
  rw [B.action_eq U ht he' hp, B.action_eq U hs he ho, ← map_mul, ← mul_assoc,
      ← Events.inter _ e'.m e.m]
  rw [A.pair_ae hxy (e'.m.inter e.m) e'.m (by
    filter_upwards [hst] with z hz
    exact propext ⟨fun ha => ha.1, fun ha => ⟨ha,hz ha⟩⟩)]

omit [Abelian D] [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
lemma Port.nil_x : U.Y.IsNil (expPin p x 1) := U.nil _ pair₁
omit [Abelian D] [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
lemma Port.nil_y : U.Y.IsNil (expPin p y 1) := U.nil _ pair₂

abbrev Port.Xop (A : PhaseActions p n F) :=
  (testWAct (A.act x) r).atSlot U.isSlot U.nil_x.complete

abbrev Port.Yop (A : PhaseActions p n F) :=
  (testWAct (A.act y) r).atSlot U.isSlot U.nil_y.complete

lemma Port.x_eq (b) : U.Xop A b = U.on (left A x y b) :=
  (towerOn_testWAct U.isSlot U.nil subPair₁ _ _ b).symm

lemma Port.y_eq (b) : U.Yop A b = U.on (right A x y b) :=
  (towerOn_testWAct U.isSlot U.nil subPair₂ _ _ b).symm

lemma act_eq (hs : Eligible (seamCut x y) U.Y h s)
    {e : Pass h s} (he : U.Y.Truncated (e.cuts x y)) {a O} (ho : B.Rep e a O) :
    B.act U hs a = U.on (A.pair hxy s * O) :=
  B.action_eq U hs he ho

def ops : EdgeOps (seamCut x y) (U.Xop A) (U.Yop A) where
  proj := (A.pair hxy).map U.on
  proj_ae ms mt eq := congrArg U.on (A.pair_ae hxy ms mt eq)
  proj_degree _ := degree_towerOn _ _ _
  proj_x m := by
    rw [Events.map_apply, A.pair_fst hxy m, Port.x_eq, ← A.act_indicator x m]
    rfl
  proj_y m := by
    rw [Events.map_apply, A.pair_snd hxy m, Port.y_eq, ← A.act_indicator y m]
    rfl
  commute_proj_x s b := by rw [Port.x_eq]; exact (commute_pair_left A hxy s b).map U.on
  commute_proj_y s b := by rw [Port.y_eq]; exact (commute_pair_right A hxy s b).map U.on
  act hs := B.act U hs
  act_degree hs a := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    rw [B.act_eq U hs he ho]
    exact degree_towerOn _ _ _
  act_one hs := by
    change B.action U hs 1 = _
    simpa using B.action_x U hs 1
  act_x hs a := by rw [Port.x_eq]; exact B.action_x U hs a
  act_y hs a := by
    obtain ⟨e,he⟩ := U.pass hs
    rw [B.act_eq U hs he (B.ri e a), map_mul, Port.y_eq]
    rfl
  commute_proj_act hs t a := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    rw [B.act_eq U hs he ho]
    exact (((A.pair hxy).commute t _).mul_right ((B.commute ho).1 _)).map U.on
  commute_act_x hs a b := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    rw [B.act_eq U hs he ho, Port.x_eq]
    exact ((commute_pair_left A hxy _ b).mul_left ((B.commute ho).2.1 b)).map U.on
  commute_act_y hs a b := by
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨O,ho⟩ := B.lift e a
    rw [B.act_eq U hs he ho, Port.y_eq]
    exact ((commute_pair_right A hxy _ b).mul_left ((B.commute ho).2.2 b)).map U.on
  act_res := B.act_res U

lemma respects (V : Port F x y r) (f : Map U.Y V.Y)
    (hf : ∀ x, f (U.into x) = V.into x) :
    (B.ops U).Respects (B.ops V) f where
  proj s v := towerOn_factor U.isSlot U.nil V.isSlot V.nil f hf _ v
  act hs hs' a v := by
    change f ((B.act U hs a) v) = (B.act V hs' a) (f v)
    obtain ⟨e,he⟩ := U.pass hs
    obtain ⟨e',he'⟩ := V.pass hs'
    obtain ⟨O,ho,ho'⟩ := B.simultaneous e e' a
    rw [B.act_eq U hs he ho, B.act_eq V hs' he' ho']
    exact towerOn_factor U.isSlot U.nil V.isSlot V.nil f hf _ v

lemma Port.box_from {a b} (h : U.Y.Truncated (box p x y a b)) :
    ∃ g : Map (test (QSlot F (box p x y a b)) r) U.Y, Function.Surjective g ∧
      ∀ O v, g (testBox r a b O v) = U.on O (g v) := by
  obtain ⟨g,hg,e⟩ := exists_from_test U.isSlot h
  exact ⟨g,hg,towerOn_from U.isSlot U.nil (live_box F x y a b) g e⟩

lemma proj_eq (s) : (B.ops U).proj s = U.on (A.pair hxy s) := rfl

lemma rules (H : BoxRules A hxy r) :
    (B.ops U).Rules (physPin p x) (physPin p y) where
  heavy E hc a b ha hb s m h := by
    obtain ⟨g,hg,e⟩ := U.box_from (a := a) (b := b) (by simp [Truncated,box,ha,hb])
    ext v
    obtain ⟨v,rfl⟩ := hg v
    rw [proj_eq, Map.mul_apply, ← g.map_shift, ← e, ← Map.mul_apply,
      H.heavy E hc a b m h, Map.zero_apply, map_zero]
    rfl
  legs E hc J H' c k l hk s m h v := by
    obtain ⟨a,b,hU⟩ := exists_truncated U.nil
    obtain ⟨g,hg,e⟩ := U.box_from hU
    obtain ⟨v,rfl⟩ := hg v
    obtain ⟨u,w,heq⟩ := H.legs E hc a b J H' c k l hk m h v
    refine ⟨g u, g w, ?_⟩
    rw [proj_eq, ← g.map_shift, ← e, heq, map_add, e, e, map_pow, map_pow,
      Port.x_eq, Port.y_eq]

abbrev openPort {Y : Space.{u} C (Tw p I)} {ps} {f : Map (test F r) Y}
    (hf : IsSlot ps f) (hx : Y.IsNil (expPin p x 1)) (hy : Y.IsNil (expPin p y 1)) :
    Port F x y r :=
  ⟨Y,ps,f,hf,fun c hc => by
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · exact hx
    · exact hy⟩

end Representatives

lemma exists_box {ps} (l : Live F (pair p x y) ps) :
    ∃ a b, Restr F (box p x y a b) ps := by
  obtain ⟨n,hn⟩ := l _ pair₁
  obtain ⟨m,hm⟩ := l _ pair₂
  obtain ⟨a,ha⟩ := exists_phys (p := p) x n
  obtain ⟨b,hb⟩ := exists_phys (p := p) y m
  exact ⟨a,b,by simpa [Restr,box] using And.intro (hn.mono ha) (hm.mono hb)⟩

namespace Bridge
open Representatives

variable {A : PhaseActions p n F} {hxy : x ≠ y}
variable (B : Bridge.{u} A hxy)
variable (r)

def kit : EdgeKit (seamCut x y) (physPin p x) (physPin p y)
    (testWAct (A.act x) r) (testWAct (A.act y) r) where
  cofinal E hc := (B.propagates E hc).1.cofinal
  revCofinal E hc := (B.propagates E hc).2.cofinal
  atSlot hf hx hy := B.ops (openPort hf hx hy)
  rules hf hx hy := B.toRepresentatives.rules (openPort hf hx hy) (B.rules r)
  respects hf hx hy hg hx' hy' :=
    B.respects (openPort hf hx hy) (openPort hg hx' hy')

abbrev testPort {ps} (l : Live F (pair p x y) ps) : Port F x y r :=
  openPort (test_isSlot F r ps) (test_nil r (l _ pair₁))
    (test_nil r (l _ pair₂))

lemma testPort_on {ps} (l : Live F (pair p x y) ps) (O) :
    (testPort r l).on O = testNat (TowerEnd.slot ps l O) r :=
  towerOn_test l O (testPort r l).nil

/-- Joint-window estimates suffice to build the edge kits. -/
def system : PhaseActions.EdgeSystem.{u} A hxy where
  kit r := B.kit r
  proj_eq r _ _ _ _ l s := testPort_on r l (A.pair hxy s)
  act_exists {ps} l {E h s} m hc hk hv a := by
    obtain ⟨i,j,hb⟩ := exists_box l
    let e : Pass h s := ⟨m,E,hc,hv,i,j⟩
    have hr : Restr F (e.cuts x y) ps := by
      intro c hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hk
      · exact hb c hz
    obtain ⟨O,ho⟩ := B.lift e a
    refine ⟨TowerEnd.slot ps l (A.pair hxy s * O), ?_⟩
    intro r _ _ _
    have he : (testPort r l).Y.Truncated (e.cuts x y) :=
      fun c hz => test_shift_zero _ _ _ (hr c hz)
    exact (B.act_eq (testPort r l) (test_eligible _ m hc hk hv) he ho).trans
      (testPort_on r l _)

end Bridge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Edge
