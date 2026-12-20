module

public import OAI.NumberTheory.BSD.C02.Timbre.Sheet
public import OAI.NumberTheory.BSD.C02.Timbre.Term
import OAI.NumberTheory.RankCircuits.Virtual.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Timbre

open RankCircuits Spectrum Set Filter

variable {S : Scene} {K A : Type} [NormedField K] [CommRing A] [Algebra K A]

namespace Sheet

@[expose] public section

/-- Realization with output. Includes support witnesses at every cut. -/
def Plays (s : Sheet S K A) : Term S A → A → Prop
| .leaf y, z => s.Live y ∧ z = y
| .add v w, z => ∃ a b, Plays s v a ∧ Plays s w b ∧ z = a+b
| .mul v w, z => ∃ a b, Plays s v a ∧ Plays s w b ∧ z = a*b
| .cut F U _ w, z => ∃ a, Plays s w a ∧ s.Image F U a z

variable {s : Sheet S K A} {w v : Term S A} {y z : A}

lemma Live.plays (hy : s.Live y) : s.Plays (.leaf y) y :=
  ⟨hy,rfl⟩

lemma Plays.add (h : s.Plays v y) (g : s.Plays w z) : s.Plays (.add v w) (y+z) :=
  ⟨_, _, h, g, rfl⟩

lemma Plays.mul (h : s.Plays v y) (g : s.Plays w z) : s.Plays (.mul v w) (y*z) :=
  ⟨_, _, h, g, rfl⟩

lemma Plays.all (h : s.Plays w y) : w.All s.Live := by
  induction w generalizing y with
  | leaf => exact h.1
  | add _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨_,_,ha,hb,-⟩ := h
    exact ⟨ih ha, jh hb⟩
  | cut _ _ _ _ ih =>
    obtain ⟨_,ha,-⟩ := h
    exact ih ha

lemma Plays.live (h : s.Plays w y) : s.Live y := by
  induction w generalizing y with
  | leaf => rw [h.2]; exact h.1
  | add _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    exact (ih ha).add (jh hb)
  | mul _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    exact (ih ha).mul (jh hb)
  | cut => obtain ⟨_,_,hi⟩ := h; exact hi.live

lemma Plays.near (h : s.Plays w y) (g : s.Plays w z) (hc : s.Coherent) : s.Near y z := by
  induction w generalizing y z with
  | leaf => rw [h.2,g.2]; exact s.near_refl _
  | add _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    obtain ⟨_,_,ha',hb',rfl⟩ := g
    exact (ih ha ha').add (jh hb hb')
  | mul _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    obtain ⟨_,_,ha',hb',rfl⟩ := g
    exact (ih ha ha').mul (jh hb hb') ha.live hb'.live
  | cut _ _ _ _ ih =>
    obtain ⟨_,ha,hi⟩ := h
    obtain ⟨_,ha',hi'⟩ := g
    exact hi.projects.coequal hi'.projects hc hi.live hi'.live (ih ha ha')

lemma Plays.cut_image {F : Frame S} {U} {hU : IsCell U}
    (h : s.Plays (.cut F U hU w) z) (g : s.Plays w y) (hc : s.Coherent) :
    s.Image F U y z := by
  obtain ⟨_,g',h⟩ := h
  exact ⟨h.projects.congr (g'.near g hc) (s.near_refl z), h.guard⟩

lemma Plays.push {B : Type} [CommRing B] [Algebra K B]
    {t : Sheet S K B} {f : A →ₐ[K] B}
    (h : s.Plays w y) (hf : s.Push t f) : t.Plays (w.map f) (f y) := by
  induction w generalizing y with
  | leaf => rw [h.2, Term.map]; exact (h.1.push hf).plays
  | add _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    rw [Term.map,map_add]
    exact (ih ha).add (jh hb)
  | mul _ _ ih jh =>
    obtain ⟨_,_,ha,hb,rfl⟩ := h
    rw [Term.map,map_mul]
    exact (ih ha).mul (jh hb)
  | cut _ _ _ _ ih =>
    obtain ⟨_,ha,hi⟩ := h
    exact ⟨_, ih ha, hi.push hf⟩

/-- A performance venue realizing a finite list, respecting the prescription
on all terms realized from valid root terms. -/
structure Venue (s : Sheet S K A) (N : Term S A → ℝ)
    (l : Finset {w : Term S A // w.All s.Live}) where
  B : Type
  [ring : CommRing B]
  [alg : Algebra K B]
  t : Sheet S K B
  f : A →ₐ[K] B
  coherent : t.Coherent
  push : s.Push t f
  has : ∀ w ∈ l, ∃ y, t.Plays (w.val.map f) y
  norm : ∀ w : Term S A, w.All s.Live → ∀ y, t.Plays (w.map f) y → t.gain y = N w

attribute [instance] Venue.ring Venue.alg

/-- Desired output. -/
structure Performance (s : Sheet S K A) (N : Term S A → ℝ) where
  model : Model.{1} S K
  val : A → model.A
  scalar (c : K) : val (algebraMap K A c) = algebraMap K _ c
  add {y z : A} : s.Live y → s.Live z → val (y+z) = val y + val z
  mul {y z : A} : s.Live y → s.Live z → val (y*z) = val y * val z
  norm {w : Term S A} : w.All s.Live → ‖w.eval model val‖ = N w

end

lemma normalize {R : Type 1} [CommRing R] [Algebra K R] (p : RingSeminorm R)
    (hp : ∀ c : K, p (algebraMap K R c) ≤ ‖c‖) :
    ∃ (V : Type 1) (_ : NormedCommRing V) (_ : NormedAlgebra K V)
      (q : R →ₐ[K] V), Function.Surjective q ∧ ∀ x, ‖q x‖ = p x := by
  let : SeminormedCommRing R :=
    { p.toSeminormedRing, (inferInstance : CommRing R) with }
  let : NormedAlgebra K R := ⟨fun c x => by
    rw [Algebra.smul_def]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hp c) (norm_nonneg x))⟩
  let q : R →ₐ[K] SeparationQuotient R :=
    { SeparationQuotient.mkRingHom with commutes' := SeparationQuotient.mk_algebraMap }
  exact ⟨_, inferInstance, inferInstance, q, SeparationQuotient.surjective_mk,
    fun x => SeparationQuotient.norm_mk x⟩

structure Tour (s : Sheet S K A) (N : Term S A → ℝ) where
  venue (l) : Venue s N l

namespace Tour

variable {s : Sheet S K A} {N : Term S A → ℝ} (D : Tour s N)

abbrev Index (s : Sheet S K A) := Finset {w : Term S A // w.All s.Live}
abbrev L (s : Sheet S K A) : Filter (Index s) := atTop

open scoped Classical

abbrev Rows := ∀ i, (D.venue i).B

def Performed (w : Term S A) (x : D.Rows) : Prop :=
  ∀ᶠ i in L s, (D.venue i).t.Plays (w.map (D.venue i).f) (x i)

variable {w v : Term S A} {a : A}

lemma performed_leaf (ha : s.Live a) :
    D.Performed (.leaf a) (fun i => (D.venue i).f a) :=
  Eventually.of_forall fun i => (ha.push (D.venue i).push).plays

lemma Performed.add {D : Tour s N} {x y : D.Rows} (hx : D.Performed v x)
    (hy : D.Performed w y) : D.Performed (.add v w) (x+y) :=
  (hx.and hy).mono fun _ h => h.1.add h.2

lemma Performed.mul {D : Tour s N} {x y : D.Rows} (hx : D.Performed v x)
    (hy : D.Performed w y) : D.Performed (.mul v w) (x*y) :=
  (hx.and hy).mono fun _ h => h.1.mul h.2

def stage : Subalgebra K D.Rows where
  carrier := {x | ∃ v : Term S A, v.All s.Live ∧ D.Performed v x}
  add_mem' := by
    rintro _ _ ⟨_,hv,hx⟩ ⟨_,hw,hy⟩
    exact ⟨.add _ _,⟨hv,hw⟩,hx.add hy⟩
  mul_mem' := by
    rintro _ _ ⟨_,hv,hx⟩ ⟨_,hw,hy⟩
    exact ⟨.mul _ _,⟨hv,hw⟩,hx.mul hy⟩
  algebraMap_mem' c := by
    refine ⟨.leaf (algebraMap K A c), s.live_scalar c, ?_⟩
    convert D.performed_leaf (s.live_scalar c) using 1
    funext i
    exact ((D.venue i).f.commutes c).symm

def entrance (ha : s.Live a) : D.stage :=
  ⟨_, .leaf a, ha, D.performed_leaf ha⟩

lemma exists_performed (hw : w.All s.Live) : ∃ x : D.stage, D.Performed w x := by
  let x : D.Rows := fun i => if h : (⟨w,hw⟩ : {v : Term S A // v.All s.Live}) ∈ i then
      ((D.venue i).has _ h).choose else 0
  have hx : D.Performed w x := by
    filter_upwards [eventually_finset_mem_atTop
      (⟨w,hw⟩ : {v : Term S A // v.All s.Live})] with i hi
    unfold x
    rw [dite_eq_left hi]
    exact ((D.venue i).has _ hi).choose_spec
  exact ⟨⟨x,w,hw,hx⟩,hx⟩

lemma performed (x : D.stage) : ∃ w : Term S A, w.All s.Live ∧ D.Performed w x :=
  x.property

lemma live (x : D.stage) : ∀ᶠ i in L s, (D.venue i).t.Live (x.val i) := by
  obtain ⟨_,_,hx⟩ := D.performed x
  exact hx.mono fun _ h => h.live

def n (x : D.stage) := N (D.performed x).choose

lemma settles (x : D.stage) : ∀ᶠ i in L s, (D.venue i).t.gain (x.val i) = D.n x :=
  (D.performed x).choose_spec.2.mono fun i h =>
    (D.venue i).norm _ (D.performed x).choose_spec.1 _ h

lemma n_scalar (c : K) : D.n (algebraMap K D.stage c) ≤ ‖c‖ := by
  obtain ⟨i,h⟩ := (D.settles (algebraMap K D.stage c)).exists
  rw [← h]
  exact (D.venue i).t.gain_scalar c

lemma n_ultra (x y : D.stage) : D.n (x+y) ≤ max (D.n x) (D.n y) := by
  apply (eventually_const (f := L s)).mp
  filter_upwards [D.live x, D.live y, D.settles x, D.settles y, D.settles (x+y)]
    with i hx hy a b c
  rw [← a, ← b, ← c]
  exact hx.ultra hy

lemma n_nonneg (x : D.stage) : 0 ≤ D.n x := by
  obtain ⟨_,hx,a⟩ := ((D.live x).and (D.settles x)).exists
  rw [← a]; exact hx.nonneg

def seminorm : RingSeminorm D.stage where
  toFun := D.n
  map_zero' := by
    obtain ⟨i,h⟩ := (D.settles 0).exists
    rw [← h]; exact (D.venue i).t.gain_zero
  add_le' x y := (D.n_ultra x y).trans (max_le (le_add_of_nonneg_right (D.n_nonneg y))
    (le_add_of_nonneg_left (D.n_nonneg x)))
  neg' x := by
    obtain ⟨i,a,b⟩ := ((D.settles (-x)).and (D.settles x)).exists
    rw [← a, ← b]
    exact (D.venue i).t.gain_neg _
  mul_le' x y := by
    apply (eventually_const (f := L s)).mp
    filter_upwards [D.live x, D.live y, D.settles x, D.settles y, D.settles (x*y)]
      with i hx hy a b c
    rw [← a, ← b, ← c]
    exact hx.gain_mul hy

structure Instrument where
  V : Type 1
  [ring : NormedCommRing V]
  [alg : NormedAlgebra K V]
  q : D.stage →ₐ[K] V
  surj : Function.Surjective q
  norm (x) : ‖q x‖ = D.n x

attribute [instance] Instrument.ring Instrument.alg

lemma available : Nonempty D.Instrument := by
  obtain ⟨V,_,_,q,h,g⟩ := normalize D.seminorm D.n_scalar
  exact ⟨⟨V,q,h,g⟩⟩

variable {F : Frame S} {U : Set F.M}

/-- Eventual projection identity. -/
def Sends (F : Frame S) (U : Set F.M) (x y : D.stage) : Prop :=
  ∀ᶠ i in L s, (D.venue i).t.Projects F U (x.val i) (y.val i)

def Guarded (F : Frame S) (U : Set F.M) (x : D.stage) : Prop :=
  ∀ᶠ i in L s, (D.venue i).t.Guard F U (x.val i)

lemma rich (hU : IsCell U) (x : D.stage) :
    ∃ y, D.Sends F U x y ∧ D.Guarded F U y := by
  obtain ⟨w,hw,hx⟩ := D.performed x
  obtain ⟨y,hy⟩ := D.exists_performed (w := .cut F U hU w) hw
  have h : ∀ᶠ i in L s, (D.venue i).t.Image F U (x.val i) (y.val i) :=
    (hx.and hy).mono fun i h => h.2.cut_image h.1 (D.venue i).coherent
  exact ⟨y,h.mono fun _ h => h.projects, h.mono fun _ h => h.guard⟩

namespace Instrument
variable {D} (I : D.Instrument) {x y x' y' : D.stage}

lemma norm_settles (x : D.stage) :
    ∀ᶠ i in L s, (D.venue i).t.gain (x.val i) = ‖I.q x‖ := by
  rw [I.norm]; exact D.settles x

lemma eq_iff :
    I.q x = I.q y ↔ ∀ᶠ i in L s, (D.venue i).t.Near (x.val i) (y.val i) := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  constructor
  · intro h
    filter_upwards [I.norm_settles (x-y), D.live (x-y)] with i n hx
    exact fun _ => hx.read (by rw [n,h]; exact Real.exp_pos _)
  · intro h
    obtain ⟨i,near,n,hx⟩ := (h.and ((I.norm_settles (x-y)).and (D.live (x-y)))).exists
    rw [← n]
    exact le_antisymm
      (exp_probe le_rfl fun a _ => gain_le (near a))
      hx.nonneg

lemma unique (h : D.Sends F U x y) (g : D.Sends F U x' y')
    (e : I.q x = I.q x') : I.q y = I.q y' := by
  rw [I.eq_iff] at e ⊢
  filter_upwards [h,g,D.live y,D.live y',e] with i h g hy hy' e
  exact h.coequal g (D.venue i).coherent hy hy' e

-- Specialized to reduce expensive typeclass searches on stage.
lemma adds {B C : Type*} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (f : B →ₐ[K] C) (u v : B) : f (u+v) = f u + f v := map_add ..

lemma scales {B C : Type*} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    (f : B →ₐ[K] C) (c : K) (u : B) : f (c • u) = c • f u := map_smul ..

lemma exists_projector (F : Frame S) (U : Set F.M) :
    ∃ L : I.V →ₗ[K] I.V,
      IsCell U → ∀ ⦃x y⦄, D.Sends F U x y → L (I.q x) = I.q y := by
  by_cases hU : IsCell U; swap
  · exact ⟨0, fun h => (hU h).elim⟩
  choose rep hrep using I.surj
  choose p hp _ using D.rich hU
  let f a := I.q (p (rep a))
  have hf {x y} (h : D.Sends F U x y) : f (I.q x) = I.q y :=
    I.unique (hp _) h (hrep _)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, fun _ _ _ => hf⟩
  · intro a b
    obtain ⟨x,rfl⟩ := I.surj a
    obtain ⟨y,rfl⟩ := I.surj b
    rw [hf (hp x), hf (hp y), ← adds, ← adds]
    exact hf (((hp x).and (hp y)).mono fun _ h => h.1.add h.2)
  · intro c a
    change f (c • a) = c • f a
    obtain ⟨x,rfl⟩ := I.surj a
    rw [hf (hp x), ← scales, ← scales]
    exact hf ((hp x).mono fun _ h => h.smul c)

def projector (F : Frame S) (U : Set F.M) := (I.exists_projector F U).choose

lemma proj (hU : IsCell U) (h : D.Sends F U x y) :
    I.projector F U (I.q x) = I.q y :=
  (I.exists_projector F U).choose_spec hU h

lemma proj_empty (F : Frame S) (a) : I.projector F ∅ a = 0 := by
  obtain ⟨x,rfl⟩ := I.surj a
  rw [← map_zero I.q]
  exact I.proj .empty (Eventually.of_forall fun i => (D.venue i).t.projects_empty ..)

lemma image_guard (hU : IsCell U) {a} (ha : I.projector F U a = a) :
    ∃ x, I.q x = a ∧ D.Guarded F U x := by
  obtain ⟨x,rfl⟩ := I.surj a
  obtain ⟨y,h,g⟩ := D.rich hU x
  exact ⟨y,(I.proj hU h).symm.trans ha,g⟩

def action : Action S K I.V where
  e := I.projector
  univ F a := by
    obtain ⟨x,rfl⟩ := I.surj a
    exact I.proj .univ (Eventually.of_forall fun i => (D.venue i).t.projects_univ ..)
  empty := I.proj_empty
  one F _ hU h := by
    rw [← map_one I.q]
    exact I.proj hU (Eventually.of_forall fun i => (D.venue i).t.projects_one _ h)
  one_zero F _ hU h := by
    rw [← map_one I.q, ← map_zero I.q]
    exact I.proj hU (Eventually.of_forall fun i => (D.venue i).t.projects_one_zero _ h)
  cut F _ _ _ c a := by
    obtain ⟨x,rfl⟩ := I.surj a
    obtain ⟨y,h,_⟩ := D.rich c.left x
    obtain ⟨z,g,_⟩ := D.rich c.flip.left x
    rw [I.proj c.left h, I.proj c.flip.left g, ← adds]
    exact (I.proj c.cell ((h.and g).mono fun _ h => h.1.cut h.2 c)).symm
  inter F _ _ hU hV a := by
    obtain ⟨x,rfl⟩ := I.surj a
    obtain ⟨y,h,_⟩ := D.rich hV x
    obtain ⟨z,g,_⟩ := D.rich hU y
    rw [I.proj hV h,I.proj hU g]
    exact (I.proj (hU.inter hV) ((h.and g).mono fun _ h => h.1.inter h.2)).symm
  mul F U V W hU hV hW h _ _ ha hb := by
    rcases U.eq_empty_or_nonempty with rfl|hu
    · rw [← ha, I.proj_empty, zero_mul, map_zero]
    rcases V.eq_empty_or_nonempty with rfl|hv
    · rw [← hb, I.proj_empty, mul_zero, map_zero]
    obtain ⟨x,rfl,g⟩ := I.image_guard hU ha
    obtain ⟨y,rfl,g'⟩ := I.image_guard hV hb
    rw [← map_mul]
    exact I.proj hW ((g.and g').mono fun _ g => (g.1.mul g.2 hu hv h).projects hW)
  cross h _ ha := by
    obtain ⟨x,rfl,g⟩ := I.image_guard h.cell ha
    exact I.proj h.symm.cell (g.mono fun _ g => g.cross h)

def room : Virtual.Room S K I.V where
  act := I.action
  contraction F U hU a := by
    obtain ⟨x,rfl⟩ := I.surj a
    obtain ⟨y,h,_⟩ := D.rich hU x
    change ‖I.projector F U _‖ ≤ _
    rw [I.proj hU h]
    apply (eventually_const (f := L s)).mp
    filter_upwards [h,D.live x,D.live y,I.norm_settles x,I.norm_settles y] with i h hx hy a b
    rw [← a, ← b]
    exact h.contraction (D.venue i).coherent hx hy
  unit := by
    rw [← map_one I.q, I.norm]
    simpa using D.n_scalar 1
  power a n hn := by
    obtain ⟨x,rfl⟩ := I.surj a
    rw [← map_pow]
    apply (eventually_const (f := L s)).mp
    filter_upwards [D.live x,I.norm_settles x,I.norm_settles (x^n)] with i hx a b
    rw [← a, ← b]
    exact hx.gain_pow n hn
  ultra a b := by
    obtain ⟨x,rfl⟩ := I.surj a
    obtain ⟨y,rfl⟩ := I.surj b
    rw [← adds, I.norm, I.norm, I.norm]
    exact D.n_ultra x y

abbrev model := I.room.model

open UniformSpace Completion

def includeStage : D.stage →ₐ[K] I.model.A :=
  let i : I.V →ₐ[K] Completion I.V :=
    { coeRingHom with commutes' := fun r => (algebraMap_def _ _ r).symm }
  i.comp I.q

lemma act_stage (hU : IsCell U) (h : D.Sends F U x y) :
    I.model.act.e F U (I.includeStage x) = I.includeStage y := by
  refine (I.room.cut_coe hU (I.q x)).trans ?_
  exact congrArg (fun a : I.V => (a : Completion I.V)) (I.proj hU h)

def val (a : A) : I.model.A :=
  if h : s.Live a then I.includeStage (D.entrance h) else 0

lemma presents (hw : w.All s.Live) :
    ∃ x : D.stage, D.Performed w x ∧ w.eval I.model I.val = I.includeStage x := by
  induction w with
  | leaf =>
    exact ⟨D.entrance hw, D.performed_leaf hw, dite_eq_left hw⟩
  | add _ _ ih jh =>
    obtain ⟨x,hx,a⟩ := ih hw.1
    obtain ⟨y,hy,b⟩ := jh hw.2
    exact ⟨x+y,hx.add hy,by rw [Term.eval,a,b,adds]⟩
  | mul _ _ ih jh =>
    obtain ⟨x,hx,a⟩ := ih hw.1
    obtain ⟨y,hy,b⟩ := jh hw.2
    exact ⟨x*y,hx.mul hy,by rw [Term.eval,a,b,map_mul]⟩
  | cut _ _ hU _ ih =>
    obtain ⟨x,hx,a⟩ := ih hw
    obtain ⟨y,hy⟩ := D.exists_performed hw
    rw [Term.eval,a]
    exact ⟨y,hy,I.act_stage hU ((hx.and hy).mono fun i h =>
      (h.2.cut_image h.1 (D.venue i).coherent).projects)⟩

def performance : Performance s N where
  model := I.model
  val := I.val
  scalar c := by
    rw [val,dite_eq_left (s.live_scalar c), ← I.includeStage.commutes]
    exact congrArg I.includeStage (Subtype.ext (funext fun i => (D.venue i).f.commutes c))
  add ha hb := by
    rw [val,val,val,dite_eq_left ha,dite_eq_left hb,dite_eq_left (ha.add hb), ← adds]
    exact congrArg I.includeStage (Subtype.ext (funext fun i => adds (D.venue i).f _ _))
  mul ha hb := by
    rw [val,val,val,dite_eq_left ha,dite_eq_left hb,dite_eq_left (ha.mul hb), ← map_mul]
    exact congrArg I.includeStage (Subtype.ext (funext fun i => map_mul (D.venue i).f _ _))
  norm hw := by
    obtain ⟨x,hx,e⟩ := I.presents hw
    rw [e, show ‖I.includeStage x‖ = ‖I.q x‖ from norm_coe _]
    obtain ⟨i,h,a⟩ := (hx.and (I.norm_settles x)).exists
    exact a.symm.trans ((D.venue i).norm _ hw _ h)

end Instrument
end Tour

public theorem performance {s : Sheet S K A} {N}
    (h : ∀ l, Nonempty (Venue s N l)) : Nonempty (Performance s N) := by
  let D : Tour s N := ⟨fun l => (h l).some⟩
  obtain ⟨I⟩ := D.available
  exact ⟨I.performance⟩

end Sheet
end OAI.NumberTheory.BSD.C02.Timbre
