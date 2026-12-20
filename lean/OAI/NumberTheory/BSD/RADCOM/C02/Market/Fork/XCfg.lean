module

public import OAI.NumberTheory.RankCircuits.Config.Basic
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Show

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

variable {S : Scene} {K α β γ : Type} [Field K]

namespace XCfg

/-- A show with bundled alphabets. -/
structure Script (K : Type) [Field K] where
  A : Type
  ξ : Type
  [fa : Finite A]
  [na : Nonempty A]
  [fx : Finite ξ]
  [nx : Nonempty ξ]
  q : OAI.NumberTheory.BSD.RADCOM.Rostrum.Show K A ξ

attribute [instance] Script.fa Script.na Script.fx Script.nx

structure Token (K α : Type) [Field K] where
  script : Script K
  read : α → script.A
  center : ℝ
  size : ℝ

end XCfg

/-- Configuration. -/
@[ext]
structure XCfg (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)
  tokens : Multiset (XCfg.Token K α)

namespace XCfg

instance : Zero (XCfg S K α) := ⟨⟨0,0,0⟩⟩
instance : Add (XCfg S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors, x.tokens+y.tokens⟩⟩

@[simp] theorem records_zero : (0 : XCfg S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : XCfg S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : XCfg S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : XCfg S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl

@[simp] theorem tokens_zero : (0 : XCfg S K α).tokens = 0 := rfl
@[simp] theorem tokens_add (x y : XCfg S K α) :
    (x+y).tokens = x.tokens + y.tokens := rfl

instance : AddCommMonoid (XCfg S K α) where
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

/-- Records alone separate labels. -/
def Sep (x : XCfg S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : XCfg S K α) : Prop :=
  (∀ z ∈ x.sensors, 0 ≤ z.size) ∧ (∀ z ∈ x.tokens, 0 ≤ z.size)

structure Valid (x : XCfg S K α) : Prop where
  sep : x.Sep
  good : x.Good

/-- Records at the site determine this reading. -/
def Holds (x : XCfg S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : XCfg S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0,0⟩

def sensor (z : Sensor K α) : XCfg S K α :=
  ⟨0,{z},0⟩

/-- Same as sensor. -/
abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : XCfg S K α :=
  sensor ⟨b,f,c,s⟩

def play (q : Script K) (f : α → q.A) (c s : ℝ) : XCfg S K α :=
  ⟨0,0,{⟨q,f,c,s⟩}⟩

def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β)
    (w : Token K α → Token K β) :
    XCfg S K α →+ XCfg S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z, x.tokens.map w⟩
  map_zero' := by simp; rfl
  map_add' _ _ := by ext1 <;> simp

/-- Pullback along label map. -/
def pull (f : α → β) : XCfg S K β →+ XCfg S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)
    (fun z => ⟨z.script,z.read ∘ f,z.center,z.size⟩)

/-- Independent product. -/
def prod (x : XCfg S K α) (y : XCfg S K β) : XCfg S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : XCfg S K α →+ XCfg S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : XCfg S K α →+ XCfg S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})
    (fun z => {z with center := t * z.center, size := t * z.size})


/-- Interpolation of configurations. Same payload readings; record
locations nominal apartment interpolation; centers and sizes affine. -/
inductive Mix (t : ℝ) : XCfg S K α → XCfg S K α → XCfg S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (XCfg.record p f) (XCfg.record q f) (XCfg.record m f)
  | mask {b f c s c' s'} :
      Mix t (XCfg.mask b f c s) (XCfg.mask b f c' s')
        (XCfg.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))
  | play {q f c s c' s'} :
      Mix t (XCfg.play q f c s) (XCfg.play q f c' s')
        (XCfg.play q f ((1-t)*c+t*c') ((1-t)*s+t*s'))

variable {x y : XCfg S K α} {B C : Type*} {f : α → B} {p : S.Site}
variable {I : Type*}

@[simp] theorem records_record :
    (record (K := K) p f).records = {⟨p, Setoid.ker f⟩} := rfl
@[simp] theorem sensors_record : (record (K := K) p f).sensors = 0 := rfl
@[simp] theorem records_sensor (z : Sensor K α) : (sensor (S := S) z).records = 0 := rfl
@[simp] theorem sensors_sensor (z : Sensor K α) : (sensor (S := S) z).sensors = {z} := rfl

@[simp] theorem tokens_record : (record (K := K) p f).tokens = 0 := rfl
@[simp] theorem tokens_sensor (z : Sensor K α) : (sensor (S := S) z).tokens = 0 := rfl

variable {q : Script K} {u : α → q.A} {c s : ℝ}
@[simp] theorem records_play : (play (S := S) q u c s).records = 0 := rfl
@[simp] theorem sensors_play : (play (S := S) q u c s).sensors = 0 := rfl
@[simp] theorem tokens_play : (play (S := S) q u c s).tokens = {⟨q,u,c,s⟩} := rfl

@[simp] theorem tokens_map (r z w) :
    (map (β := β) r z w x).tokens = x.tokens.map w := rfl

@[simp] theorem records_map (r z w) :
    (map (β := β) r z w x).records = x.records.map r := rfl
@[simp] theorem sensors_map (r z w) :
    (map (β := β) r z w x).sensors = x.sensors.map z := rfl

@[simp] theorem records_sum (s : Finset I) (w : I → XCfg S K α) :
    (∑ i ∈ s, w i).records = ∑ i ∈ s, (w i).records :=
  map_sum (⟨⟨records,rfl⟩,fun _ _ => rfl⟩ : XCfg S K α →+ _) _ _

@[simp] theorem sensors_sum (s : Finset I) (w : I → XCfg S K α) :
    (∑ i ∈ s, w i).sensors = ∑ i ∈ s, (w i).sensors :=
  map_sum (⟨⟨sensors,rfl⟩,fun _ _ => rfl⟩ : XCfg S K α →+ _) _ _

theorem record_congr (g : α → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record (K := K) p f = record p g := by
  simpa [record] using (Setoid.ext h : Setoid.ker f = Setoid.ker g)

@[elab_as_elim] theorem induction_on {P : XCfg S K α → Prop}
    (x : XCfg S K α) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (record : ∀ p {B : Type} (f : α → B), P (record p f))
    (mask : ∀ b f c s, P (mask b f c s))
    (play : ∀ q u c s, P (play q u c s)) : P x := by
  obtain ⟨rs,ss,ww⟩ := x
  induction rs using Multiset.induction_on with
  | empty =>
    induction ss using Multiset.induction_on with
    | empty =>
      induction ww using Multiset.induction_on with
      | empty => exact zero
      | cons t ww ih =>
        convert add _ _ (play t.script t.read t.center t.size) ih using 2
        all_goals simp
    | cons z ss ih =>
      convert add _ _ (mask z.band z.read z.center z.size) ih using 2
      all_goals simp [XCfg.mask]
  | cons r rs ih =>
    convert add _ _ (record r.site (Quotient.mk r.eqv)) ih using 2
    all_goals simp


@[simp] theorem good_zero : (0 : XCfg S K α).Good := by simp [Good]

@[simp] theorem good_add : (x+y).Good ↔ x.Good ∧ y.Good := by
  simp [Good, or_imp, forall_and, and_and_and_comm]

theorem Good.add (hx : x.Good) (hy : y.Good) : (x+y).Good :=
  good_add.mpr ⟨hx,hy⟩

@[simp] theorem good_record : (record (K := K) p f).Good := by simp [Good]

@[simp] theorem good_sensor {z : Sensor K α} :
    (sensor (S := S) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_mask {b} {f : α → 𝓞 K} {c s} :
    (mask (S := S) b f c s).Good ↔ 0 ≤ s := good_sensor

@[simp] theorem good_play : (play (S := S) q u c s).Good ↔ 0 ≤ s := by simp [Good]

@[simp] theorem good_sum (s : Finset I) (w : I → XCfg S K α) :
    (∑ i ∈ s, w i).Good ↔ ∀ i ∈ s, (w i).Good := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- All records agree. -/
def Same (x : XCfg S K α) (a b : α) : Prop :=
  ∀ r ∈ x.records, r.eqv.r a b

variable {a b : α}

@[simp] theorem same_add : (x+y).Same a b ↔ x.Same a b ∧ y.Same a b := by
  simp [Same, or_imp, forall_and]

@[simp] theorem same_record : (record (K := K) p f).Same a b ↔ f a = f b := by
  simp [Same]

@[simp] theorem same_sensor {z : Sensor K α} :
    (sensor (S := S) z).Same a b := by simp [Same]

@[simp] theorem same_play : (play (S := S) q u c s).Same a b := by simp [Same]

theorem sep_iff : x.Sep ↔ ∀ a b, x.Same a b → a = b := .rfl

theorem Sep.add (hx : x.Sep) : (x+y).Sep :=
  fun _ _ h => hx (same_add.mp h).1

theorem valid_zero [Subsingleton α] : (0 : XCfg S K α).Valid :=
  ⟨fun _ _ _ => Subsingleton.elim .., good_zero⟩

theorem Valid.add (hx : x.Valid) (hy : y.Good) : (x+y).Valid :=
  ⟨hx.sep.add,hx.good.add hy⟩

theorem Valid.record (hx : x.Valid) : (x + record p f).Valid :=
  hx.add good_record

@[simp] theorem valid_record_iff :
    (record (K := K) p f).Valid ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact h.sep (same_record.mpr hab)
  · exact fun h => ⟨fun _ _ hab => h (same_record.mp hab), good_record⟩

theorem valid_id : (record (K := K) p (@id α)).Valid :=
  valid_record_iff.mpr Function.injective_id


theorem valid_iff : x.Valid ↔ x.Sep ∧ x.Good :=
  ⟨fun h => ⟨h.sep,h.good⟩,fun h => ⟨h.1,h.2⟩⟩

theorem valid_move_record (q : S.Site) :
    (x + record p f).Valid ↔ (x + record q f).Valid := by
  simp [valid_iff, sep_iff]

@[simp] theorem holds_record : (record (K := K) p f).Holds p f :=
  fun _ _ h => h ⟨p, Setoid.ker f⟩ (by simp) rfl

theorem Holds.mono (h : x.Holds p f) {g : α → C}
    (hg : ∀ ⦃a b⦄, f a = f b → g a = g b) : x.Holds p g :=
  fun _ _ hab => hg (h hab)

theorem Holds.comp (h : x.Holds p f) (g : B → C) : x.Holds p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

theorem Holds.add (h : x.Holds p f) : (x+y).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by simp [hr])

theorem Holds.add_left (h : y.Holds p f) : (x+y).Holds p f :=
  add_comm y x ▸ h.add

theorem holds_sum {s : Finset I} {w : I → XCfg S K α} {i : I} (hi : i ∈ s)
    (h : (w i).Holds p f) : (∑ j ∈ s, w j).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by rw [records_sum]; exact Multiset.mem_sum.mpr ⟨_,hi,hr⟩)


section pull

@[simp] theorem pull_record (g : β → α) :
    pull g (record (K := K) p f) = record p (f ∘ g) := by
  ext1 <;> simp [pull]
  rfl

@[simp] theorem pull_mask (g : β → α) (b : Band) (f : α → 𝓞 K) (c s) :
    pull g (mask (S := S) b f c s) = mask b (f ∘ g) c s := by
  ext1 <;> simp [pull, mask]

@[simp] theorem pull_play (g : β → α) :
    pull g (play (S := S) q u c s) = play q (u ∘ g) c s := by
  ext1 <;> simp [pull]

@[simp] theorem pull_id : pull id x = x := by
  induction x using XCfg.induction_on <;> simp [*]

theorem pull_pull (g : β → α) (h : γ → β) : pull h (pull g x) = pull (g ∘ h) x := by
  induction x using XCfg.induction_on <;> simp [*, Function.comp_assoc]

@[simp] theorem good_pull (g : β → α) : (pull g x).Good ↔ x.Good := by
  simp [Good, pull]

@[simp] theorem same_pull (g : β → α) {a b : β} :
    (pull g x).Same a b ↔ x.Same (g a) (g b) := by
  simp [Same, pull]
  rfl

theorem Valid.pull (hx : x.Valid) {g : β → α} (hg : Function.Injective g) :
    (pull g x).Valid :=
  ⟨fun _ _ hab => hg (hx.sep ((same_pull g).mp hab)), (good_pull g).mpr hx.good⟩


theorem Holds.pull (h : x.Holds p f) (g : β → α) :
    (pull g x).Holds p (f ∘ g) :=
  fun _ _ hab => h fun r hr => hab ⟨_, r.eqv.comap g⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)

theorem Valid.prod {y : XCfg S K β} (hx : x.Valid) (hy : y.Valid) :
    (x.prod y).Valid := by
  simp [XCfg.prod, valid_iff, sep_iff, hx.good, hy.good]
  exact fun _ _ _ _ h1 h2 => ⟨hx.sep h1, hy.sep h2⟩

end pull

@[simp] theorem shift_record (d : ℝ) :
    shift d (record (K := K) p f) = record (Scene.shift d p) f := by
  ext1 <;> simp [shift]

@[simp] theorem shift_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    shift d (mask (S := S) b f c s) = mask b f (c+d) s := by
  ext1 <;> simp [shift, mask]

@[simp] theorem scale_record (d : ℝ) :
    scale d (record (K := K) p f) = record (d • p) f := by
  ext1 <;> simp [scale]

@[simp] theorem scale_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    scale d (mask (S := S) b f c s) = mask b f (d*c) (d*s) := by
  ext1 <;> simp [scale, mask]


@[simp] theorem shift_play (d : ℝ) :
    shift d (play (S := S) q u c s) = play q u (c+d) s := by
  ext1 <;> simp [shift]

@[simp] theorem scale_play (d : ℝ) :
    scale d (play (S := S) q u c s) = play q u (d*c) (d*s) := by
  ext1 <;> simp [scale]

@[simp] theorem shift_zero : shift 0 x = x := by
  induction x using XCfg.induction_on <;> simp [*]

@[simp] theorem scale_one : scale 1 x = x := by
  induction x using XCfg.induction_on <;> simp [*]

theorem shift_shift (a b) : shift b (shift a x) = shift (a+b) x := by
  induction x using XCfg.induction_on <;> simp [*,Scene.shift_shift,add_assoc]

theorem scale_scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scale a (scale b x) = scale (a*b) x := by
  induction x using XCfg.induction_on <;> simp [*,Scene.mul_smul_site ha hb,mul_assoc]

theorem scale_shift (a b) : scale a (shift b x) = shift (a*b) (scale a x) := by
  induction x using XCfg.induction_on <;> simp [*,Scene.smul_shift,mul_add]

theorem pull_shift (g : β → α) (d) : pull g (shift d x) = shift d (pull g x) := by
  induction x using XCfg.induction_on <;> simp [*]

theorem pull_scale (g : β → α) (d) : pull g (scale d x) = scale d (pull g x) := by
  induction x using XCfg.induction_on <;> simp [*]


@[simp] theorem same_shift (d) : (shift d x).Same a b ↔ x.Same a b := by
  simp [Same, shift]

@[simp] theorem same_scale (d) : (scale d x).Same a b ↔ x.Same a b := by
  simp [Same, scale]

@[simp] theorem good_shift (d) : (shift d x).Good ↔ x.Good := by simp [Good,shift]

theorem Good.scale (hx : x.Good) {d} (hd : 0 ≤ d) : (scale d x).Good := by
  simp [Good,XCfg.scale]
  exact ⟨fun z hz => mul_nonneg hd (hx.1 _ hz), fun z hz => mul_nonneg hd (hx.2 _ hz)⟩

@[simp] theorem valid_shift (d) : (shift d x).Valid ↔ x.Valid := by
  simp [valid_iff, sep_iff]

theorem Valid.scale (hx : x.Valid) {d} (hd : 0 ≤ d) : (scale d x).Valid :=
  ⟨fun _ _ hab => hx.sep ((same_scale d).mp hab), hx.good.scale hd⟩

theorem Holds.shift (h : x.Holds p f) (d) : (shift d x).Holds (Scene.shift d p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨Scene.shift d r.site, r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (Scene.shift d) he)

theorem Holds.scale (h : x.Holds p f) (d) : (scale d x).Holds (d • p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨d • r.site,r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (d • ·) he)


variable {t : ℝ} {z : XCfg S K α}

theorem Mix.sum {s : Finset I} {x y z : I → XCfg S K α}
    (h : ∀ i ∈ s, Mix t (x i) (y i) (z i)) :
    Mix t (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mix.refl _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Mix.pull (h : Mix t x y z) (g : β → α) :
    Mix t (pull g x) (pull g y) (pull g z) := by
  induction h with
  | refl => exact refl _
  | add _ _ hx hy => simpa using add hx hy
  | record f h => simp only [pull_record]; exact record _ h
  | mask => simp only [pull_mask]; exact mask
  | play => simp only [pull_play]; exact play

theorem Mix.same (h : Mix t x y z) :
    (x.Same a b ↔ y.Same a b) ∧ (x.Same a b ↔ z.Same a b) := by
  induction h with
  | add _ _ hx hy =>
    simp only [same_add]
    exact ⟨and_congr hx.1 hy.1, and_congr hx.2 hy.2⟩
  | _ => simp [XCfg.mask]

theorem Mix.good (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Good) (hy : y.Good) : z.Good := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask | play =>
    simp at hx hy ⊢
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | add _ _ ix iy =>
    rw [good_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1, iy hx.2 hy.2⟩

theorem Mix.valid (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Valid) (hy : y.Valid) : z.Valid :=
  ⟨fun _ _ hab => hx.sep (h.same.2.mpr hab), h.good ht hx.good hy.good⟩

/-! ### Legacy projection -/

def base (x : XCfg S K α) : Config S K α := ⟨x.records,x.sensors⟩

@[simp] theorem base_records : x.base.records = x.records := rfl
@[simp] theorem base_sensors : x.base.sensors = x.sensors := rfl
@[simp] theorem base_zero : (0 : XCfg S K α).base = 0 := rfl
@[simp] theorem base_add : (x+y).base = x.base + y.base := rfl
@[simp] theorem base_pull (g : β → α) : (pull g x).base = Config.pull g x.base := rfl
@[simp] theorem base_scale (d) : (scale d x).base = Config.scale d x.base := rfl
@[simp] theorem base_shift (d) : (shift d x).base = Config.shift d x.base := rfl
@[simp] theorem base_record : (record (K := K) p f).base = Config.record p f := rfl
@[simp] theorem base_sensor (z : Sensor K α) : (sensor (S := S) z).base = Config.sensor z := rfl
@[simp] theorem base_play : (play (S := S) q u c s).base = 0 := rfl

@[simp] theorem base_holds : x.base.Holds p f ↔ x.Holds p f := .rfl

theorem Good.base (h : x.Good) : x.base.Good := h.1

theorem Valid.base (h : x.Valid) : x.base.Valid := ⟨h.sep,h.good.1⟩

theorem Mix.base (h : Mix t x y z) : Config.Mix t x.base y.base z.base := by
  induction h with
  | refl => exact .refl _
  | add _ _ i j => exact i.add j
  | record f h => exact .record f h
  | mask => exact Config.Mix.mask
  | play => exact .refl 0

end XCfg
end OAI.NumberTheory.RankCircuits
