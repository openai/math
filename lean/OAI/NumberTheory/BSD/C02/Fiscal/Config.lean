module
public import OAI.NumberTheory.RankCircuits.Config.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill

open RankCircuits hiding Config
open NumberField

/-- Types of additional observations. -/
structure Objects where
  payload : Type 1
  X : payload → Type

/-- Additional observation of a reading at given core center and size. -/
structure Invoice (O : Objects) (α : Type) where
  val : O.payload
  read : α → O.X val
  center : ℝ
  size : ℝ

variable {O : Objects}

section Syntax

variable {S : Scene} {K α β γ : Type} [Field K]

/-- Configuration. -/
@[ext]
structure Config (O : Objects) (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)
  matrices : Multiset (Invoice O α)

namespace Config

instance : Zero (Config O S K α) := ⟨⟨0,0,0⟩⟩
instance : Add (Config O S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors, x.matrices+y.matrices⟩⟩

@[simp] theorem records_zero : (0 : Config O S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : Config O S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : Config O S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : Config O S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl
@[simp] theorem matrices_zero : (0 : Config O S K α).matrices = 0 := rfl
@[simp] theorem matrices_add (x y : Config O S K α) :
    (x+y).matrices = x.matrices + y.matrices := rfl

instance : AddCommMonoid (Config O S K α) where
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

/-- Records alone separate labels. -/
def Sep (x : Config O S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : Config O S K α) : Prop :=
  (∀ z ∈ x.sensors, 0 ≤ z.size) ∧ ∀ z ∈ x.matrices, 0 ≤ z.size

structure Valid (x : Config O S K α) : Prop where
  sep : x.Sep
  good : x.Good

/-- Records at the site determine this reading. -/
def Holds (x : Config O S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : Config O S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0,0⟩

def sensor (z : Sensor K α) : Config O S K α :=
  ⟨0,{z},0⟩

/-- Same as sensor. -/
abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : Config O S K α :=
  sensor ⟨b,f,c,s⟩

def invoice (z : Invoice O α) : Config O S K α :=
  ⟨0,0,{z}⟩

abbrev matrix (v : O.payload) (f : α → O.X v) (c s : ℝ) : Config O S K α :=
  invoice ⟨v,f,c,s⟩

/-- Transform all observations. -/
def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β)
    (w : Invoice O α → Invoice O β) :
    Config O S K α →+ Config O S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z, x.matrices.map w⟩
  map_zero' := by simp; rfl
  map_add' _ _ := by ext1 <;> simp

/-- Pullback along label map. -/
def pull (f : α → β) : Config O S K β →+ Config O S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)
    (fun z => ⟨z.val,z.read ∘ f,z.center,z.size⟩)

/-- Independent product. -/
def prod (x : Config O S K α) (y : Config O S K β) : Config O S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : Config O S K α →+ Config O S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : Config O S K α →+ Config O S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})
    (fun z => {z with center := t * z.center, size := t * z.size})


/-- Interpolation of configurations. Same payload readings; record
locations nominal apartment interpolation; centers and sizes affine. -/
inductive Mix (t : ℝ) : Config O S K α → Config O S K α → Config O S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (Config.record p f) (Config.record q f) (Config.record m f)
  | mask {b f c s c' s'} :
      Mix t (Config.mask b f c s) (Config.mask b f c' s')
        (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))
  | matrix {v f c s c' s'} :
      Mix t (Config.matrix v f c s) (Config.matrix v f c' s')
        (Config.matrix v f ((1-t)*c+t*c') ((1-t)*s+t*s'))

end Config


end Syntax

namespace Config

section Basic

variable {S : Scene} {K α β γ : Type} [Field K]
variable {x y : Config O S K α} {B C : Type*} {f : α → B} {p : S.Site}
variable {I : Type*}

@[simp] theorem records_record :
    (record (O := O) (K := K) p f).records = {⟨p, Setoid.ker f⟩} := rfl
@[simp] theorem sensors_record : (record (O := O) (K := K) p f).sensors = 0 := rfl
@[simp] theorem records_sensor (z : Sensor K α) : (sensor (O := O) (S := S) z).records = 0 := rfl
@[simp] theorem sensors_sensor (z : Sensor K α) : (sensor (O := O) (S := S) z).sensors = {z} := rfl

@[simp] theorem records_map (r z u) :
    (map (β := β) r z u x).records = x.records.map r := rfl
@[simp] theorem sensors_map (r z u) :
    (map (β := β) r z u x).sensors = x.sensors.map z := rfl

@[simp] theorem records_sum (s : Finset I) (w : I → Config O S K α) :
    (∑ i ∈ s, w i).records = ∑ i ∈ s, (w i).records :=
  map_sum (⟨⟨records,rfl⟩,fun _ _ => rfl⟩ : Config O S K α →+ _) _ _

@[simp] theorem sensors_sum (s : Finset I) (w : I → Config O S K α) :
    (∑ i ∈ s, w i).sensors = ∑ i ∈ s, (w i).sensors :=
  map_sum (⟨⟨sensors,rfl⟩,fun _ _ => rfl⟩ : Config O S K α →+ _) _ _

@[simp] theorem matrices_record : (record (O := O) (K := K) p f).matrices = 0 := rfl
@[simp] theorem matrices_sensor (z : Sensor K α) : (sensor (O := O) (S := S) z).matrices = 0 := rfl
@[simp] theorem records_invoice (z : Invoice O α) :
    (invoice (S := S) (K := K) z).records = 0 := rfl
@[simp] theorem sensors_invoice (z : Invoice O α) :
    (invoice (S := S) (K := K) z).sensors = 0 := rfl
@[simp] theorem matrices_invoice (z : Invoice O α) :
    (invoice (S := S) (K := K) z).matrices = {z} := rfl

@[simp] theorem matrices_map (r z u) :
    (map (β := β) r z u x).matrices = x.matrices.map u := rfl

@[simp] theorem matrices_sum (s : Finset I) (w : I → Config O S K α) :
    (∑ i ∈ s, w i).matrices = ∑ i ∈ s, (w i).matrices :=
  map_sum (⟨⟨matrices,rfl⟩,fun _ _ => rfl⟩ : Config O S K α →+ _) _ _

theorem record_congr (g : α → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record (O := O) (K := K) p f = record p g := by
  simpa [record] using (Setoid.ext h : Setoid.ker f = Setoid.ker g)

@[elab_as_elim] theorem induction_on {P : Config O S K α → Prop}
    (x : Config O S K α) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (record : ∀ p {B : Type} (f : α → B), P (record p f))
    (mask : ∀ b f c s, P (mask b f c s))
    (matrix : ∀ v f c s, P (matrix v f c s)) : P x := by
  obtain ⟨rs,ss,ms⟩ := x
  induction rs using Multiset.induction_on with
  | empty =>
    induction ss using Multiset.induction_on with
    | empty =>
      induction ms using Multiset.induction_on with
      | empty => exact zero
      | cons z ms ih =>
        convert add _ _ (matrix z.val z.read z.center z.size) ih using 2
        all_goals simp [Config.matrix]
    | cons z ss ih =>
      convert add _ _ (mask z.band z.read z.center z.size) ih using 2
      all_goals simp [Config.mask]
  | cons r rs ih =>
    convert add _ _ (record r.site (Quotient.mk r.eqv)) ih using 2
    all_goals simp


@[simp] theorem good_zero : (0 : Config O S K α).Good := by simp [Good]

@[simp] theorem good_add : (x+y).Good ↔ x.Good ∧ y.Good := by
  simp [Good, or_imp, forall_and, and_and_and_comm]

theorem Good.add (hx : x.Good) (hy : y.Good) : (x+y).Good :=
  good_add.mpr ⟨hx,hy⟩

@[simp] theorem good_record : (record (O := O) (K := K) p f).Good := by simp [Good]

@[simp] theorem good_sensor {z : Sensor K α} :
    (sensor (O := O) (S := S) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_mask {b} {f : α → 𝓞 K} {c s} :
    (mask (O := O) (S := S) b f c s).Good ↔ 0 ≤ s := good_sensor

@[simp] theorem good_invoice {z : Invoice O α} :
    (invoice (S := S) (K := K) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_matrix {v : O.payload} {f : α → O.X v} {c s} :
    (matrix (O := O) (S := S) (K := K) v f c s).Good ↔ 0 ≤ s := good_invoice

@[simp] theorem good_sum (s : Finset I) (w : I → Config O S K α) :
    (∑ i ∈ s, w i).Good ↔ ∀ i ∈ s, (w i).Good := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- All records agree. -/
def Same (x : Config O S K α) (a b : α) : Prop :=
  ∀ r ∈ x.records, r.eqv.r a b

variable {a b : α}

@[simp] theorem same_add : (x+y).Same a b ↔ x.Same a b ∧ y.Same a b := by
  simp [Same, or_imp, forall_and]

@[simp] theorem same_record : (record (O := O) (K := K) p f).Same a b ↔ f a = f b := by
  simp [Same]

@[simp] theorem same_sensor {z : Sensor K α} :
    (sensor (O := O) (S := S) z).Same a b := by simp [Same]

@[simp] theorem same_invoice {z : Invoice O α} :
    (invoice (S := S) (K := K) z).Same a b := by simp [Same]

theorem sep_iff : x.Sep ↔ ∀ a b, x.Same a b → a = b := .rfl

theorem Sep.add (hx : x.Sep) : (x+y).Sep :=
  fun _ _ h => hx (same_add.mp h).1

theorem valid_zero [Subsingleton α] : (0 : Config O S K α).Valid :=
  ⟨fun _ _ _ => Subsingleton.elim .., good_zero⟩

theorem Valid.add (hx : x.Valid) (hy : y.Good) : (x+y).Valid :=
  ⟨hx.sep.add,hx.good.add hy⟩

theorem Valid.record (hx : x.Valid) : (x + record p f).Valid :=
  hx.add good_record

@[simp] theorem valid_record_iff :
    (record (O := O) (K := K) p f).Valid ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact h.sep (same_record.mpr hab)
  · exact fun h => ⟨fun _ _ hab => h (same_record.mp hab), good_record⟩

theorem valid_id : (record (O := O) (K := K) p (@id α)).Valid :=
  valid_record_iff.mpr Function.injective_id


theorem valid_iff : x.Valid ↔ x.Sep ∧ x.Good :=
  ⟨fun h => ⟨h.sep,h.good⟩,fun h => ⟨h.1,h.2⟩⟩

theorem valid_move_record (q : S.Site) :
    (x + record p f).Valid ↔ (x + record q f).Valid := by
  simp [valid_iff, sep_iff]

@[simp] theorem holds_record : (record (O := O) (K := K) p f).Holds p f :=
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

theorem holds_sum {s : Finset I} {w : I → Config O S K α} {i : I} (hi : i ∈ s)
    (h : (w i).Holds p f) : (∑ j ∈ s, w j).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by rw [records_sum]; exact Multiset.mem_sum.mpr ⟨_,hi,hr⟩)


section pull

@[simp] theorem pull_record (g : β → α) :
    pull g (record (O := O) (K := K) p f) = record p (f ∘ g) := by
  ext1 <;> simp [pull]
  rfl

@[simp] theorem pull_mask (g : β → α) (b : Band) (f : α → 𝓞 K) (c s) :
    pull g (mask (O := O) (S := S) b f c s) = mask b (f ∘ g) c s := by
  ext1 <;> simp [pull, mask]

@[simp] theorem pull_matrix (g : β → α) (v : O.payload) (f : α → O.X v) (c s) :
    pull g (matrix (O := O) (S := S) (K := K) v f c s) = matrix v (f ∘ g) c s := by
  ext1 <;> simp [pull, matrix]

@[simp] theorem pull_id : pull id x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_pull (g : β → α) (h : γ → β) : pull h (pull g x) = pull (g ∘ h) x := by
  induction x using Config.induction_on <;> simp [*, Function.comp_assoc]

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

theorem Valid.prod {y : Config O S K β} (hx : x.Valid) (hy : y.Valid) :
    (x.prod y).Valid := by
  simp [Config.prod, valid_iff, sep_iff, hx.good, hy.good]
  exact fun _ _ _ _ h1 h2 => ⟨hx.sep h1, hy.sep h2⟩

end pull

@[simp] theorem shift_record (d : ℝ) :
    shift d (record (O := O) (K := K) p f) = record (Scene.shift d p) f := by
  ext1 <;> simp [shift]

@[simp] theorem shift_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    shift d (mask (O := O) (S := S) b f c s) = mask b f (c+d) s := by
  ext1 <;> simp [shift, mask]

@[simp] theorem shift_matrix (d : ℝ) (v : O.payload) (f : α → O.X v) (c s) :
    shift d (matrix (O := O) (S := S) (K := K) v f c s) = matrix v f (c+d) s := by
  ext1 <;> simp [shift, matrix]

@[simp] theorem scale_record (d : ℝ) :
    scale d (record (O := O) (K := K) p f) = record (d • p) f := by
  ext1 <;> simp [scale]

@[simp] theorem scale_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    scale d (mask (O := O) (S := S) b f c s) = mask b f (d*c) (d*s) := by
  ext1 <;> simp [scale, mask]

@[simp] theorem scale_matrix (d : ℝ) (v : O.payload) (f : α → O.X v) (c s) :
    scale d (matrix (O := O) (S := S) (K := K) v f c s) = matrix v f (d*c) (d*s) := by
  ext1 <;> simp [scale, matrix]


@[simp] theorem shift_zero : shift 0 x = x := by
  induction x using Config.induction_on <;> simp [*]

@[simp] theorem scale_one : scale 1 x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem shift_shift (a b) : shift b (shift a x) = shift (a+b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.shift_shift,add_assoc]

theorem scale_scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scale a (scale b x) = scale (a*b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.mul_smul_site ha hb,mul_assoc]

theorem scale_shift (a b) : scale a (shift b x) = shift (a*b) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,Scene.smul_shift,mul_add]

theorem pull_shift (g : β → α) (d) : pull g (shift d x) = shift d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_scale (g : β → α) (d) : pull g (scale d x) = scale d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]


@[simp] theorem same_shift (d) : (shift d x).Same a b ↔ x.Same a b := by
  simp [Same, shift]

@[simp] theorem same_scale (d) : (scale d x).Same a b ↔ x.Same a b := by
  simp [Same, scale]

@[simp] theorem good_shift (d) : (shift d x).Good ↔ x.Good := by simp [Good,shift]

theorem Good.scale (hx : x.Good) {d} (hd : 0 ≤ d) : (scale d x).Good := by
  simp [Good,Config.scale]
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


variable {t : ℝ} {z : Config O S K α}

theorem Mix.sum {s : Finset I} {x y z : I → Config O S K α}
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
  | matrix => simp only [pull_matrix]; exact matrix

theorem Mix.same (h : Mix t x y z) :
    (x.Same a b ↔ y.Same a b) ∧ (x.Same a b ↔ z.Same a b) := by
  induction h with
  | add _ _ hx hy =>
    simp only [same_add]
    exact ⟨and_congr hx.1 hy.1, and_congr hx.2 hy.2⟩
  | _ => simp [Config.mask, Config.matrix]

theorem Mix.good (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Good) (hy : y.Good) : z.Good := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [good_mask] at *
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | matrix =>
    simp only [good_matrix] at *
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | add _ _ ix iy =>
    rw [good_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1, iy hx.2 hy.2⟩

theorem Mix.valid (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Valid) (hy : y.Valid) : z.Valid :=
  ⟨fun _ _ hab => hx.sep (h.same.2.mpr hab), h.good ht hx.good hy.good⟩


end Basic

section Costs

export RankCircuits.Config (Flavor Cert Gauge expAvg rangeLog)
export RankCircuits.Config (Flavor.NA Flavor.fin Flavor.arch Flavor.cold Flavor.NA.fin Flavor.NA.cold Cert.bound)

variable {K : Type} [Field K]

/-- A bound for arch excesses, additive in sensors and matrices.
`fee` depends only on band and read function. -/
structure Fees (O : Objects) (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x
  fee_pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (g : β → α) (hg : Function.Surjective g) (b : Band) (x : α → 𝓞 K) :
    fee b (x ∘ g) = fee b x
  matrixFee : O.payload → ℝ
  matrixFee_nonneg (v) : 0 ≤ matrixFee v

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees O K)
    (x : Config O S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum +
  (x.matrices.map (fun z => f.matrixFee z.val)).sum

open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config O S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

end Cluster

/-- Configuration costs. -/
structure Costs (O : Objects) (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config O S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : Config O S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config O S K α} {y : Config O S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config O S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : Config O S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : Config O S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : Config O S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : Config O S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : Config O S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config O S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  collapsed {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config O S K α} (hx : x.Valid) (q : O.payload) {f : α → O.X q}
    (h : x.Holds 0 f) :
    cost v (x + matrix q f 0 0) = cost v x
  scale {α : Type} [Finite α] [Nonempty α] {x : Config O S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : Config O S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees O K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : Config O S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : Config O S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : Config O S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end Costs

end Config

end OAI.NumberTheory.BSD.C02.Mill
