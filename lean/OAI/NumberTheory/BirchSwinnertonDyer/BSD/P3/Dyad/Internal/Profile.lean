module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.PartOps

/-!
# Exponential scale levels

More generally use profiles (ball families), closed under pull, push and
addition. Their levels are additive and permit actual infinitesimal lifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

open Real
open RAb.Part

section single

def dil (X : Ban ℝ P) (t : ℝ) : X ⟶ X := X.action (exp t)

variable {X Y : Ban ℝ P}

@[simp] theorem dil_zero : dil X 0 = 𝟙 X := by simp [dil]
theorem dil_add (s t) : dil X (s+t) = dil X s ≫ dil X t := by
  rw [add_comm]
  exact (congrArg X.action (exp_add t s)).trans (X.action.mul ..)

theorem dil_comm (f : X ⟶ Y) (t) : dil X t ≫ f = f ≫ dil Y t :=
  Ban.hom_ext (f.linear _)

theorem dil_un (S : X.obj.Part) (t) :
    (S.image (dil X t).hom).image (dil X (-t)).hom = S := by
  rw [← image_comp, ← Ban.comp_hom, ← dil_add]
  simp

/-- A profile indexed by log-radius. -/
structure Profile (X : Ban ℝ P) where
  toFun : ℝ → X.obj.Part
  mono : Monotone toFun
  symm (s) : -toFun s = toFun s
  plus {s t u} : exp s + exp t ≤ exp u → toFun s + toFun t ≤ toFun u
  scale_le (s t) : (toFun s).image (dil X t).hom ≤ toFun (s+t)

namespace Profile

instance : CoeFun (Profile X) (fun _ => ℝ → X.obj.Part) := ⟨toFun⟩

theorem scale (b : Profile X) (s t) :
    (b s).image (dil X t).hom = b (s+t) := by
  refine le_antisymm (b.scale_le ..) ?_
  have he := dil_un (b (s+t)) (-t)
  rw [neg_neg] at he
  rw [← he]
  exact image_mono _ (by simpa using b.scale_le (s+t) (-t))

theorem plus_self (b : Profile X) (s) :
    b s + b s ≤ b (s+1) := by
  apply b.plus
  rw [← mul_two, exp_add]
  gcongr
  linarith [add_one_le_exp 1]

def ball (X : Ban ℝ P) : Profile X where
  toFun s := X.ball (exp s)
  mono := X.gauge.ball_mono.comp exp_monotone
  symm _ := X.gauge.neg_ball _
  plus h := le_trans (X.gauge.add_ball (exp_pos _).le (exp_pos _).le)
    (X.gauge.ball_mono h)
  scale_le s t := by
    simp [dil,X.gauge.image_ball_scalar,exp_add,mul_comm]

def push (b : Profile X) (f : X ⟶ Y) : Profile Y where
  toFun s := (b s).image f.hom
  mono _ _ h := image_mono _ (b.mono h)
  symm _ := by rw [← image_neg,b.symm]
  plus h := by rw [← image_add]; exact image_mono _ (b.plus h)
  scale_le s t := by
    rw [← image_comp, ← Ban.comp_hom, ← dil_comm, Ban.comp_hom, image_comp, b.scale]

def pull (b : Profile Y) (f : X ⟶ Y) : Profile X where
  toFun s := (b s).preimage f.hom
  mono _ _ h := preimage_mono _ (b.mono h)
  symm _ := by rw [← preimage_neg, b.symm]
  plus h := le_trans (add_preimage_le ..) (preimage_mono _ (b.plus h))
  scale_le s t := by
    rw [image_le_iff_le_preimage, ← preimage_comp, ← Ban.comp_hom, dil_comm,
      Ban.comp_hom, preimage_comp]
    exact preimage_mono _ (image_le_iff_le_preimage.mp (b.scale_le ..))

instance : Top (Profile X) := ⟨{
  toFun _ := ⊤
  mono := monotone_const
  symm _ := rfl
  plus _ := le_top
  scale_le _ _ := le_top }⟩

instance : Bot (Profile X) := ⟨{
  toFun _ := 0
  mono := monotone_const
  symm _ := neg_zero
  plus _ := (zero_add _).le
  scale_le _ _ := image_le_iff_le_preimage.mpr bot_le }⟩

instance : Add (Profile X) := ⟨fun b c => {
  toFun s := b s + c s
  mono _ _ h := add_le_add (b.mono h) (c.mono h)
  symm _ := by rw [neg_add_rev, b.symm, c.symm, add_comm]
  plus h := by rw [add_add_add_comm]; exact add_le_add (b.plus h) (c.plus h)
  scale_le _ _ := by rw [image_add,b.scale,c.scale] }⟩

instance : Min (Profile X) := ⟨fun b c => {
  toFun s := b s ⊓ c s
  mono _ _ h := inf_le_inf (b.mono h) (c.mono h)
  symm s := (negOrderIso.map_inf _ _).trans (by change -b s ⊓ -c s = _; rw [b.symm,c.symm])
  plus h := le_inf ((add_le_add inf_le_left inf_le_left).trans (b.plus h))
    ((add_le_add inf_le_right inf_le_right).trans (c.plus h))
  scale_le _ _ := le_inf ((image_mono _ inf_le_left).trans (b.scale_le ..))
    ((image_mono _ inf_le_right).trans (c.scale_le ..)) }⟩

@[simp] theorem ball_apply (s) : ball X s = X.ball (exp s) := rfl
@[simp] theorem push_apply (b : Profile X) (f : X ⟶ Y) (s) :
    b.push f s = (b s).image f.hom := rfl
@[simp] theorem pull_apply (b : Profile Y) (f : X ⟶ Y) (s) :
    b.pull f s = (b s).preimage f.hom := rfl
@[simp] theorem top_apply (s) : (⊤ : Profile X) s = ⊤ := rfl
@[simp] theorem bot_apply (s) : (⊥ : Profile X) s = 0 := rfl
@[simp] theorem add_apply (b c : Profile X) (s) : (b+c) s = b s + c s := rfl
@[simp] theorem inf_apply (b c : Profile X) (s) : (b⊓c) s = b s ⊓ c s := rfl

end Profile
end single

/-! ## Level calculus in arrays -/

structure Region (X : Obj G P) where
  atCell : ∀ i, Profile (X i)

variable {X Y : Obj G P}

instance : CoeFun (Region X) (fun _ => ∀ i, Profile (X i)) := ⟨Region.atCell⟩

/-- The standard ball profile. -/
def Obj.std (X : Obj G P) : Region X := ⟨fun _ => Profile.ball _⟩

@[simp] theorem Obj.std_apply (X : Obj G P) (i) : X.std i = Profile.ball _ := rfl

theorem Grid.big_gap (G : Grid) {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ i in G.F, a*i.T + c ≤ b*i.T := by
  have t := G.tendsto_T.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [t.eventually (eventually_ge_atTop c)] with i hi
  change c ≤ _ at hi
  linarith

namespace Region

def pack (R : Region X) (s : G.I → ℝ) : Pack X := ⟨fun i => R i (s i)⟩

def ball (R : Region X) (a : ℝ) : Pack X := R.pack (fun i => a*i.T)

@[simp] theorem pack_apply (R : Region X) (s i) : R.pack s i = R i (s i) := rfl
@[simp] theorem ball_apply (R : Region X) (a i) : R.ball a i = R i (a*i.T) := rfl

variable {R : Region X} {a b : ℝ} {x y : Pre X}

theorem pack_mono (R : Region X) {s t}
    (h : ∀ᶠ i in G.F, s i ≤ t i) : (R.pack s).body ⊆ (R.pack t).body :=
  Pack.body_mono' (h.mono fun i hi => (R i).mono hi)

theorem ball_mono (R : Region X) (h : a ≤ b) :
    (R.ball a).body ⊆ (R.ball b).body :=
  Pack.body_mono fun i => (R i).mono (mul_le_mul_of_nonneg_right h i.T_pos.le)

theorem neg_ball (hx : x ∈ (R.ball a).body) : -x ∈ (R.ball a).body := by
  have e : -R.ball a = R.ball a := Pack.ext fun i => (R i).symm _
  rw [← e, Pack.neg_body]
  exact Set.neg_mem_neg.mpr hx

theorem add_ball (h : a < b) (hx : x ∈ (R.ball a).body)
    (hy : y ∈ (R.ball a).body) : x+y ∈ (R.ball b).body := by
  have m : x+y ∈ (R.ball a + R.ball a).body := by
    rw [Pack.add_body]; exact Set.add_mem_add hx hy
  exact Pack.body_mono'
    ((G.big_gap h 1).mono fun i hi => ((R i).plus_self _).trans ((R i).mono hi)) m

def Level (R : Region X) (a : ℝ) (x : Pre X) : Prop :=
  ∃ b < a, x ∈ (R.ball b).body

def Tiny (R : Region X) (x : Pre X) : Prop := ∀ a, R.Level a x
def Bdd (R : Region X) (x : Pre X) : Prop := ∃ a, R.Level a x

theorem level_of_mem (h : a < b) (hx : x ∈ (R.ball a).body) : R.Level b x := ⟨a,h,hx⟩
theorem Level.mono (hx : R.Level a x) (h : a ≤ b) : R.Level b x :=
  let ⟨_,k,u⟩ := hx; ⟨_,k.trans_le h,u⟩

theorem Level.mem (hx : R.Level a x) : x ∈ (R.ball a).body :=
  let ⟨_,k,u⟩ := hx; R.ball_mono k.le u
theorem Tiny.mem (hx : R.Tiny x) (a) : x ∈ (R.ball a).body := (hx a).mem

theorem Level.bdd (hx : R.Level a x) : R.Bdd x := ⟨a,hx⟩
theorem Tiny.bdd (hx : R.Tiny x) : R.Bdd x := (hx 0).bdd
theorem bdd_of_mem (hx : x ∈ (R.ball a).body) : R.Bdd x :=
  (level_of_mem (lt_add_one a) hx).bdd

theorem tiny_iff : R.Tiny x ↔ ∀ a, x ∈ (R.ball a).body :=
  ⟨Tiny.mem, fun h a => ⟨_,sub_one_lt a,h _⟩⟩

theorem Level.lower (hx : R.Level a x) : ∃ b < a, R.Level b x := by
  obtain ⟨_,h,u⟩ := hx
  obtain ⟨_,k,l⟩ := exists_between h
  exact ⟨_,l,_,k,u⟩

@[simp] theorem Level.zero : R.Level a 0 := ⟨_, sub_one_lt a, Pack.zero_mem _⟩
theorem Level.neg (hx : R.Level a x) : R.Level a (-x) :=
  let ⟨_,k,u⟩ := hx; ⟨_,k,neg_ball u⟩
theorem Level.add (hx : R.Level a x) (hy : R.Level a y) : R.Level a (x+y) := by
  obtain ⟨b,hb,hx⟩ := hx
  obtain ⟨c,hc,hy⟩ := hy
  obtain ⟨d,k,l⟩ := exists_between (max_lt hb hc)
  exact ⟨d,l,add_ball k (R.ball_mono (le_max_left ..) hx) (R.ball_mono (le_max_right ..) hy)⟩

theorem Level.sub (hx : R.Level a x) (hy : R.Level a y) : R.Level a (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Level.op (hx : R.Level a x) (u : Op G P) : R.Level a (u • x) :=
  let ⟨_,k,v⟩ := hx; ⟨_,k,Pack.op_mem u v⟩

@[simp] theorem Tiny.zero : R.Tiny 0 := fun _ => Level.zero
theorem Tiny.neg (hx : R.Tiny x) : R.Tiny (-x) := fun a => (hx a).neg
theorem Tiny.add (hx : R.Tiny x) (hy : R.Tiny y) : R.Tiny (x+y) := fun a => (hx a).add (hy a)
theorem Tiny.sub (hx : R.Tiny x) (hy : R.Tiny y) : R.Tiny (x-y) := fun a => (hx a).sub (hy a)
theorem Tiny.op (hx : R.Tiny x) (u : Op G P) : R.Tiny (u • x) := fun a => (hx a).op u

@[simp] theorem Bdd.zero : R.Bdd 0 := Tiny.zero.bdd
theorem Bdd.neg (hx : R.Bdd x) : R.Bdd (-x) :=
  let ⟨_,k⟩ := hx; k.neg.bdd
theorem Bdd.add (hx : R.Bdd x) (hy : R.Bdd y) : R.Bdd (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ((ha.mono (le_max_left a b)).add (hb.mono (le_max_right a b))).bdd

theorem Bdd.sub (hx : R.Bdd x) (hy : R.Bdd y) : R.Bdd (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem Bdd.op (hx : R.Bdd x) (u : Op G P) : R.Bdd (u • x) :=
  let ⟨_,k⟩ := hx; (k.op u).bdd

/-- A variable log-radius below every level. -/
def Micro (s : G.I → ℝ) : Prop := ∀ a, ∀ᶠ i in G.F, s i ≤ a*i.T

theorem tiny_micro {s} (hs : Micro s) (hx : x ∈ (R.pack s).body) : R.Tiny x :=
  tiny_iff.mpr fun a => R.pack_mono (hs a) hx

theorem micro_nat {k : G.I → ℕ} (hk : Tendsto k G.F atTop) :
    Micro (fun i => -(k i : ℝ)*i.T) := by
  intro a
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hk).eventually
    (eventually_ge_atTop (-a))] with i hi
  exact mul_le_mul_of_nonneg_right (neg_le.mp hi) i.T_pos.le

theorem Tiny.micro (hx : R.Tiny x) : ∃ s, Micro s ∧ x ∈ (R.pack s).body := by
  obtain ⟨k,hk,h⟩ := Pack.diagonal (fun n => hx.mem (-n))
  exact ⟨_,micro_nat hk,h⟩

def subgroup (R : Region X) (a : ℝ) : AddSubgroup (Pre X) where
  carrier := {x | R.Level a x}
  zero_mem' := Level.zero
  neg_mem' := Level.neg
  add_mem' := Level.add

def bounded (R : Region X) : AddSubgroup (Pre X) where
  carrier := {x | R.Bdd x}
  zero_mem' := Bdd.zero
  neg_mem' := Bdd.neg
  add_mem' := Bdd.add

def infinitesimal (R : Region X) : AddSubgroup (Pre X) where
  carrier := {x | R.Tiny x}
  zero_mem' := Tiny.zero
  neg_mem' := Tiny.neg
  add_mem' := Tiny.add

/-! ### Region operations -/

def push (R : Region X) (f : Raw X Y) : Region Y :=
  ⟨fun i => (R i).push (f i)⟩

def pull (S : Region Y) (f : Raw X Y) : Region X :=
  ⟨fun i => (S i).pull (f i)⟩

instance : Top (Region X) := ⟨⟨fun _ => ⊤⟩⟩
instance : Bot (Region X) := ⟨⟨fun _ => ⊥⟩⟩
instance : Add (Region X) := ⟨fun R S => ⟨fun i => R i + S i⟩⟩
instance : Min (Region X) := ⟨fun R S => ⟨fun i => R i ⊓ S i⟩⟩

variable {f : Raw X Y} {S : Region X} {V : Region Y} {z : Pre Y}

@[simp] theorem push_apply (i) : R.push f i = (R i).push (f i) := rfl
@[simp] theorem pull_apply (i) : V.pull f i = (V i).pull (f i) := rfl
@[simp] theorem top_apply (i) : (⊤ : Region X) i = ⊤ := rfl
@[simp] theorem bot_apply (i) : (⊥ : Region X) i = ⊥ := rfl
@[simp] theorem add_apply (i) : (R+S) i = R i + S i := rfl
@[simp] theorem inf_apply (i) : (R⊓S) i = R i ⊓ S i := rfl

@[simp] theorem push_ball : (R.push f).ball a = (R.ball a).image f := rfl
@[simp] theorem pull_ball : (V.pull f).ball a = (V.ball a).preimage f := rfl
@[simp] theorem top_ball : (⊤ : Region X).ball a = ⊤ := rfl
@[simp] theorem bot_ball : (⊥ : Region X).ball a = 0 := rfl
@[simp] theorem add_ball_eq : (R+S).ball a = R.ball a + S.ball a := rfl
@[simp] theorem inf_ball : (R⊓S).ball a = R.ball a ⊓ S.ball a := rfl

@[simp] theorem pull_level : (V.pull f).Level a x ↔ V.Level a (f.run x) := by
  simp [Level]
@[simp] theorem pull_tiny : (V.pull f).Tiny x ↔ V.Tiny (f.run x) := by simp [Tiny]
@[simp] theorem pull_bdd : (V.pull f).Bdd x ↔ V.Bdd (f.run x) := by simp [Bdd]

@[simp] theorem push_level :
    (R.push f).Level a z ↔ ∃ x, R.Level a x ∧ f.run x = z := by
  simp only [Level,push_ball,Pack.image_body,Set.mem_image]
  exact ⟨fun ⟨b,h,x,k,e⟩ => ⟨x,⟨b,h,k⟩,e⟩,
    fun ⟨x,⟨b,h,k⟩,e⟩ => ⟨b,h,x,k,e⟩⟩

@[simp] theorem push_tiny :
    (R.push f).Tiny z ↔ ∃ x, R.Tiny x ∧ f.run x = z := by
  constructor
  · intro h
    obtain ⟨s,hs,h⟩ := h.micro
    change z ∈ ((R.pack s).image f).body at h
    rw [Pack.image_body] at h
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x,tiny_micro hs hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩ a
    exact push_level.mpr ⟨x,hx a,rfl⟩

@[simp] theorem top_tiny : (⊤ : Region X).Tiny x := tiny_iff.mpr fun _ => by simp
@[simp] theorem top_level : (⊤ : Region X).Level a x := top_tiny a
@[simp] theorem bot_level : (⊥ : Region X).Level a x ↔ x = 0 :=
  ⟨fun h => by simpa using h.mem, by rintro rfl; exact Level.zero⟩
@[simp] theorem bot_tiny : (⊥ : Region X).Tiny x ↔ x = 0 := by simp [Tiny]

@[simp] theorem inf_level : (R⊓S).Level a x ↔ R.Level a x ∧ S.Level a x := by
  simp only [Level,inf_ball,Pack.inf_body,Set.mem_inter_iff]
  constructor
  · exact fun ⟨b,h,r,s⟩ => ⟨⟨b,h,r⟩,⟨b,h,s⟩⟩
  · rintro ⟨⟨b,h,r⟩, c,k,s⟩
    exact ⟨max b c,max_lt h k, R.ball_mono (le_max_left ..) r,S.ball_mono (le_max_right ..) s⟩

@[simp] theorem inf_tiny : (R⊓S).Tiny x ↔ R.Tiny x ∧ S.Tiny x := by simp [Tiny,forall_and]

@[simp] theorem add_level : (R+S).Level a x ↔
    ∃ y z, R.Level a y ∧ S.Level a z ∧ y + z = x := by
  simp only [Level,add_ball_eq,Pack.add_body]
  constructor
  · rintro ⟨b,h,y,hy,z,hz,rfl⟩
    exact ⟨y,z,⟨b,h,hy⟩,⟨b,h,hz⟩,rfl⟩
  · rintro ⟨y,z,⟨b,h,r⟩,⟨c,k,s⟩,rfl⟩
    exact ⟨max b c,max_lt h k, y,R.ball_mono (le_max_left ..) r,z,S.ball_mono (le_max_right ..) s,rfl⟩

@[simp] theorem add_tiny : (R+S).Tiny x ↔
    ∃ y z, R.Tiny y ∧ S.Tiny z ∧ y + z = x := by
  constructor
  · intro h
    obtain ⟨s,hs,h⟩ := h.micro
    change x ∈ (R.pack s + S.pack s).body at h
    rw [Pack.add_body] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    exact ⟨u,v,tiny_micro hs hu,tiny_micro hs hv,rfl⟩
  · rintro ⟨u,v,hu,hv,rfl⟩ a
    exact add_level.mpr ⟨u,v,hu a,hv a,rfl⟩

end Region

variable {a : ℝ}

/-! ## Products -/

open Raw

theorem prod_ball (a) :
    (X.prod Y).std.ball a = (X.std.ball a).prod (Y.std.ball a) :=
  rfl

theorem prod_level {z : Pre (X.prod Y)} :
    (X.prod Y).std.Level a z ↔ X.std.Level a (p1.run z) ∧ Y.std.Level a (p2.run z) := by
  rw [← X.std.pull_level, ← Y.std.pull_level, ← Region.inf_level]
  rfl

theorem prod_tiny {z : Pre (X.prod Y)} :
    (X.prod Y).std.Tiny z ↔ X.std.Tiny (p1.run z) ∧ Y.std.Tiny (p2.run z) := by
  simp [Region.Tiny,prod_level,forall_and]

theorem prod_bdd {z : Pre (X.prod Y)} :
    (X.prod Y).std.Bdd z ↔ X.std.Bdd (p1.run z) ∧ Y.std.Bdd (p2.run z) := by
  simp only [Region.Bdd,prod_level]
  exact ⟨fun ⟨a,x,y⟩ => ⟨⟨a,x⟩,⟨a,y⟩⟩,
    fun ⟨⟨b,x⟩,⟨c,y⟩⟩ => ⟨max b c,x.mono (le_max_left ..),y.mono (le_max_right ..)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
