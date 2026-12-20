module
public import OAI.NumberTheory.BSD.AG.QC.Free

/-!
# Germs of raw sections

An auxiliary module for sheaf constructions. For a space map f : Y → X
and an arbitrary family B of would-be stalks on Y, `B.Cloud f x` is
all raw sections modulo agreement on some neighborhood above x.

One use of this module: to define a sheaf on a given family B, it's enough
to give at each y a linear map σ from B y to raw germs, such that every
stalk element is represented by some section s agreeing with σ (meaning,
near y, the germ of s equals σ applied to its value). This last condition
can be checked on generators.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology

structure Rack (X : Space) where
  stalk : Point X → Type 1
  [add : ∀ x, AddCommGroup (stalk x)]
  [instModule : ∀ x, Module (Germ x) (stalk x)]

variable {X Y : Space}

abbrev rack (M : Sh X) : Rack X := ⟨M.stalk⟩

namespace Rack
attribute [instance] add instModule

abbrev Raw (B : Rack Y) := ∀ y, B.stalk y

def null (B : Rack Y) (f : Hom Y X) (x : Point X) : AddSubgroup B.Raw where
  carrier := {s | ∀ᶠ y in above f x, s y = 0}
  zero_mem' := by simp
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact fun hs ht => (hs.and ht).mono fun _ h => by
      rw [Pi.add_apply, h.1, h.2, add_zero]
  neg_mem' := by simp

@[implicit_reducible] def Cloud (B : Rack Y) (f : Hom Y X) (x : Point X) : Type 1 :=
  B.Raw ⧸ B.null f x

variable {B : Rack Y} {f : Hom Y X} {x : Point X}

instance : AddCommGroup (B.Cloud f x) :=
  (inferInstance : AddCommGroup (B.Raw ⧸ B.null f x))

namespace Cloud

def mk (B : Rack Y) (f : Hom Y X) (x : Point X) : B.Raw →+ B.Cloud f x :=
  QuotientAddGroup.mk' _

theorem surj (c : B.Cloud f x) : ∃ s, mk B f x s = c :=
  QuotientAddGroup.mk'_surjective _ c

theorem eq {s t : B.Raw} :
    mk B f x s = mk B f x t ↔ ∀ᶠ y in above f x, s y = t y := by
  rw [← sub_eq_zero, ← map_sub, mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change (∀ᶠ y in above f x, s y - t y = 0) ↔ _
  simp only [sub_eq_zero]

instance : SMul (Germ x) (B.Cloud f x) where
  smul r c :=
    mk B f x fun y => Germ.mouth y (f.val (Germ.mouth_surj r).choose) • (surj c).choose y

theorem smul_mk {a : Val X} (ha : AG.RegAt x a) (s : B.Raw) :
    Germ.mouth x a • mk B f x s =
      mk B f x (fun y => Germ.mouth y (f.val a) • s y) := by
  let a' := (Germ.mouth_surj (Germ.mouth x a)).choose
  let t := (surj (mk B f x s)).choose
  obtain ⟨ha', e⟩ : AG.RegAt x a' ∧ Germ.mouth x a' = Germ.mouth x a :=
    (Germ.mouth_surj _).choose_spec
  have h : ∀ᶠ y in above f x, (f.val a') y.x = (f.val a) y.x :=
    (tendsto_above f x).eventually ((Germ.mouth_eq ha' ha).mp e)
  have ht : ∀ᶠ y in above f x, t y = s y :=
    eq.mp (surj _).choose_spec
  change mk B f x (fun y => Germ.mouth y (f.val a') • t y) = _
  apply eq.mpr
  filter_upwards [(tendsto_above f x).eventually (spread_above h), ht] with y hy ey
  rw [Germ.mouth_congr (hy.filter_mono (nhds_le_above _ _)), ey]

instance : Module (Germ x) (B.Cloud f x) where
  one_smul c := by
    obtain ⟨s, rfl⟩ := surj c
    rw [← Germ.mouth_one, smul_mk .one]
    simp
  zero_smul c := by
    obtain ⟨s, rfl⟩ := surj c
    rw [← Germ.mouth_zero, smul_mk .zero, ← map_zero (mk B f x)]
    apply eq.mpr
    simp
  smul_zero r := by
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    rw [← map_zero (mk B f x), smul_mk ha]
    apply eq.mpr
    simp
  smul_add r c d := by
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    obtain ⟨s, rfl⟩ := surj c
    obtain ⟨t, rfl⟩ := surj d
    rw [← map_add, smul_mk ha, smul_mk ha, smul_mk ha, ← map_add]
    apply eq.mpr
    simp [smul_add]

  mul_smul r t c := by
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    obtain ⟨b, hb, rfl⟩ := Germ.mouth_surj t
    obtain ⟨s, rfl⟩ := surj c
    rw [← Germ.mouth_mul ha hb, smul_mk (ha.mul hb), smul_mk hb, smul_mk ha]
    apply eq.mpr
    filter_upwards [(tendsto_above f x).eventually (ha.eventually.and hb.eventually)]
      with y hy
    rw [map_mul, Germ.mouth_mul hy.1.pull hy.2.pull, mul_smul]
  add_smul r t c := by
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    obtain ⟨b, hb, rfl⟩ := Germ.mouth_surj t
    obtain ⟨s, rfl⟩ := surj c
    rw [← Germ.mouth_add ha hb, smul_mk (ha.add hb), smul_mk ha, smul_mk hb, ← map_add]
    apply eq.mpr
    filter_upwards [(tendsto_above f x).eventually (ha.eventually.and hb.eventually)]
      with y hy
    rw [map_add, Germ.mouth_add hy.1.pull hy.2.pull, add_smul]
    rfl

end Cloud

/-! ### Splitting criterion -/

abbrev Fog (B : Rack X) (x) := B.Cloud (Hom.id X) x

def mist (B : Rack X) (x) : B.Raw →+ B.Fog x :=
  Cloud.mk _ _ _

section
variable {A : Rack X}

theorem mist_eq {s t : A.Raw} :
    A.mist x s = A.mist x t ↔ ∀ᶠ y in 𝓝 x, s y = t y := by
  rw [mist, Cloud.eq, show above (Hom.id X) x = 𝓝 x from comap_id]

theorem smul_mist {a : Val X} (ha : AG.RegAt x a) (s : A.Raw) :
    Germ.mouth x a • A.mist x s =
      A.mist x (fun y => Germ.mouth y a • s y) :=
  Cloud.smul_mk ha s

abbrev Splitting (A : Rack X) := ∀ x, A.stalk x →ₗ[Germ x] A.Fog x

def Honest (σ : Splitting A) (x : Point X) (s : A.Raw) : Prop :=
  ∀ᶠ y in 𝓝 x, σ y (s y) = A.mist y s

variable {σ : Splitting A}

theorem Honest.zero : Honest σ x 0 :=
  Eventually.of_forall fun _ => by rw [Pi.zero_apply, map_zero, map_zero]

theorem Honest.add {s t} (hs : Honest σ x s) (ht : Honest σ x t) : Honest σ x (s + t) := by
  unfold Honest at *
  filter_upwards [hs, ht] with y hs ht
  rw [Pi.add_apply, map_add, hs, ht, map_add]

theorem Honest.smul {s} (hs : Honest σ x s) {a : Val X} (ha : AG.RegAt x a) :
    Honest σ x (fun y => Germ.mouth y a • s y) := by
  unfold Honest at *
  filter_upwards [hs, ha.eventually] with y hs ha
  rw [map_smul, hs, smul_mist ha]

def represented (σ : Splitting A) (x) : Submodule (Germ x) (A.stalk x) where
  carrier := {v | ∃ s, Honest σ x s ∧ s x = v}
  zero_mem' := ⟨0, .zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩
    exact ⟨_, hs.add ht, rfl⟩
  smul_mem' := by
    rintro r _ ⟨_, hs, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    exact ⟨_, hs.smul ha, rfl⟩

@[implicit_reducible] def obj (σ : Splitting A) (h : ∀ x, represented σ x = ⊤) : Sh X where
  stalk := A.stalk
  RegAt := Honest σ
  zero := .zero
  add := Honest.add
  smul hs ha := hs.smul ha
  congr := by
    intro x s t hs e
    unfold Honest at *
    filter_upwards [hs, eventually_eventually_nhds.mpr e] with y hy he
    rw [← he.self_of_nhds, hy, mist_eq]
    exact he
  spread hs := eventually_eventually_nhds.mpr hs
  repr {x} v := show v ∈ represented σ x by rw [h]; trivial
  determines := by
    intro x s t hs ht e
    unfold Honest at *
    rw [← mist_eq, ← hs.self_of_nhds, ← ht.self_of_nhds, e]

end
end Rack

/-! ### Choosing representatives -/

def sectionOf (M : Sh X) (x) (v : M.stalk x) : M.Raw :=
  (M.repr v).choose

variable {M : Sh X} {x : Point X}

theorem sectionOf_reg (v : M.stalk x) : M.RegAt x (M.sectionOf x v) :=
  (M.repr v).choose_spec.1

@[simp] theorem sectionOf_eval (v : M.stalk x) : M.sectionOf x v x = v :=
  (M.repr v).choose_spec.2

theorem sectionOf_eq {s} (hs : M.RegAt x s) :
    ∀ᶠ y in 𝓝 x, M.sectionOf x (s x) y = s y :=
  (sectionOf_reg _).determines hs (sectionOf_eval _)

/-! ### Construction of pullback

The desired stalk is a base change. To define the splitting into raw
germs, first send source stalk elements to germs using representatives;
then extend by the universal property.
-/

namespace Pull
open Rack

@[implicit_reducible] def rack (M : Sh X) (f : Hom Y X) : Rack Y where
  stalk y := BC.Tensor (f.germ y) (M.stalk (f.point y))

def inc (M : Sh X) (f : Hom Y X) (y) :
    M.stalk (f.point y) →ₛₗ[f.germ y] (rack M f).stalk y :=
  BC.tensor _ _

theorem bc (M : Sh X) (f : Hom Y X) (y) : BC (inc M f y) :=
  BC.bc_tensor _ _

def act (M : Sh X) (f : Hom Y X) (s : M.Raw) : (rack M f).Raw :=
  fun y => inc M f y (s (f.point y))

def germ (M : Sh X) (f : Hom Y X) (y) (v : M.stalk (f.point y)) : (rack M f).Fog y :=
  (rack M f).mist y (act M f (M.sectionOf _ v))

theorem germ_spec {f : Hom Y X} {y s} (hs : M.RegAt (f.point y) s) :
    germ M f y (s (f.point y)) = (rack M f).mist y (act M f s) :=
  mist_eq.mpr (((f.continuous_point.tendsto y).eventually (sectionOf_eq hs)).mono
    fun z => congrArg (inc M f z))

def semi (M : Sh X) (f : Hom Y X) (y) :
    M.stalk (f.point y) →ₛₗ[f.germ y] (rack M f).Fog y where
  toFun := germ M f y
  map_add' v w := by
    obtain ⟨s, hs, rfl⟩ := M.repr v
    obtain ⟨t, ht, rfl⟩ := M.repr w
    rw [germ_spec hs, germ_spec ht, ← Pi.add_apply, germ_spec (hs.add ht), ← map_add]
    exact congrArg _ (funext fun z => (inc M f z).map_add _ _)
  map_smul' r v := by
    obtain ⟨s, hs, rfl⟩ := M.repr v
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    rw [germ_spec hs, f.germ_mouth y ha, smul_mist ha.pull]
    refine (germ_spec (hs.smul ha)).trans (mist_eq.mpr ?_)
    filter_upwards [(f.continuous_point.tendsto y).eventually ha.eventually] with z hz
    unfold act
    rw [LinearMap.map_smulₛₗ, f.germ_mouth z hz]

def splitting (M : Sh X) (f : Hom Y X) : Splitting (rack M f) :=
  fun y => ((bc M f y).lift_unique (semi M f y)).exists.choose

theorem honest {f : Hom Y X} {y s} (hs : M.RegAt (f.point y) s) :
    Honest (splitting M f) y (act M f s) :=
  ((f.continuous_point.tendsto y).eventually hs.spread).mono fun z hz =>
    (((bc M f z).lift_unique (semi M f z)).exists.choose_spec _).trans (germ_spec hz)

theorem rep (M : Sh X) (f : Hom Y X) (y) :
    represented (splitting M f) y = ⊤ := by
  apply top_unique
  rw [← (bc M f y).span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  obtain ⟨s, hs, rfl⟩ := M.repr v
  exact ⟨_, honest hs, rfl⟩

end Pull

/-- A chosen pullback. -/
def pull (M : Sh X) (f : Hom Y X) : Sh Y :=
  Rack.obj (Pull.splitting M f) (Pull.rep M f)

def toPull (M : Sh X) (f : Hom Y X) : Map f M (M.pull f) where
  app y := Pull.inc M f y
  map_add y := (Pull.inc M f y).map_add
  map_smul y := (Pull.inc M f y).map_smulₛₗ
  reg hs := Pull.honest hs

theorem isPull (M : Sh X) (f : Hom Y X) : (M.toPull f).IsPull :=
  Pull.bc M f

/-! ### Construction of pushforward -/

namespace Push
open Rack

def part (N : Sh Y) (f : Hom Y X) (x) : Submodule (Germ x) (N.rack.Cloud f x) where
  carrier := {c | ∃ t, (∀ᶠ y in above f x, N.RegAt y t) ∧ Cloud.mk _ _ _ t = c}
  zero_mem' := ⟨0, Eventually.of_forall (fun _ => N.zero), map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, (hs.and ht).mono (fun _ h => h.1.add h.2), map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨t, ht, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    refine ⟨_, ?_, (Cloud.smul_mk ha _).symm⟩
    filter_upwards [ht, (tendsto_above f x).eventually ha.eventually] with y hy ha
    exact hy.smul ha.pull

def Reg (N : Sh Y) (f : Hom Y X) (x : Point X) (s : ∀ z, part N f z) : Prop :=
  ∃ t, (∀ᶠ y in above f x, N.RegAt y t) ∧
    ∀ᶠ z in 𝓝 x, Cloud.mk _ _ _ t = (s z).val

theorem exists_section {N : Sh Y} {f : Hom Y X} {t}
    (h : ∀ᶠ y in above f x, N.RegAt y t) :
    ∃ s, Reg N f x s ∧ ∀ᶠ z in 𝓝 x, Cloud.mk _ _ _ t = (s z).val := by
  classical
  let s (z) : part N f z :=
    if h : Cloud.mk _ _ _ t ∈ part N f z then ⟨_, h⟩ else 0
  have e : ∀ᶠ z in 𝓝 x, Cloud.mk _ _ _ t = (s z).val :=
    (spread_above h).mono fun z hz => by
      dsimp only [s]
      rw [dite_eq_left (show Cloud.mk _ _ _ t ∈ part N f z from ⟨t, hz, rfl⟩)]
  exact ⟨s, ⟨t, h, e⟩, e⟩

end Push

open Rack

/-- A chosen pushforward. -/
def push (N : Sh Y) (f : Hom Y X) : Sh X where
  stalk x := Push.part N f x
  RegAt := Push.Reg N f
  congr := by
    rintro x s t ⟨u, hu, e⟩ h
    exact ⟨u, hu, (e.and h).mono fun _ k => k.1.trans (congrArg Subtype.val k.2)⟩
  spread := by
    rintro x s ⟨u, hu, e⟩
    filter_upwards [spread_above hu, eventually_eventually_nhds.mpr e] with _ h k
    exact ⟨u, h, k⟩
  zero := ⟨0, Eventually.of_forall (fun _ => N.zero), Eventually.of_forall fun _ => map_zero _⟩

  add := by
    rintro x s t ⟨u, hu, e⟩ ⟨v, hv, d⟩
    refine ⟨_, (hu.and hv).mono (fun _ k => k.1.add k.2), ?_⟩
    filter_upwards [e, d] with _ h k
    rw [map_add, h, k]
    rfl
  smul := by
    rintro x s a ⟨u, hu, e⟩ ha
    refine ⟨fun y => Germ.mouth y (f.val a) • u y, ?_, ?_⟩
    · filter_upwards [hu, (tendsto_above f x).eventually ha.eventually] with _ h k
      exact h.smul k.pull
    · filter_upwards [e, ha.eventually] with _ h k
      rw [← Cloud.smul_mk k, h]
      rfl
  repr := by
    intro x v
    obtain ⟨t, ht, e⟩ := v.property
    obtain ⟨s, hs, d⟩ := Push.exists_section ht
    exact ⟨s, hs, Subtype.ext (d.self_of_nhds.symm.trans e)⟩
  determines := by
    rintro x s t ⟨u, -, e⟩ ⟨v, -, d⟩ h
    have c := Cloud.eq.mp
      (e.self_of_nhds.trans ((congrArg Subtype.val h).trans d.self_of_nhds.symm))
    filter_upwards [e, d, spread_above c] with _ h k g
    exact Subtype.ext (h.symm.trans ((Cloud.eq.mpr g).trans k))

namespace Push

variable (N : Sh Y) (f : Hom Y X)

def evalRaw (y) (c : N.rack.Cloud f (f.point y)) : N.stalk y :=
  (Cloud.surj c).choose y

theorem evalRaw_mk (y) (t) :
    evalRaw N f y (Cloud.mk _ _ _ t) = t y :=
  ((Cloud.eq.mp (Cloud.surj _).choose_spec).filter_mono (nhds_le_above f y)).self_of_nhds

def eval (y) : N.rack.Cloud f (f.point y) →ₛₗ[f.germ y] N.stalk y where
  toFun := evalRaw N f y
  map_add' a b := by
    obtain ⟨s, rfl⟩ := Cloud.surj a
    obtain ⟨t, rfl⟩ := Cloud.surj b
    rw [← map_add, evalRaw_mk, evalRaw_mk, evalRaw_mk]
    rfl
  map_smul' r c := by
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    obtain ⟨t, rfl⟩ := Cloud.surj c
    rw [Cloud.smul_mk ha, evalRaw_mk, evalRaw_mk, f.germ_mouth y ha]

def app (y) (v : (N.push f).stalk (f.point y)) : N.stalk y :=
  eval N f y v.val

theorem app_eq {s : (N.push f).Raw} {t}
    (e : ∀ᶠ z in 𝓝 x, Cloud.mk _ _ _ t = (s z).val) :
    ∀ᶠ y in above f x, app N f y (s (f.point y)) = t y := by
  filter_upwards [(tendsto_above f x).eventually e] with y hy
  rw [app, ← hy]
  exact evalRaw_mk N f y t

end Push

def ofPush (N : Sh Y) (f : Hom Y X) : Map f (N.push f) N where
  app := Push.app N f
  map_add y _ _ := (Push.eval N f y).map_add _ _
  map_smul y _ _ := (Push.eval N f y).map_smulₛₗ _ _
  reg := by
    rintro y s ⟨t, ht, e⟩
    have h := (ht.filter_mono (nhds_le_above f y)).self_of_nhds
    exact h.congr (((Push.app_eq N f e).filter_mono (nhds_le_above f y)).mono fun _ => Eq.symm)

theorem isPush (N : Sh Y) (f : Hom Y X) : (N.ofPush f).IsPush := by
  constructor
  · rintro x s t ⟨u, -, e⟩ ⟨v, -, d⟩ h
    apply Subtype.ext
    rw [← e.self_of_nhds, ← d.self_of_nhds, Cloud.eq]
    filter_upwards [Push.app_eq N f e, Push.app_eq N f d, h] with _ h k g
    exact h.symm.trans (g.trans k)
  · intro x t ht
    obtain ⟨s, hs, e⟩ := Push.exists_section ht
    exact ⟨s, hs, Push.app_eq N f e⟩

-- Clients should rely on isPull / isPush, not the implementation.
attribute [irreducible] pull push toPull ofPush

end OAI.NumberTheory.BSD.AG.Sh
