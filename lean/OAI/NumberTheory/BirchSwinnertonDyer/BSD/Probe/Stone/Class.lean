module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.PreAb.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Info


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

universe u

namespace BSD.Probe.Stone

variable {P : Probe.{u}} (B : P.Stone)

@[instance_reducible] def labels (M : Type u) [AddCommGroup M] : P.PreAb where
  val U := B.L U M
  res := B.pull
  res_id := B.pull_id
  res_comp := B.pull_comp
  addGroup _ := inferInstance
  res_add := B.pull_add

namespace Privacy

variable {B} (q : B.Privacy) (M : Type u) [AddCommGroup M]

def readGroup (U) : AddSubgroup (B.L U M) where
  carrier := {x | q.read x}
  zero_mem' := q.read_zero
  add_mem' := read.add
  neg_mem' := read.neg

def kernel : (B.labels M).Kernel where
  sub := q.readGroup M
  res a _ h := read.pull h a
  quiet := q.read_quiet

def W : P.RAb := (q.kernel M).Quo

def project : PreAb.Hom (B.labels M) (q.W M).toPreAb := (q.kernel M).π

variable {M} {N N' : Type u} [AddCommGroup N] [AddCommGroup N']
variable {U V : P.C} {Y : P.RAb}

def cls : B.L U M →+ q.W M U :=
  (q.project M).appAdd U

theorem loc_cls (w : q.W M U) : Loc (fun a => ∃ x, q.cls x = (q.W M).res a w) :=
  (q.kernel M).isProjection_π.surj w

@[simp]
theorem res_cls (a : V ⟶ U) (x : B.L U M) :
    (q.W M).res a (q.cls x) = q.cls (B.pull a x) :=
  (q.project M).natural a x

@[simp]
theorem cls_eq_zero (x : B.L U M) :
    q.cls x = 0 ↔ q.read x :=
  ⟨fun h => q.read_local x ((q.kernel M).isProjection_π.reflects h),
    fun h => (q.kernel M).isProjection_π.kills h⟩

theorem cls_eq_cls (x y : B.L U M) :
    q.cls x = q.cls y ↔ q.read (x - y) := by
  rw [← q.cls_eq_zero, map_sub, sub_eq_zero]

@[simp]
theorem cls_const (a : M) : q.cls (U := U) (.const _ a) = 0 :=
  (q.cls_eq_zero _).mpr (q.read_const a)

section Desc

variable (f : ∀ U, B.L U M →+ Y U)
  (natural : ∀ ⦃U V⦄ (a : V ⟶ U) x, Y.res a (f U x) = f V (B.pull a x))
  (kills : ∀ ⦃U x⦄, q.read x → f U x = 0)

def desc : q.W M ⟶ Y :=
  (q.kernel M).desc
    { app := fun {_} => f _
      natural := fun a => natural a
      app_add := fun {_} => map_add (f _) }
    (fun _ _ hx => kills hx)

@[simp]
theorem desc_cls (x : B.L U M) :
    q.desc f natural kills (q.cls x) = f U x :=
  (q.kernel M).desc_π _ _ x

end Desc

theorem W_ext {f g : q.W M ⟶ Y}
    (h : ∀ ⦃U⦄ (x : B.L U M), f (q.cls x) = g (q.cls x)) : f = g :=
  (q.kernel M).ext h

def push (φ : M →+ N) : q.W M ⟶ q.W N :=
  q.desc (fun _ => q.cls.comp {
    toFun := fun x => x.map φ
    map_zero' := by ext; exact map_zero φ
    map_add' := by intros; ext; exact map_add φ _ _
  }) (fun _ _ a _ => q.res_cls a _) (fun _ _ hx => (q.cls_eq_zero _).mpr (hx.map φ))

@[simp]
theorem push_cls (φ : M →+ N) (x : B.L U M) :
    q.push φ (q.cls x) = q.cls (x.map φ) := by
  rw [push, desc_cls]
  rfl

@[simp]
theorem push_id : q.push (.id M) = 𝟙 _ :=
  q.W_ext fun _ x => q.push_cls _ x

theorem push_comp (ψ : N →+ N') (φ : M →+ N) :
    q.push (ψ.comp φ) = q.push φ ≫ q.push ψ :=
  q.W_ext fun _ _ => by rw [RAb.comp_apply, push_cls, push_cls, push_cls]; rfl

end Privacy

variable {q S T : B.Privacy}

def modulo (h : q ≤ S) (M : Type u) [AddCommGroup M] : q.W M ⟶ S.W M :=
  q.desc (fun _ => S.cls) (fun _ _ a => S.res_cls a)
    (fun _ _ hx => (S.cls_eq_zero _).mpr (hx.mono h))

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N]

@[simp]
theorem modulo_cls (h : q ≤ S) {U} (x : B.L U M) :
    B.modulo h M (q.cls x) = S.cls x :=
  q.desc_cls _ _ _ x

@[simp]
theorem modulo_refl : B.modulo (le_refl q) M = 𝟙 _ :=
  q.W_ext fun _ x => B.modulo_cls _ x

@[reassoc]
theorem modulo_modulo (h : q ≤ S) (k : S ≤ T) :
    B.modulo h M ≫ B.modulo k M = B.modulo (h.trans k) M :=
  q.W_ext fun _ _ => by simp

@[reassoc]
theorem push_modulo (h : q ≤ S) (φ : M →+ N) :
    q.push φ ≫ B.modulo h N = B.modulo h M ≫ S.push φ :=
  q.W_ext fun _ _ => by simp

instance (h : q ≤ S) : Epi (B.modulo h M) where
  left_cancellation f g hfg := S.W_ext fun _ x => by
    rw [← B.modulo_cls h x, ← RAb.comp_apply, hfg]; rfl

end BSD.Probe.Stone

end
end OAI.NumberTheory.BirchSwinnertonDyer
