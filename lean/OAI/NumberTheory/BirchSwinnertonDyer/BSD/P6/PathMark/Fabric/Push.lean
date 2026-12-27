module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Pull

/-!
# Direct image

We use products of fibers as fibers, so actual fields on the preimage
are fields on the target and evaluation is literally defined on fibers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Y Z : QP ℚ} {F G H : Fabric X}

abbrev pushFiber (F : Fabric X) (p : X ⟶ Y) (y : Y.space.All) :=
  ∀ x : {x // p.hom.allApp x = y}, F.fiber x

/-- Flatten a raw field. -/
def unpack (F : Fabric X) (p : X ⟶ Y)
    (v : ∀ y, F.pushFiber p y) : F.Raw :=
  fun x ↦ v _ ⟨x,rfl⟩

variable {p : X ⟶ Y}

theorem push_ext {v w : ∀ y, F.pushFiber p y} {y}
    (h : ∀ x, p.hom.allApp x = y → F.unpack p v x = F.unpack p w x) : v y = w y := by
  funext z
  rcases z with ⟨x,hx⟩
  subst y
  exact h x rfl

theorem unpack_eq {v w : ∀ y, F.pushFiber p y} {x}
    (e : v (p.hom.allApp x) = w (p.hom.allApp x)) :
    F.unpack p v x = F.unpack p w x :=
  congrFun e ⟨x,rfl⟩

theorem unpack_zero {v : ∀ y, F.pushFiber p y} {x}
    (e : v (p.hom.allApp x) = 0) :
    F.unpack p v x = 0 := by unfold unpack; rw [e]; rfl

/-- Direct image; validity iff valid over a neighborhood. -/
@[instance_reducible] def push (F : Fabric X) (p : X ⟶ Y) : Fabric Y where
  fiber := F.pushFiber p
  Valid v y := ∀ᶠ z in 𝓝 y, ∀ x, p.hom.allApp x = z → F.Valid (F.unpack p v) x
  event h := h.eventually_nhds
  cong h e := by
    filter_upwards [h,e.eventually_nhds] with z hz hz'
    rintro x rfl
    apply F.cong (hz x rfl)
    exact ((p.hom.continuous_allApp.tendsto x).eventually hz').mono fun _ k ↦ unpack_eq k
  zero _ := .of_forall fun _ _ _ ↦ F.zero _
  add h k := (h.and k).mono fun _ ⟨a,b⟩ x e ↦ F.add (a x e) (b x e)
  smul ha h := by
    filter_upwards [ha.eventually,h] with z hz hz'
    rintro x rfl
    exact F.smul (hz.comp p.hom) (hz' x rfl)

theorem valid_push (F : Fabric X) (p : X ⟶ Y) (v) (y) :
    (F.push p).Valid v y ↔
      ∀ᶠ z in 𝓝 y, ∀ x, p.hom.allApp x = z → F.Valid (F.unpack p v) x := Iff.rfl

theorem unpack_valid {v x} (h : (F.push p).Valid v (p.hom.allApp x)) :
    F.Valid (F.unpack p v) x :=
  ((F.valid_push p _ _).mp h).self_of_nhds x rfl

/-- Bundle a raw field. -/
def wrap (F : Fabric X) (p : X ⟶ Y) (v : F.Raw) : (F.push p).Raw :=
  fun _ x ↦ v x

@[simp] theorem unpack_wrap (F : Fabric X) (p : X ⟶ Y) (v) :
    F.unpack p (F.wrap p v) = v := rfl

@[simp] theorem wrap_unpack (F : Fabric X) (p : X ⟶ Y) (v) :
    F.wrap p (F.unpack p v) = v :=
  funext fun _ ↦ push_ext (fun _ _ ↦ rfl)

@[simp] theorem unpack_add (F : Fabric X) (p : X ⟶ Y) (v w) :
    F.unpack p (v+w) = F.unpack p v + F.unpack p w := rfl

@[simp] theorem unpack_smul (F : Fabric X) (p : X ⟶ Y) (r : Y.space.All → ℂ) (v) :
    F.unpack p (r • v) = (r ∘ p.hom.allApp) • F.unpack p v := rfl

theorem push_zero {v : ∀ y, F.pushFiber p y} {y}
    (h : ∀ x, p.hom.allApp x = y → F.unpack p v x = 0) : v y = 0 :=
  push_ext (w := 0) h

def Hom.push (f : F ⟶ G) (p : X ⟶ Y) : F.push p ⟶ G.push p where
  atPt _ := {
    toFun := fun v x ↦ f.atPt _ (v x)
    map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
    map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
  }
  valid' h := ((F.valid_push p _ _).mp h).mono fun _ k x e ↦ f.valid (k x e)

def pushing (p : X ⟶ Y) : Fabric X ⥤ Fabric Y where
  obj F := F.push p
  map f := f.push p
  map_id _ := rfl
  map_comp _ _ := rfl

theorem unpack_act (f : F ⟶ G) (p : X ⟶ Y) (v) :
    G.unpack p ((f.push p).act v) = f.act (F.unpack p v) := rfl

def eval (F : Fabric X) (p : X ⟶ Y) : (F.push p).pull p ⟶ F :=
  pullOut p (fun x ↦ ⟨⟨fun v ↦ v ⟨x,rfl⟩,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩) (fun _ _ h ↦ unpack_valid h)

def counit (p : X ⟶ Y) : pushing p ⋙ pulling p ⟶ 𝟭 (Fabric X) where
  app F := F.eval p
  naturality _ _ _ := rfl

variable {f : F ⟶ G}

theorem Null.push (h : F.Null) (p : X ⟶ Y) : (F.push p).Null := by
  intro y v hv
  apply push_zero
  rintro x rfl
  exact h (unpack_valid hv)

theorem Thin.push (h : Thin f) (p : X ⟶ Y) : Thin (f.push p) := by
  intro y v hv he
  filter_upwards [(F.push p).event hv, he.eventually_nhds] with z hz hz'
  apply push_zero
  rintro x rfl
  refine (h (unpack_valid hz) ?_).self_of_nhds
  exact ((p.hom.continuous_allApp.tendsto x).eventually hz').mono fun _ k ↦
    unpack_zero (F := G) (p := p) (v := (f.push p).act v) k

theorem Clean.push (h : Clean f) (p : X ⟶ Y) : Clean (f.push p) := by
  refine ⟨h.1.push p,?_⟩
  intro y w hw
  obtain ⟨v,hv⟩ := h.lift (G.unpack p w)
  rw [valid_push] at hw
  exact ⟨F.wrap p v,
    hw.mono (fun _ k x e ↦ (hv x (k x e)).1),
    hw.mono fun _ k ↦ push_ext (fun x e ↦ (hv x (k x e)).2)⟩

/-- Locally generated over base. -/
def Relative (F : Fabric X) (p : X ⟶ Y) : Prop :=
  Thick (F.eval p)

theorem Relative.map (h : F.Relative p) (k : Thick f) : G.Relative p := by
  have := Thick.comp h k
  change Thick (((f.push p).pull p) ≫ G.eval p) at this
  exact this.of_comp

/-- Flattening comparison. -/
def collapse (F : Fabric X) (p : X ⟶ Y) (q : Y ⟶ Z) :
    (F.push p).push q ⟶ F.push (p ≫ q) where
  atPt _ := {
    toFun := fun v x ↦ v ⟨_,x.property⟩ ⟨x,rfl⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }
  valid' hv := ((valid_push _ _ _ _).mp hv).mono fun _ k x e ↦
    have a := unpack_valid (x := x) (k (p.hom.allApp x) e)
    a

theorem clean_collapse (F : Fabric X) (p : X ⟶ Y) (q : Y ⟶ Z) :
    Clean (F.collapse p q) := by
  constructor
  · intro z v _ he
    refine he.mono fun _ hz ↦ push_zero ?_
    rintro y rfl
    apply push_zero
    rintro x rfl
    have := unpack_zero (F := F) (p := p ≫ q) (v := (F.collapse p q).act v) (x := x) hz
    exact this
  · intro z v hv
    refine ⟨(F.push p).wrap q (F.wrap p (F.unpack (p ≫ q) v)),?_,.of_forall fun _ ↦
      push_ext (fun _ _ ↦ rfl)⟩
    rw [valid_push] at hv ⊢
    filter_upwards [hv.eventually_nhds] with t ht
    rintro y rfl
    exact ((q.hom.continuous_allApp.tendsto y).eventually ht).mono
      (fun _ k _ e ↦ k _ (congrArg q.hom.allApp e))

theorem Relative.comp {q : Y ⟶ Z} (h : F.Relative p) (k : (F.push p).Relative q) :
    F.Relative (p ≫ q) := by
  let T := (F.push p).push q
  let m : (T.pull q).pull p ⟶ T.pull (p ≫ q) :=
    ⟨fun _ ↦ .id, fun hv ↦ (nested_valid p q).mp hv⟩
  let n := m ≫ (F.collapse p q).pull (p ≫ q)
  apply Thick.of_comp (f := n)
  change Thick (((F.push p).eval q).pull p ≫ F.eval p)
  exact (Thick.pull k p).comp h

def atId (F : Fabric X) : F.push (𝟙 X) ⟶ F where
  atPt x := ⟨⟨fun v ↦ v ⟨x,rfl⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  valid' h := unpack_valid (p := 𝟙 X) h

theorem clean_atId (F : Fabric X) : Clean F.atId := by
  constructor
  · intro x v _ he
    refine he.mono fun y k ↦ push_zero ?_
    rintro z rfl; exact k
  · intro x v hv
    refine ⟨F.wrap (𝟙 X) v, ?_, .of_forall fun _ ↦ rfl⟩
    rw [valid_push]
    refine (F.event hv).mono fun y k ↦ ?_
    rintro z rfl; exact k

theorem relative_id (F : Fabric X) : F.Relative (𝟙 X) := by
  intro x v hv
  obtain ⟨w,hw,e⟩ := F.clean_atId.2 hv
  exact ⟨_,(F.push (𝟙 X)).valid_rebase (𝟙 X) hw,e⟩

/-- Projection formula. -/
theorem projection (F : Fabric X) (p : X ⟶ Y) (d : Scale Y) (v y) :
    ((F.push p).twist d).Valid v y ↔ ((F.twist (d.pull p)).push p).Valid v y := by
  rw [valid_twist,valid_push,valid_push]
  apply eventually_congr
  filter_upwards [(d.reg_frm y).eventually] with z hz
  refine forall_congr' fun x ↦ imp_congr_right ?_
  rintro rfl
  have h : (d.pull p).Reg (Scale.front p (d.frm y)).val x := AlgAt.comp p.hom hz
  exact (F.valid_twist_unit h).symm

theorem shift_valid (F : Fabric X) (p : X ⟶ Y) (a : Scale X) (d : Scale Y) (v y) :
    (((F.twist a).push p).twist d).Valid v y ↔
    ((F.twist (a * d.pull p)).push p).Valid v y := by
  rw [projection, valid_push, valid_push]
  exact eventually_congr (.of_forall fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ (F.valid_twist_mul ..).symm)

def shift (F : Fabric X) (p : X ⟶ Y) (a : Scale X) (d : Scale Y) :
    ((F.twist a).push p).twist d ⟶ (F.twist (a * d.pull p)).push p :=
  ⟨fun _ ↦ .id, fun h ↦ (shift_valid ..).mp h⟩

theorem clean_shift (F : Fabric X) (p : X ⟶ Y) (a : Scale X) (d : Scale Y) :
    Clean (F.shift p a d) :=
  ⟨fun _ _ _ h ↦ h, fun _ _ h ↦ ⟨_, (shift_valid ..).mpr h, .of_forall fun _ ↦ rfl⟩⟩

theorem relative_shift (a : Scale X) (d : Scale Y) (h : (F.twist a).Relative p) :
    (F.twist (a * d.pull p)).Relative p := by
  let E := F.twist a
  let T := E.push p
  let m : (T.pull p).twist (d.pull p) ⟶ (T.twist d).pull p :=
    ⟨fun _ ↦ .id, fun hv ↦ (T.valid_pull_twist ..).mpr hv⟩
  intro x v hv
  obtain ⟨w,hw,e⟩ := Thick.twist h (d.pull p) ((F.valid_twist_mul ..).mp hv)
  exact ⟨_, ((F.shift p a d).pull p).valid (m.valid hw),e⟩

/-- A successful twist for one object. -/
def Bright (F : Fabric X) (p : X ⟶ Y) (a : Scale X) : Prop :=
  ((F.twist a).push p).Co ∧ (F.twist a).Relative p

/-- Successful twist for exactness. -/
def Fluent (f : F ⟶ G) (g : G ⟶ H) (p : X ⟶ Y) (a : Scale X) : Prop :=
  Short ((f.twist a).push p) ((g.twist a).push p)

theorem Co.bright_id (h : F.Co) (a : Scale X) : F.Bright (𝟙 X) a :=
  ⟨(clean_atId _).co.mpr (h.twist a),relative_id _⟩

variable {g : G ⟶ H} {q : Y ⟶ Z} {a : Scale X} {d : Scale Y}

theorem Short.fluent_id (h : Short f g) (a : Scale X) : Fluent f g (𝟙 X) a :=
  (clean_short (clean_atId _) (clean_atId _) (clean_atId _) (by rfl) (by rfl)).mpr (h.twist a)

theorem Bright.comp (h : F.Bright p a)
    (k : ((F.twist a).push p).Bright q d) :
    F.Bright (p ≫ q) (a * d.pull p) := by
  have s := F.clean_shift p a d
  exact ⟨(clean_collapse ..).co.mp ((s.push q).co.mp k.1),
    (relative_shift a d h.2).comp (k.2.map s.2)⟩

theorem fluent_comp
    (k : Fluent ((f.twist a).push p) ((g.twist a).push p) q d) :
    Fluent f g (p ≫ q) (a * d.pull p) := by
  have z (T : Fabric X) := ((T.clean_shift p a d).push q).comp (clean_collapse ..)
  exact (clean_short (z F) (z G) (z H) (by rfl) (by rfl)).mp k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
