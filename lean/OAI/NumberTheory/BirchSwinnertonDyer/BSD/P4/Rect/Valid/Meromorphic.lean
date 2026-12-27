module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid.Laurent
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# The meromorphic system of a valid frame

We form the systems as filtered unions in IP. The construction
has no rate parameter; the formulas for arrow action work for
*any* witnessing rate. This feature makes the uniform-rate reflection
and non-uniform-rate comparison arguments compatible.

* `gc`: sections under a cutoff, arbitrary poles.
* `g` also arbitrary cutoff.
* `gl`: expansion into the direct sum of Laurent systems.

Since the sections embed into Laurent sections (even at one puncture),
we use the embeddings for a short proof of functoriality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Wide SharedCat Filter
universe v
variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} {r : Rate p}
namespace Valid
variable (x : Valid X) {s t u : p.Plays}


attribute [local instance] IsFiltered.isConnected

def gc (s : p.Plays) (c : ℝ) : IP C :=
  colimit (x.highs s c ⋙ IP.const)

def highGc (s : p.Plays) (c) (a : PVec p) :
    IP.const.obj (X.high s c a) ⟶ x.gc s c :=
  colimit.ι (x.highs s c ⋙ IP.const) a

@[reassoc]
lemma highGc_inc (s) (c) {a b} (ab : a ≤ b) :
    IP.const.map (X.carry (le_refl s) c a c b) ≫ x.highGc s c b = x.highGc s c a :=
  colimit.w (x.highs s c ⋙ IP.const) (homOfLE ab)



def gcCocone (s) (c) : Cocone (x.highs s c ⋙ IP.const) :=
  colimit.cocone _

def gcColimit (s) (c) : IsColimit (x.gcCocone s c) :=
  colimit.isColimit _

variable {c d e : ℝ} {a b : PVec p}

section desc
variable {B : IP C} (f : ∀ a, IP.const.obj (X.high s c a) ⟶ B)
    (w : ∀ {a b}, a ≤ b → IP.const.map (X.carry le_rfl c a c b) ≫ f b = f a)
include w

def gcDesc : x.gc s c ⟶ B :=
  (x.gcColimit s c).desc {
    pt := B
    ι := {
      app := f
      naturality := fun _ _ i ↦ (w i.le).trans (Category.comp_id _).symm
    } }

@[reassoc]
lemma highGc_desc (a) : x.highGc s c a ≫ x.gcDesc f w = f a :=
  (x.gcColimit s c).fac _ _

end desc

lemma gc_ext {B} {f g : x.gc s c ⟶ B}
    (h : ∀ a, x.highGc s c a ≫ f = x.highGc s c a ≫ g) : f = g :=
  (x.gcColimit s c).hom_ext h

lemma gc_ext' {B} {f g : x.gc s c ⟶ B}
    (h : ∀ᶠ a in atTop, x.highGc s c a ≫ f = x.highGc s c a ≫ g) : f = g := by
  refine x.gc_ext fun a ↦ ?_
  obtain ⟨b,hb,ab⟩ := (h.and (eventually_ge_atTop a)).exists
  rw [← x.highGc_inc s c ab, Category.assoc, Category.assoc, hb]


variable (s c)

def gcL : x.gc s c ⟶ x.l.obj s :=
  x.gcDesc (x.highL s c) (x.highL_inc s c)

@[reassoc]
lemma highGc_gcL (a) :
    x.highGc s c a ≫ x.gcL s c = x.highL s c a :=
  x.highGc_desc _ _ _

instance highGc_mono (a) : Mono (x.highGc s c a) :=
  mono_of_mono_fac (x.highGc_gcL s c a)

lemma gc_mono_of {B} (f : x.gc s c ⟶ B) (h : ∀ a, Mono (x.highGc s c a ≫ f)) : Mono f :=
  (x.gcColimit s c).mono_of_mono_comp f h

instance gcL_mono : Mono (x.gcL s c) :=
  x.gc_mono_of s c _ fun a ↦ by rw [highGc_gcL]; infer_instance

lemma gcLv_mono (v) : Mono (x.gcL s c ≫ (x.lparts s).π v) :=
  x.gc_mono_of s c _ fun a ↦ by rw [highGc_gcL_assoc, highL_π]; infer_instance


variable {s c}

def gcMap (st : s ≤ t) (w : s.val.CanSwitch t.val c d) : x.gc s c ⟶ x.gc t d :=
  (ExactPair.cokernel (x.gcL t d)).lift (x.gcL s c ≫ x.l.map (homOfLE st)) (by
    apply x.gc_ext'
    filter_upwards [x.rate.eventually_high s c] with a ha
    obtain ⟨b,hb,pay⟩ :=
      ((x.rate.eventually_high t d).and (eventually_ge_atTop ((x.rate.fee s t).pay a))).exists
    rw [Category.assoc, x.highGc_gcL_assoc, x.highL_map_assoc x.spec ⟨st,w,ha,hb,pay⟩,
      ← x.highGc_gcL t d b, Category.assoc, cokernel.condition]
    simp)

@[reassoc]
lemma gcMap_gcL (st : s ≤ t) (w : s.val.CanSwitch t.val c d) :
    x.gcMap st w ≫ x.gcL t d = x.gcL s c ≫ x.l.map (homOfLE st) :=
  (ExactPair.cokernel _).lift_f _ _

@[reassoc]
lemma gcMap_gcL_same (w : s.val.CanSwitch s.val c d) :
    x.gcMap (le_refl s) w ≫ x.gcL s d = x.gcL s c := by
  rw [gcMap_gcL, show homOfLE (le_refl s) = 𝟙 _ from rfl, x.l.map_id, Category.comp_id]

@[reassoc]
lemma highGc_map (h : Strong X r) (j : r.Trip s t c a d b) :
    x.highGc s c a ≫ x.gcMap j.le j.cut =
    IP.const.map (X.carry j.le c a d b) ≫ x.highGc t d b := by
  rw [← cancel_mono (x.gcL t d), Category.assoc, Category.assoc,
    gcMap_gcL, highGc_gcL_assoc, highGc_gcL, x.highL_map h j]


lemma gcMap_id (s) (c) :
    x.gcMap (le_refl s) (Aster.canSwitch_same rfl (le_refl c)) = 𝟙 (x.gc s c) :=
  (cancel_mono (x.gcL s c)).1 (by rw [gcMap_gcL_same, Category.id_comp])

@[reassoc]
lemma gcMap_comp (st : s ≤ t) (tu : t ≤ u) (i : s.val.CanSwitch t.val c d)
    (j : t.val.CanSwitch u.val d e) (k : s.val.CanSwitch u.val c e) :
    x.gcMap st i ≫ x.gcMap tu j = x.gcMap (st.trans tu) k := by
  rw [← cancel_mono (x.gcL u e), Category.assoc, gcMap_gcL, gcMap_gcL_assoc,
    ← x.l.map_comp, gcMap_gcL]
  rfl

variable (s)

def cuts : ℝ ⥤ IP C where
  obj := x.gc s
  map f := x.gcMap le_rfl (Aster.canSwitch_same rfl f.le)
  map_id c := x.gcMap_id s c
  map_comp _ _ := (x.gcMap_comp ..).symm

def gObj : IP C := colimit (x.cuts s)

def gcIn (c) : x.gc s c ⟶ x.gObj s :=
  colimit.ι (x.cuts s) c

@[reassoc]
lemma gcIn_w (cd : c ≤ d) :
    x.gcMap le_rfl (Aster.canSwitch_same rfl cd) ≫ x.gcIn s d = x.gcIn s c :=
  colimit.w (x.cuts s) (homOfLE cd)

def gCocone : Cocone (x.cuts s) :=
  colimit.cocone _

def gColimit : IsColimit (x.gCocone s) :=
  colimit.isColimit _


section desc
variable {s} {B : IP C} (f : ∀ c, x.gc s c ⟶ B)
    (w : ∀ {c d} (cd : c ≤ d), x.gcMap le_rfl (Aster.canSwitch_same rfl cd) ≫ f d = f c)
include w

def gDesc : x.gObj s ⟶ B :=
  (x.gColimit s).desc {
    pt := B
    ι := {
      app := f
      naturality := fun _ _ i ↦ (w i.le).trans (Category.comp_id _).symm
    } }

@[reassoc]
lemma gcIn_desc (c) : x.gcIn s c ≫ x.gDesc f w = f c :=
  (x.gColimit s).fac _ _

end desc

lemma g_mono_of {B} (f : x.gObj s ⟶ B) (h : ∀ c, Mono (x.gcIn s c ≫ f)) :
    Mono f :=
  (x.gColimit s).mono_of_mono_comp f h

lemma g_ext {s} {B} {f g : x.gObj s ⟶ B}
    (h : ∀ c, x.gcIn s c ≫ f = x.gcIn s c ≫ g) : f = g :=
  (x.gColimit s).hom_ext h

def glApp : x.gObj s ⟶ x.l.obj s :=
  x.gDesc (x.gcL s) (fun _ ↦ x.gcMap_gcL_same _)

@[reassoc]
lemma gcIn_glApp (c) :
    x.gcIn s c ≫ x.glApp s = x.gcL s c :=
  x.gcIn_desc _ (fun _ ↦ x.gcMap_gcL_same _) _

instance gcIn_mono (c) : Mono (x.gcIn s c) :=
  mono_of_mono_fac (x.gcIn_glApp s c)

instance mono_glApp : Mono (x.glApp s) :=
  x.g_mono_of s _ fun c ↦ by rw [gcIn_glApp]; infer_instance


variable {s}

def gMap (f : s ⟶ t) : x.gObj s ⟶ x.gObj t :=
  (ExactPair.cokernel (x.glApp t)).lift (x.glApp s ≫ x.l.map f) (by
    apply x.g_ext
    intro c
    obtain ⟨d,w⟩ := (eventually_switch s t c).exists
    rw [Category.assoc,gcIn_glApp_assoc]
    have ft : f = homOfLE f.le := rfl
    rw [ft, ← x.gcMap_gcL_assoc f.le w, ← x.gcIn_glApp t d, Category.assoc,
      cokernel.condition]
    simp)

@[reassoc]
lemma gMap_glApp (f : s ⟶ t) :
    x.gMap f ≫ x.glApp t = x.glApp s ≫ x.l.map f :=
  (ExactPair.cokernel _).lift_f _ _

/-- Meromorphic stars. -/
@[instance_reducible]
def g : p.Plays ⥤ IP C where
  obj := x.gObj
  map f := x.gMap f
  map_id s := by
    rw [← cancel_mono (x.glApp s), gMap_glApp, x.l.map_id, Category.comp_id, Category.id_comp]
  map_comp {s t u} f d := by
    rw [← cancel_mono (x.glApp u), Category.assoc, gMap_glApp, gMap_glApp,
      gMap_glApp_assoc, x.l.map_comp]

/-- Expansion from meromorphic. -/
def gl : x.g ⟶ x.l where
  app := x.glApp
  naturality _ _ f := x.gMap_glApp f

def glv (v) : x.g ⟶ x.lv v :=
  x.gl ≫ x.lParts.π v


instance gl_app_mono (s) : Mono (x.gl.app s) :=
  x.mono_glApp s

instance gl_mono : Mono x.gl :=
  NatTrans.mono_of_mono_app _

instance glv_app_mono (v s) : Mono ((x.glv v).app s) :=
  x.g_mono_of s (x.glApp s ≫ (x.lparts s).π v) fun c ↦ by
    rw [gcIn_glApp_assoc]; exact x.gcLv_mono s c v

instance glv_mono (v) : Mono (x.glv v) :=
  NatTrans.mono_of_mono_app _

@[reassoc] lemma gcIn_gl (s c) :
    x.gcIn s c ≫ x.gl.app s = x.gcL s c :=
  x.gcIn_glApp ..

@[reassoc] lemma gcIn_map (st : s ≤ t) (w : s.val.CanSwitch t.val c d) :
    x.gcIn s c ≫ x.g.map (homOfLE st) = x.gcMap st w ≫ x.gcIn t d := by
  rw [← cancel_mono (x.gl.app t), Category.assoc, Category.assoc,
    x.gl.naturality, gcIn_gl_assoc, gcIn_gl, gcMap_gcL]

/-- Generator from any high-section vertex. -/
def highG (s c a) :
    IP.const.obj (X.high s c a) ⟶ x.g.obj s :=
  x.highGc s c a ≫ x.gcIn s c

instance highG_mono (s c a) : Mono (x.highG s c a) := by
  unfold highG; infer_instance

@[reassoc] lemma highG_gl (s c a) :
    x.highG s c a ≫ x.gl.app s = x.highL s c a := by
  unfold highG
  rw [Category.assoc,gcIn_gl,highGc_gcL]


@[reassoc] lemma highG_glv (s c a v) :
    x.highG s c a ≫ (x.glv v).app s = x.highLv s v c a := by
  unfold glv; rw [NatTrans.comp_app, highG_gl_assoc]; exact x.highL_π ..

@[reassoc] lemma highG_map (h : Strong X r) (j : r.Trip s t c a d b) :
    x.highG s c a ≫ x.g.map (homOfLE j.le) =
    IP.const.map (X.carry j.le c a d b) ≫ x.highG t d b := by
  unfold highG
  rw [Category.assoc, x.gcIn_map j.le j.cut, x.highGc_map_assoc h j]

@[reassoc] lemma highG_carry (h : Strong X r) (j : r.Trip s s c a d b) :
    IP.const.map (X.carry j.le c a d b) ≫ x.highG s d b = x.highG s c a := by
  rw [← x.highG_map h j, show homOfLE j.le = 𝟙 s from rfl, x.g.map_id, Category.comp_id]

@[reassoc] lemma highG_inc (s c) (ab : a ≤ b) :
    IP.const.map (X.carry le_rfl c a c b) ≫ x.highG s c b = x.highG s c a :=
  x.highGc_inc_assoc s c ab _

lemma highG_ext {B} {f g : x.g.obj s ⟶ B}
    (h : ∀ c a, x.highG s c a ≫ f = x.highG s c a ≫ g) : f = g :=
  x.g_ext fun c ↦ x.gc_ext fun a ↦ by
    simpa only [highG,Category.assoc] using h c a


lemma highG_ext' {B} {f g : x.g.obj s ⟶ B}
    (h : ∀ᶠ c in atTop, ∀ᶠ a in atTop, x.highG s c a ≫ f = x.highG s c a ≫ g) : f = g := by
  apply x.g_ext
  intro c
  obtain ⟨d,hd,cd⟩ := (h.and (eventually_ge_atTop c)).exists
  have e : x.gcIn s d ≫ f = x.gcIn s d ≫ g :=
    x.gc_ext' (by simpa only [highG,Category.assoc] using hd)
  rw [← x.gcIn_w s cd, Category.assoc, Category.assoc, e]


/-- It suffices to identify a proposed filtered presentation by
monicity and joint epicity. -/
@[no_expose]
def filteredCocone
    {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ IP C} (q : Cocone D)
    (hm : ∀ j, Mono (q.ι.app j))
    (he : ∀ {B} {f g : q.pt ⟶ B},
        (∀ j, q.ι.app j ≫ f = q.ι.app j ≫ g) → f = g) :
    IsColimit q := by
  have : IsIso ((colimit.isColimit D).desc q) := by
    rw [isIso_iff_mono_and_epi]
    refine ⟨(colimit.isColimit D).mono_of_mono_comp _ (fun j ↦ ?_), ⟨?_⟩⟩
    · rw [(colimit.isColimit D).leg_desc]
      exact hm j
    · intro _ f g e
      refine he fun j ↦ ?_
      erw [← (colimit.isColimit D).fac q j, Category.assoc, Category.assoc,e]
  exact (colimit.isColimit D).ofPointIso

section profile

variable (s) {J : Type} [SmallCategory J] (h : Strong X r) (c : J → ℝ) (a : J → PVec p)
    (trip : ∀ {i j}, (i ⟶ j) → r.Trip s s (c i) (a i) (c j) (a j))

include trip in
def profile : J ⥤ C where
  obj i := X.high s (c i) (a i)
  map _ := X.carry le_rfl ..
  map_id _ := h.carry_id ..
  map_comp f g := (h.carry_carry (trip f) (trip g) (trip (f ≫ g))).symm



def profileCocone : Cocone (profile s h c a trip ⋙ IP.const) where
  pt := x.g.obj s
  ι := {
    app i := x.highG s (c i) (a i)
    naturality _ _ f := (x.highG_carry h (trip f)).trans (Category.comp_id _).symm
  }

/-- Any increasing high profile cofinal in cutoff and pole
is a presentation of the meromorphic star. -/
def profileColimit [IsFiltered J]
    (cof : ∀ d b, ∃ i, d ≤ c i ∧ b ≤ a i) :
    IsColimit (x.profileCocone s h c a trip) :=
  filteredCocone _ (fun _ ↦ highG_mono ..) fun p ↦ by
    apply x.highG_ext'
    filter_upwards with d
    filter_upwards [r.eventually_high s d] with b hb
    obtain ⟨i,cd,ab⟩ := cof d b
    rw [← x.highG_carry h (hb.trip (trip (𝟙 i)).src cd ab), Category.assoc, Category.assoc]
    congr 1
    exact p i

end profile
end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
