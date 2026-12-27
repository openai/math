module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.EpiMono

/-!
# Models of sensed objects

For working entirely in the sensing target(s). Given an object there, a
`Rig` is a source representative with a match. We work almost exclusively
with liftability predicates on sensed arrows, NOT actual lifts (which we'd
have to run through many comparison diagrams, and which in some contexts
would not even be unique since the functor need not be faithful in general).

* `u.Lift v f` for ordinary sensed arrow.
* `u.LIso v e` for sensed iso, both ways.
* `u.LSM v f` and `u.LSE v f` for lifting with split mono/epi data.
  These just say that `f` and some retraction/section lift. When
  endomorphisms are sensed faithfully, any lift is then split.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4

variable {P C : Type*} [Category* P] [Category* C]

structure Rig (F : P ⥤ C) (a : C) where
  rep : P
  iso : F.obj rep ≅ a

namespace Rig

variable {F : P ⥤ C} {a b c : C}

def taut (F : P ⥤ C) (X : P) : Rig F (F.obj X) :=
  ⟨X, .refl _⟩

def trans (u : Rig F a) (e : a ≅ b) : Rig F b :=
  ⟨u.rep, u.iso ≪≫ e⟩

def change (u : Rig F a) {X : P} (e : X ≅ u.rep) : Rig F a :=
  ⟨X, F.mapIso e ≪≫ u.iso⟩

variable (u : Rig F a) (v : Rig F b) (w : Rig F c)

def ap (f : u.rep ⟶ v.rep) : a ⟶ b :=
  u.iso.inv ≫ F.map f ≫ v.iso.hom

@[reassoc (attr := simp)]
lemma iso_ap (f : u.rep ⟶ v.rep) : u.iso.hom ≫ u.ap v f = F.map f ≫ v.iso.hom := by
  simp [ap]

@[simp] lemma ap_id : u.ap u (𝟙 u.rep) = 𝟙 a := by simp [ap]

@[reassoc]
lemma ap_comp (f : u.rep ⟶ v.rep) (g : v.rep ⟶ w.rep) :
    u.ap w (f ≫ g) = u.ap v f ≫ v.ap w g := by simp [ap]

def Lift (f : a ⟶ b) : Prop := ∃ g, u.ap v g = f

lemma lift_ap (f : u.rep ⟶ v.rep) : u.Lift v (u.ap v f) := ⟨f, rfl⟩

lemma lift_id : u.Lift u (𝟙 a) := ⟨𝟙 _, ap_id u⟩

lemma ap_eq_iff (f : u.rep ⟶ v.rep) (g : a ⟶ b) :
    u.ap v f = g ↔ F.map f ≫ v.iso.hom = u.iso.hom ≫ g := by
  rw [← iso_ap, cancel_epi]

lemma ap_injective_of (h : Function.Injective (F.map (X := u.rep) (Y := v.rep))) :
    Function.Injective (u.ap v) := fun _ _ e => h (by simpa [ap] using e)

lemma ap_injective [F.Faithful] : Function.Injective (u.ap v) :=
  u.ap_injective_of v F.map_injective

structure LIso (e : a ≅ b) : Prop where
  hom : u.Lift v e.hom
  inv : v.Lift u e.inv

lemma lIso_refl : u.LIso u (.refl _) := ⟨u.lift_id, u.lift_id⟩

lemma lIso_trans (e : a ≅ b) : u.LIso (u.trans e) e :=
  ⟨⟨𝟙 _, by simp [ap, trans]⟩, ⟨𝟙 _, by simp [ap, trans]⟩⟩

lemma lIso_change {X : P} (e : X ≅ u.rep) : (u.change e).LIso u (.refl a) :=
  ⟨⟨e.hom, (ap_eq_iff ..).2 (by simp [change])⟩,
    ⟨e.inv, (ap_eq_iff ..).2 (by simp [change])⟩⟩

structure LSM (f : a ⟶ b) : Prop where
  lift : u.Lift v f
  exists_ret : ∃ g, v.Lift u g ∧ f ≫ g = 𝟙 a

structure LSE (f : a ⟶ b) : Prop where
  lift : u.Lift v f
  exists_sec : ∃ g, v.Lift u g ∧ g ≫ f = 𝟙 b

lemma lsm_ap (f : u.rep ⟶ v.rep) [IsSplitMono f] : u.LSM v (u.ap v f) :=
  ⟨u.lift_ap v f, _, v.lift_ap u (retraction f), by rw [← ap_comp]; simp⟩

lemma lse_ap (f : u.rep ⟶ v.rep) [IsSplitEpi f] : u.LSE v (u.ap v f) :=
  ⟨u.lift_ap v f, _, v.lift_ap u (section_ f), by rw [← ap_comp]; simp⟩

variable {u v w} {f : a ⟶ b} {g : b ⟶ c}

lemma Lift.comp (hf : u.Lift v f) (hg : v.Lift w g) : u.Lift w (f ≫ g) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨_, ap_comp u v w f g⟩

lemma Lift.congr (hf : u.Lift v f) {f'} (h : f = f') : u.Lift v f' := h ▸ hf

def Lift.pick (hf : u.Lift v f) : u.rep ⟶ v.rep := hf.choose
@[simp] lemma Lift.ap_pick (hf : u.Lift v f) : u.ap v hf.pick = f := hf.choose_spec

lemma LIso.symm {e} (h : u.LIso v e) : v.LIso u e.symm := ⟨h.inv, h.hom⟩

lemma LIso.trans {e e'} (h : u.LIso v e) (h' : v.LIso w e') : u.LIso w (e ≪≫ e') :=
  ⟨h.hom.comp h'.hom, h'.inv.comp h.inv⟩

lemma LIso.lsm {e} (h : u.LIso v e) : u.LSM v e.hom :=
  ⟨h.hom, _, h.inv, e.hom_inv_id⟩

lemma LIso.lse {e} (h : u.LIso v e) : u.LSE v e.hom :=
  ⟨h.hom, _, h.inv, e.inv_hom_id⟩

lemma LSM.split (h : u.LSM v f) : IsSplitMono f :=
  let ⟨k, _, e⟩ := h.exists_ret
  IsSplitMono.mk' ⟨k, e⟩

lemma LSE.split (h : u.LSE v f) : IsSplitEpi f :=
  let ⟨k, _, e⟩ := h.exists_sec
  IsSplitEpi.mk' ⟨k, e⟩

lemma LSM.comp (hf : u.LSM v f) (hg : v.LSM w g) : u.LSM w (f ≫ g) := by
  obtain ⟨k, hk, ek⟩ := hf.exists_ret
  obtain ⟨l, hl, el⟩ := hg.exists_ret
  exact ⟨hf.lift.comp hg.lift, _, hl.comp hk, by simp [Category.assoc, reassoc_of% el, ek]⟩

lemma LSE.comp (hf : u.LSE v f) (hg : v.LSE w g) : u.LSE w (f ≫ g) := by
  obtain ⟨k, hk, ek⟩ := hf.exists_sec
  obtain ⟨l, hl, el⟩ := hg.exists_sec
  exact ⟨hf.lift.comp hg.lift, _, hl.comp hk, by simp [Category.assoc, reassoc_of% ek, el]⟩

lemma LSM.lift_of_comp (hg : v.LSM w g) (h : u.Lift w (f ≫ g)) : u.Lift v f := by
  obtain ⟨k, hk, e⟩ := hg.exists_ret
  simpa [Category.assoc, e] using h.comp hk

lemma LSE.lift_of_comp (hf : u.LSE v f) (h : u.Lift w (f ≫ g)) : v.Lift w g := by
  obtain ⟨k, hk, e⟩ := hf.exists_sec
  simpa [reassoc_of% e] using hk.comp h

lemma LSM.of_comp (h : u.LSM w (f ≫ g)) (hf : u.Lift v f) (hg : v.Lift w g) : u.LSM v f := by
  obtain ⟨k, hk, e⟩ := h.exists_ret
  exact ⟨hf, _, hg.comp hk, by simpa using e⟩

lemma LSE.of_comp (h : u.LSE w (f ≫ g)) (hf : u.Lift v f) (hg : v.Lift w g) : v.LSE w g := by
  obtain ⟨k, hk, e⟩ := h.exists_sec
  exact ⟨hg, _, hk.comp hf, by simpa using e⟩

lemma LSM.of_comp' (h : u.LSM w (f ≫ g)) (hg : v.LSM w g) : u.LSM v f :=
  h.of_comp (hg.lift_of_comp h.lift) hg.lift

lemma LSE.of_comp' (h : u.LSE w (f ≫ g)) (hf : u.LSE v f) : v.LSE w g :=
  h.of_comp hf.lift (hf.lift_of_comp h.lift)

lemma LSM.split_lift (hf : u.LSM v f) (inj : Function.Injective (u.ap u))
    {k : u.rep ⟶ v.rep} (hk : u.ap v k = f) : IsSplitMono k := by
  obtain ⟨_, ⟨l, rfl⟩, e⟩ := hf.exists_ret
  exact IsSplitMono.mk' ⟨l, inj (by rw [ap_id, ap_comp u v u, hk, e])⟩

lemma LSE.split_lift (hf : u.LSE v f) (inj : Function.Injective (v.ap v))
    {k : u.rep ⟶ v.rep} (hk : u.ap v k = f) : IsSplitEpi k := by
  obtain ⟨_, ⟨l, rfl⟩, e⟩ := hf.exists_sec
  exact IsSplitEpi.mk' ⟨l, inj (by rw [ap_id, ap_comp v u v, hk, e])⟩

lemma LIso.iso_lift {e} (h : u.LIso v e) (iu : Function.Injective (u.ap u))
    (iv : Function.Injective (v.ap v)) {k : u.rep ⟶ v.rep}
    (hk : u.ap v k = e.hom) : IsIso k := by
  have := h.lsm.split_lift iu hk
  have := h.lse.split_lift iv hk
  exact isIso_of_mono_of_isSplitEpi k

lemma LIso.of_iso {e} (q : u.rep ≅ v.rep)
    (h : u.ap v q.hom = Iso.hom e) : u.LIso v e :=
  ⟨⟨_, h⟩, q.inv, by rw [← cancel_epi e.hom, e.hom_inv_id, ← h, ← ap_comp]; simp⟩

section Additive

variable [Preadditive P] [Preadditive C] [F.Additive]

@[simp] lemma ap_zero : u.ap v 0 = 0 := by simp [ap]
@[simp] lemma ap_add (x y : u.rep ⟶ v.rep) : u.ap v (x+y) = u.ap v x + u.ap v y := by
  simp [ap, Preadditive.comp_add, Preadditive.add_comp]
@[simp] lemma ap_sub (x y : u.rep ⟶ v.rep) : u.ap v (x-y) = u.ap v x - u.ap v y := by
  simp [ap, Preadditive.comp_sub, Preadditive.sub_comp]

lemma lift_zero (u : Rig F a) (v : Rig F b) : u.Lift v 0 := ⟨0, ap_zero⟩
lemma Lift.add {g} (hf : u.Lift v f) (hg : u.Lift v g) : u.Lift v (f+g) :=
  ⟨hf.pick + hg.pick, by simp⟩
lemma Lift.sub {g} (hf : u.Lift v f) (hg : u.Lift v g) : u.Lift v (f-g) :=
  ⟨hf.pick - hg.pick, by simp⟩

end Additive


section replace
variable {u' : Rig F a} {v' : Rig F b}
    (hu : u.LIso u' (.refl _)) (hv : v.LIso v' (.refl _))

include hu hv in lemma Lift.replace (h : u.Lift v f) : u'.Lift v' f := by
  simpa using hu.inv.comp (h.comp hv.hom)

include hu hv in lemma LSM.replace (h : u.LSM v f) : u'.LSM v' f := by
  simpa using hu.symm.lsm.comp (h.comp hv.lsm)

include hu hv in lemma LSE.replace (h : u.LSE v f) : u'.LSE v' f := by
  simpa using hu.symm.lse.comp (h.comp hv.lse)

end replace

variable {Q D : Type*} [Category* Q] [Category* D]

section push
variable {F' : Q ⥤ D} {G : P ⥤ Q} {H : C ⥤ D}
    (sq : G ⋙ F' ≅ F ⋙ H)

def push (u : Rig F a) : Rig F' (H.obj a) where
  rep := G.obj u.rep
  iso := sq.app _ ≪≫ H.mapIso u.iso

lemma ap_push (x : u.rep ⟶ v.rep) :
    (u.push sq).ap (v.push sq) (G.map x) = H.map (u.ap v x) := by
  have h : F'.map (G.map x) ≫ sq.hom.app v.rep =
      sq.hom.app u.rep ≫ H.map (F.map x) := sq.hom.naturality x
  rw [ap_eq_iff]
  simp only [push, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  erw [← H.map_comp, iso_ap, H.map_comp, ← Category.assoc, h, Category.assoc]

lemma Lift.push (h : u.Lift v f) :
    (u.push sq).Lift (v.push sq) (H.map f) :=
  ⟨G.map h.pick, by rw [ap_push, h.ap_pick]⟩

lemma LIso.push {e} (h : u.LIso v e) :
    (u.push sq).LIso (v.push sq) (H.mapIso e) :=
  ⟨h.hom.push sq, h.inv.push sq⟩

lemma LSM.push (h : u.LSM v f) :
    (u.push sq).LSM (v.push sq) (H.map f) :=
  let ⟨_, hk, e⟩ := h.exists_ret
  ⟨h.lift.push sq, _, hk.push sq, by rw [← Functor.map_comp, e, H.map_id]⟩

lemma LSE.push (h : u.LSE v f) :
    (u.push sq).LSE (v.push sq) (H.map f) :=
  let ⟨_, hk, e⟩ := h.exists_sec
  ⟨h.lift.push sq, _, hk.push sq, by rw [← Functor.map_comp, e, H.map_id]⟩

end push

section Pre
variable {G : Q ⥤ P} {x : Rig (G ⋙ F) a} {y : Rig (G ⋙ F) b}

def post (x : Rig (G ⋙ F) a) : Rig F a :=
  ⟨G.obj x.rep, x.iso⟩

lemma Lift.post (h : x.Lift y f) : x.post.Lift y.post f :=
  ⟨G.map h.pick, h.ap_pick⟩

lemma lift_post_iff [G.Full] : x.post.Lift y.post f ↔ x.Lift y f := by
  refine ⟨?_, Lift.post⟩
  rintro ⟨k, rfl⟩
  obtain ⟨l, rfl⟩ := G.map_surjective k
  exact ⟨l, rfl⟩

lemma lIso_post_iff [G.Full] {e} : x.post.LIso y.post e ↔ x.LIso y e :=
  ⟨fun h => ⟨lift_post_iff.mp h.hom, lift_post_iff.mp h.inv⟩,
    fun h => ⟨h.hom.post, h.inv.post⟩⟩

lemma lsm_post_iff [G.Full] : x.post.LSM y.post f ↔ x.LSM y f := by
  constructor <;> rintro ⟨h,k,hk,e⟩
  · exact ⟨lift_post_iff.mp h, k, lift_post_iff.mp hk, e⟩
  · exact ⟨h.post,k,hk.post,e⟩

lemma lse_post_iff [G.Full] : x.post.LSE y.post f ↔ x.LSE y f := by
  constructor <;> rintro ⟨h,k,hk,e⟩
  · exact ⟨lift_post_iff.mp h, k, lift_post_iff.mp hk, e⟩
  · exact ⟨h.post,k,hk.post,e⟩

variable (u v) {X Y : Q}

def pre (e : G.obj X ≅ u.rep) : Rig (G ⋙ F) a :=
  ⟨X, (u.change e).iso⟩

lemma lIso_pre_post (e : G.obj X ≅ u.rep) :
    (u.pre e).post.LIso u (.refl _) := u.lIso_change e

end Pre

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
