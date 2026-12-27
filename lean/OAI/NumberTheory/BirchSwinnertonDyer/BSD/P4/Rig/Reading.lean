module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Rigged readings

For example, the arrows out of X may be a marker reading, and
a composite of some operation with another marker reading. We
ask: can we recover the latter from the former by an operation
which lifts between our riggings on the markers?
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig

open _root_.CategoryTheory CategoryTheory Limits

variable {C P : Type*} [Category* C] [Category* P] {F : P ⥤ C}
    {X X' A B D : C} {u : Rig F A} {v : Rig F B} {w : Rig F D}

/-- The second arrow can be read from the first via a lifted map.
For example, if g = q ≫ g', this says q extends between readings f,g'. -/
def Reads (u : Rig F A) (v : Rig F B) (f : X ⟶ A) (g : X ⟶ B) : Prop :=
  ∃ k, u.Lift v k ∧ f ≫ k = g

variable {f : X ⟶ A} {g : X ⟶ B}

lemma Lift.reads {m} (h : u.Lift v m) (f : X ⟶ A) : u.Reads v f (f ≫ m) :=
  ⟨_,h,rfl⟩

namespace Reads

lemma congr (h : u.Reads v f g) {f' g'} (hf : f = f') (hg : g = g') :
    u.Reads v f' g' :=
  hg ▸ hf ▸ h

lemma pre (h : u.Reads v f g) (l : X' ⟶ X) :
    u.Reads v (l ≫ f) (l ≫ g) :=
  let ⟨_,h,e⟩ := h
  ⟨_,h, by rw [Category.assoc, e]⟩

lemma trans {k} (h : u.Reads v f g) (h' : v.Reads w g k) :
    u.Reads w f k :=
  let ⟨_,h,e⟩ := h
  let ⟨_,h',e'⟩ := h'
  ⟨_,h.comp h',by rw [← Category.assoc, e, e']⟩

lemma post (h : u.Reads v f g) {m} (hm : v.Lift w m) :
    u.Reads w f (g ≫ m) :=
  h.trans (hm.reads g)

lemma lift (h : u.Reads v f g) {x : Rig F X} (hf : x.Lift u f) : x.Lift v g := by
  obtain ⟨_,h,rfl⟩ := h
  exact hf.comp h

lemma lsm (h : u.Reads v f g) {x : Rig F X} (hf : x.Lift u f)
    (hg : x.LSM v g) : x.LSM u f := by
  obtain ⟨_,h,rfl⟩ := h
  exact hg.of_comp hf h

lemma cancel {i} (h : u.Reads w f (g ≫ i)) (hi : v.LSM w i) : u.Reads v f g := by
  obtain ⟨s,hs,e⟩ := hi.exists_ret
  simpa [e] using h.post hs

lemma replace {u' : Rig F A} {v' : Rig F B} (h : u.Reads v f g)
    (hu : u.LIso u' (.refl _)) (hv : v.LIso v' (.refl _)) : u'.Reads v' f g :=
  let ⟨_,h,e⟩ := h
  ⟨_,h.replace hu hv,e⟩

lemma recover {q : X ⟶ X'} {g : X ⟶ B} {r : X' ⟶ D}
    (h : u.Reads w f (q ≫ r))
    {l} (hl : v.LSM w l) (e : g ≫ l = q ≫ r) :
    u.Reads v f g :=
  (h.congr rfl e.symm).cancel hl

lemma adjust [Preadditive P] [Preadditive C] [F.Additive]
    (h : u.Reads v f g)
    {s} (hs : v.LSE w s)
    {a} (ha : u.Lift w a)
    (e : f ≫ a = g ≫ s) :
    ∃ k, u.Lift v k ∧ f ≫ k = g ∧ k ≫ s = a := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨t,ht,et⟩ := hs.exists_sec
  refine ⟨_, ((ha.sub (hb.comp hs.lift)).comp ht).add hb, ?_, ?_⟩
  · rw [Preadditive.comp_add, ← Category.assoc, Preadditive.comp_sub, ← Category.assoc,
      h, e, sub_self, zero_comp, zero_add]
  · rw [Preadditive.add_comp, Category.assoc, et, Category.comp_id, sub_add_cancel]

lemma descend [Abelian C] {X' : C} {a : X' ⟶ X} {j : X ⟶ D}
    (h : u.Reads v f g)
    (epi : Epi f) (ses : IsSES a j)
    (z : a ≫ g = 0) {k} (hk : u.LSE w k) (e : f ≫ k = j) :
    w.Reads v j g := by
  obtain ⟨l,hl,el⟩ := h
  refine ⟨_, hk.lift_of_comp (hl.congr ?_), ses.g_desc _ z⟩
  rw [← cancel_epi f, ← Category.assoc, e, el, ses.g_desc]

lemma shorter [Abelian C] {Y Y' B' : C} {v' : Rig F B'}
    {a : X' ⟶ X} {b : Y' ⟶ Y} {q : X ⟶ Y} {r : Y ⟶ B}
    {j : X ⟶ D} {l : Y ⟶ B'}
    (h : u.Reads v f (q ≫ r))
    (epi : Epi f) (ses : IsSES a j) (z : b ≫ l = 0)
    (q' : X' ⟶ Y') (eq : a ≫ q = q' ≫ b)
    {k} (hk : u.LSE w k) (e : f ≫ k = j)
    {k'} (hk' : v.Lift v' k') (e' : r ≫ k' = l) :
    w.Reads v' j (q ≫ l) :=
  ((h.post hk').congr rfl (by rw [Category.assoc,e'])).descend epi ses
    (by rw [reassoc_of% eq, z, comp_zero]) hk e

end Reads

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig
