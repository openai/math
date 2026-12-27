module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv

/-!
# Squares descending rigged arrows

A square between sensing functors is called descending if
maps which lift after passing down the square lift already,
and similarly for complemented summands. This formulation
lets us separate the basic sensor descent argument from
restoring additional structure on the sensing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rig
open CategoryTheory SharedCat

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ C} {G : B ⥤ D} {p : A ⥤ B} {q : C ⥤ D}

structure Down (s : p ⋙ G ≅ F ⋙ q) : Prop where
  desc {X Y} {u : Rig F X} {v : Rig F Y} {f} :
    (u.push s).Lift (v.push s) (q.map f) → u.Lift v f
  mono {X Y} {u : Rig F Y} {i : X ⟶ Y} {k} :
    IsSplitMono i → (u.push s).Lift (u.push s) (k ≫ q.map i) →
    q.map i ≫ k = 𝟙 _ →
    ∃ (v : Rig F X) (g : v.rep ⟶ u.rep), IsSplitMono g ∧ v.ap u g = i
  epi {X Y} {u : Rig F X} {i : X ⟶ Y} {k} :
    IsSplitEpi i → (u.push s).Lift (u.push s) (q.map i ≫ k) →
    k ≫ q.map i = 𝟙 _ →
    ∃ (v : Rig F Y) (g : u.rep ⟶ v.rep), IsSplitEpi g ∧ u.ap v g = i

section split

variable {s : p ⋙ G ≅ F ⋙ q} (h : Down s)
    [p.Faithful] [G.Faithful] (hp : ReflectsGInv p)
    {X Y : C} {u : Rig F X} {v : Rig F Y} {f : X ⟶ Y}

include h hp

lemma Down.lsm (hf : (u.push s).LSM (v.push s) (q.map f)) : u.LSM v f := by
  obtain ⟨g,rfl⟩ := h.desc hf.lift
  have := hp.isSplitMono (hf.split_lift (ap_injective ..) (ap_push s g))
  exact lsm_ap ..

lemma Down.lse (hf : (u.push s).LSE (v.push s) (q.map f)) : u.LSE v f := by
  obtain ⟨g,rfl⟩ := h.desc hf.lift
  have := hp.isSplitEpi (hf.split_lift (ap_injective ..) (ap_push s g))
  exact lse_ap ..

end split

namespace Down

variable (s : p ⋙ G ≅ F ⋙ q)

def applyNear {x y : A} (g : p.obj x ⟶ p.obj y) :
    q.obj (F.obj x) ⟶ q.obj (F.obj y) :=
  (s.app x).inv ≫ G.map g ≫ (s.app y).hom

lemma applyNear_ap {X Y} {u : Rig F X} {v : Rig F Y} (g : p.obj u.rep ⟶ p.obj v.rep) :
    applyNear s g = q.map u.iso.hom ≫ (u.push s).ap (v.push s) g ≫ q.map v.iso.inv := by
  simp [applyNear, push, ap]

lemma of_apply
    (desc : ∀ {x y} (f : F.obj x ⟶ F.obj y) g,
      applyNear s g = q.map f → ∃ l, F.map l = f)
    (mono : ∀ {X y} (i : X ⟶ F.obj y) k, q.map i ≫ k = 𝟙 _ →
      ∀ g, applyNear s g = k ≫ q.map i →
      ∃ (x : A) (e : F.obj x ≅ X) (l : x ⟶ y), IsSplitMono l ∧ F.map l = e.hom ≫ i)
    (epi : ∀ {x Y} (i : F.obj x ⟶ Y) k, k ≫ q.map i = 𝟙 _ →
      ∀ g, applyNear s g = q.map i ≫ k →
      ∃ (y : A) (e : F.obj y ≅ Y) (l : x ⟶ y), IsSplitEpi l ∧ F.map l = i ≫ e.inv) :
    Down s where
  desc := by
    rintro X Y u v f ⟨g,h⟩
    obtain ⟨l,hl⟩ := desc (u.iso.hom ≫ f ≫ v.iso.inv) g
      ((applyNear_ap s (u := u) (v := v) g).trans (by rw [h]; simp))
    exact ⟨l, by simp [ap,hl]⟩
  mono := by
    rintro X Y u i k _ ⟨g,h⟩ e
    obtain ⟨x,z,l,hl,el⟩ := mono (i ≫ u.iso.inv) (q.map u.iso.hom ≫ k)
      (by simpa using e) g ((applyNear_ap s (u := u) (v := u) g).trans (by rw [h]; simp))
    exact ⟨⟨x,z⟩,l,hl, by simp [ap,el]⟩
  epi := by
    rintro X Y u i k _ ⟨g,h⟩ e
    obtain ⟨y,z,l,hl,el⟩ := epi (u.iso.hom ≫ i) (k ≫ q.map u.iso.inv)
      (by simpa using e) g ((applyNear_ap s (u := u) (v := u) g).trans (by rw [h]; simp))
    exact ⟨⟨y,z⟩,l,hl, by simp [ap,el]⟩

lemma sameMono (H : C ⥤ D) {X Y Z : C} (inj : Function.Injective (H.map (X := Z) (Y := Z)))
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsSplitMono i] [IsSplitMono j]
    (e : H.obj X ≅ H.obj Y) (h : e.hom ≫ H.map j = H.map i) :
    ∃ d : X ≅ Y, d.hom ≫ j = i := by
  have h' : e.inv ≫ H.map i = H.map j := by rw [← h, e.inv_hom_id_assoc]
  have hj : (j ≫ retraction i) ≫ i = j := by
    rw [← cancel_epi (retraction j)]
    apply inj
    simp only [Functor.map_comp, ← h']
    simp only [Category.assoc, ← H.map_comp, IsSplitMono.id]
    simp
  have hi : (i ≫ retraction j) ≫ j = i := by
    rw [← cancel_epi (retraction i)]
    apply inj
    simp only [Functor.map_comp, ← h]
    simp only [Category.assoc, ← H.map_comp, IsSplitMono.id]
    simp
  exact ⟨⟨_, _, by rw [← cancel_mono i, Category.assoc,hj,hi,Category.id_comp],
    by rw [← cancel_mono j, Category.assoc,hi,hj,Category.id_comp]⟩, hi⟩

lemma sameEpi (H : C ⥤ D) {X Y Z : C} (inj : Function.Injective (H.map (X := Z) (Y := Z)))
    (i : Z ⟶ X) (j : Z ⟶ Y) [IsSplitEpi i] [IsSplitEpi j]
    (e : H.obj X ≅ H.obj Y) (h : H.map i ≫ e.hom = H.map j) :
    ∃ d : X ≅ Y, i ≫ d.hom = j := by
  obtain ⟨d,hd⟩ := sameMono H.op (fun _ _ hh => congrArg Quiver.Hom.op
    (inj (congrArg Quiver.Hom.unop hh))) j.op i.op e.op (congrArg Quiver.Hom.op h)
  exact ⟨d.unop,congrArg Quiver.Hom.unop hd⟩

variable {E : Type*} [Category* E] {L : A ⥤ E} {H : E ⥤ C}
    (c : F ≅ L ⋙ H)

def along : p ⋙ G ≅ L ⋙ (H ⋙ q) :=
  s ≪≫ Functor.isoWhiskerRight c q

def over {X} (u : Rig L X) : Rig F (H.obj X) :=
  ⟨u.rep, c.app _ ≪≫ H.mapIso u.iso⟩

lemma push_eq {X} (u : Rig L X) :
    (over c u).push s = u.push (along s c) := by
  unfold push over
  congr 1
  ext
  simp [along]

lemma ap_over {X Y} (u : Rig L X) (v : Rig L Y) (f : u.rep ⟶ v.rep) :
    (over c u).ap (over c v) f = H.map (u.ap v f) := by
  simp [over,ap]

variable {s}

/-- Restore structure on the sensing side. It suffices that forgetting is
faithful on the rigged objects (not arbitrary objects). -/
lemma restore (h : Down s)
    (inj : ∀ {X Y}, Rig L X → Rig L Y → Function.Injective (H.map (X := X) (Y := Y))) :
    Down (along s c) where
  desc {X Y} {u} {v} {f} hf := by
    have h' : ((over c u).push s).Lift ((over c v).push s) (q.map (H.map f)) := by
      rw [push_eq, push_eq]; exact hf
    obtain ⟨g,hg⟩ := h.desc h'
    exact ⟨g, inj u v ((ap_over c u v g).symm.trans hg)⟩
  mono {X Y} {u} {i} {k} hi hk e := by
    have h' : ((over c u).push s).Lift ((over c u).push s) (k ≫ q.map (H.map i)) := by
      rw [push_eq]; exact hk
    obtain ⟨v,g,hg,eg⟩ := h.mono inferInstance h' e
    let f := L.map g ≫ u.iso.hom
    let d := (c.app v.rep).symm ≪≫ v.iso
    have hd : d.hom ≫ H.map i = H.map f := by
      unfold f d
      rw [← eg]
      simp [over,ap]
    obtain ⟨d,hd⟩ := sameMono H (inj u u) f i d hd
    refine ⟨⟨v.rep,d⟩,g,hg,(ap_eq_iff ..).mpr hd.symm⟩
  epi {X Y} {u} {i} {k} hi hk e := by
    have h' : ((over c u).push s).Lift ((over c u).push s) (q.map (H.map i) ≫ k) := by
      rw [push_eq]; exact hk
    obtain ⟨v,g,hg,eg⟩ := h.epi inferInstance h' e
    change u.rep ⟶ _ at g
    change IsSplitEpi g at hg
    let f := u.iso.inv ≫ L.map g
    let d := (c.app v.rep).symm ≪≫ v.iso
    have hd : H.map f ≫ d.hom = H.map i := by
      unfold f d
      rw [← eg]
      simp [over,ap]
      exact congrArg (H.map u.iso.inv ≫ ·) (c.inv.naturality_assoc g _)
    obtain ⟨d,hd⟩ := sameEpi H (inj u u) f i d hd
    exact ⟨⟨v.rep,d⟩,g,hg,(Category.assoc _ _ _).symm.trans hd⟩

end Down
end BSD.P4.Rig

namespace BSD.P4.Rig
open CategoryTheory

/-! Transport across a full span. To change sensing functor when a
representative is known to lie over the span. -/

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ C} {G : B ⥤ C} {p : D ⥤ A} {q : D ⥤ B}
    (s : q ⋙ G ≅ p ⋙ F)
    {X Y : C}

def advance (u : Rig (p ⋙ F) X) : Rig G X :=
  ⟨q.obj u.rep, s.app _ ≪≫ u.iso⟩

lemma ap_advance (u : Rig (p ⋙ F) X) (v : Rig (p ⋙ F) Y) (f : u.rep ⟶ v.rep) :
    (u.advance s).ap (v.advance s) (q.map f) = u.ap v f := by
  simp [advance, ap]
  exact (congrArg (s.inv.app _ ≫ ·) (s.hom.naturality_assoc f _)).trans (by simp)

/-- Passage to rigging one level up with the same lifting information. -/
def Above (u : Rig F X) (v : Rig G X) : Prop :=
  ∃ w : Rig (p ⋙ F) X, w.post.LIso u (.refl _) ∧ advance s w = v

lemma above (u : Rig (p ⋙ F) X) : u.post.Above s (u.advance s) :=
  ⟨_, lIso_refl _, rfl⟩

namespace Above

variable {s} [p.Full] [q.Full]
    {u : Rig F X} {a : Rig G X} {v : Rig F Y} {b : Rig G Y}
    (hu : u.Above s a) (hv : v.Above s b)

include hu hv

lemma lift {f} : u.Lift v f ↔ a.Lift b f := by
  obtain ⟨u',h,rfl⟩ := hu
  obtain ⟨v',k,rfl⟩ := hv
  refine (show u.Lift v f ↔ u'.post.Lift v'.post f from
    ⟨Lift.replace h.symm k.symm,Lift.replace h k⟩).trans ?_
  rw [lift_post_iff]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, ap_advance s u' v' x⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := q.map_surjective y
    exact ⟨_,(ap_advance s u' v' x).symm⟩

lemma lsm {f} : u.LSM v f ↔ a.LSM b f := by
  constructor <;> rintro ⟨h,k,hk,e⟩
  · exact ⟨(hu.lift hv).mp h, k, (hv.lift hu).mp hk,e⟩
  · exact ⟨(hu.lift hv).mpr h, k, (hv.lift hu).mpr hk,e⟩

lemma lse {f} : u.LSE v f ↔ a.LSE b f := by
  constructor <;> rintro ⟨h,k,hk,e⟩
  · exact ⟨(hu.lift hv).mp h, k, (hv.lift hu).mp hk,e⟩
  · exact ⟨(hu.lift hv).mpr h, k, (hv.lift hu).mpr hk,e⟩

lemma lIso {e} : u.LIso v e ↔ a.LIso b e :=
  ⟨fun h => ⟨(hu.lift hv).mp h.hom, (hv.lift hu).mp h.inv⟩,
   fun h => ⟨(hu.lift hv).mpr h.hom, (hv.lift hu).mpr h.inv⟩⟩

end Above

variable {u c d : Rig F X} {a : Rig G X}

lemma LIso.same_comp (h : u.LIso c (.refl _)) (k : c.LIso d (.refl _)) :
    u.LIso d (.refl _) := by simpa using h.trans k

lemma Above.replace {s : q ⋙ G ≅ p ⋙ F} (h : u.Above s a) (k : u.LIso c (.refl _)) :
    c.Above s a :=
  let ⟨_,h',e⟩ := h
  ⟨_,h'.same_comp k,e⟩

end BSD.P4.Rig

end OAI.NumberTheory.BirchSwinnertonDyer
