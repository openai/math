module

public import OAI.NumberTheory.Langlands.DG.SeqExhaust

/-!
# Rules for using the extension property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D T U : DGCat.{0}} {P : Diag seq R → Prop} {j : Enh R D}

section

variable {X Y : Diag seq D}

lemma send_strict (F : Strict D T) (u : X ⟶ Y) :
    Send F.enh u ↔ IsColim ((F.post seq).h.map u) := by
  unfold Send
  rw [Strict.enh_post, Strict.enh_h]

/-- A colimit preserved by a functor. -/
def GoodColim (F : Enh D T) (X : Diag seq D) : Prop :=
  ∃ Y, ∃ u : X ⟶ Y, IsColim u ∧ Send F u

lemma GoodColim.send {F : Enh D T} (h : GoodColim F X)
    {u : X ⟶ Y} (hu : IsColim u) : Send F u := by
  obtain ⟨_,_,a,b⟩ := h
  exact b.other a hu

lemma GoodColim.admits {F : Enh D T} (h : GoodColim F X) :
    ∃ Y, ∃ u : X ⟶ Y, IsColim u := by
  obtain ⟨_,_,a,_⟩ := h
  exact ⟨_,_,a⟩

lemma GoodColim.iso {F : Enh D T} (h : GoodColim F X)
    (e : X ≅ Y) : GoodColim F Y := by
  obtain ⟨_,u,a,b⟩ := h
  have eq : u ≫ 𝟙 _ = e.hom ≫ e.inv ≫ u := by simp
  refine ⟨_,_,a.square e (Iso.refl _) eq,?_⟩
  refine IsColim.square b ((F.post seq).h.mapIso e) (Iso.refl _) ?_
  rw [Iso.refl_hom, ← (F.post seq).h.map_id, Functor.mapIso_hom,
    ← Functor.map_comp, ← Functor.map_comp, eq]

end

lemma Realizes.iso {F G : Enh D T} (h : Realizes P j F) (e : F ≅ G) : Realizes P j G :=
  fun X x Y u c => Send.iso (h X x Y u c) e

lemma Realizes.post {G : Enh D T} (g : Realizes P j G) (v : Enh T U)
    (h : ∀ X, P X → GoodColim v (G.comp (j.comp X))) : Realizes P j (v.comp G) := by
  intro X x Y u c
  exact (send_comp ..).mpr ((h X x).send (g X x Y u c))

lemma Realizes.post₂ {G : Enh D T} (g : Realizes P j G) (v : Enh T U)
    {F : Enh R T} (e : G.comp j ≅ F)
    (h : ∀ X, P X → GoodColim v (F.comp X)) : Realizes P j (v.comp G) := by
  refine g.post v (fun X x => ?_)
  rw [← DGCat.Obj.comp_assoc]
  exact (h X x).iso ((X.pre T).h.mapIso e.symm)

section

variable {K : Shape} [Stable T]

lemma realizes_pointwise {G : Enh D (K ⤇ T)}
    (g : ∀ i, Realizes P j ((vert T i).enh.comp G)) : Realizes P j G := by
  intro X x Y u c
  apply isColim_pointwise
  exact fun i => (send_strict ..).mp ((send_comp ..).mp (g i X x Y u c))

lemma ScriptUP.pointwise (up : ScriptUP P j (K ⤇ T)) (F : Enh R (K ⤇ T))
    (a : ∀ i, Admits P ((vert T i).enh.comp F))
    (r : ∀ i, RespectsNull P j ((vert T i).enh.comp F)) :
    ∃ G : Enh D (K ⤇ T), (∀ i, Realizes P j ((vert T i).enh.comp G)) ∧
      Nonempty (G.comp j ≅ F) := by
  have k (X) (x : P X) : ∃ Z, ∃ u : F.comp X ⟶ Z,
      IsColim u ∧ ∀ i, Send (vert T i).enh u := by
    obtain ⟨Z,u,h⟩ := exists_colim_pointwise (X := F.comp X) (fun i => by
      rw [← Strict.enh_comp, ← DGCat.Obj.comp_assoc]; exact a i X x)
    exact ⟨Z,u,isColim_pointwise h,fun i => (send_strict ..).mpr (h i)⟩
  have h : Admits P F := by
    intro X x
    obtain ⟨_,_,c,_⟩ := k X x
    exact ⟨_,_,c⟩
  have n : RespectsNull P j F := by
    intro X x hx
    apply isNull_pointwise
    intro i
    rw [← Strict.enh_comp, ← DGCat.Obj.comp_assoc]
    exact r i X x hx
  obtain ⟨G,g,⟨e⟩⟩ := up.extend F h n
  refine ⟨G,fun i => g.post₂ _ e (fun X x => ?_),⟨e⟩⟩
  obtain ⟨_,_,c,t⟩ := k X x
  exact ⟨_,_,c,t i⟩

end

section

private lemma pull_iso {A B : Type*} [Category* A] [Category* B] (q : A ⥤ B)
    {S : A → Prop} (bij : ∀ X Y, S X → S Y → Function.Bijective (fun a : X ⟶ Y => q.map a))
    {X Y} (x : S X) (y : S Y) (e : q.obj X ≅ q.obj Y) :
    ∃ i : X ≅ Y, q.map i.hom = e.hom := by
  obtain ⟨a,ha⟩ := (bij X Y x y).2 e.hom
  obtain ⟨b,hb⟩ := (bij Y X y x).2 e.inv
  beta_reduce at ha hb
  refine ⟨⟨a,b,(bij X X x x).1 ?_,(bij Y Y y y).1 ?_⟩,ha⟩
  · beta_reduce
    rw [q.map_comp,ha,hb,Iso.hom_inv_id,q.map_id]
  · beta_reduce
    rw [q.map_comp,hb,ha,Iso.inv_hom_id,q.map_id]

lemma ScriptUP.lift_iso (up : ScriptUP P j T) {F G : Enh D T}
    (f : Realizes P j F) (g : Realizes P j G) (e : F.comp j ≅ G.comp j) :
    ∃ i : F ≅ G, (j.pre T).h.map i.hom = e.hom :=
  pull_iso _ up.bijective f g e

end

end OAI.NumberTheory.Langlands.DG.seq
