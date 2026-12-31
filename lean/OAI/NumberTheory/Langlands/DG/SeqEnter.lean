module

public import OAI.NumberTheory.Langlands.DG.SeqStall

/-!
# Exhaustions and the constant section
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

open Filter

section

variable {R : DGCat.{0}} [Stable R] {C : Type*} [Category* C]
    (I : C ⥤ (seq ⤇ R).Obj) [I.Full] [I.Faithful]
    (J : R.Obj ⥤ C)
    (c : ∀ x, IsConst (I.obj (J.obj x)))
    (e : (J ⋙ I) ⋙ (vertZero R).h = 𝟭 _)

include c e

omit [I.Full] [I.Faithful] in
lemma enter_surj (x y : R.Obj) :
    Function.Surjective (fun f : x ⟶ y => (J ⋙ I).map f) := by
  refine (bijective_of_post (J ⋙ I) (vertZero R).h x y ?_
    ((c x).bij _)).2
  rw [e]
  exact bij_of_full_faithful (𝟭 _) x y

lemma enter_stopped (n : ℕ) (b : C) (s : Stops n (I.obj b)) :
    ∃ x, ∃ f : b ⟶ J.obj x, Tail (I.map f) ∧
      ∀ y (v : b ⟶ J.obj y), ∃ u, f ≫ J.map u = v := by
  let x := (I.obj b).ob n
  have k : (I.obj (J.obj x)).ob 0 = x := congrArg (fun G => G.obj x) e
  obtain ⟨a⟩ := (c x).iso_const' (eqToIso k)
  obtain ⟨p,_,h⟩ := s.cocone
  obtain ⟨f,hf⟩ := I.map_surjective (p ≫ a.inv)
  have g : IsColim (I.map f) :=
    h.square (Iso.refl _) a.symm (by rw [Iso.refl_hom,Category.id_comp,hf]; rfl)
  refine ⟨x,f,(eventually_ge_atTop n).mono (fun _ i => g.stopped s i),?_⟩
  intro y v
  obtain ⟨w,q⟩ := (g.universal _ (c y)).2 (I.map v)
  obtain ⟨u,rfl⟩ := enter_surj I J c e x y w
  exact ⟨u,I.map_injective (by rw [I.map_comp]; exact q)⟩

end

variable {R D A : DGCat.{0}}

lemma enter_diag [Stable R] (I : A.Obj ⥤ (seq ⤇ R).Obj) [I.Full] [I.Faithful]
    (J : Enh R A)
    (c : ∀ x, IsConst (I.obj (J.h.obj x)))
    (e : (J.h ⋙ I) ⋙ (vertZero R).h = 𝟭 _)
    (E : Diag seq A) (s : ∀ i, Stops i (I.obj (E.ob i))) :
    ∃ X : Diag seq R, ∃ u : E ⟶ J.comp X, ∀ i, Tail (I.map (atV u i)) := by
  choose Y f t h using fun i => enter_stopped I J.h c e i _ (s i)
  choose d k using fun i => h i (Y (i+1)) (E.step i ≫ f (i+1))
  obtain ⟨u,v⟩ := full E (J.comp (mk Y d)) f
    (fun i => by rw [DGCat.Obj.comp_step,mk_step]; exact (k i).symm)
  exact ⟨_,u,fun i => by rw [v]; exact t i⟩

lemma Tail.perform {S : Diag seq R → Prop} {x y : (Scripts S).Obj} {v : x ⟶ y}
    (t : Tail ((inputs S).h.map v)) (j : Enh R D) : Tail ((perform S j).h.map v) := by
  unfold seq.perform
  rw [DGCat.Obj.comp_h,Strict.enh_h]
  apply t.mono
  intro i h
  change IsIso (atV ((j.post seq).h.map ((inputs S).h.map v)) i)
  rw [atV_post_enh]
  exact j.h.map_isIso _

variable [Stable R] [Stable D] {S : Diag seq R → Prop} {j : Enh R D}

lemma ScriptCone.enter_stopped (b : ScriptCone S j) (a : Enter S) (E : Diag seq (Scripts S))
    (s : ∀ i, Stops i (E.ob i).val) :
    ∃ X : Diag seq R, ∃ u : E ⟶ a.raw.comp X, IsIso ((b.apex.post seq).h.map u) := by
  have := ((seq ⤇ R).ι_qff S).full
  have := ((seq ⤇ R).ι_qff S).faithful
  have e := congrArg DGCat.Obj.h a.value
  rw [DGCat.Obj.comp_h,DGCat.Obj.comp_h,Strict.enh_h,Strict.enh_h,
    DGCat.eta_h] at e
  obtain ⟨X,u,h⟩ := enter_diag (inputs S).h a.raw a.flat e E s
  exact ⟨X,u,isIso_of_atV _ (fun i => by
    rw [atV_post_enh]
    exact b.tail ((h i).perform j))⟩

end OAI.NumberTheory.Langlands.DG.seq
