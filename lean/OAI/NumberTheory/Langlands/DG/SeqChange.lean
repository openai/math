module

public import OAI.NumberTheory.Langlands.DG.SeqExtend
public import OAI.NumberTheory.Langlands.DG.Fibration

/-!
# Changing presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

section

variable {C D : TriCat} {F : C ⥤ D}

open scoped ZeroObject

variable [F.Full] [F.Faithful]

lemma reflect_ext (ex : TriCat.Exact F) {x y z : C}
    (t : D.ext (F.obj x) (F.obj y) (F.obj z)) : C.ext x y z := by
  obtain ⟨f,_,t⟩ := t
  obtain ⟨f,rfl⟩ := F.map_surjective f
  obtain ⟨_,_,s⟩ := C.cone f
  obtain ⟨e,_⟩ := (ex s).cone_iso t
  exact s.ext.of_iso (.refl _) (.refl _) (F.preimageIso e)

lemma stable_smaller (ex : TriCat.Exact F) {S Q : D → Prop}
    (s : D.Stable S) (surj : ∀ x, S x → ∃ y, F.obj y = x)
    (q : C.Stable (fun y => Q (F.obj y))) (sub : Q ≤ S) :
    D.Stable Q where
  zero := by
    obtain ⟨y,e⟩ := surj _ s.zero
    rw [← e]
    exact q.via_iso (F.preimageIso ((ex.isZero (isZero_zero _)).isoZero ≪≫ eqToIso e.symm)) q.zero
  left {x y z} t a b := by
    obtain ⟨_,rfl⟩ := surj _ (s.left t (sub _ a) (sub _ b))
    obtain ⟨_,rfl⟩ := surj y (sub _ a)
    obtain ⟨_,rfl⟩ := surj z (sub _ b)
    exact q.left (reflect_ext ex t) a b
  mid {x y z} t a b := by
    obtain ⟨_,rfl⟩ := surj _ (s.mid t (sub _ a) (sub _ b))
    obtain ⟨_,rfl⟩ := surj x (sub _ a)
    obtain ⟨_,rfl⟩ := surj z (sub _ b)
    exact q.mid (reflect_ext ex t) a b
  right {x y z} t a b := by
    obtain ⟨_,rfl⟩ := surj _ (s.right t (sub _ a) (sub _ b))
    obtain ⟨_,rfl⟩ := surj x (sub _ a)
    obtain ⟨_,rfl⟩ := surj y (sub _ b)
    exact q.right (reflect_ext ex t) a b

end

section

variable {B D : DGCat.{0}}

/-- Factor a diagram through a full subcategory. -/
lemma factor {K : Shape} (S : D.Obj → Prop) (X : Diag K D) (h : ∀ i, S (X.ob i)) :
    ∃ Y, (D.ι S).enh.comp Y = X := by
  obtain ⟨Y,e⟩ := Diag.factor_full S X h
  exact ⟨Y, ((D.ι S).enh_comp Y).trans e⟩

/-- A double diagram likewise factors. -/
lemma factor_pair {K L : Shape} (S : D.Obj → Prop) (X : Diag K (L ⤇ D))
    (h : ∀ i j, S ((X.ob i).ob j)) :
    ∃ Y, (((D.ι S).post L).post K).obj Y = X := by
  obtain ⟨U,e⟩ := Diag.factor_full S ((uncurry K L D).obj X) (fun i => h i.1 i.2)
  refine ⟨(curry K L _).obj U,?_⟩
  rw [← Strict.comp_obj, ← curry_post, Strict.comp_obj, e, ← Strict.comp_obj, curry_uncurry]
  rfl

lemma reflect_colim {i : Strict B D} (q : i.QFF)
    {X Y : Diag seq B} {w : X ⟶ Y} (h : IsColim ((i.post seq).h.map w)) :
    IsColim w := by
  have := q.full
  have := q.faithful
  have := (q.post seq).full
  have := (q.post seq).faithful
  constructor
  · intro n
    have : IsIso (((i.post seq).obj Y).step n) := h.isConst n
    rw [Strict.post_step] at this
    exact isIso_of_reflects_iso _ i.h
  · intro Z z
    exact (test_map_iff _ w (bij_of_full_faithful (i.post seq).h X Z)
      (bij_of_full_faithful _ Y Z)).mp (h.universal _ (z.post i))

end

private lemma lift_exists {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] (Good : ∀ {s t : D}, (s ⟶ t) → Prop)
    {x y : D} (u : x ⟶ y) (h : Good u) (a b : C)
    (ex : F.obj a = x) (ey : F.obj b = y) :
    ∃ v : a ⟶ b, Good (F.map v) := by
  subst x
  subst y
  obtain ⟨v,rfl⟩ := F.map_surjective u
  exact ⟨v,h⟩

lemma realizes_of_cone {R D T : DGCat.{0}} {P : Diag seq R → Prop}
    {j : Enh R D} (c : ScriptCone P j) (G : Enh D T)
    (h : ∀ x, Send G (atV c.u x)) :
    Realizes P j G := by
  let Good (Z : Diag seq D) := ∀ Y (v : Z ⟶ Y), IsColim v → Send G v
  have k (x : (Scripts P).Obj) : Good (j.comp x.1) := by
    rw [← perform_ob]
    exact fun _ _ hv => (h x).other (c.colim x) hv
  intro X p
  change Good (j.comp X)
  exact k ⟨X,p⟩

section

variable {R D B : DGCat.{0}} {P : Diag seq R → Prop}

lemma perform_comp (i : Enh B D) (j : Enh R B) :
    (i.post seq).comp (perform P j) = perform P (i.comp j) := by
  unfold perform
  rw [DGCat.Obj.comp_post, DGCat.Obj.comp_assoc]

lemma ScriptCone.pull_target {i : Strict B D} {j : Enh R B}
    (c : ScriptCone P (i.enh.comp j)) (q : i.QFF)
    (Y : Enh (Scripts P) (seq ⤇ B))
    (ey : (i.enh.post seq).comp Y = c.Y) :
    (∃ b : ScriptCone P j, i.enh.comp b.apex = c.apex) ∧ Realizes P j i.enh := by
  have := ((q.post seq).post (Scripts P).bar).full
  have ex := perform_comp (P := P) i.enh j
  rw [Strict.enh_post, Strict.enh_comp] at ex
  obtain ⟨w,h⟩ := lift_exists (((i.post seq).post (Scripts P).bar).h)
    (fun u => ∀ x, IsColim (atV u x)) c.u c.colim (perform P j) Y ex (by
      rw [Strict.enh_post, Strict.enh_comp] at ey; exact ey)
  have k (x) : IsColim ((i.post seq).h.map (atV w x)) := by
    rw [← atV_post]
    exact h x
  let b : ScriptCone P j := ⟨Y,w,fun x => reflect_colim q (k x)⟩
  refine ⟨⟨b,?_⟩,realizes_of_cone b i.enh (fun x => ?_)⟩
  · unfold apex
    rw [← ey, ← DGCat.Obj.comp_assoc (vertZero D).enh, vertZero_post, DGCat.Obj.comp_assoc]
  · change Send i.enh (atV w x)
    unfold Send
    rw [Strict.enh_post, Strict.enh_h]
    exact k x

variable {j : Enh R D} {Q : Diag seq B → Prop}

private lemma cone_of {X : Enh (Scripts P) (seq ⤇ D)}
    {Y : Enh (Scripts P) (seq ⤇ D)} (u : X ⟶ Y)
    (ex : X = perform P j) (h : ∀ x, IsColim (atV u x)) :
    ∃ c : ScriptCone P j, c.Y = Y := by
  subst X
  exact ⟨⟨Y,u,h⟩,rfl⟩

lemma ScriptCone.pull_perform (c : ScriptCone P j)
    (k : Enh (Scripts Q) (Scripts P)) (F : Enh B D)
    (e : (perform P j).comp k = perform Q F) :
    ∃ b : ScriptCone Q F, b.apex = c.apex.comp k := by
  obtain ⟨b,eb⟩ := cone_of ((k.pre (seq ⤇ D)).h.map c.u) e (fun x => by
    rw [atV_pre]; exact c.colim _)
  refine ⟨b,?_⟩
  unfold apex
  rw [eb, DGCat.Obj.comp_assoc]
  rfl

lemma ScriptCone.pull_source (c : ScriptCone P j)
    (i : Enh B R) (k : Enh (Scripts Q) (Scripts P))
    (e : (inputs P).enh.comp k = (i.post seq).comp (inputs Q).enh) :
    ∃ b : ScriptCone Q (j.comp i), b.apex = c.apex.comp k := by
  apply c.pull_perform
  unfold perform
  rw [DGCat.Obj.comp_assoc, e, DGCat.Obj.comp_post, DGCat.Obj.comp_assoc]

end

end OAI.NumberTheory.Langlands.DG.seq
