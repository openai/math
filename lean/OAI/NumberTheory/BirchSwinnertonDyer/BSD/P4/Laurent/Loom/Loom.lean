module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame

/-!
# Adding a core slot and replacing one side of a splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom
open Wide
open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open Category Limits Preadditive

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


section
variable (X : DSeq C) (p : X.ι → Prop) (A : C)

abbrev slot : DSeq C :=
  ⟨opt (X.restr p).toShape,
   Option.rec A (fun x => X.obj x.1)⟩

def cropMat : Mat X (slot X p A) :=
  .of fun i j => match i with
    | none => 0
    | some y => Mat.id X y.1 j

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma cropMat_level [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (X : DSeq C) (p : X.ι → Prop) (A : C) : (cropMat X p A).LevelId := by
  rintro (_|y) j
  · exact Or.inl rfl
  · by_cases h : y.1 = j
    · subst j; exact Or.inr ⟨rfl,rfl,Mat.id_self _⟩
    · exact Or.inl (Mat.id_ne h)

def crop : X ⟶ slot X p A :=
  ⟨_,(cropMat_level X p A).literal⟩

def padMat : Mat (slot X p A) X :=
  .of fun i j => match j with
    | none => 0
    | some x => Mat.id X i x.1

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma padMat_level [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    (X : DSeq C) (p : X.ι → Prop) (A : C) : (padMat X p A).LevelId := by
  rintro i (_|x)
  · exact Or.inl rfl
  · by_cases h : i = x.1
    · subst i; exact Or.inr ⟨rfl,rfl,Mat.id_self _⟩
    · exact Or.inl (Mat.id_ne h)

def pad : slot X p A ⟶ X :=
  ⟨_,(padMat_level X p A).literal⟩

variable {X A}

/-- Keep coordinates `p` and add a core coordinate. -/
def harvest (f : X ⟶ core A) : X ⟶ slot X p A :=
  crop .. + f ≫ (slot X p A).ιCore none

/-- Insert into coordinates `p`, and send the core via `f`. -/
def sow (f : core A ⟶ X) : slot X p A ⟶ X :=
  pad .. + (slot X p A).πCore none ≫ f

@[reassoc] lemma harvest_none (f : X ⟶ core A) :
    harvest p f ≫ (slot X p A).πCore none = f := by
  rw [harvest,add_comp,assoc,ιCore_πCore,comp_id]
  convert zero_add f using 2
  apply row_ext; intro; rw [comp_πCore_apply]; rfl

@[reassoc] lemma harvest_some (f : X ⟶ core A) (x) :
    harvest p f ≫ (slot X p A).πCore (some x) = X.πCore x.1 := by
  rw [harvest,add_comp,assoc,ιCore_πCore_ne (by simp),comp_zero,add_zero]
  apply row_ext; intro; rw [comp_πCore_apply]; rfl

@[reassoc] lemma sow_none (f : core A ⟶ X) :
    (slot X p A).ιCore none ≫ sow p f = f := by
  rw [sow,comp_add,ιCore_πCore_assoc]
  convert zero_add f using 2
  apply col_ext; intro; rw [ιCore_comp_apply]; rfl

@[reassoc] lemma sow_some (f : core A ⟶ X) (x) :
    (slot X p A).ιCore (some x) ≫ sow p f = X.ιCore x.1 := by
  rw [sow,comp_add,ιCore_πCore_ne_assoc (by simp),zero_comp,add_zero]
  apply col_ext; intro; rw [ιCore_comp_apply]; rfl

end

section Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
  {X : I → DSeq C} {A : I → C} (p : ∀ i, (X i).ι → Prop)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
private lemma obj_option [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {T : TameSys C} [T.Law] {I : Type}
    {J : I → Type} {v : (Σ i, Option (J i)) → ℝ}
    {B : (Σ i, Option (J i)) → C}
    (hn : T.GoodObj (fun i => v ⟨i, none⟩) (fun i => B ⟨i, none⟩))
    (hs : T.GoodObj (fun x : Σ i, J i => v ⟨x.1, some x.2⟩) (fun x => B ⟨x.1, some x.2⟩)) :
    T.GoodObj v B := by
  apply TameSys.GoodObj.glue (fun x => x.2 = none)
  · have e : (fun x : {x : Σ i, Option (J i) // x.2 = none} => x.1) =
        (fun x => ⟨x.1.1, none⟩) := funext fun x => by rw [←x.2]
    change T.GoodObj (v ∘ (fun x => Subtype.val x)) (B ∘ (fun x => Subtype.val x))
    rw [e]
    exact hn.reindex (fun x : {x : Σ i, Option (J i) // x.2 = none} => x.1.1)
  · let P := {x : Σ i, Option (J i) // x.2 ≠ none}
    choose y e using fun x : P => Option.ne_none_iff_exists'.mp x.2
    have g : (fun x : P => x.1) = (fun x => ⟨x.1.1, some (y x)⟩) :=
      funext fun x => by rw [←e]
    change T.GoodObj (v ∘ (fun x => Subtype.val x)) (B ∘ (fun x => Subtype.val x))
    rw [g]
    exact hs.reindex (fun x : P => ⟨_, y x⟩)

lemma tame_slot (hX : RTame T u X) (hA : T.GoodObj u A) :
    RTame T u (fun i => slot (X i) (p i) (A i)) where
  format := (hX.restr p).format.opt
  obj := by
    apply obj_option
    · exact hA.mono ((Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _)))
    · exact (hX.restr p).obj

lemma tame_harvest {f : ∀ i, X i ⟶ core (A i)} (hf : DSeq.Tame T u f) :
    DSeq.Tame T u (fun i => harvest (p i) (f i)) :=
  have h := tame_slot p hf.source (hf.target.get (fun _ => ()) (.const _ (0:ℤ)))
  .add (.level hf.source h (fun _ => cropMat_level _ _ _))
    (hf.comp (.ιCore h _ (.const _ (0:ℤ))))

lemma tame_sow {f : ∀ i, core (A i) ⟶ X i} (hf : DSeq.Tame T u f) :
    DSeq.Tame T u (fun i => sow (p i) (f i)) :=
  have h := tame_slot p hf.target (hf.source.get (fun _ => ()) (.const _ (0:ℤ)))
  .add (.level h hf.target (fun _ => padMat_level _ _ _))
    (.comp (.πCore h _ (.const _ (0:ℤ))) hf)

end Tame

/-- The finite middle, and its distinguished summand. -/
structure Hub (X : DSeq C) (r : ℤ) (A : C) where
  bound : 0 < r
  M : C
  put : core M ⟶ X
  get : X ⟶ core M
  put_get : put ≫ get = 𝟙 _
  get_put : get ≫ put = X.mask (X.mid (-r) r)
  i : A ⟶ M
  q : M ⟶ A
  iq : i ≫ q = 𝟙 _

namespace Hub
variable {X : DSeq C} {r : ℤ} {A : C} (H : Hub X r A) (P : Pack C)

attribute [reassoc] put_get get_put iq

def center : X ⟶ core A := H.get ≫ coreMap H.q

def ret : X ⟶ slot X (X.lt (-r)) A := harvest _ H.center

@[reassoc] lemma ret_some (x) : H.ret ≫ DSeq.πCore _ (some x) = X.πCore x.1 :=
  harvest_some ..

@[reassoc] lemma ret_none : H.ret ≫ DSeq.πCore _ none = H.center :=
  harvest_none ..

def rem : H.M ⟶ H.M := 𝟙 _ - H.q ≫ H.i

@[reassoc] lemma rem_q : H.rem ≫ H.q = 0 := by
  rw [rem,sub_comp,id_comp,assoc,H.iq,comp_id,sub_self]

lemma rem_idem : H.rem ≫ H.rem = H.rem := by
  change H.rem ≫ (𝟙 _ - _) = _
  rw [comp_sub,comp_id,H.rem_q_assoc,zero_comp,sub_zero]

abbrev Y : C := P.im H.rem H.rem_idem

def sec : slot X (X.ge r) (H.Y P) ⟶ X :=
  sow _ (coreMap (P.incl ..) ≫ H.put)

def raw : X ⟶ slot X (X.ge r) (H.Y P) :=
  harvest _ (H.get ≫ coreMap (P.proj ..))

@[reassoc] lemma sec_some (x) : DSeq.ιCore _ (some x) ≫ H.sec P = X.ιCore x.1 :=
  sow_some ..

@[reassoc] lemma sec_none :
    DSeq.ιCore _ none ≫ H.sec P = coreMap (P.incl H.rem _) ≫ H.put :=
  sow_none ..

@[reassoc] lemma raw_some (x) : H.raw P ≫ DSeq.πCore _ (some x) = X.πCore x.1 :=
  harvest_some ..

@[reassoc] lemma raw_none :
    H.raw P ≫ DSeq.πCore _ none = H.get ≫ coreMap (P.proj H.rem _) :=
  harvest_none ..

@[reassoc] lemma get_high {x} (h : X.ge r x) : X.ιCore x ≫ H.get = 0 := by
  rw [←comp_id H.get,←H.put_get,H.get_put_assoc,
      ιCore_mask_zero_assoc,zero_comp]
  exact fun m => m.2.not_ge h

lemma put_zero {x} (h : ¬ X.mid (-r) r x) : H.put ≫ X.πCore x = 0 := by
  rw [← id_comp H.put, ← H.put_get, assoc,assoc,H.get_put_assoc,mask_πCore_zero _ _ h, comp_zero]

@[reassoc] lemma sec_ret : H.sec P ≫ H.ret = 0 := by
  apply ιCore_ext
  rintro (_|x)
  · rw [sec_none_assoc,comp_zero]
    apply πCore_ext
    rintro (_|y)
    · have e : P.incl H.rem H.rem_idem ≫ H.q = 0 := by
        rw [←id_comp (P.incl ..), ←P.incl_proj,assoc,assoc,P.proj_incl_assoc,H.rem_q,comp_zero]
      rw [assoc,assoc,H.ret_none,center,H.put_get_assoc,coreMap_comp,e,coreMap_zero,zero_comp]
    · rw [assoc,assoc,H.ret_some,H.put_zero,comp_zero,zero_comp]
      exact fun m => y.2.not_ge m.1
  rw [sec_some_assoc,comp_zero]
  apply πCore_ext
  rintro (_|y)
  · rw [assoc,H.ret_none,center,H.get_high_assoc x.2,zero_comp,zero_comp]
  · rw [assoc,H.ret_some,ιCore_πCore_ne,zero_comp]
    intro e
    exact y.2.not_ge ((show -r ≤ r by have := H.bound; omega).trans (e ▸ x.2))

@[reassoc] lemma sec_raw : H.sec P ≫ H.raw P = 𝟙 _ := by
  apply ιCore_ext
  rintro (_|x)
  · rw [H.sec_none_assoc,comp_id]
    apply πCore_ext
    rintro (_|y)
    · rw [assoc,assoc,H.raw_none,H.put_get_assoc,coreMap_comp,P.incl_proj,coreMap_id,ιCore_πCore]
    · rw [assoc,assoc,H.raw_some,H.put_zero,comp_zero,ιCore_πCore_ne]
      · simp
      · exact fun m => m.2.not_ge y.2
  rw [H.sec_some_assoc,comp_id]
  apply πCore_ext
  rintro (_|y)
  · rw [assoc,H.raw_none,H.get_high_assoc x.2,zero_comp,ιCore_πCore_ne]
    simp
  · rw [assoc,H.raw_some]
    by_cases e : x = y
    · subst y; rw [ιCore_πCore,ιCore_πCore]
    · rw [ιCore_πCore_ne (fun h => e (Subtype.ext h)),ιCore_πCore_ne (by simpa)]

lemma detect_zero {D : DSeq C} (f : D ⟶ X) (hq : f ≫ H.ret = 0)
    (hp : f ≫ H.raw P = 0) : f = 0 := by
  have q : f ≫ H.get ≫ coreMap H.q = 0 := by
    rw [← show H.center = H.get ≫ coreMap H.q from rfl,←H.ret_none,←assoc,hq,zero_comp]
  have y : f ≫ H.get ≫ coreMap H.rem = 0 := by
    rw [←P.proj_incl H.rem H.rem_idem,← coreMap_comp,←assoc H.get,←H.raw_none]
    rw [assoc (H.raw P),← assoc, hp, zero_comp]
  rw [rem,coreMap_sub,coreMap_id,←coreMap_comp,comp_sub,comp_id,comp_sub,
      ←assoc H.get,← assoc _ _ (coreMap H.i),q,zero_comp,sub_zero] at y
  apply πCore_ext; intro x
  rw [zero_comp]
  rcases lt_or_ge (X.d x) (-r) with a|a
  · rw [←H.ret_some ⟨x,a⟩,←assoc,hq,zero_comp]
  rcases lt_or_ge (X.d x) r with b|b
  · rw [←mask_πCore (p:=X.mid (-r) r) (h:=⟨a,b⟩),←H.get_put, assoc, ←assoc,y,zero_comp]
  · rw [←H.raw_some P ⟨x,b⟩,←assoc,hp,zero_comp]

lemma detect {D : DSeq C} {f g : D ⟶ X} (hq : f ≫ H.ret = g ≫ H.ret)
    (hp : f ≫ H.raw P = g ≫ H.raw P) : f = g :=
  sub_eq_zero.mp (H.detect_zero P _ (by rw [sub_comp,hq,sub_self])
    (by rw [sub_comp,hp,sub_self]))

/-- Projection along the proposed global inclusion. -/
def projection (f : slot X (X.lt (-r)) A ⟶ X) :=
  (𝟙 _ - H.ret ≫ f) ≫ H.raw P

/-- Any section yields a Laurent splitting. -/
abbrev splitting (f : slot X (X.lt (-r)) A ⟶ X) (e : f ≫ H.ret = 𝟙 _) :
    Splitting f (H.projection P f) where
  r := H.ret
  s := H.sec P
  zero := by
    rw [projection,←assoc,comp_sub,comp_id,←assoc f,e,id_comp,sub_self,zero_comp]
  i_r := e
  s_p := by
    rw [projection,←assoc,comp_sub,comp_id,sec_ret_assoc,zero_comp,sub_zero,sec_raw]
  total := by
    apply H.detect P
    · rw [add_comp,id_comp,assoc,e,comp_id,assoc,sec_ret,comp_zero,add_zero]
    · rw [add_comp,id_comp,assoc _ (H.sec P),sec_raw,comp_id,projection,sub_comp,id_comp]
      abel

section Tame
variable {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
  {D : I → DSeq C} {B : I → C} {n : I → ℤ}

structure Sound (T : TameSys C) (u : I → ℝ) (J : ∀ i, Hub (D i) (n i) (B i)) : Prop where
  A : T.GoodObj u B
  put : DSeq.Tame T u (fun i => (J i).put)
  get : DSeq.Tame T u (fun i => (J i).get)
  i : T.GoodMap u (fun i => (J i).i)
  q : T.GoodMap u (fun i => (J i).q)

namespace Sound
variable {J : ∀ i, Hub (D i) (n i) (B i)} (h : Sound T u J)
include h

lemma middle : T.GoodObj u (fun i => (J i).M) :=
  h.put.source.get (fun _ => ()) (.const _ (0:ℤ))

lemma center : DSeq.Tame T u (fun i => (J i).center) :=
  h.get.comp (.coreMap h.middle h.A h.q)

lemma ret : DSeq.Tame T u (fun i => (J i).ret) := tame_harvest _ h.center

lemma rem : T.GoodMap u (fun i => (J i).rem) :=
  h.middle.id.sub (h.q.comp h.i)

variable [T.Packs P]

lemma y : T.GoodObj u (fun i => (J i).Y P) := TameSys.Packs.im _ h.middle h.rem

lemma sec : DSeq.Tame T u (fun i => (J i).sec P) :=
  tame_sow _ (.comp (.coreMap (h.y P) h.middle (TameSys.Packs.incl _ h.middle h.rem)) h.put)

lemma raw : DSeq.Tame T u (fun i => (J i).raw P) :=
  tame_harvest _ (h.get.comp (.coreMap h.middle (h.y P) (TameSys.Packs.proj _ h.middle h.rem)))

lemma projection {f : ∀ i, slot (D i) ((D i).lt (-(n i))) (B i) ⟶ D i} (hf : DSeq.Tame T u f) :
    DSeq.Tame T u (fun i => (J i).projection P (f i)) :=
  ((DSeq.Tame.id hf.target).sub (h.ret.comp hf)).comp (h.raw P)

end Sound
end Tame
end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Loom
