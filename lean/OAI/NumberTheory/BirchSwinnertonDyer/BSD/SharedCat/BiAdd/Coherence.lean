module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change

/-!
# Day comparisons and associativity

We lift `BiAdd.Compare` along `Obj.change`, and
`BiAdd.Assoc` to `day`. Proofs are direct, i.e. by expanding the
iterated evaluations in all components.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Functor
open BSD.P2

namespace BSD.SharedCat.BiAdd

universe h

namespace Ev

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F G : A ⥤+ B} {a a' b b' : A}

/-- Map in both arguments of evaluation. -/
def step (f : F ⟶ G) (x : a ⟶ a') : F.obj.obj a ⟶ G.obj.obj a' :=
  f.hom.app _ ≫ G.obj.map x

lemma step_id (F : A ⥤+ B) (x : a ⟶ a') :
    step (𝟙 F) x = F.obj.map x :=
  id_comp _

lemma step_identity (f : F ⟶ G) (a) :
    step f (𝟙 a) = f.hom.app a := by simp [step]

lemma step_square (f : F ⟶ G) (x : a ⟶ a') (y : b ⟶ b')
    (v : a ⟶ b) (w : a' ⟶ b')
    (h : x ≫ w = v ≫ y) :
    step f x ≫ G.obj.map w = F.obj.map v ≫ step f y := by
  rw [step, step, assoc, ← G.obj.map_comp, h, G.obj.map_comp, f.hom.naturality_assoc]


def isoOfComponents
    (e : ∀ x, F.obj.obj x ≅ G.obj.obj x)
    (h : ∀ {x y} (f : x ⟶ y), F.obj.map f ≫ (e y).hom = (e x).hom ≫ G.obj.map f) :
    F ≅ G :=
  ObjectProperty.isoMk _ (NatIso.ofComponents e h)

end Ev

open Ev

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

section
variable (μ : BiAdd P Q R) {T T' : TestAb R} {G G' : Obj Q}
  {p p' : P} {q q' : Q}

def view (G : Obj Q) (T : TestAb R) : TestAb P := (μ.observer G).obj T
def eye (T : TestAb R) (p : P) : TestAb Q := (μ.focus T).obj p

def vw (g : G ⟶ G') (t : T ⟶ T') : μ.view G T ⟶ μ.view G' T' :=
  (μ.observerFunctor.map g).app T ≫ (μ.observer G').map t

def ey (t : T ⟶ T') (u : p ⟶ p') : μ.eye T p ⟶ μ.eye T' p' :=
  (μ.focusFunctor.map t).app p ≫ (μ.focus T').map u

private lemma reduce {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F G : A ⥤+ B} (f : F ⟶ G) {a b c : A} (x : a ⟶ b) (y : b ⟶ c) (z : a ⟶ c)
    (h : x ≫ y = z) :
    (f.hom.app a ≫ G.obj.map x) ≫ G.obj.map y = step f z := by
  rw [assoc, ← G.obj.map_comp, h, step]

lemma step_day {F F' : Obj P} (f : F ⟶ F') (g : G ⟶ G') (t : T ⟶ T') :
    step (μ.day.map f g) t = step f (μ.vw g t) := by
  rw [step, day_map]
  exact reduce f ((μ.observerFunctor.map g).app T) ((μ.observer G').map t) _ rfl

lemma step_vw (g : G ⟶ G') (t : T ⟶ T') (u : p ⟶ p') :
    step (μ.vw g t) u = step g (μ.ey t u) :=
  reduce g ((μ.focusFunctor.map t).app p) ((μ.focus T').map u) _ rfl

lemma step_ey (t : T ⟶ T') (u : p ⟶ p') (v : q ⟶ q') :
    step (μ.ey t u) v = step t (μ.map u v) :=
  reduce t (μ.map u (𝟙 q)) (μ.map (𝟙 p') v) _ (by rw [comp_map, id_comp, comp_id])

lemma vw_id (G : Obj Q) (T : TestAb R) :
    μ.vw (𝟙 G) (𝟙 T) = 𝟙 _ := by simp [vw]; exact id_comp _

lemma ey_id (T : TestAb R) (p : P) :
    μ.ey (𝟙 T) (𝟙 p) = 𝟙 _ := by simp [ey]; exact id_comp _

end


lemma step_pre {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    (F : A ⥤ B) [F.Additive] {G G' : B ⥤+ C} (g : G ⟶ G') {a a'} (u : a ⟶ a') :
    step ((Additive.pre F).map g) u = step g (F.map u) := rfl


namespace Ev

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    {F F' G G' : A ⥤+ B}

/-- Compatibility with two isos. -/
def Sq {C : Type*} [Category* C] {x y x' y' : C}
    (e : x ≅ y) (e' : x' ≅ y') (f : x ⟶ x') (g : y ⟶ y') : Prop :=
  f ≫ e'.hom = e.hom ≫ g

lemma Sq.step (f : F ⟶ F') {a a' b b' : A}
    {e : a ≅ b} {e' : a' ≅ b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (h : Sq e e' u v) :
    Sq (F.obj.mapIso e) (F'.obj.mapIso e') (step f u) (step f v) :=
  step_square _ _ _ _ _ h

def mkIso
    (e : ∀ x, F.obj.obj x ≅ G.obj.obj x)
    (h : ∀ x y (w : x ⟶ y), Sq (e x) (e y) (step (𝟙 F) w) (step (𝟙 G) w)) : F ≅ G :=
  isoOfComponents e (by
    intro x y w
    specialize h x y w
    rw [step_id, step_id] at h
    exact h)

lemma mkIso_sq {e e' he he'} {f : F ⟶ F'} {g : G ⟶ G'}
    (h : ∀ a, Sq (e a) (e' a) (step f (𝟙 a)) (step g (𝟙 a))) :
    Sq (mkIso e he) (mkIso e' he') f g := by
  unfold Sq
  ext a
  specialize h a
  rw [step_identity, step_identity] at h
  exact h

end Ev


variable {P' Q' R' : Type*} [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

namespace Compare

variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
    {U : P ⥤ P'} {V : Q ⥤ Q'} {W : R ⥤ R'}
    [U.Additive] [V.Additive] [W.Additive] (e : Compare μ ν U V W)
    {p p' : P} {q q' : Q} {F F' : Obj P} {G G' : Obj Q} {T T' : TestAb R'}

open TestAb Obj

omit [U.Additive] in
lemma ey_step (u : p ⟶ p') (v : q ⟶ q') (t : T ⟶ T') :
    Sq (T.obj.mapIso (e.app p q)) (T'.obj.mapIso (e.app p' q'))
      (without_expected_type step ((restrict V).map (ν.ey t (U.map u))) v)
      (without_expected_type step (μ.ey ((restrict W).map t) u) v) := by
  rw [step_pre, step_ey, step_ey, step_pre]
  apply Sq.step
  exact e.naturality u v

def eyeIso (p : P) (T : TestAb R') :
    (restrict V).obj (ν.eye T (U.obj p)) ≅ μ.eye ((restrict W).obj T) p :=
  mkIso (fun q ↦ T.obj.mapIso (e.app p q)) (fun q q' v ↦ by
    have := e.ey_step (𝟙 p) v (𝟙 T)
    rw [U.map_id, ey_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ey_id] at this
    exact this)


omit [U.Additive] in
lemma eyeIso_sq (u : p ⟶ p') (t : T ⟶ T') :
    Sq (e.eyeIso p T) (e.eyeIso p' T')
      ((restrict V).map (ν.ey t (U.map u)))
      (μ.ey ((restrict W).map t) u) :=
  mkIso_sq (fun q ↦ e.ey_step u (𝟙 q) t)

lemma vw_step (u : p ⟶ p') (g : G ⟶ G') (t : T ⟶ T') :
    Sq (G.obj.mapIso (e.eyeIso p T)) (G'.obj.mapIso (e.eyeIso p' T'))
      (without_expected_type step ((restrict U).map (ν.vw ((change V).map g) t)) u)
      (without_expected_type step (μ.vw g ((restrict W).map t)) u) := by
  rw [step_pre, step_vw, step_vw]
  exact Sq.step g (e.eyeIso_sq u t)

def viewIso (G : Obj Q) (T : TestAb R') :
    (restrict U).obj (ν.view ((change V).obj G) T) ≅ μ.view G ((restrict W).obj T) :=
  mkIso (fun p ↦ G.obj.mapIso (e.eyeIso p T)) fun _ _ u ↦ by
    have := e.vw_step u (𝟙 G) (𝟙 T)
    rw [(change V).map_id, vw_id, (restrict U).map_id, (restrict W).map_id, vw_id] at this
    exact this

lemma viewIso_sq (g : G ⟶ G') (t : T ⟶ T') :
    Sq (e.viewIso G T) (e.viewIso G' T')
      ((restrict U).map (ν.vw ((change V).map g) t))
      (μ.vw g ((restrict W).map t)) :=
  mkIso_sq (fun p ↦ e.vw_step (𝟙 p) g t)


lemma day_step (f : F ⟶ F') (g : G ⟶ G') (t : T ⟶ T') :
    Sq (F.obj.mapIso (e.viewIso G T)) (F'.obj.mapIso (e.viewIso G' T'))
      (without_expected_type step (ν.day.map ((change U).map f) ((change V).map g)) t)
      (without_expected_type step ((change W).map (μ.day.map f g)) t) := by
  unfold change
  rw [step_day, step_pre (restrict W), step_day]
  exact Sq.step f (e.viewIso_sq g t)

/-- Day product commutes with compatible changes. -/
def day : Compare μ.day ν.day (change U) (change V) (change W) where
  app F G :=
    mkIso (fun T ↦ F.obj.mapIso (e.viewIso G T)) fun _ _ t ↦ by
      have := e.day_step (𝟙 F) (𝟙 G) t
      rw [(change U).map_id, (change V).map_id, ν.day.map_id, μ.day.map_id, (change W).map_id]
        at this
      exact this
  naturality f g := mkIso_sq (fun T ↦ e.day_step f g (𝟙 T))

/-- Compatibility of Day comparisons on represented observations. -/
@[reassoc]
lemma day_reps (p : P) (q : Q) :
    ν.day.map ((changeReps U).hom.app p) ((changeReps V).hom.app q) ≫
      (ν.dayReps.app (U.obj p) (V.obj q)).hom ≫ (reps R').map (e.app p q).hom =
    (e.day.app ((reps P).obj p) ((reps Q).obj q)).hom ≫
      (change W).map (μ.dayReps.app p q).hom ≫ (changeReps W).hom.app (μ.obj p q) := by
  have H : ν.day.map ((changeReps U).hom.app p) ((changeReps V).hom.app q) = 𝟙 _ :=
    ν.day.map_id ..
  rw [H]
  change 𝟙 _ ≫ 𝟙 _ ≫ (reps R').map (e.app p q).hom = (reps R').map (e.app p q).hom ≫ 𝟙 _ ≫ 𝟙 _
  simp

end Compare

namespace Assoc

variable {μ : BiAdd P Q P'} {ν : BiAdd Q R Q'}
    {ρ : BiAdd P' R R'} {σ : BiAdd P Q' R'}
    (e : Assoc μ ν ρ σ)
    {p p' : P} {q q' : Q} {r r' : R} {F F' : Obj P} {G G' : Obj Q} {H H' : Obj R}
    {T T' : TestAb R'}

lemma step₃ (u : p ⟶ p') (v : q ⟶ q') (w : r ⟶ r') (t : T ⟶ T') :
    Sq (T.obj.mapIso (e.app p q r)) (T'.obj.mapIso (e.app p' q' r'))
      (without_expected_type step (ρ.ey t (μ.map u v)) w)
      (without_expected_type step (ν.ey (σ.ey t u) v) w) := by
  rw [step_ey, step_ey, step_ey]
  apply Sq.step
  exact e.naturality ..

def iso₃ (p : P) (q : Q) (T : TestAb R') :
    ρ.eye T (μ.obj p q) ≅ ν.eye (σ.eye T p) q :=
  mkIso (fun r ↦ T.obj.mapIso (e.app p q r)) (fun _ _ w ↦ by
    have := e.step₃ (𝟙 p) (𝟙 q) w (𝟙 T)
    rw [μ.map_id, ey_id, ey_id, ey_id] at this
    exact this)


lemma sq₃ (u : p ⟶ p') (v : q ⟶ q') (t : T ⟶ T') :
    Sq (e.iso₃ p q T) (e.iso₃ p' q' T') (ρ.ey t (μ.map u v)) (ν.ey (σ.ey t u) v) :=
  mkIso_sq (fun r ↦ e.step₃ u v (𝟙 r) t)

lemma step₂ (u : p ⟶ p') (v : q ⟶ q') (h : H ⟶ H') (t : T ⟶ T') :
    Sq (H.obj.mapIso (e.iso₃ p q T)) (H'.obj.mapIso (e.iso₃ p' q' T'))
      (without_expected_type step (μ.ey (ρ.vw h t) u) v)
      (without_expected_type step (ν.vw h (σ.ey t u)) v) := by
  rw [step_ey, step_vw, step_vw]
  exact Sq.step h (e.sq₃ u v t)

def iso₂ (p : P) (H : Obj R) (T : TestAb R') :
    μ.eye (ρ.view H T) p ≅ ν.view H (σ.eye T p) :=
  mkIso (fun q ↦ H.obj.mapIso (e.iso₃ p q T)) (fun _ _ v ↦ by
    have := e.step₂ (𝟙 p) v (𝟙 H) (𝟙 T)
    rw [vw_id, ey_id, ey_id, vw_id] at this
    exact this)

lemma sq₂ (u : p ⟶ p') (h : H ⟶ H') (t : T ⟶ T') :
    Sq (e.iso₂ p H T) (e.iso₂ p' H' T')
      (μ.ey (ρ.vw h t) u) (ν.vw h (σ.ey t u)) :=
  mkIso_sq (fun q ↦ e.step₂ u (𝟙 q) h t)


lemma step₁ (u : p ⟶ p') (g : G ⟶ G') (h : H ⟶ H') (t : T ⟶ T') :
    Sq (G.obj.mapIso (e.iso₂ p H T)) (G'.obj.mapIso (e.iso₂ p' H' T'))
      (without_expected_type step (μ.vw g (ρ.vw h t)) u)
      (without_expected_type step (σ.vw (ν.day.map g h) t) u) := by
  rw [step_vw, step_vw, step_day]
  exact Sq.step g (e.sq₂ u h t)

def iso₁ (G : Obj Q) (H : Obj R) (T : TestAb R') :
    μ.view G (ρ.view H T) ≅ σ.view (ν.day.obj G H) T :=
  mkIso (fun p ↦ G.obj.mapIso (e.iso₂ p H T)) (fun _ _ u ↦ by
    have := e.step₁ u (𝟙 G) (𝟙 H) (𝟙 T)
    rw [vw_id, vw_id, ν.day.map_id, vw_id] at this
    exact this)

lemma sq₁ (g : G ⟶ G') (h : H ⟶ H') (t : T ⟶ T') :
    Sq (e.iso₁ G H T) (e.iso₁ G' H' T')
      (μ.vw g (ρ.vw h t)) (σ.vw (ν.day.map g h) t) :=
  mkIso_sq (fun p ↦ e.step₁ (𝟙 p) g h t)


lemma step₀ (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H') (t : T ⟶ T') :
    Sq (F.obj.mapIso (e.iso₁ G H T)) (F'.obj.mapIso (e.iso₁ G' H' T'))
      (without_expected_type step (ρ.day.map (μ.day.map f g) h) t)
      (without_expected_type step (σ.day.map f (ν.day.map g h)) t) := by
  rw [step_day, step_day, step_day]
  exact Sq.step f (e.sq₁ g h t)

/-- Associativity for nested products. -/
def day : Assoc μ.day ν.day ρ.day σ.day where
  app F G H := mkIso (fun T ↦ F.obj.mapIso (e.iso₁ G H T)) (fun _ _ t ↦ by
    have := e.step₀ (𝟙 F) (𝟙 G) (𝟙 H) t
    rw [μ.day.map_id, ρ.day.map_id, ν.day.map_id, σ.day.map_id] at this
    exact this)
  naturality f g h := mkIso_sq (fun T ↦ e.step₀ f g h (𝟙 T))


@[reassoc]
lemma day_reps (p : P) (q : Q) (r : R) :
    (e.day.app ((reps P).obj p) ((reps Q).obj q) ((reps R).obj r)).hom ≫
        σ.day.map (𝟙 _) (ν.dayReps.app q r).hom ≫
        (σ.dayReps.app p (ν.obj q r)).hom =
      ρ.day.map (μ.dayReps.app p q).hom (𝟙 _) ≫
        (ρ.dayReps.app (μ.obj p q) r).hom ≫
        (reps R').map (e.app p q r).hom := by
  have hx : σ.day.map (𝟙 ((reps P).obj p)) (ν.dayReps.app q r).hom = 𝟙 _ :=
    σ.day.map_id ..
  have hy : ρ.day.map (μ.dayReps.app p q).hom (𝟙 ((reps R).obj r)) = 𝟙 _ :=
    ρ.day.map_id ..
  rw [hx, hy]
  change (reps R').map (e.app p q r).hom ≫ 𝟙 _ ≫ 𝟙 _ =
    𝟙 _ ≫ 𝟙 _ ≫ (reps R').map (e.app p q r).hom
  simp

end Assoc
end BSD.SharedCat.BiAdd

end OAI.NumberTheory.BirchSwinnertonDyer
