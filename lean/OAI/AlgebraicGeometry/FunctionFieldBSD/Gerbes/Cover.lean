module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rings
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSlice

/-!
# Raw rings on étale covers

All three are sheaves of independent stalk coordinates, permuted/projected
and transported isomorphically on étale charts. Gluing & detection lemmas.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open Limits Site Function

variable {X Y Z : Scheme.{0}} {ι : Type*}

lemma exists_geomPt_pair {f : Y ⟶ X} {g : Z ⟶ X}
    {p : Y.GeomPt} {q : Z.GeomPt} (e : p.push f = q.push g) :
    ∃ r : (pullback f g).GeomPt, r.push (pullback.fst ..) = p ∧
      r.push (pullback.snd ..) = q := by
  rcases p with ⟨Ω,p⟩
  rcases q with ⟨Ω',q⟩
  obtain rfl : Ω = Ω' := congrArg OverPoint.idx e
  have h : p ≫ f = q ≫ g := eq_of_heq (OverPoint.mk.inj e).2
  exact ⟨⟨Ω,pullback.lift p q h⟩,
    congrArg (OverPoint.mk _) (pullback.lift_fst ..),
    congrArg (OverPoint.mk _) (pullback.lift_snd ..)⟩

lemma geomPt_push_exists (f : Y ⟶ X) [Etale f] (p : X.GeomPt)
    (h : p.center ∈ Set.range f) : ∃ q : Y.GeomPt, q.push f = p := by
  obtain ⟨t⟩ := (OverPoint.nonempty_lift_iff ..).mpr h
  exact ⟨t.up, t.push_up⟩

private lemma rawGlue
    (R : Scheme.{0} → Type*) (ev : ∀ {X : Scheme.{0}}, X.GeomPt → R X → R X → Prop)
    (mk : ∀ {X : Scheme.{0}} (s : X.GeomPt → R X), ∃ x, ∀ p, ev p x (s p))
    (ext : ∀ {X : Scheme.{0}} {x y : R X}, (∀ p, ev p x y) → x = y)
    (trans : ∀ {X : Scheme.{0}} {p : X.GeomPt} {x y z}, ev p x y → ev p y z → ev p x z)
    (pb : ∀ {X Y}, (X ⟶ Y) → R Y → R X)
    (comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x), pb (f ≫ g) x = pb f (pb g x))
    (cart : ∀ {X Y} (f : X ⟶ Y) [Etale f] (p x y), ev p (pb f x) (pb f y) ↔
      ev (p.push f) x y)
    (surj : ∀ {X Y} (f : X ⟶ Y) [Etale f] (p x), ∃ y, ev p (pb f y) x)
    {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (cover : ∀ x, ∃ i, x ∈ Set.range (f i))
    (s : ∀ i, R (U i))
    (compat : ∀ i j, pb (pullback.fst (f i) (f j)) (s i) =
      pb (pullback.snd (f i) (f j)) (s j)) :
    ∃ t, ∀ i, pb (f i) t = s i := by
  have h (p : X.GeomPt) :
      ∃ t, ∀ i (q : (U i).GeomPt), q.push (f i) = p → ev q (pb (f i) t) (s i) := by
    obtain ⟨i,hi⟩ := cover p.center
    obtain ⟨q,rfl⟩ := geomPt_push_exists (f i) p hi
    obtain ⟨t,ht⟩ := surj (f i) q (s i)
    refine ⟨t,fun j r e ↦ ?_⟩
    obtain ⟨z,hq,hr⟩ := exists_geomPt_pair e.symm
    rw [← hr, ← cart, ← comp, ← pullback.condition, comp, ← compat, cart, hq]
    exact ht
  choose t ht using h
  obtain ⟨u,hu⟩ := mk t
  exact ⟨u,fun i ↦ ext fun q ↦ trans ((cart (f i) q _ _).mpr (hu _)) (ht _ i q rfl)⟩

lemma _root_.OAI.NumberTheory.Transcendence.OverPoint.bijective_mapG (p : X.GeomPt) (f : X ⟶ Y)
    [Etale f] : Bijective (p.mapG f) :=
  (OverSite.isSlice_tautPiece EtField.sp (EtChart.of f)).bijective_gOver
    (A := EtO Y) (fun q _ ↦ q.bijective_mapO f) p ()

lemma _root_.OAI.NumberTheory.Transcendence.OverPoint.bijective_mapG2 (p : X.GeomPt) (f : X ⟶ Y)
    [Etale f] : Bijective (p.mapG2 f) :=
  (OverSite.isSlice_tautPiece EtField.sp (EtChart.of f)).bijective_gOver
    (A := G (EtO Y)) (fun q _ ↦ q.bijective_mapG f) p ()

namespace R0

lemma surjective_eval (p : X.GeomPt) : Function.Surjective p.r0 := by
  classical
  intro a
  exact ⟨mk (Pi.single p a), (r0_mk ..).trans (Pi.single_eq_same p a)⟩

lemma cart (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x y) :
    p.r0 (f.r0 x) = p.r0 (f.r0 y) ↔ (p.push f).r0 x = (p.push f).r0 y :=
  by rw [eval_r0,eval_r0]; exact (p.bijective_mapO f).1.eq_iff

lemma cart_unit (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x) :
    IsUnit (p.r0 (f.r0 x)) ↔ IsUnit ((p.push f).r0 x) :=
  by rw [eval_r0]; exact isUnit_map_iff (RingEquiv.ofBijective _ (p.bijective_mapO f)) _

lemma ext_etale {a b : X.R0}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ f.r0 a = f.r0 b) :
    a = b := by
  apply ext
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart f q _ _).mp (congrArg q.r0 e)

lemma isUnit_etale {a : X.R0}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ IsUnit (f.r0 a)) :
    IsUnit a := by
  apply isUnit_iff.mpr
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart_unit f q _).mp (e.map q.r0)

lemma glue {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (cover : ∀ x, ∃ i, x ∈ Set.range (f i))
    (s : ∀ i, (U i).R0)
    (compat : ∀ i j, (pullback.fst (f i) (f j)).r0 (s i) =
      (pullback.snd (f i) (f j)).r0 (s j)) :
    ∃ t, ∀ i, (f i).r0 t = s i :=
  rawGlue R0 (fun p x y ↦ p.r0 x = p.r0 y)
    (fun s ↦ ⟨mk (fun p ↦ p.r0 (s p)), fun _ ↦ r0_mk ..⟩) ext Eq.trans
    (fun f ↦ f.r0) (fun f g _ ↦ by rw [Hom.r0_comp, RingHom.comp_apply])
    cart (fun f _ p x ↦ by
      obtain ⟨y, hy⟩ := ((p.bijective_mapO f).2.comp (surjective_eval _)) (p.r0 x)
      exact ⟨y,(eval_r0 p f y).trans hy⟩)
    f cover s compat

end R0

namespace R1

lemma surjective_eval (p : X.GeomPt) : Function.Surjective p.r1 := by
  classical
  intro a
  exact ⟨mk (Pi.single p a), (r1_mk ..).trans (Pi.single_eq_same p a)⟩

lemma cart (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x y) :
    p.r1 (f.r1 x) = p.r1 (f.r1 y) ↔ (p.push f).r1 x = (p.push f).r1 y :=
  by rw [eval_r1,eval_r1]; exact (p.bijective_mapG f).1.eq_iff

lemma cart_unit (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x) :
    IsUnit (p.r1 (f.r1 x)) ↔ IsUnit ((p.push f).r1 x) :=
  by rw [eval_r1]; exact isUnit_map_iff (RingEquiv.ofBijective _ (p.bijective_mapG f)) _

lemma ext_etale {a b : X.R1}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ f.r1 a = f.r1 b) :
    a = b := by
  apply ext
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart f q _ _).mp (congrArg q.r1 e)

lemma isUnit_etale {a : X.R1}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ IsUnit (f.r1 a)) :
    IsUnit a := by
  apply isUnit_iff.mpr
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart_unit f q _).mp (e.map q.r1)

lemma glue {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (cover : ∀ x, ∃ i, x ∈ Set.range (f i))
    (s : ∀ i, (U i).R1)
    (compat : ∀ i j, (pullback.fst (f i) (f j)).r1 (s i) =
      (pullback.snd (f i) (f j)).r1 (s j)) :
    ∃ t, ∀ i, (f i).r1 t = s i :=
  rawGlue R1 (fun p x y ↦ p.r1 x = p.r1 y)
    (fun s ↦ ⟨mk (fun p ↦ p.r1 (s p)), fun _ ↦ r1_mk ..⟩) ext Eq.trans
    (fun f ↦ f.r1) (fun f g _ ↦ by rw [Hom.r1_comp, RingHom.comp_apply])
    cart (fun f _ p x ↦ by
      obtain ⟨y, hy⟩ := ((p.bijective_mapG f).2.comp (surjective_eval _)) (p.r1 x)
      exact ⟨y,(eval_r1 p f y).trans hy⟩)
    f cover s compat

end R1

namespace R2

lemma surjective_eval (p : X.GeomPt) : Function.Surjective p.r2 := by
  classical
  intro a
  exact ⟨mk (Pi.single p a), (r2_mk ..).trans (Pi.single_eq_same p a)⟩

lemma cart (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x y) :
    p.r2 (f.r2 x) = p.r2 (f.r2 y) ↔ (p.push f).r2 x = (p.push f).r2 y :=
  by rw [eval_r2,eval_r2]; exact (p.bijective_mapG2 f).1.eq_iff

lemma cart_unit (f : X ⟶ Y) [Etale f] (p : X.GeomPt) (x) :
    IsUnit (p.r2 (f.r2 x)) ↔ IsUnit ((p.push f).r2 x) :=
  by rw [eval_r2]; exact isUnit_map_iff (RingEquiv.ofBijective _ (p.bijective_mapG2 f)) _

lemma ext_etale {a b : X.R2}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ f.r2 a = f.r2 b) :
    a = b := by
  apply ext
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart f q _ _).mp (congrArg q.r2 e)

lemma isUnit_etale {a : X.R2}
    (h : ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧
        x ∈ Set.range f ∧ IsUnit (f.r2 a)) :
    IsUnit a := by
  apply isUnit_iff.mpr
  intro p
  obtain ⟨_,f,_,hp,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p hp
  exact (cart_unit f q _).mp (e.map q.r2)

lemma glue {U : ι → Scheme.{0}} (f : ∀ i, U i ⟶ X) [∀ i, Etale (f i)]
    (cover : ∀ x, ∃ i, x ∈ Set.range (f i))
    (s : ∀ i, (U i).R2)
    (compat : ∀ i j, (pullback.fst (f i) (f j)).r2 (s i) =
      (pullback.snd (f i) (f j)).r2 (s j)) :
    ∃ t, ∀ i, (f i).r2 t = s i :=
  rawGlue R2 (fun p x y ↦ p.r2 x = p.r2 y)
    (fun s ↦ ⟨mk (fun p ↦ p.r2 (s p)), fun _ ↦ r2_mk ..⟩) ext Eq.trans
    (fun f ↦ f.r2) (fun f g _ ↦ by rw [Hom.r2_comp, RingHom.comp_apply])
    cart (fun f _ p x ↦ by
      obtain ⟨y, hy⟩ := ((p.bijective_mapG2 f).2.comp (surjective_eval _)) (p.r2 x)
      exact ⟨y,(eval_r2 p f y).trans hy⟩)
    f cover s compat

end R2

end AlgebraicGeometry.Scheme
