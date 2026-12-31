module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic.RingOps

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic
open CategoryTheory Sites Opposite
variable {k : Type} [Field k] {D : Display k}

/-!
Small supplement on the input comparison for ringed unary stack recovery.
Compatibility with the motion action, as used there, includes compatibility
on the ring. Here we show that's automatic given the action comparison
on underlying categories, by rigidity with respect to the line.
-/

section

open Polynomial

variable (k) [CharZero k]

-- Elementary interpolation; coefficients over arbitrary k-algebra.
private lemma vanish {R : Type} [CommRing R] [Algebra k R] (p : R[X])
    (m : ℕ) (h : ∀ n : ℕ, n ≥ m → p.eval (n:R) = 0) : p = 0 := by
  induction e : p.natDegree using Nat.strong_induction_on generalizing p m with
  | h i ih =>
    nontriviality R
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (h m le_rfl)
    by_contra hn
    have nq : q ≠ 0 := by rintro rfl; simp at hn
    rw [(monic_X_sub_C _).natDegree_mul' nq, natDegree_X_sub_C] at e
    refine nq (ih q.natDegree (by omega) q (m+1) ?_ rfl)
    intro n hm
    have u := ((sub_ne_zero.mpr (Nat.cast_injective (R := k) |>.ne (show n ≠ m by omega))).isUnit.map
      (algebraMap k R))
    simp only [map_sub,map_natCast] at u
    exact u.mul_right_eq_zero.mp (by simpa using h n (by omega))

variable {k}

/-- Endomorphism of the underlying presheaf of sets, fixing natural numbers. -/
private lemma line [IsPrest D]
    (z : ∀ X : D.Test, X.base.unop → X.base.unop)
    (nat : ∀ {X Y : D.Test} (f : X ⟶ Y) a,
      z X (coeff (baseMap f) a) = coeff (baseMap f) (z Y a))
    (one : ∀ X (n : ℕ), z X n = n)
    (V : D.Test) (a : V.base.unop) : z V a = a := by
  obtain ⟨u,f,hf,e⟩ := IsPrest.hasLift V
    (CommAlgCat.ofHom (CAlgHom (R := k) (A := V.base.unop))).op
  let p : Polynomial V.base.unop := z ⟨_,u⟩ X
  have read (b : V.base.unop) : z V b = p.eval b := by
    obtain ⟨s,_,hs⟩ := hf.exists_lift (𝟙 _)
      (CommAlgCat.ofHom ((aeval b (R := V.base.unop)).restrictScalars k)).op (by
        rw [baseMap_id,e]
        apply Quiver.Hom.unop_inj
        ext x
        exact (aeval_C (A := V.base.unop) b x).symm)
    have h := nat s X
    rw [hs] at h
    change z V (aeval b X) = p.eval b at h
    rwa [aeval_X] at h
  have : p = X := by
    apply sub_eq_zero.mp
    apply vanish k _ 0
    intro n _
    rw [eval_sub, ← read, one, eval_X, sub_self]
  rw [read,this,eval_X]

end

variable {C : Type 2} [Category.{1} C]
variable [IsPrest D] [CharZero k] {p : C ⥤ D.Sh} [p.IsEquivalence]
variable {T : DisplayMap D D} [IsSiteMap T]

/-- Even along the endofunctor T, the requested action on rings is automatic. -/
private lemma flow_rigid
    (d : ∀ A, notes (p.obj A) →+* notes (T.restrictSh.obj (p.obj A)))
    (nat : ∀ {A B} (f : A ⟶ B) a,
      d A (sub (p.map f) a) = sub (T.restrictSh.map (p.map f)) (d B a))
    {A} (a : notes (p.obj A)) : d A a = flow T a := by
  -- Evaluate d at a universal section. Transport its output back to T*(tone).
  let i := p.objObjPreimageIso (tone D)
  obtain ⟨b,hb⟩ := hum_bij.2 i.hom
  let g := sub (T.restrictSh.map i.inv) (d _ b)
  let z (X : D.Test) (x : X.base.unop) := val (X := X) (A := T.restrictSh.obj (tone D)) (.up x) g
  -- By naturality all outputs factor through this operation.
  have read {A} (a : notes (p.obj A)) (X : D.Test)
      (x : SAt (T.restrictSh.obj (p.obj A)).obj X) :
      val x (d A a) = z X (val x (flow T a)) := by
    obtain ⟨f,e⟩ := p.map_surjective (hum a ≫ i.inv)
    have a' : a = sub (p.map f) b :=
      hum_bij.1 (by rw [hum_sub,e,hb,Category.assoc,i.inv_hom_id,Category.comp_id])
    conv_lhs => rw [a',nat,e,Functor.map_comp,sub_comp]
    rfl
  apply val_ext; intro X x
  rw [read]
  refine line z ?_ ?_ X _
  · intro X Y f a
    unfold z
    erw [← val_res]
    have : rsec (T.restrictSh.obj (tone D)).obj f (.up a) =
        .up (coeff (baseMap f) a) := by
      change ULift.up (coeff (baseMap (T.map f)) a) = _
      rw [T.base_map]
      rfl
    rw [this]
  · intro X n
    have e := read n X (asec (T.restrictSh.map i.inv).hom X (.up (0 : X.base.unop)))
    simpa only [map_natCast] using e.symm

variable {l : Type} [Field l] {E : Display l} [IsSite E] {q : C ⥤ E.Sh}
variable {U : DisplayMap E E} [IsSiteMap U] {F : C ⥤ C}

/-- No extra ring condition on the action is needed. Input:
structured-topos comparison (matching the rings) and action
comparison on underlying categories. -/
theorem Across.run_comm (w : Across p q) (r : Run p T F) (s : Run q U F) :
    ∀ {A : C} a, w.ring (F.obj A) (r.start a) = s.start (w.ring A a) := by
  let t (A : C) : notes (p.obj A) →+* notes (p.obj (F.obj A)) :=
    (w.ring _).symm.toRingHom.comp
      ((sub ((Iso.hom s).app A)).toRingHom.comp
        ((flow U).toRingHom.comp (w.ring A).toRingHom))
  have eq (A) (a) :
      w.ring _ (t A a) = sub ((Iso.hom s).app A) (flow U (w.ring A a)) :=
    RingEquiv.apply_symm_apply _ _
  have nat {A B} (f : A ⟶ B) a :
      t A (sub (p.map f) a) = sub (p.map (F.map f)) (t B a) := by
    apply (w.ring _).injective
    rw [eq,w.natural,w.natural,eq,flow_sub]
    exact congrArg (fun g => sub g (flow U (w.ring _ a))) ((Iso.hom s).naturality f).symm
  intro A a
  change w.ring _ (sub _ (flow T a)) = _
  suffices h : sub ((Iso.inv r).app A) (t A a) = flow T a by
    rw [← h]
    exact (congrArg (fun g => w.ring _ (sub g (t A a))) (Iso.hom_inv_id_app r A)).trans (eq A a)
  refine flow_rigid (fun A => (sub ((Iso.inv r).app A)).toRingHom.comp (t A)) ?_ a
  intro A B f a
  change sub _ (t A _) = _
  rw [nat]
  exact congrArg (fun g => sub g (t B a)) ((Iso.inv r).naturality f).symm

theorem Across.action_of_run (w : Across p q) (r : Run p T F) (s : Run q U F) :
    w.Action T U :=
  ⟨F,r,s,w.run_comm _ _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic
