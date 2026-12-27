module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Basic

/-!
# Changing endpoints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {a b c : X} {a' b' c' : Y} {a'' b'' : Z}
  {R : Type*} [CommRing R] {d : ℕ}

open Path.Homotopic.Quotient

def send (f : C(X,Y)) (ha : f a = a') (hb : f b = b') (p : Arc a b) : Arc a' b' :=
  (p.map f).cast ha.symm hb.symm

@[simp]
theorem send_rfl (f : C(X,Y)) (p : Arc a b) : send f rfl rfl p = p.map f := by
  simp [send]

theorem send_trans (f : C(X,Y)) (ha : f a = a') (hb : f b = b') (hc : f c = c')
    (p : Arc a b) (q : Arc b c) :
    send f ha hc (p.trans q) = (send f ha hb p).trans (send f hb hc q) := by
  subst_vars; simp [map_trans]

theorem send_refl (f : C(X,Y)) (ha : f a = a') : send f ha ha (.refl a) = .refl a' := by
  subst_vars; simp

  rfl

theorem send_comp {f : C(X,Y)} {g : C(Y,Z)} {h : C(X,Z)}
    (eq : ∀ x, g (f x) = h x)
    {ha : f a = a'} {hb : f b = b'} {ha' : g a' = a''} {hb' : g b' = b''}
    {ha'' : h a = a''} {hb'' : h b = b''} (p : Arc a b) :
    send g ha' hb' (send f ha hb p) = send h ha'' hb'' p := by
  obtain rfl : g.comp f = h := ContinuousMap.ext eq
  subst a' b'
  subst a'' b''
  erw [send_rfl, send_rfl, send_rfl]
  exact Path.Homotopic.Quotient.map_comp.symm

theorem send_id {f : C(X,X)} (eq : ∀ x, f x = x) (p : Arc a b) :
    send f (eq a) (eq b) p = p := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext eq
  erw [send_rfl]
  induction p using Path.Homotopic.Quotient.ind
  rfl

theorem send_cancel {f : C(X,Y)} {g : C(Y,X)} (eq : ∀ x, g (f x) = x)
    {ha : f a = a'} {hb : f b = b'} {ha' : g a' = a} {hb' : g b' = b} (p : Arc a b) :
    send g ha' hb' (send f ha hb p) = p :=
  (send_comp (h:=.id X) (ha'':=rfl) (hb'':=rfl) eq p).trans (send_id _ _)

def mapTo (f : C(X,Y)) (ha : f a = a') (hb : f b = b') :
    P R d a b →ₗ[R] P R d a' b' := by
  subst_vars; exact map f


@[simp]
theorem mapTo_cls (f : C(X,Y)) (ha : f a = a') (hb : f b = b') (p : Arc a b) :
    mapTo f ha hb (cls R d p) = cls R d (send f ha hb p) := by
  subst_vars; rw [send_rfl]; exact map_cls p f

theorem mapTo_comp (f : C(X,Y)) (ha : f a = a') (hb : f b = b') (hc : f c = c')
    (x : P R d a b) (y : P R d b c) :
    mapTo f ha hc (comp x y) = comp (mapTo f ha hb x) (mapTo f hb hc y) := by
  subst_vars; exact map_comp x y f

theorem mapTo_one (f : C(X,Y)) (ha : f a = a') :
    mapTo f ha ha (1:P R d a a) = 1 := by
  rw [← cls_refl, mapTo_cls, send_refl, cls_refl]

theorem extend_mapTo (S : Type*) [CommRing S] [Algebra R S]
    (f : C(X,Y)) (ha : f a = a') (hb : f b = b') (x : P R d a b) :
    extend S (mapTo f ha hb x) = mapTo f ha hb (extend S x) := by
  induction x <;> simp_all


theorem mapTo_cancel {f : C(X,Y)} {g : C(Y,X)} (eq : ∀ x, g (f x) = x)
    {ha : f a = a'} {hb : f b = b'} {ha' : g a' = a} {hb' : g b' = b} (x : P R d a b) :
    mapTo g ha' hb' (mapTo f ha hb x) = x := by
  induction x <;> simp_all [send_cancel]

def mapEquiv (e : X ≃ₜ Y) (ha : e a = a') (hb : e b = b') :
    P R d a b ≃ₗ[R] P R d a' b' :=
  _root_.LinearEquiv.ofLinearMap (mapTo e ha hb) (mapTo e.symm (by simp [← ha]) (by simp [← hb]))
    (LinearMap.ext fun _ => mapTo_cancel e.apply_symm_apply _)
    (LinearMap.ext fun _ => mapTo_cancel e.symm_apply_apply _)

theorem mapEquiv_apply (e : X ≃ₜ Y) (ha : e a = a') (hb : e b = b') (x : P R d a b) :
    mapEquiv e ha hb x = mapTo e ha hb x := rfl

theorem mapEquiv_symm_apply (e : X ≃ₜ Y) (ha : e a = a') (hb : e b = b') (x : P R d a' b') :
    (mapEquiv e ha hb).symm x = mapTo e.symm (by simp [← ha]) (by simp [← hb]) x := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
