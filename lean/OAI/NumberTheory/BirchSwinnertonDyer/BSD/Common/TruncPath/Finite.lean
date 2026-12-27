module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Image

/-!
# Galois transport at finite levels

Beyond analytic continuation, the input is Riemann existence,
to find a cover detecting path classes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic

variable {K : Type} [Field K] [IsAlgClosed K]
  {X : Sch K} [X.IsAffineCurve] {a b c : X.pts K}
  {e f g : K →+* ℂ} {d : ℕ}

namespace Cover

/-- Fiber labels detect truncation classes modulo m. -/
def Detects (D : Cover X) (d m : ℕ) (e : K →+* ℂ) (y : D.fiber a) : Prop :=
  ∀ p : SectArc X a a e, D.walk p y = y ↔ img (ZMod m) d p = 1

lemma exists_detector (X : Sch K) [X.IsAffineCurve] (d m : ℕ) [NeZero m]
    (a : X.pts K) (e : K →+* ℂ) :
    ∃ (D : Cover X) (y : D.fiber a), D.Conn ∧ D.Detects d m e y := by
  obtain ⟨D,y,h⟩ := exists_detector_weak X d m a e
  obtain ⟨C,u,x,hc,rfl,hu⟩ := D.component y
  refine ⟨C,x,hc,fun p => ?_⟩
  rw [← (hu a).eq_iff,u.app_walk,h]

namespace Detects

open Image

variable {m : ℕ} {D : Cover X} {y : D.fiber a}

lemma iff_img (h : D.Detects d m e y) (p q : SectArc X a b e) :
    D.walk p y = D.walk q y ↔ img (ZMod m) d p = img (ZMod m) d q := by
  rw [← (D.walk_injective q.symm).eq_iff,D.walk_symm,← D.walk_trans,h,img_trans,img_symm]
  rw [← (img (ZMod m) d q).trans_symm]
  exact (trans_inj_left _).eq_iff

lemma iff_cls (h : D.Detects d m e y) (p q : SectArc X a b e) :
    D.walk p y = D.walk q y ↔ cls (ZMod m) d p = cls (ZMod m) d q :=
  (h.iff_img p q).trans Image.ext_iff

end Detects
end Cover


lemma Order.transfer {M : Type*} [AddCommGroup M] {n : ℕ} {S : List (Cover X)}
    {F : SectArc X a b f → M} {G : SectArc X a b e → M}
    (h : Order n F) (k : ∀ p q, Matches S p q → G p = F q) :
    Order n G := by
  induction n generalizing F G with
  | zero =>
    rw [order_zero] at h ⊢
    intro p
    obtain ⟨q,hq⟩ := exists_matches p f S
    exact (k p q hq).trans (h q)
  | succ n ih =>
    rw [order_succ] at h ⊢
    intro p
    obtain ⟨q,hq⟩ := exists_matches p f S
    exact ih (h q) (fun _ _ m => congrArg₂ _ (k _ _ (hq.append m)) (k _ _ m))

variable {m : ℕ}


namespace IsGalFinite

lemma exists_map (X : Sch K) [X.IsAffineCurve] (d m : ℕ) [NeZero m] (a b : X.pts K)
    (e f : K →+* ℂ) :
    ∃ u : SectP X (ZMod m) d a b e →ₗ[ZMod m] SectP X (ZMod m) d a b f, IsGalFinite u := by
  obtain ⟨D,y,_,h⟩ := Cover.exists_detector X d m a f
  choose r hr using fun p : SectArc X a b e => exists_matches p f [D]
  have k (p : SectArc X a b e) (q : SectArc X a b f) (hq : Matches [D] p q) :
      cls (ZMod m) d (r p) = cls (ZMod m) d q :=
    (h.iff_cls _ _).mp (((hr p).symm.trans hq).walk D (by simp) y)
  refine ⟨lift _ _ _ ((order_cls _ _).transfer k), fun p S => ?_⟩
  obtain ⟨q,hq⟩ := exists_matches p f (D::S)
  exact ⟨q,hq.mono (by simp), by rw [lift_cls]; exact k p q (hq.mono (by simp))⟩

variable {u : SectP X (ZMod m) d a b e →ₗ[ZMod m] SectP X (ZMod m) d a b f}

lemma of_walk (h : IsGalFinite u) {D : Cover X} {y : D.fiber a} (k : D.Detects d m f y)
    {p : SectArc X a b e} {q : SectArc X a b f} (w : D.walk p y = D.walk q y) :
    u (cls _ d p) = cls _ d q := by
  obtain ⟨r,hr,ur⟩ := h p [D]
  exact ur.trans ((k.iff_cls _ _).mp ((hr.symm.walk D (by simp) y).trans w))


lemma test [NeZero m] (h : IsGalFinite u) :
    ∃ D : Cover X, ∀ (p : SectArc X a b e) (q : SectArc X a b f),
      Matches [D] p q → u (cls _ d p) = cls _ d q := by
  obtain ⟨D,y,_,hd⟩ := Cover.exists_detector X d m a f
  exact ⟨D,fun p q w => h.of_walk hd (w.walk D (by simp) y)⟩

lemma unique [NeZero m] (h : IsGalFinite u)
    {v : SectP X (ZMod m) d a b e →ₗ[ZMod m] SectP X (ZMod m) d a b f}
    (hv : IsGalFinite v) : u = v := by
  obtain ⟨D,hd⟩ := h.test
  refine ext fun p => ?_
  obtain ⟨q,hq,vq⟩ := hv p [D]
  exact (hd p q hq).trans vq.symm

end IsGalFinite

section
variable (X : Sch K) [X.IsAffineCurve] (d m : ℕ) [NeZero m] (a b : X.pts K) (e f : K →+* ℂ)

def galM : SectP X (ZMod m) d a b e →ₗ[ZMod m] SectP X (ZMod m) d a b f :=
  (IsGalFinite.exists_map X d m a b e f).choose

lemma galM_spec : IsGalFinite (galM X d m a b e f) :=
  (IsGalFinite.exists_map X d m a b e f).choose_spec

end

namespace galM

variable [NeZero m]

lemma refl (x : SectP X (ZMod m) d a b e) : galM X d m a b e e x = x := by
  exact LinearMap.congr_fun ((galM_spec _ _ _ _ _ _ _).unique (v:=.id)
    (fun p _ => ⟨p,.refl _,rfl⟩)) _

lemma trans (f g : K →+* ℂ) (x : SectP X (ZMod m) d a b e) :
    galM X d m a b f g (galM X d m a b e f x) = galM X d m a b e g x := by
  refine (LinearMap.congr_fun ((galM_spec X d m a b e g).unique
    (v:=(galM X d m a b f g).comp (galM X d m a b e f)) ?_) x).symm
  intro p S
  obtain ⟨q,hq,eq⟩ := galM_spec X d m a b e f p S
  obtain ⟨r,hr,er⟩ := galM_spec X d m a b f g q S
  exact ⟨r,hq.trans hr,by rw [LinearMap.comp_apply,eq,er]⟩

lemma injective : Function.Injective (galM X d m a b e f) :=
  Function.LeftInverse.injective (fun x => (trans f e x).trans (refl x))


lemma one (a : X.pts K) (e f : K →+* ℂ) :
    galM X d m a a e f 1 = 1 := by
  obtain ⟨D,y,_,h⟩ := Cover.exists_detector X d m a f
  rw [← cls_refl,← cls_refl]
  exact (galM_spec _ _ _ _ _ _ _).of_walk h (by simp)

lemma aug_eq (f : K →+* ℂ) (x : SectP X (ZMod m) d a b e) :
    aug (galM X d m a b e f x) = aug x := by
  induction x using P.inductionOn with
  | cls p =>
    obtain ⟨q,-,h⟩ := galM_spec X d m a b e f p []
    rw [h]; simp
  | _ => simp_all

lemma comp_eq (f : K →+* ℂ) (x : SectP X (ZMod m) d a b e) (y : SectP X (ZMod m) d b c e) :
    galM X d m a c e f (comp x y) =
      comp (galM X d m a b e f x) (galM X d m b c e f y) := by
  induction x using P.inductionOn with
  | cls p =>
    induction y using P.inductionOn with
    | cls q =>
      obtain ⟨D,h⟩ := (galM_spec X d m a c e f).test
      obtain ⟨p',hp,ep⟩ := galM_spec X d m a b e f p [D]
      obtain ⟨q',hq,eq⟩ := galM_spec X d m b c e f q [D]
      rw [ep,eq,comp_cls,comp_cls]
      exact h _ _ (hp.append hq)
    | _ => simp_all
  | _ => simp_all


lemma trunc_eq (f : K →+* ℂ) {d'} (l : d' ≤ d) (x : SectP X (ZMod m) d a b e) :
    galM X d' m a b e f (trunc l x) =
      trunc l (galM X d m a b e f x) := by
  induction x using P.inductionOn with
  | cls p =>
    obtain ⟨D,h⟩ := (galM_spec X d' m a b e f).test
    obtain ⟨q,hq,eq⟩ := galM_spec X d m a b e f p [D]
    rw [eq,trunc_cls,trunc_cls]
    exact h _ _ hq
  | _ => simp_all

lemma extend_eq (f : K →+* ℂ) (m' : ℕ) [NeZero m'] [Algebra (ZMod m) (ZMod m')]
    (x : SectP X (ZMod m) d a b e) :
    galM X d m' a b e f (extend (ZMod m') x) =
      extend (ZMod m') (galM X d m a b e f x) := by
  induction x using P.inductionOn with
  | cls p =>
    obtain ⟨D,h⟩ := (galM_spec X d m' a b e f).test
    obtain ⟨q,hq,eq⟩ := galM_spec X d m a b e f p [D]
    rw [eq,extend_cls,extend_cls]
    exact h _ _ hq
  | _ => simp_all

lemma map_eq {Y : Sch K} [Y.IsAffineCurve] (i : X ⟶ Y)
    {a' b' : Y.pts K} (ha : i.onPts _ a = a') (hb : i.onPts _ b = b')
    (j : C(X.pt e, Y.pt e)) (hj : ∀ x, j x = i.app e x)
    (k : C(X.pt f, Y.pt f)) (hk : ∀ x, k x = i.app f x)
    {hja hjb hka hkb}
    (x : SectP X (ZMod m) d a b e) :
    galM Y d m a' b' e f (mapTo j hja hjb x) =
      mapTo k hka hkb (galM X d m a b e f x) := by
  induction x using P.inductionOn with
  | cls p =>
    obtain ⟨D,h⟩ := (galM_spec Y d m a' b' e f).test
    obtain ⟨q,hq,eq⟩ := galM_spec X d m a b e f p [D.pull i]
    rw [eq,mapTo_cls,mapTo_cls]
    exact h _ _ (Matches.map i ha hb hj hk hq)
  | _ => simp_all

end galM


namespace Cover.Detects

/-- A path detector works in all embeddings. -/
lemma all [NeZero m] {D : Cover X} {y : D.fiber a} (h : D.Detects d m e y)
    (f : K →+* ℂ) : D.Detects d m f y := by
  intro p
  obtain ⟨q,hq,eq⟩ := galM_spec X d m a a f e p [D]
  rw [hq.walk D (by simp), h, Image.ext_iff, Image.ext_iff]
  dsimp only [img_val]
  rw [Image.one_val,Image.one_val,← eq, ← galM.one a f e,galM.injective.eq_iff]

end Cover.Detects

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
