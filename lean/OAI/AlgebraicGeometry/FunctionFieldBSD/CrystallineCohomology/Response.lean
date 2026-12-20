module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Shell
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Here
/-!
# Comparisons with change of base

A response for an arrow describes compatible action on points and on
coordinates, respecting jets. Initial shells are those for which all
arrows out into any other shell have a unique response.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]
  {X Y Z : Base p}
  {s : X.R →+* T} {t : Y.R →+* T} {u : Z.R →+* T}

structure Response (H : Shell X) (K : Shell Y) (f : Arrow X Y s t) where
  val {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) :
    H.H (i.comp s) →+ K.H (i.comp t)
  lin {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) :
    X.M S →ₗ[S] Y.M S
  nat {S D : Type} [CommRing S] [CommRing D] {i : T →+* S} {j : T →+* D}
    (g : WTest p S) (h : WTest p D) (φ : S →+* D) (e : φ.comp i = j)
    (x : H.H (i.comp s)) :
    K.map g h φ (UVBase.over t e) (val g i x) =
      val h j (H.map g h φ (UVBase.over s e) x)
  val_vec {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) (v : X.M S) :
    val g i (H.vec g (i.comp s) v) = K.vec g (i.comp t) (lin g i v)
  val_sp {S : Type} [CommRing S] {a : X.K →+* S} {b : Y.K →+* S}
    (i : T →+* S) (z : (p : S) = 0)
    (e : i.comp s = a.comp X.π) (d : i.comp t = b.comp Y.π)
    (x : X.U.E.atPt a) :
    val (.of_char z) i (H.sp z e x) =
      K.sp z d ((X.U.mapOver Y.U (f.eval i z e d)).here x)
  val_jet {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) (v : X.M S) :
    val g.dualNumber (thickOver i) (H.jet g (i.comp s) v) =
      K.jet g (i.comp t) (lin g i v)

namespace Response

variable {H : Shell X} {K : Shell Y} {L : Shell Z} {f : Arrow X Y s t}

lemma ext {r r' : Response H K f}
    (h : ∀ {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) (x : H.H (i.comp s)),
      r.val g i x = r'.val g i x) : r = r' := by
  have h' {S : Type} [CommRing S] (g : WTest p S) (i : T →+* S) :
      r.lin g i = r'.lin g i := by
    apply LinearMap.ext; intro v
    apply K.vec_inj g (i.comp t)
    rw [← val_vec,h,val_vec]
  cases r; cases r'
  congr
  · funext _ _ g i
    exact AddMonoidHom.ext (h g i)
  · funext _ _ g i
    exact h' g i

def id (H : Shell X) (s : X.R →+* T) : Response H H (.id _ s) where
  val _ _ := .id _
  lin _ _ := .id
  nat _ _ _ _ _ := rfl
  val_vec _ _ _ := rfl
  val_sp i z e d x := by
    obtain rfl := X.uniq (e.symm.trans d)
    rw [Arrow.eval_id,UVE.mapOver_id]
    rfl
  val_jet _ _ _ := rfl

def comp {k : Arrow Y Z t u} (q : Response K L k) (r : Response H K f) :
    Response H L (k.comp f) where
  val g i := (q.val g i).comp (r.val g i)
  lin g i := (q.lin g i).comp (r.lin g i)
  nat g h φ e x := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,q.nat _ _ _ e,r.nat _ _ _ e]
  val_vec g i v := by rw [AddMonoidHom.comp_apply,val_vec,val_vec,LinearMap.comp_apply]
  val_sp i z e d x := by
    obtain ⟨b,h⟩ := Y.lifts (i.comp t) z
    rw [AddMonoidHom.comp_apply,r.val_sp i z e h,q.val_sp i z h d,
      Arrow.eval_comp _ _ i z e h d,UVE.mapOver_comp _ Y.U]
    rfl
  val_jet g i v := by rw [AddMonoidHom.comp_apply,val_jet,val_jet,LinearMap.comp_apply]

def add {k : Arrow X Y s t} (r : Response H K f) (q : Response H K k) :
    Response H K (f + k) where
  val g i := r.val g i + q.val g i
  lin g i := r.lin g i + q.lin g i
  nat g h φ e x := by
    rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,r.nat _ _ _ e,q.nat _ _ _ e]
  val_vec g i v := by simp [val_vec]
  val_sp i z e d x := by
    rw [AddMonoidHom.add_apply,r.val_sp i z e d,q.val_sp i z e d,Arrow.eval_add]
    simp
  val_jet g i v := by simp [val_jet]

def bc (r : Response H K f) (φ : T →+* S) :
    Response H K (f.bc φ rfl rfl) where
  val g i := r.val g (i.comp φ)
  lin g i := r.lin g (i.comp φ)
  nat g h ψ e x := r.nat g h ψ (UVBase.over φ e) x
  val_vec g i v := r.val_vec g (i.comp φ) v
  val_sp i z e d x := r.val_sp (i.comp φ) z e d x
  val_jet g i v := r.val_jet g (i.comp φ) v

end Response

structure Initial (X : Base p) extends Shell X where
  answer {Y : Base p} (K : Shell Y)
    {T : Type} [CommRing T] {s : X.R →+* T} {t : Y.R →+* T}
    (g : WTest p T) (f : Arrow X Y s t) :
    Response toShell K f
  unique {Y : Base p} (K : Shell Y)
    {T : Type} [CommRing T] {s : X.R →+* T} {t : Y.R →+* T}
    (g : WTest p T) (f : Arrow X Y s t) (r q : Response toShell K f) :
    r = q

namespace Initial

variable (H : Initial X) (K : Initial Y) (L : Initial Z)

def send (g : WTest p T) (f : Arrow X Y s t) : H.H s →+ K.H t :=
  (H.answer K.toShell g f).val g (.id T)

def lin (g : WTest p T) (f : Arrow X Y s t) : X.M T →ₗ[T] Y.M T :=
  (H.answer K.toShell g f).lin g (.id T)

lemma send_eq (g : WTest p T) (f : Arrow X Y s t) (r : Response H.toShell K.toShell f) :
    H.send K g f = r.val g (.id T) := by rw [send,H.unique _ g f (H.answer _ g f) r]

lemma lin_eq (g : WTest p T) (f : Arrow X Y s t) (r : Response H.toShell K.toShell f) :
    H.lin K g f = r.lin g (.id T) := by rw [lin,H.unique _ g f (H.answer _ g f) r]

lemma send_id (g : WTest p T) (s : X.R →+* T) :
    H.send H g (.id X s) = .id _ :=
  H.send_eq H g _ (.id _ _)

lemma send_comp (g : WTest p T) (k : Arrow Y Z t u) (f : Arrow X Y s t) :
    H.send L g (k.comp f) = (K.send L g k).comp (H.send K g f) :=
  H.send_eq L g _ ((K.answer _ g k).comp (H.answer _ g f))

lemma send_add (g : WTest p T) (f k : Arrow X Y s t) :
    H.send K g (f+k) = H.send K g f + H.send K g k :=
  H.send_eq K g _ ((H.answer _ g f).add (H.answer _ g k))

lemma lin_id (g : WTest p T) (s : X.R →+* T) :
    H.lin H g (.id X s) = LinearMap.id :=
  H.lin_eq H g _ (.id _ _)

lemma lin_comp (g : WTest p T) (k : Arrow Y Z t u) (f : Arrow X Y s t) :
    H.lin L g (k.comp f) = (K.lin L g k).comp (H.lin K g f) :=
  H.lin_eq L g _ ((K.answer _ g k).comp (H.answer _ g f))

lemma lin_add (g : WTest p T) (f k : Arrow X Y s t) :
    H.lin K g (f+k) = H.lin K g f + H.lin K g k :=
  H.lin_eq K g _ ((H.answer _ g f).add (H.answer _ g k))

lemma send_vec (g : WTest p T) (f : Arrow X Y s t) (v : X.M T) :
    H.send K g f (H.vec g s v) = K.vec g t (H.lin K g f v) :=
  (H.answer _ g f).val_vec g (.id T) v

lemma send_sp (z : (p : T) = 0) (f : Arrow X Y s t)
    {a : X.K →+* T} {b : Y.K →+* T}
    (e : s = a.comp X.π) (d : t = b.comp Y.π)
    (x : X.U.E.atPt a) :
    H.send K (.of_char z) f (H.sp z e x) =
      K.sp z d ((X.U.mapOver Y.U (f.eval (.id T) z e d)).here x) :=
  (H.answer _ (.of_char z) f).val_sp (.id T) z e d x

lemma send_bc (g : WTest p T) (h : WTest p S) (f : Arrow X Y s t) (φ : T →+* S) :
    H.send K h (f.bc φ rfl rfl) = (H.answer K.toShell g f).val h φ :=
  H.send_eq K h _ ((H.answer _ g f).bc φ)

lemma map_send (g : WTest p T) (h : WTest p S) (f : Arrow X Y s t)
    {s' : X.R →+* S} {t' : Y.R →+* S}
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (x : H.H s) :
    K.map g h φ ht (H.send K g f x) =
      H.send K h (f.bc φ hs ht) (H.map g h φ hs x) := by
  subst s' t'
  rw [send_bc _ _ g]
  exact (H.answer _ g f).nat g h φ (RingHom.comp_id φ) x

lemma map_lin (g : WTest p T) (h : WTest p S) (f : Arrow X Y s t)
    {s' : X.R →+* S} {t' : Y.R →+* S}
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (v : X.M T) :
    φ ∘ (H.lin K g f v) = H.lin K h (f.bc φ hs ht) (φ ∘ v) := by
  apply K.vec_inj h t'
  rw [← K.map_vec g h φ ht,← send_vec,map_send _ _ _ _ _ φ hs ht,Shell.map_vec,send_vec]

lemma send_jet (g : WTest p T) (f : Arrow X Y s t) (v : X.M T) :
    H.send K g.dualNumber (f.bc (algebraMap T T[ε]) rfl rfl) (H.jet g s v) =
      K.jet g t (H.lin K g f v) := by
  rw [send_bc _ _ g]
  exact (H.answer _ g f).val_jet g (.id T) v

end Initial
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
