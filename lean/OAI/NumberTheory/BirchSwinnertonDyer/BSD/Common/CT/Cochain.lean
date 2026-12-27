module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Decor

/-!
# Čech differential and prisms

Write the alternating deletion operator and the usual prism homotopy
on **all functions**, checking naturality. Then we use them on Čech
cochains with values in a line bundle and depending on decoration tuples.
Also we introduce arrows between lines.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

namespace Simplex

variable {A B C : Type} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

abbrev Fn (A : Type) (X : Type*) (n : ℕ) := (Fin n → A) → X

def head {n : ℕ} (a : A) (s : Fn A X (n+1)) : Fn A X n := fun v => s (Fin.cons a v)

/-- Alternating deletion, recursively. -/
def del : {n : ℕ} → Fn A X n → Fn A X (n+1)
  | 0, s => fun v => s (Fin.tail v)
  | _+1, s => fun v => s (Fin.tail v) - del (head (v 0) s) (Fin.tail v)

variable {n : ℕ}

@[simp] theorem del_zero (s : Fn A X 0) (v : Fin 1 → A) :
    del s v = s (Fin.tail v) := rfl

@[simp] theorem del_cons (s : Fn A X (n+1)) (a : A) (v : Fin (n+1) → A) :
    del s (Fin.cons a v) = s v - del (head a s) v := by
  simp only [del, Fin.cons_zero, Fin.tail_cons]

theorem head_del (a : A) (s : Fn A X (n+1)) :
    head a (del s) = s - del (head a s) :=
  funext (del_cons s a)

theorem del_naturality {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
    (u : A → B) (h : F) (s : Fn A X n) (t : Fn B Y n)
    (e : ∀ v, h (s v) = t (u ∘ v)) (v : Fin (n+1) → A) :
    h (del s v) = del t (u ∘ v) := by
  induction n with
  | zero => exact e (Fin.tail v)
  | succ n ih =>
    rw [← Fin.cons_self_tail v, Fin.comp_cons, del_cons, del_cons, map_sub]
    exact congrArg₂ _ (e _) (ih _ _ (fun w => (e _).trans (congrArg t (Fin.comp_cons ..))) _)

theorem del_sub (s t : Fn A X n) : del (s-t) = del s - del t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext v
    rw [← Fin.cons_self_tail v, Pi.sub_apply, del_cons, del_cons, del_cons]
    rw [show head (v 0) (s-t) = head _ s - head _ t from rfl, ih]
    simp only [Pi.sub_apply]
    abel

theorem del_del (s : Fn A X n) : del (del s) = 0 := by
  induction n with
  | zero =>
    ext v
    rw [del]
    change s _ - s _ = 0
    exact sub_eq_zero.mpr (congrArg _ (Subsingleton.elim ..))
  | succ n ih =>
    ext v
    rw [← Fin.cons_self_tail v, del_cons, head_del, del_sub, ih, sub_zero, sub_self]
    rfl

variable (f g : A → B)

/-- Prism operator for two possible vertex maps f,g.
Recursive step: split off the first interpolating simplex, in which
the switch from f to g is made at vertex 0. -/
def prism : {n : ℕ} → Fn B X (n+1) → Fn A X n
  | 0, _ => 0
  | _+1, s => fun v =>
    head (f (v 0)) s (g ∘ v) - prism (head (f (v 0)) s) (Fin.tail v)

theorem prism_sub (s t : Fn B X (n+1)) : prism f g (s-t) = prism f g s - prism f g t := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    ext v
    simp only [prism, Pi.sub_apply]
    rw [show head (f (v 0)) (s-t) = head _ s - head _ t from rfl, ih]
    simp only [Pi.sub_apply]
    abel

@[simp] theorem prism_zero : prism f g (0 : Fn B X (n+1)) = 0 := by
  simpa using prism_sub f g (0 : Fn B X (n+1)) 0

theorem prism_naturality {A' B' : Type} (f' g' : A' → B')
    (u : A → A') (w : B → B')
    (hf : ∀ a, w (f a) = f' (u a)) (hg : ∀ a, w (g a) = g' (u a))
    {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y]
    (h : F) (s : Fn B X (n+1)) (t : Fn B' Y (n+1))
    (e : ∀ v, h (s v) = t (w ∘ v)) (v : Fin n → A) :
    h (prism f g s v) = prism f' g' t (u ∘ v) := by
  induction n with
  | zero => exact map_zero h
  | succ n ih =>
    have e' : ∀ l, h (head (f (v 0)) s l) = head (f' ((u ∘ v) 0)) t (w ∘ l) := by
      intro l
      unfold head
      rw [e, Fin.comp_cons, hf]
      rfl
    simp only [prism, map_sub]
    refine congrArg₂ _ ((e' _).trans ?_) (ih _ _ e' _)
    exact congrArg _ (funext fun i => hg (v i))

theorem head_prism (s : Fn B X (n+2)) (a : A) :
    head a (prism f g s) =
      (fun v => head (g a) (head (f a) s) (g ∘ v)) - prism f g (head (f a) s) := by
  ext v
  simp [head, prism, Fin.comp_cons]

theorem del_comp (s : Fn B X n) (v : Fin (n+1) → A) :
    del (fun w => s (g ∘ w)) v = del s (g ∘ v) :=
  del_naturality g (AddMonoidHom.id X) (fun w => s (g ∘ w)) s (fun _ => rfl) v

theorem homotopy (s : Fn B X (n+1)) (v : Fin (n+1) → A) :
    prism f g (del s) v + del (prism f g s) v = s (g ∘ v) - s (f ∘ v) := by
  induction n with
  | zero =>
    have t : Fin.cons (f (v 0)) (Fin.tail (g ∘ v)) = f ∘ v := by
      rw [Subsingleton.elim (Fin.tail (g ∘ v)) (Fin.tail (f ∘ v))]
      exact Fin.cons_self_tail (f ∘ v)
    simp [prism, head, t]
  | succ n ih =>
    have goal (a : A) (w : Fin (n+1) → A) :
        let v := Fin.cons a w
        prism f g (del s) v + del (prism f g s) v = s (g ∘ v) - s (f ∘ v) := by
      dsimp only
      rw [del_cons, head_prism, del_sub, Pi.sub_apply, del_comp]
      rw [prism]
      simp only [Fin.comp_cons, Fin.cons_zero, Fin.tail_cons]
      rw [head_del, Pi.sub_apply, del_cons, prism_sub, Pi.sub_apply]
      have h := ih (head (f a) s) w
      unfold head at *
      linear_combination (norm := abel) h
    rw [← Fin.cons_self_tail v]; exact goal _ _

end Simplex

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  {X Y Z : Sch R} {f : R →+* S} {g : R →+* T} {h : R →+* U}

/-- Degree n cochains, i.e., sections with n+1 decorations. -/
abbrev C (L : LineBundle X) (D : Decor X) (n : ℕ) := Form L (D.tuple (n+1))

open Simplex

variable {L : LineBundle X} {D : Decor X} {n : ℕ}

/-- Čech differential (alternating deletion). -/
def δ : C L D n →ₗ[R] C L D (n+1) :=
  let d (α : C L D n) : C L D (n+1) := {
    app := fun x => del (α.app x)
    naturality := fun i w e =>
      del_naturality (D.map i w e) (L.map i w e) _ _ (α.naturality i w e) }
  let sub (α β : C L D n) : d (α - β) = d α - d β :=
    Form.ext fun x v => congrFun (del_sub (α.app x) (β.app x)) v
  { toFun := d
    map_add' := fun α β => sub_eq_iff_eq_add.mp <|
      (sub (α+β) β).symm.trans (congrArg d (add_sub_cancel_right ..))
    map_smul' := fun r α => Form.ext fun {_} _ {f} x v =>
      (del_naturality id (DistribSMul.toAddMonoidHom _ (f r))
        (α.app x) ((r • α).app x) (fun _ => rfl) v).symm }

theorem δ_app (α : C L D n) (x : X.pt f) :
    (δ α).app x = del (α.app x) := rfl

@[simp] theorem δδ (α : C L D n) : δ (δ α) = 0 :=
  Form.ext fun x v => congrFun (del_del (α.app x)) v

def boundaries : (n : ℕ) → Submodule R (C L D n)
  | 0 => ⊥
  | _ + 1 => LinearMap.range δ

/-- Exactness of the unaugmented Čech complex. -/
def Acyclic (L : LineBundle X) (D : Decor X) : Prop :=
  ∀ {n} (α : C L D n), δ α = 0 → α ∈ boundaries n

/-- The choice of a map of decorations is immaterial on cohomology. -/
theorem pre_sub {E : Decor X} (f g : E.Hom D) (α : C L D n) (h : δ α = 0) :
    α.pre (g.tuple _) - α.pre (f.tuple _) ∈ boundaries n := by
  let p : Form L (E.tuple n) := {
    app := fun x => prism (f.app x) (g.app x) (α.app x)
    naturality := fun i w e =>
      prism_naturality _ _ _ _ (E.map i w e) (D.map i w e)
        (f.naturality i w e) (g.naturality i w e)
        (L.map i w e) _ _ (α.naturality i w e) }
  have hp {S} [CommRing S] {i : R →+* S} (x : X.pt i) (v : Fin (n+1) → E.obj x) :
      (α.pre (g.tuple _) - α.pre (f.tuple _)).app x v = del (p.app x) v := by
    have e := (homotopy (f.app x) (g.app x) (α.app x) v).symm
    have z : del (α.app x) = 0 := congr($(h).app x)
    rw [z, prism_zero, Pi.zero_apply, zero_add] at e
    exact e
  cases n with
  | zero => exact (show _ = 0 from Form.ext hp)
  | succ n => exact ⟨p, (Form.ext hp).symm⟩

/-- Homomorphism of lines. -/
structure Arr (L M : LineBundle X) where
  app {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f) :
    L.fiber x →ₗ[S] M.fiber x
  naturality {S T : Type} [CommRing S] [CommRing T]
    {f : R →+* S} {g : R →+* T} {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y) (a : L.fiber x) :
    M.map i w e (app x a) = app y (L.map i w e a)

namespace Arr

variable {M N : LineBundle X}

@[instance_reducible]
def iso (e : L.Iso M) : Arr L M :=
  ⟨fun x => (e.app x).toLinearMap, e.naturality⟩

variable (φ : Arr L M)

@[instance_reducible]
def bc (f : R →+* S) : Arr (L.bc f) (M.bc f) :=
  ⟨φ.app, fun i w e => φ.naturality i (right_whisker f w) e⟩

@[instance_reducible]
def thenDo (ψ : Arr M N) : Arr L N := {
  app := fun x => (ψ.app x).comp (φ.app x)
  naturality := fun i w e a => by simp [φ.naturality, ψ.naturality] }

@[instance_reducible]
def forms : Form L D →ₗ[R] Form M D where
  toFun α :=
    { app := fun x d => φ.app x (α.app x d)
      naturality := fun i w e d => by rw [φ.naturality, α.naturality] }
  map_add' _ _ := Form.ext fun x _ => map_add (φ.app x) ..
  map_smul' _ _ := Form.ext fun x _ => map_smul (φ.app x) ..

theorem forms_δ (α : C L D n) :
    φ.forms (δ α) = δ (φ.forms α) :=
  Form.ext fun x v => del_naturality id (φ.app x)
    (α.app x) ((φ.forms α).app x) (fun _ => rfl) v

theorem forms_mem {α : C L D n} (h : α ∈ boundaries n) :
    φ.forms α ∈ boundaries n := by
  cases n with
  | zero =>
    rw [show α = 0 from h, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨β,rfl⟩ := h
    exact ⟨_, (φ.forms_δ β).symm⟩

def IsIso : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f),
    Function.Bijective (φ.app x)

theorem iso_isIso (e : L.Iso M) : (iso e).IsIso :=
  fun x => (e.app x).bijective

theorem thenDo_isIso (ψ : Arr M N) (h : φ.IsIso) (k : ψ.IsIso) : (φ.thenDo ψ).IsIso :=
  fun x => (k x).comp (h x)

variable {φ}

theorem IsIso.reflect (h : φ.IsIso) (α : C L D n)
    (b : φ.forms α ∈ boundaries n) : α ∈ boundaries n := by
  let ψ : Arr M L := {
    app := fun x => (LinearEquiv.ofBijective _ (h x)).symm.toLinearMap
    naturality := fun {_ _ _ _ _ _ x y} i w e a => by
      apply (h y).injective
      rw [← φ.naturality]
      exact (congrArg (M.map i w e) ((LinearEquiv.ofBijective _ (h x)).apply_symm_apply a)).trans
        ((LinearEquiv.ofBijective _ (h y)).apply_symm_apply _).symm }
  have e : ψ.forms (φ.forms α) = α :=
    Form.ext fun x d => (LinearEquiv.ofBijective _ (h x)).symm_apply_apply _
  exact e ▸ ψ.forms_mem b

end Arr

theorem Acyclic.of_iso {M : LineBundle X} (iso : L.Iso M)
    (h : Acyclic M D) : Acyclic L D := by
  intro n α ha
  apply Arr.IsIso.reflect (Arr.iso_isIso iso)
  apply h
  rw [← Arr.forms_δ, ha, map_zero]

/-- Our probes are both lifting (Jouanolou style) and have affine Čech nerve. -/
structure Decor.Probe (D : Decor X) : Prop where
  full : D.Full
  representable (n : ℕ) : (D.tuple (n+1)).Representable

theorem Decor.Probe.bc (h : D.Probe) (f : R →+* S) :
    (D.bc f).Probe where
  full x := h.full x
  representable n := (h.representable n).bc f

/-- We can lift decoratively to full decorations:
choose the extra decoration just once at a universal point. -/
theorem Decor.Probe.lift (h : D.Probe) (E : Decor X) (g : E.Full) : Nonempty (D.Hom E) := by
  obtain ⟨S,_,_,x,d,a⟩ := h.representable 0
  obtain ⟨e⟩ := g x
  obtain ⟨F,_⟩ := a.extend e
  exact ⟨⟨fun x d => F.app x (fun _ => d), fun i w e d => F.naturality i w e (fun _ => d)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
