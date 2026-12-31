module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Env.Disk

/-!
# Mixed relative thickening

Two factors: the envelope over R and the ring A. The relative differential
kills the first factor.
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix

variable {R A : Type} [CommRing R] [CommRing A]
  (d : ℕ) (x : R →+* A) (I : Type)

abbrev B := Env.shell d x I
abbrev T (d : ℕ) (A : Type) [CommRing A] (I : Type) :=
  Env.shell d (RingHom.id A) I

open Env

def f : B d x I →+* T d A I :=
  lift 0 (d+1) x I ((const d (.id A) I).comp x) (var d (.id A) I)
    (eval d (.id A) I) (.id A) (map_zero _)
    (fun _ ↦ eval_c ..) (fun _ _ ↦ eval_v ..) (eval_nil ..)

lemma f_c (r) : f d x I (const d x I r) = const d (.id A) I (x r) := by
  rw [f,lift_c]
  rfl

lemma f_v (i a) : f d x I (var d x I i a) = var d (.id A) I i a := by
  rw [f,lift_v]

lemma eval_f : (eval d (.id A) I).comp (f d x I) = eval d x I := by
  refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · rw [RingHom.comp_apply,f_c,eval_c,eval_c]; rfl
  · rw [RingHom.comp_apply,f_v,eval_v,eval_v]

@[instance_reducible]
def tube : Basin where
  n := d+1
  B := B d x I
  T := T d A I
  f := f d x I
  I := RingHom.ker (eval d (.id A) I)

local notation "P" => tube d x I

def right : Basin.Hom (Basin.plain (d+1) x) (P) where
  u := const d (.id A) I
  bound := le_rfl
  ideal {a} h := by
    have : a = 0 := h
    rw [this,map_zero]
    exact Ideal.zero_mem _
  zero b := by erw [← f_c d x I b]; exact (P).slope_const _

def c : A →+* (P).FormsQ := (P).c.comp (const d (.id A) I)

def D := (P).slope.comp (c d x I).toAddMonoidHom

def atom (i a) := (P).c (var d (.id A) I i a)

lemma slope_atom (i a) : (P).slope (atom d x I i a) = 0 := by
  rw [atom,← f_v d x]
  exact (P).slope_const _

lemma ext {S : Type} [Ring S] (g h : (P).FormsQ →+* S)
    (hc : ∀ a, g (c d x I a) = h (c d x I a))
    (hd : ∀ a, g (D d x I a) = h (D d x I a))
    (hv : ∀ i a, g (atom d x I i a) = h (atom d x I i a)) :
    ∀ z, g z = h z := by
  have e (z) : g ((P).c z) = h ((P).c z) ∧
      g ((P).slope ((P).c z)) = h ((P).slope ((P).c z)) := by
    induction z using Env.induction with
    | cst => exact ⟨hc _,hd _⟩
    | atom i a =>
      refine ⟨hv ..,?_⟩
      change g ((P).slope (atom ..)) = h ((P).slope (atom ..))
      rw [slope_atom,map_zero,map_zero]
    | add _ _ i j => simp only [map_add,i.1,j.1,i.2,j.2,and_self]
    | mul _ _ i j => simp only [map_mul,Basin.slope_c_mul,map_add,i.1,j.1,i.2,j.2,and_self]
  intro z
  induction z using Basin.induction with
  | base => exact (e _).1
  | head _ _ i => rw [map_mul,map_mul,i,(e _).2]
  | add _ _ i j => rw [map_add,map_add,i,j]

def unright [IsEmpty I] : Basin.Hom (P) (Basin.plain (d+1) x) where
  u := eval d (.id A) I
  bound := le_rfl
  ideal h := h
  zero b := by
    have e := DFunLike.congr_fun (eval_f d x I) b
    change eval _ _ _ ((P).f b) = _ at e
    rw [e]
    clear e
    have : ∃ r, const d x I r = b := by
      induction b using Env.induction with
      | cst => exact ⟨_,rfl⟩
      | atom i => exact isEmptyElim i
      | add _ _ i j =>
        obtain ⟨r,rfl⟩ := i; obtain ⟨s,rfl⟩ := j
        exact ⟨_,map_add _ r s⟩
      | mul _ _ i j =>
        obtain ⟨r,rfl⟩ := i; obtain ⟨s,rfl⟩ := j
        exact ⟨_,map_mul _ r s⟩
    obtain ⟨r,rfl⟩ := this
    rw [eval_c]
    exact (Basin.plain (d+1) x).slope_const r


lemma left_right [IsEmpty I] (z) :
    (unright d x I).map ((right d x I).map z) = z :=
  (right d x I).cancel _ (fun _ ↦ eval_c ..) z

lemma right_left [IsEmpty I] (z) :
    (right d x I).map ((unright d x I).map z) = z := by
  have e : (const d (.id A) I).comp (eval d (.id A) I) = .id _ :=
    Env.ext (fun _ ↦ by rw [RingHom.comp_apply,eval_c]; rfl) (fun i ↦ isEmptyElim i)
  exact (unright d x I).cancel _ (DFunLike.congr_fun e) z

section

variable {A' : Type} [CommRing A'] {d e : ℕ} {I J : Type}
  (y : R →+* A') (φ : A →+* A') (hφ : ∀ r, φ (x r) = y r)
  (g : I → J) (h : e ≤ d)

def moveT : T d A I →+* T e A' J :=
  lift 0 (d+1) (.id A) I ((const e (.id A') J).comp φ)
    (fun i a ↦ var e (.id A') J (g i) (φ a)) (eval e (.id A') J)
    φ (map_zero _) (fun _ ↦ eval_c ..) (fun _ _ ↦ eval_v ..)
    (bot_unique ((Ideal.pow_le_pow_right (Nat.succ_le_succ h)).trans (eval_nil ..).le))

lemma moveT_c (a) : moveT φ g h (const d (.id A) I a) =
    const e (.id A') J (φ a) := by rw [moveT,lift_c]; rfl

lemma moveT_v (i a) : moveT φ g h (var d (.id A) I i a) =
    var e (.id A') J (g i) (φ a) := by rw [moveT,lift_v]

lemma moveT_eval :
    (eval e (.id A') J).comp (moveT φ g h) = φ.comp (eval d (.id A) I) := by
  refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · rw [RingHom.comp_apply,moveT_c,eval_c,RingHom.comp_apply,eval_c]; rfl
  · rw [RingHom.comp_apply,moveT_v,eval_v,RingHom.comp_apply,eval_v]

abbrev moveB : B d x I →+* B e y J :=
  push x y φ hφ g dvd_rfl (Nat.succ_le_succ h)

lemma moveT_f :
    (moveT φ g h).comp (f d x I) = (f e y J).comp (moveB x y φ hφ g h) := by
  refine Env.ext (fun _ ↦ ?_) (fun _ _ ↦ ?_)
  · rw [RingHom.comp_apply,f_c,moveT_c,hφ,RingHom.comp_apply,moveB,push_c,f_c]
  · rw [RingHom.comp_apply,f_v,moveT_v,RingHom.comp_apply,moveB,push_v,f_v]

def move : Basin.Hom (tube d x I) (tube e y J) where
  u := moveT φ g h
  bound := Nat.succ_le_succ h
  ideal {a} ha := by
    change eval d _ I a = 0 at ha
    change ((eval e _ J).comp (moveT φ g h)) a = 0
    rw [moveT_eval,RingHom.comp_apply,ha,map_zero]
  zero b := by
    have e' := DFunLike.congr_fun (moveT_f x y φ hφ g h) b
    rw [RingHom.comp_apply] at e'
    erw [e']
    exact (tube e y J).slope_const _

lemma move_c (a) :
    (move x y φ hφ g h).map (c d x I a) = c e y J (φ a) :=
  ((move x y φ hφ g h).map_c _).trans
    (congrArg (tube e y J).c (moveT_c φ g h _))

lemma move_D (a) :
    (move x y φ hφ g h).map (D d x I a) = D e y J (φ a) := by
  change (move x y φ hφ g h).map ((tube d x I).slope (c d x I a)) = _
  rw [Basin.Hom.map_slope,move_c]
  rfl

lemma move_atom (i a) :
    (move x y φ hφ g h).map (atom d x I i a) =
      atom e y J (g i) (φ a) :=
  ((move x y φ hφ g h).map_c _).trans
    (congrArg (tube e y J).c (moveT_v φ g h _ _))

lemma move_base (b) :
    (move x y φ hφ g h).map ((tube d x I).base b) =
      (tube e y J).base (moveB x y φ hφ g h b) :=
  ((move x y φ hφ g h).map_c _).trans
    (congrArg (tube e y J).c (DFunLike.congr_fun (moveT_f x y φ hφ g h) b))

lemma move_id :
    (move x x (.id A) (fun _ ↦ rfl) (id (α:=I)) (le_refl d)).map =
      .id _ := by
  apply RingHom.ext
  apply Mix.ext
  · intro; rw [move_c]; rfl
  · intro; rw [move_D]; rfl
  · intro _ _; rw [move_atom]; rfl

lemma move_comp {A'' : Type} [CommRing A''] {K : Type} {r : ℕ}
    (z : R →+* A'') (ψ : A' →+* A'') (hψ : ∀ s, ψ (y s) = z s)
    (k : J → K) (l : r ≤ e) :
    (move y z ψ hψ k l).map.comp (move x y φ hφ g h).map =
      (move x z (ψ.comp φ) (fun _ ↦ by rw [RingHom.comp_apply,hφ,hψ]) (k ∘ g)
        (l.trans h)).map := by
  apply RingHom.ext
  apply Mix.ext
  · intro; rw [RingHom.comp_apply,move_c,move_c,move_c]; rfl
  · intro; rw [RingHom.comp_apply,move_D,move_D,move_D]; rfl
  · intro _ _; rw [RingHom.comp_apply,move_atom,move_atom,move_atom]; rfl

end

abbrev face {I J : Type} (g : I → J) :=
  move x x (.id A) (fun _ ↦ rfl) g (le_refl d)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Mix
