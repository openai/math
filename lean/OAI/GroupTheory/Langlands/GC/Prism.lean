module

public import OAI.GroupTheory.Langlands.GC.GMod.Cochains
import Mathlib.Tactic.Abel

/-!
# Changing vertices and conjugation

Two equivariant vertex maps agree on cohomology by the prism homotopy.
-/

public section

namespace OAI.GroupTheory.Langlands.GC

variable {X Y : Type}

namespace Row

variable (u v : X → Y) {M : Type} [AddCommGroup M] {n : ℕ}

/-- Alternating sum with u on left and v on right, overlapping at a vertex. -/
@[expose] def prism : ∀ {n : ℕ}, (Row Y (n+1) → M) → Row X n → M
  | 0, _, _ => 0
  | _+1, f, t => f (u t.1, v t.1, map v t.2) - prism (fun z ↦ f (u t.1,z)) t.2

theorem prism_cons (f : Row Y (n+2) → M) (x xs) :
    prism u v f (x,xs) =
      f (u x,v x,map v xs) - prism u v (fun z ↦ f (u x,z)) xs := rfl

theorem prism_sub (f g : Row Y (n+1) → M) :
    prism u v (fun z ↦ f z - g z) = fun t ↦ prism u v f t - prism u v g t := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    funext t
    obtain ⟨x,xs⟩ := t
    rw [prism_cons,prism_cons,prism_cons,
      ih (fun z ↦ f (u x,z)) (fun z ↦ g (u x,z))]
    exact sub_sub_sub_comm ..

theorem prism_zero : prism u v (n := n) (fun _ ↦ (0 : M)) = fun _ ↦ 0 := by
  simpa only [sub_self] using prism_sub u v (n := n) (fun _ ↦ (0 : M)) (fun _ ↦ 0)

theorem homotopy (f : Row Y (n+1) → M) (t) :
    cob (prism u v f) t + prism u v (cob f) t =
      f (map v t) - f (map u t) := by
  induction n with
  | zero =>
    rcases t with ⟨x,_⟩
    exact show 0 + ((f (v x,()) - f (u x,())) - 0) = _ from by rw [sub_zero, zero_add]; rfl
  | succ n ih =>
    obtain ⟨x,xs⟩ := t
    let g z := f (u x,z)
    let h z := g (v x,z)
    change prism u v f xs - cob (fun t ↦ h (map v t) - prism u v g t) xs +
      (f (v x,map v xs) - (g (map v xs) - cob h (map v xs)) -
        prism u v (fun z ↦ f z - cob g z) xs) = f (v x,map v xs) - g (map u xs)
    rw [prism_sub, cob_sub (fun t ↦ h (map v t))]
    dsimp only
    rw [cob_map v h]
    rw [eq_sub_of_add_eq (ih g xs)]
    abel

theorem prism_nat (a : X → X) (b : Y → Y) (l : M →+ M)
    (hu : ∀ x, u (a x) = b (u x)) (hv : ∀ x, v (a x) = b (v x))
    (f g : Row Y (n+1) → M) (h : ∀ t, g (map b t) = l (f t)) (s) :
    prism u v g (map a s) = l (prism u v f s) := by
  induction n with
  | zero => exact (map_zero l).symm
  | succ n ih =>
    obtain ⟨x,xs⟩ := s
    rw [map_cons, prism_cons, prism_cons, hu, hv, map_map, map_congr hv, ← map_map,
      map_sub, ← h]
    exact congrArg _ (ih _ _ (fun t ↦ h (u x,t)) xs)

theorem continuous_prism_aux [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    {Z : Type} [TopologicalSpace Z]
    (hu : Continuous u) (hv : Continuous v)
    (f : Z → Row Y (n+1) → M) (hf : Continuous (Function.uncurry f))
    (s : Z → Row X n) (hs : Continuous s) :
    Continuous (fun z ↦ prism u v (f z) (s z)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have a := hu.comp hs.fst
    have b : Continuous (fun z ↦
        ((u (s z).1, v (s z).1, map v (s z).2) : Row Y (n+2))) :=
      a.prodMk ((hv.comp hs.fst).prodMk ((continuous_map hv).comp hs.snd))
    have c : Continuous (fun z : Z × Row Y (n+1) ↦
        ((u (s z.1).1,z.2) : Row Y (n+2))) :=
      (a.comp continuous_fst).prodMk continuous_snd
    exact (hf.comp (continuous_id.prodMk b)).sub <|
      ih (fun z t ↦ f z (u (s z).1,t)) (hf.comp (continuous_fst.prodMk c)) _ hs.snd

end Row

variable [TopologicalSpace X] [TopologicalSpace Y]
  {G : Type} [Group G] [TopologicalSpace G]

namespace GMod

/-- Equivariant map of vertices. -/
structure Vert (a : G → X → X) (b : G → Y → Y) where
  f : X → Y
  cont : Continuous f
  comm : ∀ g x, f (a g x) = b g (f x)

namespace Vert

variable {a : G → X → X} {b : G → Y → Y} (u v : Vert a b)
  (A : GMod G) {i : ℕ}

@[expose] def pull : Cx.Hom (A.homog b) (A.homog a) :=
  change u.f (AddMonoidHom.id _) u.cont continuous_id
    (fun g ↦ ⟨g,u.comm g,fun _ ↦ rfl⟩)

theorem pull_val (x) (t) :
    ((u.pull A).f i x).1 t = x.1 (Row.map u.f t) := rfl

theorem agree (x) : (v.pull A).h i x = (u.pull A).h i x := by
  obtain ⟨x,hx,rfl⟩ := (A.homog b).exists_cls x
  rw [Cx.Hom.h_cls _ hx,Cx.Hom.h_cls _ hx,
    Cx.cls_eq _ ((v.pull A).cycle hx) ((u.pull A).cycle hx)]
  have hc : Row.cob x.1 = fun _ ↦ 0 := congrArg Subtype.val hx
  have h (t) : Row.cob (Row.prism u.f v.f x.1) t =
      ((v.pull A).f i x - (u.pull A).f i x).1 t := by
    have l := Row.homotopy u.f v.f x.1 t
    rw [hc,Row.prism_zero] at l
    exact (add_zero _).symm.trans l
  cases i with
  | zero =>
    rw [Cx.mem_boundaries_zero]
    exact Subtype.ext (funext fun t ↦ (h t).symm)
  | succ i =>
    refine ⟨⟨Row.prism u.f v.f x.1,
      Row.continuous_prism_aux _ _ u.cont v.cont (fun _ ↦ x.1)
        (x.2.1.comp continuous_snd) _ continuous_id, ?_⟩, Subtype.ext (funext h)⟩
    exact fun g ↦ Row.prism_nat _ _ _ _ _ (u.comm g) (v.comm g) _ _ (x.2.2 g)

theorem inverse (w : Vert b a) (x) :
    (w.pull A).h i ((u.pull A).h i x) = x := by
  let e : Vert b b :=
    ⟨fun y ↦ u.f (w.f y), u.cont.comp w.cont,
      fun _ _ ↦ by rw [w.comm,u.comm]⟩
  let r : Vert b b := ⟨fun y ↦ y, continuous_id, fun _ _ ↦ rfl⟩
  rw [Cx.Hom.h_comp _ _ (e.pull A), agree r e]
  · exact Cx.Hom.h_id (r.pull A) (fun x ↦ Subtype.ext <|
      funext fun t ↦ congrArg x.1 (Row.map_id t)) _
  · exact fun x ↦ Subtype.ext (funext fun t ↦ congrArg x.1 (Row.map_map _ _ t))

theorem bijective (w : Vert b a) (i) :
    Function.Bijective ((u.pull A).h i) :=
  ⟨Function.LeftInverse.injective (inverse u A w),
   Function.LeftInverse.surjective (inverse w A u)⟩

end Vert

variable {J : Type} [Group J] [TopologicalSpace J]
  (A : GMod G) (r s : J →ₜ* G) (g : G) (h : ∀ a, g * r a = s a * g)

/-- Coefficient identification along conjugate maps. -/
@[expose] def conj (h : ∀ a, g * r a = s a * g) : Hom (A.res r) (A.res s) where
  f := A.ρ g
  cont := A.continuous_act_const g
  comm _ _ := by rw [res_act,res_act,← A.act_mul,← A.act_mul,h]

theorem resH_conj [IsTopologicalGroup G] (i x) :
    (A.conj r s g h).H i (A.resH r i x) = A.resH s i x := by
  let a : J → J → J := (· * ·)
  let b j t := s j * t
  let B := A.res s
  let f : Cx.Hom A.cx (B.homog b) :=
    change (fun t ↦ t) (AddMonoidHom.id _) continuous_id continuous_id
      (fun j ↦ ⟨s j, fun _ ↦ rfl, fun _ ↦ rfl⟩)
  have fv (y) (t) : (f.f i y).1 t = y.1 t := congrArg y.1 (Row.map_id t)
  let u : Vert a b := ⟨s, s.continuous, map_mul s⟩
  let v : Vert a b :=
    ⟨fun j ↦ g * r j, continuous_const.mul r.continuous, fun j k ↦
      show g * r (j*k) = s j * _ by rw [map_mul,← mul_assoc,h,mul_assoc]⟩
  calc
    _ = (v.pull B).h i (f.h i x) := by
      unfold Hom.H resH
      rw [← Cx.Hom.comp_h (v.pull B) f]
      refine Cx.Hom.h_comp _ _ _ (fun y ↦ Subtype.ext (funext fun t ↦ ?_)) _
      change A.ρ g (y.1 (Row.map r t)) = (f.f i y).1 (Row.map v.f t)
      rw [fv,← y.2.2 g,Row.map_map]
    _ = (u.pull B).h i (f.h i x) := u.agree v B _
    _ = _ := Cx.Hom.h_comp _ _ (A.restrict s)
      (fun y ↦ Subtype.ext (funext fun t ↦ fv y (Row.map s t))) _

theorem resH_zero_conj [IsTopologicalGroup G] (i x)
    (h : ∀ a, g * r a = s a * g) (hx : A.resH r i x = 0) :
    A.resH s i x = 0 := by
  rw [← A.resH_conj r s g h,hx,map_zero]

end GMod

end OAI.GroupTheory.Langlands.GC
