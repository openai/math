module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Arrow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function

variable {R : Type} [CommRing R] {X Y Z : Type}
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- A regular presentation of a prescribed module. -/
def Ticket (d : Module.End R X) (A : Type) [AddCommGroup A] [Module R A] : Prop :=
  Injective d ∧ ∃ q : X →ₗ[R] A, Function.Exact d q ∧ Surjective q

namespace Ticket

variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {s : Module.End R X} {t : Module.End R Y} {u : Module.End R Z}

lemma transport (h : Ticket s A) (e : A ≃ₗ[R] B) : Ticket s B := by
  obtain ⟨i,q,h,v⟩ := h
  refine ⟨i,e.toLinearMap.comp q,fun x => ?_,e.surjective.comp v⟩
  change e (q x) = 0 ↔ _
  rw [← map_zero e, e.injective.eq_iff, h x]

/-- Discard an invariant kernel with invertible operator. -/
lemma pull (h : Ticket t A) (f : X →ₗ[R] Y) (v : Surjective f)
    (comm : ∀ x, f (s x) = t (f x))
    (inj : ∀ x, f x = 0 → s x = 0 → x = 0)
    (lift : ∀ x, f x = 0 → ∃ z, s z = x) :
    Ticket s A := by
  obtain ⟨i,q,e,vq⟩ := h
  refine ⟨?_,q.comp f,fun x => ?_,vq.comp v⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact inj x (i (by rw [← comm,hx,map_zero,map_zero])) hx
  · change q (f x) = 0 ↔ _
    rw [e (f x)]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := v y
      obtain ⟨w,w'⟩ := lift (x - s z) (by rw [map_sub,comm,hy,sub_self])
      exact ⟨w+z,by rw [map_add,w',sub_add_cancel]⟩
    · rintro ⟨z,rfl⟩; exact ⟨_,(comm z).symm⟩

lemma via (h : Ticket t A) (f : X →ₗ[R] Y) (hf : Bijective f)
    (comm : ∀ x, f (s x) = t (f x)) : Ticket s A :=
  h.pull f hf.2 comm (fun _ e _ => hf.1 (e.trans (map_zero _).symm))
    (fun _ e => ⟨0,hf.1 (by rw [e,map_zero,map_zero])⟩)

lemma glue (hs : Ticket s A) (hu : Ticket u B)
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (i : Injective f)
    (e : Function.Exact f g) (v : Surjective g)
    (st : ∀ x, f (s x) = t (f x))
    (tu : ∀ y, g (t y) = u (g y))
    (r : R) (left : Bijective (fun a : A => r • a))
    (right : ∀ b : B, r • b = 0) :
    Ticket t (A × B) := by
  obtain ⟨si,q,sq,qv⟩ := hs
  obtain ⟨ui,p,up,pv⟩ := hu
  have gf (x) : g (f x) = 0 := (e _).mpr ⟨x,rfl⟩
  have cancel {x y} (h : t y = f x) : ∃ z, s z = x ∧ f z = y := by
    have hy : g y = 0 := ui (by rw [←tu,h,gf,map_zero])
    obtain ⟨z,rfl⟩ := (e _).mp hy
    exact ⟨z,i ((st _).trans h),rfl⟩
  have inj : Injective t := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := cancel (hy.trans (map_zero _).symm)
    rw [si (hx.trans (map_zero _).symm),map_zero]
  let b := p.comp g
  have solve (y) (hy : b y = 0) : ∃ a x, y - t a = f x := by
    obtain ⟨z,hz⟩ := (up _).mp hy
    obtain ⟨a,rfl⟩ := v z
    have h : g (y - t a) = 0 := by rw [map_sub,tu,hz,sub_self]
    obtain ⟨x,hx⟩ := (e _).mp h
    exact ⟨a,x,hx.symm⟩
  choose a c hc using fun y => solve (r • y) (by rw [map_smul,right])
  have uniq (y a' x) (h : r • y - t a' = f x) : q (c y) = q x := by
    have l : t (a' - a y) = f (c y - x) := by
      rw [map_sub,map_sub,←hc,←h]; abel
    obtain ⟨w,hw,-⟩ := cancel l
    rw [←sub_eq_zero, ←map_sub, sq _]
    exact ⟨w,hw⟩
  let l : Y →ₗ[R] A := {
    toFun := fun y => q (c y)
    map_add' := by
      intro x y
      rw [←map_add]
      refine uniq _ (a x + a y) _ ?_
      rw [map_add,map_add,←hc,←hc,smul_add]
      abel
    map_smul' := by
      intro d y
      change _ = d • _
      rw [←map_smul]
      refine uniq _ (d • a y) _ ?_
      rw [map_smul,map_smul,←hc,smul_sub,smul_comm r]
  }
  have lf (x) : l (f x) = r • q x := by
    rw [←map_smul]
    exact uniq _ 0 _ (by rw [map_zero,sub_zero,map_smul])
  have lt (y) : l (t y) = 0 := (uniq (t y) (r • y) 0
    (by rw [map_zero,map_smul,sub_self])).trans (map_zero _)
  have bt (y) : b (t y) = 0 := (up _).mpr ⟨_,(tu y).symm⟩
  refine ⟨inj,l.prod b, fun y => ?_,?_⟩
  · constructor
    · intro h
      have hl : l y = 0 := congrArg Prod.fst h
      obtain ⟨w,x,hx⟩ := solve y (congrArg Prod.snd h)
      have z : r • q x = 0 := by rw [←lf,←hx,map_sub,hl,lt,sub_self]
      have hx' : q x = 0 := left.1 (z.trans (smul_zero _).symm)
      obtain ⟨m,rfl⟩ := (sq _).mp hx'
      exact ⟨f m + w, by rw [map_add,←st,←hx,sub_add_cancel]⟩
    · rintro ⟨w,rfl⟩
      exact Prod.ext (lt w) (bt w)
  · rintro ⟨m,n⟩
    obtain ⟨y,hy⟩ : ∃ y, b y = n := pv.comp v n
    obtain ⟨x,hx⟩ : ∃ x, r • q x = m - l y := left.2.comp qv _
    refine ⟨f x + y,Prod.ext ?_ ?_⟩
    · change l _ = _
      rw [map_add,lf,hx,sub_add_cancel]
    · have bk : b (f x) = 0 := by change p (g _) = _; rw [gf,map_zero]
      change b _ = _
      rw [map_add,bk,hy,zero_add]

lemma pi {I : Type} {X A : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    {s : ∀ i, Module.End R (X i)} (h : ∀ i, Ticket (s i) (A i)) :
    Ticket (LinearMap.piMap s) (∀ i, A i) := by
  choose q e v using fun i => (h i).2
  refine ⟨fun x y he => funext fun i => (h i).1 (congrFun he i),
    LinearMap.piMap q, fun x => ?_, fun y => ?_⟩
  · constructor
    · intro he
      choose y hy using fun i => (e i _).mp (congrFun he i)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i => (e i _).mpr ⟨_,rfl⟩
  · choose x hx using fun i => v i (y i)
    exact ⟨x,funext hx⟩

lemma surjective [Subsingleton A] (h : Ticket s A) : Surjective s := by
  obtain ⟨q,e,-⟩ := h.2
  exact fun x => (e _).mp (Subsingleton.elim ..)

lemma of_bijective [Subsingleton A] (h : Bijective s) : Ticket s A :=
  ⟨h.1,0,fun _ => iff_of_true rfl (h.2 _), fun _ => ⟨0,Subsingleton.elim ..⟩⟩

/-- One cyclic fee. -/
abbrev Fee (r : R) := R ⧸ Ideal.span ({r} : Set R)

lemma smul_fee (r : R) (x : Fee r) : r • x = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨y,mul_comm y r⟩)

lemma coprime {r f : R} (h : IsUnit (r - f)) :
    Bijective (fun a : Fee f => r • a) := by
  have e : (fun a : Fee f => r • a) = fun a => h.unit • a := by
    funext a
    change r • a = (r - f) • a
    rw [sub_smul,smul_fee f a,sub_zero]
  rw [e]
  exact MulAction.bijective _

lemma assoc [IsDomain R] {r f : R} (h : Ticket s (Fee r)) (e : Associated r f) :
    Ticket s (Fee f) := by
  unfold Fee
  rw [← Ideal.span_singleton_eq_span_singleton.mpr e]
  exact h

open Module in
lemma cycle [IsDomain R] {n : ℕ} [NeZero n] (b : Basis (ZMod n) R X)
    (s : Module.End R X) (u : R) (hs : ∀ i, s (b i) = u • b (i+1))
    (ne : u^n - 1 ≠ 0) :
    Ticket (s - 1) (Fee (u^n - 1)) := by
  let r := u^n - 1
  have pow (k : ℕ) (i) : (s^k) (b i) = u^k • b (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih,map_smul,hs, ←mul_smul,←pow_succ,
          add_assoc,Nat.cast_succ]
  have top : s^n = u^n • (1 : Module.End R X) := by
    apply b.ext
    intro i
    rw [pow,ZMod.natCast_self,add_zero]
    rfl
  let T := ∑ k ∈ Finset.range n, s^k
  have pre (x) : T ((s-1) x) = r • x := by
    have h : T * (s-1) = s^n - 1 := geom_sum_mul _ _
    rw [← Module.End.mul_apply, h,top]
    unfold r
    rw [sub_smul,one_smul]
    rfl
  have post (x) : (s-1) (T x) = r • x := by
    have h : (s-1) * T = s^n - 1 := mul_geom_sum _ _
    rw [← pre, ← Module.End.mul_apply, ← Module.End.mul_apply,h,geom_sum_mul]
  let d := b.coord 0
  have dt : d (T (b 0)) = 1 := by
    unfold T
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
    · rw [pow_zero]
      simp [d]
    · intro k hk nz
      have neq : (k : ZMod n) ≠ 0 := fun he =>
        Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) (Finset.mem_range.mp hk)
          ((ZMod.natCast_eq_zero_iff ..).mp he)
      rw [pow,map_smul,zero_add]
      simp [d,neq]
    · simp [NeZero.pos]
  have peel (x) : ∃ (y : X) (a : R), x = (s-1) y + a • b 0 := by
    rw [←b.sum_repr x]
    refine Finset.sum_induction _ (fun x => ∃ (y : X) (a : R), x = (s-1) y + a • b 0)
      ?_ ⟨0,0,by simp⟩ ?_
    · rintro _ _ ⟨w,a,rfl⟩ ⟨z,c,rfl⟩
      exact ⟨w+z,a+c,by rw [map_add,add_smul]; abel⟩
    · rintro i -
      generalize b.repr x i = a
      obtain ⟨k,rfl⟩ : ∃ k : ℕ, i = -(k : ZMod n) := ⟨(-i).val, by simp⟩
      induction k generalizing a with
      | zero => exact ⟨0,a,by simp⟩
      | succ k ih =>
        obtain ⟨y,c,h⟩ := ih (a*u)
        let j := -((k+1:ℕ) : ZMod n)
        refine ⟨y - a • b j,c,?_⟩
        rw [map_sub, sub_add_eq_add_sub,←h,map_smul]
        have m : (s-1) (b j) = u • b (-k) - b j := by
          change s _ - b j = _
          rw [hs,show j+1 = -k by simp [j]]
        rw [m,smul_sub,←mul_smul]
        abel
  have inj : Injective ⇑(s-1) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply b.repr.injective
    have t : r • x = 0 := by rw [←pre,hx,map_zero]
    rw [map_zero]
    ext i
    have t' : r * (b.repr x) i = 0 := by
      change (r • b.repr x) i = 0
      rw [← map_smul,t,map_zero]
      rfl
    exact (mul_eq_zero.mp t').resolve_left ne
  let m : R →ₗ[R] Fee r := Submodule.mkQ _
  have mz a : m a = 0 ↔ r ∣ a := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let q := m.comp (d.comp T)
  have bd x : q ((s-1) x) = 0 := by
    change m (d _) = _
    rw [pre,map_smul,mz]
    exact ⟨_,rfl⟩
  have bt a : q (a • b 0) = m a := by
    change m (d (T _)) = _
    rw [map_smul,map_smul,dt,smul_eq_mul,mul_one]
  refine ⟨inj,q,fun x => ⟨?_, ?_⟩,fun z => ?_⟩
  · obtain ⟨y,a,rfl⟩ := peel x
    rw [map_add,bd,zero_add,bt,mz]
    rintro ⟨c,rfl⟩
    exact ⟨y + T (c • b 0), by rw [map_add,post,mul_smul]⟩
  · rintro ⟨_,rfl⟩; exact bd _
  · obtain ⟨a,rfl⟩ : ∃ a, m a = z := Submodule.mkQ_surjective _ z
    exact ⟨_,bt a⟩

end Ticket
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
