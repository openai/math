module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Fold
public import OAI.GroupTheory.Langlands.GC.Cx.Rel

/-! # From a shifted comparison on large local cochains to a Fold -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (Cx)

variable {R : Type} [Ring R] {A B : Cx}

/-- Already sign-corrected so that d anti-commutes. -/
structure Ray (F : Amp R) (f : Cx.Hom A B) (Y : DC R) where
  run : ∀ i, F.obj (B.X i) →ₗ[R] Y
  homog : ∀ i x, Y.p ((i:ℕ) + 1) (run i x) = run i x
  d : ∀ i x, Y.d (run i x) = -run (i+1) (F.map (B.d i) x)
  kill : ∀ i x, run i (F.map (f.f i) x) = 0

namespace Ray

variable (f : Cx.Hom A B)

def proj (i : ℕ) : f.rel.X (i+1) →+ B.X i := .snd ..

def view (i : ℕ) : f.rel.cycles (i+1) →+ B.X i :=
  (proj f i).comp (f.rel.cycles _).subtype

lemma view_inj (inj : ∀ j, Injective (f.f j)) (i : ℕ) :
    Injective (view f i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change x.1.2 = 0 at hx
  refine Subtype.ext (Prod.ext (inj _ ?_) hx)
  rw [((f.rel_cycle _).mp x.2).2, hx]
  exact (map_zero _).trans (map_zero _).symm

lemma view_range (F : Amp R) (inj : ∀ j, Injective (f.f j)) (i : ℕ)
    (b : Bound (f.rel.X (i+1))) (y : F.obj (B.X i))
    (h : F.map (B.d i) y ∈ Set.range (F.map (f.f (i+1)))) :
    y ∈ Set.range (F.map (view f i)) := by
  let q := QuotientAddGroup.mk' (f.f (i+1)).range
  have ker z : q z = 0 ↔ ∃ x, f.f _ x = z := QuotientAddGroup.eq_zero_iff ..
  have ex : Exact (view f i) (q.comp (B.d i)) := by
    intro y
    rw [AddMonoidHom.comp_apply, ker]
    constructor
    · rintro ⟨x,hx⟩
      have hy : A.d _ x = 0 := by
        apply inj (i+2)
        rw [← f.comm, hx, B.d_d, map_zero]
      exact ⟨⟨(x,y),(f.rel_cycle _).mpr ⟨hy,hx⟩⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,((f.rel_cycle _).mp z.2).2⟩
  apply (F.exact_map (b.subgroup _) _ _ ex y).mp
  obtain ⟨x,hx⟩ := h
  have t : q.comp (f.f (i+1)) = 0 := AddMonoidHom.ext fun z ↦ (ker _).mpr ⟨z,rfl⟩
  rw [F.comp, ← hx, ← F.comp, t, F.zero, LinearMap.zero_apply]

variable {f} {F : Amp R} {S : Cx} {Y : DC R} (r : Ray F f Y)

lemma view_killed (T : Fold F f.rel S Y) (inj : ∀ j, Injective (f.f j)) (i : ℕ)
    (z : F.obj (f.rel.cycles (i+1)))
    (h : F.map (view f i) z ∈ Set.range (F.map (f.f i))) :
    F.map (T.ink _) z = 0 := by
  let l : A.X i →+ f.rel.X i := .inl ..
  let m := ((f.rel.d i).comp l).codRestrict (f.rel.cycles _) (fun _ ↦ f.rel.d_d ..)
  have t : (view f i).comp m = f.f i := by
    ext x
    change _ - B.dPrev i 0 = _
    rw [map_zero, sub_zero]
    rfl
  obtain ⟨x,hx⟩ := h
  rw [← t, F.comp] at hx
  rw [← F.inj _ (view_inj f inj i) hx, T.map_ink_zero, ← F.comp]
  exact ⟨F.map l x,(F.comp (f.rel.d i) l x).symm⟩

def send : ∀ i, F.obj (f.rel.X i) →ₗ[R] Y
  | 0 => 0
  | i+1 => (r.run i).comp (F.map (proj f i))

lemma send_homog (i : ℕ) (x) : Y.p i (r.send i x) = r.send i x := by
  cases i with
  | zero => exact map_zero _
  | succ i =>
    rw [Nat.cast_succ]
    exact r.homog ..

lemma send_d (i : ℕ) (x) : Y.d (r.send i x) = r.send (i+1) (F.map (f.rel.d i) x) := by
  change _ = r.run i (F.map (proj f i) _)
  rw [← F.comp]
  cases i with
  | zero =>
    have h : (proj f 0).comp (f.rel.d 0) = (f.f 0).comp (f.relFst.f 0) :=
      AddMonoidHom.ext fun _ ↦ sub_zero _
    rw [h, F.comp, r.kill]
    exact map_zero _
  | succ i =>
    have h : (proj f _).comp (f.rel.d (i+1)) =
        (f.f _).comp (f.relFst.f _) - (B.d i).comp (proj f i) := rfl
    rw [h, F.sub, LinearMap.sub_apply, F.comp, F.comp, map_sub, r.kill, zero_sub]
    exact r.d ..

variable (T : Fold F f.rel S Y) (hs : T.send = r.send)
include hs

lemma alpha_inj (inj : ∀ j, Injective (f.f j)) (van : ∀ x, Y.p 0 x = 0)
    (faith : ∀ y, r.run 0 y = 0 → y ∈ Set.range (F.map (f.f 0))) :
    Injective (T.alpha 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := T.map_ink_surj _ x
  rw [T.alpha_ink] at hx
  obtain ⟨y,hy,he⟩ := Y.exists_primitive 0 rfl (T.homog ..) (T.send_cycle z) hx
  rw [← hy, van, map_zero, hs] at he
  apply view_killed T inj
  apply faith
  rw [view, F.comp]
  exact he.symm

lemma alpha_surj (inj : ∀ j, Injective (f.f j))
    (recover : ∀ x : Y.H 1, ∃ y,
      F.map (B.d 0) y ∈ Set.range (F.map (f.f 1)) ∧ Y.cls 1 (r.run 0 y) = x) :
    Surjective (T.alpha 1) := by
  intro x
  obtain ⟨y,h,rfl⟩ := recover x
  obtain ⟨z,rfl⟩ := view_range f F inj 0 (T.bounded _) y h
  exact ⟨_, by rw [T.alpha_ink z, hs, view, F.comp]; rfl⟩

lemma alpha_local {U : Type} [AddCommGroup U] (i : ℕ)
    (p : U →+ B.X i) (g : U →+ S.H (i+1))
    (cycle : ∀ t, B.d i (p t) = 0)
    (eq : ∀ t, S.cls (T.res.f _ (f.relIn i (p t))) = g t)
    (z : F.obj U) :
    T.alpha (i+1) (F.map g z) = Y.cls _ (r.run i (F.map p z)) := by
  rw [T.alpha_family ((f.relIn i).comp p) _ (fun t ↦ f.cycle_relIn (cycle t)) eq, hs]
  unfold send
  rw [LinearMap.comp_apply, ← F.comp]
  rfl

end Ray
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
