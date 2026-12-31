module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

/-! # Filtered tensor product -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

open scoped TensorProduct
variable {K : Type} [Field K] (A B C : FCx K) {i j n p : ℕ}

structure Pair where
  pair : A.X.Bilin B.X C.X
  d_pair {n i j : ℕ} (e : i+j=n) (x : A.X i) (y : B.X j) :
    C.d n (pair e x y) =
      pair (by omega) (A.d _ x) y + sgn i • pair (by omega) x (B.d _ y)
  flag {n i j : ℕ} (e : i+j=n) {a b x y} :
    x ∈ (A.flag i).F a → y ∈ (B.flag j).F b → pair e x y ∈ (C.flag n).F (a+b)

namespace T

def obj : GMod K where
  V n := ∀ s : GMod.Split n, A.X s.i ⊗[K] B.X s.j

def t : A.X.Bilin B.X (obj A B) :=
  fun {_ _ _} e => GMod.tmul _ _ e

def diff (n) : (obj A B) n →ₗ[K] (obj A B) (n+1) :=
  GMod.lift fun {i _} _ =>
    t A B (by omega) ∘ₗ A.d i + sgn i • (t A B (by omega)).compl₂ (B.d _)

lemma diff_t (e : i+j=n) (x : A.X i) (y : B.X j) :
    diff A B n (t A B e x y) =
      t A B (by omega) (A.d _ x) y + sgn i • t A B (by omega) x (B.d _ y) :=
  GMod.lift_tmul (D := (obj A B) (n+1)) _ e x y

def pure (n p : ℕ) (z : (obj A B) n) : Prop :=
  ∃ i j, ∃ e : i+j=n, ∃ a b, p ≤ a+b ∧ ∃ x ∈ (A.flag i).F a,
    ∃ y ∈ (B.flag j).F b, t A B e x y = z

def span (n p) := Submodule.span K {z | pure A B n p z}

variable {A B}

lemma pure_mem (e : i+j=n) {a b} (h : p ≤ a+b)
    {x y} (hx : x ∈ (A.flag i).F a) (hy : y ∈ (B.flag j).F b) :
    t A B e x y ∈ span A B n p :=
  Submodule.subset_span ⟨_, _, e, _, _, h, x, hx, y, hy, rfl⟩

@[elab_as_elim]
lemma induction {motive : (obj A B) n → Prop} (zero : motive 0)
    (tmul : ∀ {i j} (e : i+j=n) (x : A.X i) (y : B.X j), motive (t A B e x y))
    (add : ∀ z w, motive z → motive w → motive (z+w)) (z) : motive z :=
  GMod.tensor_induction zero tmul add z

lemma diff_sq (z : (obj A B) n) : diff A B _ (diff A B n z) = 0 := by
  induction z using induction with
  | zero => simp
  | add _ _ ih ik => simp [ih, ik]
  | tmul => simp [diff_t]

lemma bound (A : FCx K) (n : ℕ) :
    ∃ m, ∀ p ≥ m, ∀ i ≤ n, (A.flag i).F p = ⊥ := by
  induction n with
  | zero => simpa using (A.flag 0).late
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    obtain ⟨l,k⟩ := (A.flag (n+1)).late
    refine ⟨max m l, fun p hp i hi => ?_⟩
    obtain rfl|hi := hi.eq_or_lt
    · exact k _ (by omega)
    · exact h _ (by omega) _ (by omega)

variable (A B)

def flag (n) : FinFil K ((obj A B) n) where
  F := span A B n
  zero := by
    apply top_unique
    intro x hx
    clear hx
    induction x using induction with
    | zero => exact Submodule.zero_mem _
    | add _ _ h k => exact Submodule.add_mem _ h k
    | tmul e _ _ => exact pure_mem e (by decide) ((A.flag _).all _) ((B.flag _).all _)
  anti p q h := Submodule.span_mono (by
    rintro _ ⟨_, _, e, _, _, k, u⟩
    exact ⟨_, _, e, _, _, h.trans k, u⟩)
  bounded := by
    obtain ⟨m,h⟩ := bound A n
    obtain ⟨l,k⟩ := bound B n
    refine ⟨m+l, le_bot_iff.mp (Submodule.span_le.mpr ?_)⟩
    rintro _ ⟨i,j,e,a,b,hab,x,hx,y,hy,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    obtain h' | k' : m ≤ a ∨ l ≤ b := by omega
    · rw [h _ h' i (by omega), Submodule.mem_bot] at hx
      simp [hx]
    · rw [k _ k' j (by omega), Submodule.mem_bot] at hy
      simp [hy]

lemma from_pure {Z : Type*} [AddCommGroup Z] [Module K Z]
    {F : FinFil K Z} {f : (obj A B) n →ₗ[K] Z}
    (k : ∀ {i j} (e : i+j=n) {a b x y}, x ∈ (A.flag i).F a → y ∈ (B.flag j).F b →
      f (t A B e x y) ∈ F.F (a+b)) :
    (flag A B n).Maps F f := by
  intro p
  change span A B n p ≤ (F.F p).comap f
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, _, e, _, _, h, _, hx, _, hy, rfl⟩
  exact F.anti h (k e hx hy)

end T

def tensor : FCx K where
  X := T.obj A B
  flag := T.flag A B
  d := T.diff A B
  d_d _ := T.diff_sq
  d_flag n := T.from_pure A B (by
    intro i j e a b x y hx hy
    rw [T.diff_t]
    apply Submodule.add_mem _ (T.pure_mem _ le_rfl (A.d_flag i hx) hy)
    exact zsmul_mem (T.pure_mem _ le_rfl hx (B.d_flag j hy)) _)

def purePair : A.Pair B (A.tensor B) where
  pair := T.t A B
  d_pair := T.diff_t A B
  flag e := T.pure_mem e le_rfl

def pureT : A.X.Bilin B.X (A.tensor B).X := T.t A B

lemma d_pureT (e : i+j=n) (x : A.X i) (y : B.X j) :
    (A.tensor B).d n (A.pureT B e x y) = A.pureT B (by omega) (A.d _ x) y +
      sgn i • A.pureT B (by omega) x (B.d _ y) :=
  (A.purePair B).d_pair ..

variable {A B C}

lemma pure_mem (e : i+j=n) {a b x y} (hx : x ∈ (A.flag i).F a) (hy : y ∈ (B.flag j).F b) :
    A.pureT B e x y ∈ ((A.tensor B).flag n).F (a+b) :=
  (A.purePair B).flag e hx hy

@[elab_as_elim]
lemma inductionT {motive : (A.tensor B).X n → Prop} (zero : motive 0)
    (tmul : ∀ {i j} (e : i+j=n) (x : A.X i) (y : B.X j), motive (A.pureT B e x y))
    (add : ∀ z w, motive z → motive w → motive (z+w)) (z) : motive z :=
  T.induction zero tmul add z

set_option backward.isDefEq.respectTransparency.types false in
lemma kunPure : GMod.Kunneth (A.pureT B) := by
  intro n
  have h : GMod.lift (D := (A.tensor B).X n) (n := n) (A := A.X) (B := B.X) (fun {_ _} e => A.pureT B e) = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using GMod.tensor_induction with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, h, k]
    | tmul => rw [GMod.lift_tmul]; rfl
  rw [h]; exact Function.bijective_id

lemma from_pure {Z : Type*} [AddCommGroup Z] [Module K Z]
    {F : FinFil K Z} {f : (A.tensor B).X n →ₗ[K] Z}
    (k : ∀ {i j} (e : i+j=n) {a b x y}, x ∈ (A.flag i).F a → y ∈ (B.flag j).F b →
      f (A.pureT B e x y) ∈ F.F (a+b)) :
    ((A.tensor B).flag n).Maps F f :=
  T.from_pure A B k

namespace Pair

variable (r : A.Pair B C)

def desc : (A.tensor B).Hom C where
  f _ := kunPure.desc (fun {_ _} e => r.pair e)
  flag _ := from_pure (by
    intro _ _ e _ _ _ _ hx hy
    rw [GMod.Kunneth.desc_apply]; exact r.flag e hx hy)
  comm n z := by
    induction z using inductionT with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | tmul => simp [d_pureT, r.d_pair]

lemma desc_pure (e : i+j=n) (x : A.X i) (y : B.X j) :
    r.desc.f n (A.pureT B e x y) = r.pair e x y :=
  kunPure.desc_apply ..

def pre {A' B' : FCx K} (f : A'.Hom A) (g : B'.Hom B) : A'.Pair B' C where
  pair := fun {_ i j} e => ((r.pair e).compl₂ (g.f j)) ∘ₗ f.f i
  d_pair e x y := by simp [r.d_pair, f.comm, g.comm]
  flag e := fun hx hy => r.flag e (f.flag _ hx) (g.flag _ hy)

end Pair

variable {A' B' A'' B'' : FCx K}

def Hom.tensor (f : A.Hom A') (g : B.Hom B') : (A.tensor B).Hom (A'.tensor B') :=
  ((A'.purePair B').pre f g).desc

lemma tensor_pure (f : A.Hom A') (g : B.Hom B') (e : i+j=n) (x : A.X i) (y : B.X j) :
    (f.tensor g).f n (A.pureT B e x y) = A'.pureT B' e (f.f _ x) (g.f _ y) :=
  Pair.desc_pure ..

lemma eq_tensor {r s : (A.tensor B).Hom C}
    (h : ∀ {n i j} (e : i+j=n) (x : A.X i) (y : B.X j),
      r.f n (A.pureT B e x y) = s.f n (A.pureT B e x y)) : r = s := by
  apply Hom.eq
  intro n z
  induction z using inductionT with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | tmul => exact h ..

lemma tensor_id : A.id.tensor B.id = (A.tensor B).id :=
  eq_tensor fun _ _ _ => tensor_pure ..

lemma tensor_comp (f : A.Hom A') (f' : A'.Hom A'')
    (g : B.Hom B') (g' : B'.Hom B'') :
    (f'.tensor g').comp (f.tensor g) = (f'.comp f).tensor (g'.comp g) := by
  apply eq_tensor
  intros
  rw [tensor_pure, Hom.comp, LinearMap.comp_apply, tensor_pure, tensor_pure]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
