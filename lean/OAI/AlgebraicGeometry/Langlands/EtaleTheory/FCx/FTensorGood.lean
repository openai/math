module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FTensor
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FLift

/-! # Tensor preserves filtered quasi-isomorphisms -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx

variable {K : Type} [Field K] {A C : FCx K} (B : FCx K)
  {i j n : ℕ} (u : A.Step C)

def leftTerm : {i j : ℕ} → i+j=n+1 → A.X i →ₗ[K] B.X j →ₗ[K] (C.tensor B).X n
  | 0, _, _ => 0
  | i+1, _, _ => C.pureT B (by omega) ∘ₗ u.h i

def left : (A.tensor B).Step (C.tensor B) where
  h _ := kunPure.desc (fun {_ _} => leftTerm B u)
  flag _ := from_pure (by
    intro i j e _ _ x y hx hy
    rw [GMod.Kunneth.desc_apply]
    cases i with
    | zero => exact Submodule.zero_mem _
    | succ i => exact pure_mem _ (u.flag i hx) hy)

lemma h_left (e : i+j=n+1) (x : A.X i) (y : B.X j) :
    (left B u).h _ (A.pureT B e x y) = leftTerm B u e x y :=
  kunPure.desc_apply ..

lemma prev_left (e : i+j=n) (x : A.X i) (y : B.X j) :
    (left B u).prev _ (A.pureT B e x y) =
      C.pureT B e (u.prev _ x) y - sgn i • leftTerm B u (by omega) x (B.d j y) := by
  cases i with
  | zero =>
    cases n with
    | zero => simp [Step.prev, leftTerm]
    | succ n => simp [Step.prev, h_left, leftTerm]
  | succ i =>
    cases n with
    | zero => omega
    | succ n => simp [Step.prev, h_left, leftTerm, d_pureT]

lemma left_ok {f g : A.Hom C} (k : u.Between f g) :
    (left B u).Between (f.tensor B.id) (g.tensor B.id) := by
  intro n z
  induction z using inductionT with
  | zero => simp
  | add _ _ h l =>
    simp only [map_add]
    rw [add_add_add_comm, h, l, sub_add_sub_comm]
  | tmul e x y =>
    rw [tensor_pure, tensor_pure, d_pureT, map_add, map_zsmul, prev_left,
      h_left, h_left, add_comm (leftTerm _ _ _ (A.d _ x) _), ← add_assoc,
      sub_add_cancel]
    change _ + C.pureT B e _ _ = _
    simpa [id] using congrArg (fun z => C.pureT B e z y) (k _ x)

public lemma left_step {f g : A.Hom C} (k : u.Between f g) :
    ∃ v, Step.Between v (f.tensor B.id) (g.tensor B.id) :=
  ⟨_,left_ok B u k⟩

lemma good_left {f : A.Hom C} (k : f.Good) : (f.tensor B.id).Good := by
  obtain ⟨g, u, v, hu, hv⟩ := k.he
  apply Hom.HE.good
  refine ⟨g.tensor B.id, left B u, left B v, ?_, ?_⟩
  · rw [← tensor_id, tensor_comp]; exact left_ok B u hu
  · rw [← tensor_id, tensor_comp]; exact left_ok B v hv

variable (A)

public def swap : (A.tensor B).Hom (B.tensor A) :=
  Pair.desc {
    pair := fun {_ i j} _ => sgn (i*j) • (B.pureT A (by omega)).flip
    d_pair := by
      intro n i j e x y
      simp [d_pureT, Nat.add_mul, Nat.mul_add, sgn_add, smul_smul]
      rw [mul_left_comm, sgn_mul_self, mul_one]
      exact add_comm ..
    flag := by
      intro n i j e a b x y hx hy
      rw [add_comm a b]
      exact zsmul_mem (pure_mem _ hy hx) _
  }

public lemma swap_pure (e : i+j=n) (x : A.X i) (y : B.X j) :
    (swap A B).f n (A.pureT B e x y) = sgn (i*j) • B.pureT A (by omega) y x :=
  Pair.desc_pure ..

public lemma swap_comp : (swap B A).comp (swap A B) = (A.tensor B).id := by
  apply eq_tensor
  intro n i j e x y
  rw [Hom.comp, LinearMap.comp_apply, swap_pure, map_zsmul, swap_pure, smul_smul,
    Nat.mul_comm i j, sgn_mul_self, one_smul]
  rfl

public lemma swap_good : (swap A B).Good := by
  intro p
  apply Cx.Hom.qi_of_bijective
  intro n
  have r (A B : FCx K) :
      Function.LeftInverse (((swap B A).fil p).f n) (((swap A B).fil p).f n) :=
    fun z => Subtype.ext (congrArg (fun h => Hom.f h n z.val) (swap_comp A B))
  exact ⟨(r A B).injective, fun z => ⟨_, r B A z⟩⟩

variable {A B} {D : FCx K}

public lemma swap_tensor (f : A.Hom C) (g : B.Hom D) :
    (swap C D).comp (f.tensor g) = (g.tensor f).comp (swap A B) := by
  apply eq_tensor; intros
  simp only [Hom.comp, LinearMap.comp_apply, tensor_pure, swap_pure, map_zsmul]

public lemma Hom.Good.tensor {f : A.Hom C} {g : B.Hom D}
    (hf : f.Good) (hg : g.Good) : (f.tensor g).Good := by
  have e : ((swap D C).comp ((g.tensor C.id).comp (swap C B))).comp (f.tensor B.id) = f.tensor g := by
    rw [← swap_tensor]
    have a : ∀ {X Y Z W : FCx K} (u : X.Hom Y) (v : Y.Hom Z) (w : Z.Hom W),
      w.comp (v.comp u) = (w.comp v).comp u := by intros; rfl
    rw [a, swap_comp]
    change (C.id.tensor g).comp _ = _
    rw [tensor_comp]
    rfl
  rw [← e]
  exact ((swap_good D C).comp ((good_left C hg).comp (swap_good C B))).comp (good_left B hf)

lemma triv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (f : X →ₗ[K] Y) : (FinFil.trivial _ _).Maps (FinFil.trivial _ _) f := by
  intro p x
  by_cases p = 0 <;> simp +contextual [FinFil.trivial, *]

def plain (A : FCx K) : FCx K := {A with flag _ := .trivial _ _, d_flag _ := triv _}

def Hom.plain (f : A.Hom B) : A.plain.Hom B.plain := ⟨f.f, fun _ => triv _, f.comm⟩

lemma subsingleton (A : FCx K) (p i) : Subsingleton ((A.plain.fil (p+1)).X i) := by
  change Subsingleton (((FinFil.trivial K (A.X i)).F _))
  simp [FinFil.trivial]; infer_instance

def inc (A : FCx K) : A.plain.Hom A where
  f _ := LinearMap.id
  flag i := by
    intro p x hx
    by_cases h : p = 0
    · subst p; exact (A.flag _).all _
    · have eq : x = 0 := by
        suffices x ∈ (⊥ : Submodule K (A.plain.X i)) from (Submodule.mem_bot _).mp this
        simpa only [plain, FinFil.trivial, ite_eq_right h] using! hx
      rw [eq]
      exact Submodule.zero_mem _
  comm _ _ := rfl

lemma inc_qi (A : FCx K) : A.inc.cx.QI :=
  Cx.Hom.qi_of_bijective _ fun _ => Function.bijective_id

set_option backward.isDefEq.respectTransparency.types false in
lemma inc_tensor_qi (A B : FCx K) : (A.inc.tensor B.inc).cx.QI := by
  apply Cx.Hom.qi_of_bijective
  intro i
  change Function.Bijective ((A.inc.tensor B.inc).f i)
  have e : (A.inc.tensor B.inc).f i = LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using inductionT with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, h, k]
    | tmul => rw [tensor_pure]; rfl
  rw [e]
  exact Function.bijective_id

lemma inc_comm (f : A.Hom B) : f.comp A.inc = B.inc.comp f.plain := rfl

lemma square_qi {f : A.Hom B} {g : C.Hom D} {p : A.Hom C} {q : B.Hom D}
    (w : g.comp p = q.comp f) (hp : p.cx.QI) (hq : q.cx.QI) :
    f.cx.QI ↔ g.cx.QI := by
  have e : g.cx.comp p.cx = q.cx.comp f.cx := congrArg Hom.cx w
  exact ⟨fun h => hp.of_comp' (e.symm ▸ hq.comp h),
    fun h => hq.of_comp (e ▸ h.comp hp)⟩

lemma plain_good (f : A.Hom B) (k : f.cx.QI) : f.plain.Good := by
  have q : f.plain.cx.QI := (square_qi (inc_comm f) (A.inc_qi) (B.inc_qi)).mpr k
  rintro (_ | p)
  · apply (B.plain.incl_zero).of_comp
    have e : (B.plain.incl 0).comp (f.plain.fil 0) = f.plain.cx.comp (A.plain.incl 0) := rfl
    rw [e]
    exact q.comp (A.plain.incl_zero)
  · exact Cx.Hom.qi_of_bijective _ fun i =>
      ⟨fun _ _ _ => (A.subsingleton p i).allEq .., fun _ => ⟨0,(B.subsingleton p i).allEq ..⟩⟩

public lemma tensor_qi (f : A.Hom C) (g : B.Hom D)
    (hf : f.cx.QI) (hg : g.cx.QI) : (f.tensor g).cx.QI := by
  have e : (f.tensor g).comp (A.inc.tensor B.inc) =
      (C.inc.tensor D.inc).comp (f.plain.tensor g.plain) := by
    rw [tensor_comp, tensor_comp, inc_comm, inc_comm]
  apply (square_qi e (inc_tensor_qi _ _) (inc_tensor_qi _ _)).mp
  exact ((plain_good f hf).tensor (plain_good g hg)).cx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx
