module

public import OAI.NumberTheory.Langlands.DG.Bar.Word

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Bar.Words

variable {C : DGCat.{0}} (B : Words C) {w y z : C.Obj}

section
variable (V : C.Obj → Type) [∀ y, AddCommGroup (V y)] [∀ y, Module ℚ (V y)]
    (x : C.Obj) (n : V x)
    (c : ∀ y z, C.hom y z →ₗ[ℚ] B.edge x y →ₗ[ℚ] V z)
    (d : ∀ y z, C.hom y z →ₗ[ℚ] V y →ₗ[ℚ] V z)

def read := (B.fold V x n c d).choose

theorem read_nil : B.read V x n c d x (B.nil x) = n :=
  (B.fold V x n c d).choose_spec.1

theorem read_cons (f : C.hom y z) (a : B.edge x y) :
    B.read V x n c d z (B.cons f a) =
      c y z f a + d y z f (B.read V x n c d y a) :=
  (B.fold V x n c d).choose_spec.2 ..

end

variable {x : C.Obj}

def mul : C.hom y z →ₗ[ℚ] B.edge x y →ₗ[ℚ] B.edge x z :=
  (B.read (fun i => C.hom i z →ₗ[ℚ] B.edge x z) x 0
    (fun _ _ => ((LinearMap.llcomp ℚ _ _ _ ∘ₗ B.cons.flip).compl₂ C.comp.flip).flip) 0 y).flip

@[simp] theorem mul_nil (f : C.hom x y) : B.mul f (B.nil x) = 0 := by
  rw [mul,LinearMap.flip_apply,read_nil]; rfl

theorem mul_cons (f : C.hom y z) (g : C.hom x y) (a : B.edge w x) :
    B.mul f (B.cons g a) = B.cons (C.comp f g) a := by
  rw [mul,LinearMap.flip_apply,read_cons]
  exact add_zero _

def d : B.edge x y →ₗ[ℚ] B.edge x y :=
  B.read (fun i => B.edge x i) x 0
    (fun _ _ => -(B.cons ∘ₗ (C.hom ..).d) + B.mul ∘ₗ (C.hom ..).signs 1)
    (fun _ _ => -(B.cons ∘ₗ (C.hom ..).signs 1)) y

@[simp] theorem d_nil (x) : B.d (B.nil x) = 0 := B.read_nil ..

variable {i j : ℤ}

theorem d_cons {f : C.hom y z} (hf : Deg i f) (a : B.edge x y) :
    B.d (B.cons f a) = -B.cons ((C.hom _ _).d f) a +
      sign i • B.mul f a - sign i • B.cons f (B.d a) := by
  unfold d
  rw [read_cons]
  simp [Gr.signs_apply _ hf, sub_eq_add_neg]

@[elab_as_elim]
theorem last {motive : B.edge x y → Prop} (a : B.edge x y)
    (zero : motive 0)
    (nil : ∀ (h : x = y) (q : ℚ), motive (q • (h ▸ B.nil x)))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (cons : ∀ z i (f : C.hom z y) a, Deg i f → motive (B.cons f a)) :
    motive a := by
  refine B.ind (x:=x) (fun z c => ∀ h : z = y, motive (h ▸ c)) ?_ ?_ ?_ ?_ y a rfl
  · rintro _ rfl; exact zero
  · rintro _ rfl; exact nil rfl _
  · rintro _ _ _ s t rfl; exact add _ _ (s rfl) (t rfl)
  · rintro _ _ _ _ _ hf _ rfl; exact cons _ _ _ _ hf

theorem mul_mul (f : C.hom y z) (g : C.hom x y) (a : B.edge w x) :
    B.mul f (B.mul g a) = B.mul (C.comp f g) a := by
  induction a using B.last with
  | zero => simp
  | nil h => subst x; simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | cons => rw [mul_cons,mul_cons,mul_cons,C.assoc]

theorem d_mul {f : C.hom y z} (hf : Deg i f) (a : B.edge x y) :
    B.d (B.mul f a) = -B.mul ((C.hom _ _).d f) a + sign i • B.mul f (B.d a) := by
  induction a using B.last with
  | zero => simp
  | nil h => subst y; simp
  | add _ _ h k =>
    rw [map_add,map_add,map_add,map_add,map_add,h,k,smul_add]; abel
  | cons w j g a hg =>
    rw [mul_cons,B.d_cons (C.comp_deg hf hg),C.d_comp _ hf,B.d_cons hg]
    simp only [sign_add,map_add,map_sub,map_neg,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,mul_cons,mul_mul,
      smul_add,smul_sub,smul_neg,smul_smul]
    abel

theorem dd (a : B.edge x y) : B.d (B.d a) = 0 := by
  refine B.ind (fun _ a => B.d (B.d a) = 0) (by simp) (by simp) ?_ ?_ y a
  · intro _ _ _ h k; rw [map_add,map_add,h,k,add_zero]
  · intro _ _ i f a hf h
    rw [B.d_cons hf,map_sub,map_add,map_neg,map_smul,map_smul,B.d_cons hf.d,B.d_mul hf,B.d_cons hf,h]
    simp [sign_add,smul_add,smul_smul]

inductive Mono {x} : ∀ {y}, ℕ → ℤ → B.edge x y → Prop
  | nil : Mono 0 0 (B.nil x)
  | cons {y z n i j} {f : C.hom y z} {a : B.edge x y}
      (hf : Deg i f) (ha : Mono n j a) : Mono (n+1) (i-1+j) (B.cons f a)

theorem mono_deg {n} {a : B.edge x y} (m : B.Mono n j a) : Deg j a := by
  induction m with
  | nil => exact B.nil_deg _
  | cons hf _ h => exact B.cons_deg hf h

def span (x y) : Submodule ℚ (B.edge x y) :=
  Submodule.span ℚ {a | ∃ n j, B.Mono n j a}

theorem mem_span (a : B.edge x y) : a ∈ B.span x y := by
  refine B.ind (fun y a => a ∈ B.span x y) (fun _ => zero_mem _) ?_ (fun _ _ _ => add_mem) ?_ y a
  · intro q; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,.nil⟩)
  · intro _ _ i f a hf h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨_,_,m⟩ := h
      exact Submodule.subset_span ⟨_,_,.cons hf m⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem mono_map {G : Gr} (p : ℤ) {f : B.edge x y →ₗ[ℚ] G}
    (h : ∀ n j a, B.Mono n j a → Deg (p+j) (f a)) : OfDeg p f := by
  let g := (G.wt ∘ₗ f) - ((p:ℚ) • f + f ∘ₗ (B.edge x y).wt)
  have k : B.span x y ≤ g.ker := by
    rw [span,Submodule.span_le]
    rintro a ⟨n,j,m⟩
    change G.wt (f a) - ((p:ℚ) • f a + f ((B.edge x y).wt a)) = 0
    rw [h _ _ _ m,B.mono_deg m,map_smul,Int.cast_add,add_smul,sub_self]
  rw [ofDeg_iff]
  intro a
  exact sub_eq_zero.mp (show g a = 0 from k (B.mem_span a))

theorem mul_deg {f : C.hom y z} (hf : Deg i f) :
    OfDeg i (B.mul (x:=x) f) := by
  apply B.mono_map
  intro n j a m
  cases m with
  | nil => rw [mul_nil]; exact Deg.zero ..
  | @cons w _ _ k r _ _ hg m =>
    rw [mul_cons,show i+(k-1+r) = i+k-1+r by omega]
    exact B.cons_deg (C.comp_deg hf hg) (B.mono_deg m)

theorem d_deg {a : B.edge x y} (ha : Deg j a) : Deg (j+1) (B.d a) := by
  rw [add_comm]
  refine B.mono_map 1 ?_ ha
  clear a ha
  intro n j a m
  induction m with
  | nil => simp
  | @cons _ _ _ i j _ _ hf m h =>
    rw [B.d_cons hf]
    refine ((Deg.neg ?_).add (Deg.smul ?_ _)).sub (Deg.smul ?_ _)
    · rw [show 1+(i-1+j) = (i+1)-1+j by omega]
      exact B.cons_deg hf.d (B.mono_deg m)
    · rw [show 1+(i-1+j) = i+j by omega]
      exact B.mul_deg hf (B.mono_deg m)
    · rw [show 1+(i-1+j) = i-1+(1+j) by omega]
      exact B.cons_deg hf h

abbrev ch (B : Words C) (x y : C.Obj) : Ch := ⟨B.edge x y, B.d, B.d_deg, B.dd⟩

end Bar.Words
end OAI.NumberTheory.Langlands.DG
