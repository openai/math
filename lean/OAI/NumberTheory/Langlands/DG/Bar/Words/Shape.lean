module

public import OAI.NumberTheory.Langlands.DG.Bar.Words.Delta
public import OAI.NumberTheory.Langlands.DG.Data

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Bar.Words

variable {C : DGCat.{0}} (B : Words C) {w x y z : C.Obj} {i j : ℤ} {n : ℕ}

def eps : B.edge x y →ₗ[ℚ] ℚ :=
  B.read (fun _ => ℚ) x 1 0 0 y

@[simp] theorem eps_nil (x) : B.eps (B.nil x) = 1 := B.read_nil ..

@[simp] theorem eps_cons (f : C.hom y z) (a : B.edge x y) : B.eps (B.cons f a) = 0 := by
  rw [eps,read_cons]; exact zero_add _

theorem eps_off (h : x ≠ y) (a : B.edge x y) : B.eps a = 0 := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,i,j,add_zero]
  | nil e => exact (h e).elim
  | cons => simp

theorem eps_deg (h : i ≠ 0) {a : B.edge x y} (ha : Deg i a) : B.eps a = 0 := by
  have p : B.span x y ≤ (B.eps ∘ₗ (B.edge x y).wt).ker := by
    rw [span,Submodule.span_le]
    rintro _ ⟨_,_,m⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,B.mono_deg m,map_smul]
    cases m <;> simp
  have t := p (B.mem_span a)
  rw [LinearMap.mem_ker,LinearMap.comp_apply,ha,map_smul,smul_eq_mul] at t
  exact (mul_eq_zero.mp t).resolve_left (Int.cast_ne_zero.mpr h)

@[simp] theorem eps_mul (f : C.hom y z) (a : B.edge x y) : B.eps (B.mul f a) = 0 := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | nil e => subst y; simp
  | cons => simp [mul_cons]

@[simp] theorem eps_d (a : B.edge x y) : B.eps (B.d a) = 0 := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | nil e => subst y; simp
  | cons _ _ _ _ hf => simp [B.d_cons hf]

theorem eps_mono {a : B.edge x y} (m : B.Mono n j a) (p : 0 < n) : B.eps a = 0 := by
  cases m with
  | nil => omega
  | cons => simp

/-- Spanned by nonempty monomials. -/
theorem eps_span (S : Submodule ℚ (B.edge x y))
    (h : ∀ n j a, B.Mono n j a → 0 < n → a ∈ S) (a : B.edge x y) (e : B.eps a = 0) :
    a ∈ S := by
  classical
  let p : B.edge x y := if h : x = y then h ▸ B.nil x else 0
  suffices t : a - B.eps a • p ∈ S by rwa [e,zero_smul,sub_zero] at t
  clear e
  induction B.mem_span a using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨n,j,m⟩ := m
    by_cases nz : 0 < n
    · simpa [B.eps_mono m nz] using h n j _ m nz
    · cases m with
      | nil => simp [p]
      | cons => omega

  | zero => simp
  | add _ _ _ _ i j =>
    rw [map_add,add_smul,add_sub_add_comm]; exact add_mem i j
  | smul _ _ _ i =>
    rw [map_smul,smul_assoc,← smul_sub]; exact S.smul_mem _ i

def pieces (x z) (n : ℕ) : Submodule ℚ (B.duo x z) :=
  Submodule.span ℚ {u | ∃ y l r i j, ∃ (a : B.edge y z) (b : B.edge x y),
    0 < l ∧ l < n ∧ 0 < r ∧ r < n ∧ B.Mono l i a ∧ B.Mono r j b ∧ u = B.join a b}

theorem c_pieces {f : C.hom y z} (hf : Deg i f)
    {u} (h : u ∈ B.pieces x y n) : B.cMap f u ∈ B.pieces x z (n+1) := by
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w,l,r,_,_,a,b,_,_,_,_,ma,mb,rfl⟩ := m
    rw [c_join]
    exact Submodule.subset_span ⟨w,l+1,r,_,_,_,_,by omega,by omega,by omega,by omega,
      .cons hf ma,mb,rfl⟩
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact add_mem i j
  | smul _ _ _ i => rw [map_smul]; exact Submodule.smul_mem _ _ i

theorem delta_pieces {a : B.edge x y} (m : B.Mono n j a) (p : 0 < n) :
    B.delta a - B.join (B.nil y) a - B.join a (B.nil x) ∈ B.pieces x y n := by
  induction m with
  | nil => omega
  | @cons w z n i j f a hf m ih =>
    rw [delta_cons,add_sub_cancel_left]
    by_cases np : 0 < n
    · have k := B.c_pieces hf (ih np)
      rw [map_sub,map_sub,c_join,c_join,sub_right_comm] at k
      have l : B.join (B.cons f (B.nil w)) a ∈ B.pieces x z (n+1) :=
        Submodule.subset_span ⟨w,1,n,_,_,_,_,by omega,by omega,np,by omega,
          .cons hf .nil,m,rfl⟩
      have t := add_mem k l
      rwa [sub_add_cancel] at t
    · cases m with
      | cons => omega
      | nil => rw [delta_nil,c_join,sub_self]; exact zero_mem _

abbrev pre (B : Words C) : PreShapeData C.Obj where
  edge := B.ch
  point := B.nil
  eps := B.eps
  delta := ⟨B.delta, B.delta_deg, B.d_delta⟩

def redSpan (S : ∀ x y, Submodule ℚ (B.edge x y)) (x z) : Submodule ℚ (B.duo x z) :=
  Submodule.span ℚ {u | ∃ y, ∃ a ∈ S y z, ∃ b ∈ S x y,
    ∃ i j, Deg i a ∧ Deg j b ∧ B.eps a = 0 ∧ B.eps b = 0 ∧ B.join a b = u}

theorem conil : B.pre.out.Conil := by
  change ∀ S, (∀ x y i (a : B.edge x y), Deg i a → B.eps a = 0 →
    B.delta a - B.join (B.nil y) a - B.join a (B.nil x) ∈ B.redSpan S x y →
    a ∈ S x y) → ∀ x y a, B.eps a = 0 → a ∈ S x y
  intro S h
  suffices k : ∀ n x y j a, B.Mono n j a → 0 < n → a ∈ S x y from
    fun x y => B.eps_span _ (fun n => k n x y)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y j a m p
    have sub : B.pieces x y n ≤ B.redSpan S x y := by
      rw [pieces,Submodule.span_le]
      rintro _ ⟨z,l,r,_,_,a,b,lp,ln,rp,rn,ma,mb,rfl⟩
      exact Submodule.subset_span ⟨z,a,ih l ln _ _ _ _ ma lp,b,ih r rn _ _ _ _ mb rp,_,_,
        B.mono_deg ma,B.mono_deg mb,B.eps_mono ma lp,B.eps_mono mb rp,rfl⟩
    exact h x y j a (B.mono_deg m) (B.eps_mono m p) (sub (B.delta_pieces m p))

def unit : B.edge x y →ₗ[ℚ] C.hom x y :=
  B.read (fun z => C.hom x z) x (C.id x) 0 0 y

@[simp] theorem unit_nil (x) : B.unit (B.nil x) = C.id x := B.read_nil ..

@[simp] theorem unit_cons (f : C.hom y z) (a : B.edge x y) :
    B.unit (B.cons f a) = 0 := by
  rw [unit,read_cons]; exact zero_add _

theorem unit_zero {a : B.edge x y} (h : B.eps a = 0) : B.unit a = 0 := by
  refine B.eps_span B.unit.ker ?_ a h
  intro _ _ _ m p
  cases m with
  | nil => omega
  | cons => exact B.unit_cons ..

theorem d_unit (a : B.edge x y) : (C.hom x y).d (B.unit a) = 0 := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | nil h => subst y; rw [map_smul,map_smul,unit_nil,C.d_id,smul_zero]
  | cons => simp

def eta : B.edge x y →ₗ[ℚ] C.hom x y :=
  B.read (fun z => C.hom x z) x 0 (fun _ _ => C.comp.compl₂ B.unit) 0 y

@[simp] theorem eta_nil (x) : B.eta (B.nil x) = 0 := B.read_nil ..

theorem eta_cons (f : C.hom y z) (a : B.edge x y) :
    B.eta (B.cons f a) = C.comp f (B.unit a) := by
  rw [eta,read_cons]; exact add_zero _

theorem eta_single (f : C.hom x y) : B.eta (B.cons f (B.nil x)) = f := by
  rw [eta_cons,unit_nil,C.comp_id]

theorem eta_mul (f : C.hom y z) (a : B.edge x y) :
    B.eta (B.mul f a) = C.comp f (B.eta a) := by
  induction a using B.last with
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | nil h => subst y; simp
  | cons => rw [mul_cons,eta_cons,eta_cons,C.assoc]

theorem eta_deg : OfDeg 1 (B.eta (x:=x) (y:=y)) := by
  apply B.mono_map
  intro n j a m
  cases m with
  | nil => simp
  | @cons _ _ _ i _ _ _ hf m =>
    cases m with
    | nil =>
      rw [eta_single,show 1+(i-1+0)=i by omega]
      exact hf
    | cons => simp [eta_cons]

open CategoryTheory

abbrev shape (B : Words C) : ShapeData C.Obj where
  toPreShapeData := B.pre
  deg_point := B.nil_deg
  d_point := B.d_nil
  eps_point := B.eps_nil
  delta_point := B.delta_nil
  eps_off := B.eps_off
  eps_deg := B.eps_deg
  eps_d := B.eps_d
  coassoc := fun u v g h hu hv e a => B.coassoc a u v g h hu hv e
  conil := B.conil
  marked {x y} a := B.pre.out.Arrow a ∧
    ∃ f : C.Z x y, f.1 = B.eta a ∧ IsIso (C.π f)
  arrow h := h.1

end Bar.Words
end OAI.NumberTheory.Langlands.DG
