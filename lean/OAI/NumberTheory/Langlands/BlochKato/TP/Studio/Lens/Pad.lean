module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score

/-!
# Insert free channels before a block

Needed for migration into a longer base schedule.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens

open DC

variable (m : ℕ)

/-- Split off the first m layers (lowest levels). -/
def splitAt : ∀ n, Dot (m+n) → Dot m × Dot n
  | 0, i => (i, .root)
  | n+1, .l i => ((splitAt n i).1, (splitAt n i).2.l)
  | n+1, .r i => ((splitAt n i).1, (splitAt n i).2.r)
  | n+1, .b i => ((splitAt n i).1, (splitAt n i).2.b)

def joinAt : ∀ n, Dot m → Dot n → Dot (m+n)
  | 0, i, _ => i
  | n+1, i, .l j => (joinAt n i j).l
  | n+1, i, .r j => (joinAt n i j).r
  | n+1, i, .b j => (joinAt n i j).b

lemma join_split (n) (i) :
    joinAt m n (splitAt m n i).1 (splitAt m n i).2 = i := by
  induction n with
  | zero => simp [joinAt,splitAt]
  | succ n ih => cases i <;> simp [splitAt,joinAt,ih]

lemma split_join (n) (i j) : splitAt m n (joinAt m n i j) = (i,j) := by
  induction j <;> simp_all [splitAt,joinAt]

lemma join_wt (n) (i j) : (joinAt m n i j).wt = i.wt + j.wt := by
  induction j <;> simp_all [joinAt,Dot.wt,add_assoc]

lemma bill_join {D : Type} [AddCommMonoid D] (s t : Score D) (n)
    (h : ∀ k < n, s.l (m+k) = t.l k ∧ s.r (m+k) = t.r k) (i j) :
    s.bill (joinAt m n i j) = s.bill i + t.bill j := by
  induction n with
  | zero => cases j; simp [Score.bill,joinAt]
  | succ n ih =>
    specialize ih (fun k hk => h k (by omega))
    cases j <;> simp [Score.bill,joinAt,ih,h n (by omega),add_assoc]

variable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]

/-- The diagonal sections at a finite stage. -/
def seed : M →ₗ[R] stage R M m where
  toFun x i := if i.wt = 0 then x else 0
  map_add' _ _ := by funext i; by_cases h : i.wt = 0 <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : i.wt = 0 <;> simp [h]

set_option backward.isDefEq.respectTransparency.types false in
lemma step_seed (x) :
    (step R M m).f (seed m R M x) = seed (m+1) R M x := by
  funext i; cases i <;> simp [seed,Dot.wt]

lemma d_seed (x) : delta R M m (seed m R M x) = 0 := by
  induction m with
  | zero => simp [delta_zero]
  | succ m ih => rw [←step_seed,delta_succ]; apply ternary <;> simp [ih]

/-- Pad by an initial block. -/
def staged (n) : stage R M n →ₗ[R] stage R M (m+n) where
  toFun x i := seed m R M (x (splitAt m n i).2) (splitAt m n i).1
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

lemma staged_zero (x) : staged m R M 0 x = seed m R M (x .root) := by
  funext i; simp [staged,splitAt]

lemma staged_succ (n) (x) : staged m R M (n+1) x =
    glue (staged m R M n (left x)) (staged m R M n (right x)) (staged m R M n (both x)) := by
  funext i; cases i <;> simp [staged,splitAt,left,right,both]

def pad (n) : stage R M n ⟶d stage R M (m+n) where
  f := staged m R M n
  d_f x := by
    rw [d_stage,d_stage]
    induction n with
    | zero => rw [delta_zero,map_zero,staged_zero]; exact d_seed m R M _
    | succ n ih =>
      change delta R M (m+n+1) _ = _
      rw [delta_succ, delta_succ R x, staged_succ, staged_succ (x := glue _ _ _)]
      simp [ih]
  p_f k x := by
    rw [p_stage,p_stage]; funext i
    obtain ⟨a,b,rfl⟩ : ∃ a b, joinAt m n a b = i := ⟨_,_,join_split ..⟩
    by_cases h : a.wt = 0 <;> simp [staged, seed, join_wt, split_join,h]

lemma pad_join (n) (x) (i j) :
    (pad m R M n).f x (joinAt m n i j) = if i.wt = 0 then x j else 0 := by
  simp [pad,staged,seed,split_join]

lemma pad_step (n) (x) :
    (pad m R M (n+1)).f ((step R M n).f x) =
      (step R M (m+n)).f ((pad m R M n).f x) := by
  rw [step_f,step_f]
  change staged m R M (n+1) _ = _
  rw [staged_succ,left_glue,right_glue,both_glue,map_zero]
  rfl

lemma pad_root (x) : (pad m R M 0).f x = seed m R M (x .root) := staged_zero ..

lemma seed_cycle_iff (x : stage R M m) :
    ((stage R M m).p 0 x = x ∧ (stage R M m).d x = 0) ↔ ∃ y, seed m R M y = x := by
  rw [p_stage,d_stage]
  refine ⟨?_, ?_⟩
  · rintro ⟨px,dx⟩
    induction m with
    | zero => exact ⟨x .root,by funext i; cases i; rfl⟩
    | succ m ih =>
      have xb : both x = 0 := by
        rw [←px]; funext i
        simp [both,Dot.wt]; omega
      rw [delta_succ,xb,map_zero,sub_zero] at dx
      have eq : left x = right x := sub_eq_zero.mp (congrArg both dx)
      rw [project_succ] at px
      obtain ⟨y,hy⟩ := ih _ (congrArg left px) (congrArg left dx)
      refine ⟨y,?_⟩
      rw [←step_seed,hy]
      exact ternary rfl eq xb.symm
  · rintro ⟨y,rfl⟩
    refine ⟨?_,d_seed ..⟩
    funext i; simp [seed]; omega

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lens
