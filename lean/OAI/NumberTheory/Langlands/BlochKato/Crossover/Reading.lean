module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Corner
public import OAI.NumberTheory.Langlands.FlagChain

/-!
# Reading two filtrations in a linear extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

/-- A choice of linear extension of the product of two chains of cells. -/
structure Reading (n m p : ℕ) where
  e : Fin p ≃ Fin n × Fin m
  before : Monotone e.symm

variable {n m p : ℕ}

abbrev Reading.i (r : Reading n m p) (k : Fin p) := (r.e k).1
abbrev Reading.j (r : Reading n m p) (k : Fin p) := (r.e k).2

abbrev Reading.cost (r : Reading n m p) (s : Fin n → ℝ) (t : Fin m → ℝ) (k) :=
  s (r.i k) + t (r.j k)

namespace Reading

variable (r : Reading n m p)

def swap : Reading m n p where
  e := r.e.trans (Equiv.prodComm ..)
  before := fun _ _ h => r.before ⟨h.2,h.1⟩

lemma sum {A : Type*} [AddCommMonoid A] (f : Fin n → Fin m → A) :
    ∑ k, f (r.i k) (r.j k) = ∑ i, ∑ j, f i j :=
  (Equiv.sum_comp r.e (fun z => f z.1 z.2)).trans (Fintype.sum_prod_type _)

lemma before_pair {i : Fin n} {j : Fin m} {k} (u : i < r.i k) (v : j ≤ r.j k) :
    r.e.symm (i,j) < k := by
  have le := r.before (show (i,j) ≤ r.e k from ⟨u.le,v⟩)
  rw [Equiv.symm_apply_apply] at le
  refine lt_of_le_of_ne le fun h => u.ne ?_
  exact congrArg Prod.fst (r.e.symm_apply_eq.mp h)

lemma earlier {k k'} (h : k' < k) : r.i k' < r.i k ∨ r.j k' < r.j k := by
  by_contra! q
  have ge := r.before (show r.e k ≤ r.e k' from ⟨q.1,q.2⟩)
  simp [h.not_ge] at ge

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]

variable (P : IndepPair L M N)
variable (A : FlagChain L n) (B : FlagChain M m)


def patch (k) := P.rect (A.hi (r.i k)) (B.hi (r.j k))

lemma patch_at (i j) :
    r.patch P A B (r.e.symm (i,j)) = P.rect (A.hi i) (B.hi j) := by
  unfold patch Reading.i Reading.j
  rw [Equiv.apply_symm_apply]

omit [Ranked L] in
private lemma last_or : (⊥ : L) = ⊤ ∨ ∃ i, A.hi i = ⊤ := by
  cases n with
  | zero => exact .inl (A.cut_zero.symm.trans A.cut_last)
  | succ n => exact .inr ⟨Fin.last n, A.cut_last⟩

/-- Read rectangular cells in order. -/
def loom : FlagChain N p where
  cut t := ⨆ k, ⨆ (_ : k.succ ≤ t), r.patch P A B k
  mono _ _ h := iSup_mono (fun k => iSup_le (fun a => le_iSup_of_le (a.trans h) le_rfl))
  cut_zero := le_bot_iff.mp (iSup_le fun k => iSup_le fun e => False.elim (Nat.not_succ_le_zero _ e))
  cut_last := by
    refine top_unique ?_
    have t : P.rect ⊤ ⊤ = ⊤ := by simp
    rw [← t]
    rcases last_or A with z|⟨i,hi⟩
    · rw [← z, P.bot_rect]; exact bot_le
    rcases last_or B with z|⟨j,hj⟩
    · rw [← z, P.rect_bot]; exact bot_le
    rw [← hi, ← hj, ← r.patch_at]
    exact le_iSup₂_of_le _ (Fin.le_last _) le_rfl

lemma loom_swap :
    r.swap.loom P.swap B A = r.loom P A B := by
  have : r.swap.patch P.swap B A = r.patch P A B := by
    funext k
    exact P.swap_rect ..
  apply FlagChain.ext
  simp only [loom, this]

private lemma row (k) :
    P.rect (A.lo (r.i k)) (B.hi (r.j k)) ≤ (r.loom P A B).lo k := by
  change P.rect (A.cut (r.i k).castSucc) _ ≤ _
  rcases e : (r.i k).castSucc with ⟨_|u,h⟩
  · change P.rect (A.cut 0) _ ≤ _
    rw [A.cut_zero, P.bot_rect]; exact bot_le
  let i : Fin n := ⟨u,by omega⟩
  change P.rect (A.hi i) _ ≤ _
  rw [← r.patch_at]
  have lt : i < r.i k := show i.succ ≤ (r.i k).castSucc from le_of_eq e.symm
  have lt' := r.before_pair lt (le_refl (r.j k))
  exact le_iSup₂_of_le _ (show (r.e.symm (i,r.j k)).succ ≤ k.castSucc from lt') le_rfl

theorem corner (k) : Corner P (A.le (r.i k)) (B.le (r.j k)) ((r.loom P A B).le k) where
  row := r.row P A B k
  col := by
    have := r.swap.row P.swap B A k
    rw [P.swap_rect, loom_swap] at this
    exact this
  cap := by
    refine iSup_le fun t => iSup_le fun (h : t.succ ≤ k.castSucc) => ?_
    rcases r.earlier (show t < k from h) with a|a
    · exact (inf_le_left.trans (OrderHomClass.mono P.left (A.hi_le_lo a))).trans le_sup_left
    · exact (inf_le_right.trans (OrderHomClass.mono P.right (B.hi_le_lo a))).trans le_sup_right
  top := by
    change r.patch P A B k ⊔ _ = _
    refine le_antisymm (sup_le (le_iSup₂_of_le _ le_rfl le_rfl) ((r.loom P A B).le k)) ?_
    refine iSup_le fun t => iSup_le fun (h : t.succ ≤ k.succ) => ?_
    rcases eq_or_ne t k with rfl|ne
    · exact le_sup_left
    apply le_sup_of_le_right
    exact le_iSup₂_of_le _ (show t.succ ≤ k.castSucc from lt_of_le_of_ne (show t ≤ k from Nat.le_of_succ_le_succ h) ne) le_rfl

abbrev tooth (k) :
    IndepPair (A.Cell (r.i k)) (B.Cell (r.j k)) ((r.loom P A B).Cell k) :=
  (r.corner P A B k).cell

lemma mass (k) :
    (r.loom P A B).mass k = A.mass (r.i k) * B.mass (r.j k) := by
  simpa only [FlagChain.rk_top_cell] using (r.tooth P A B k).rk_top

variable [CutOK L] [CutOK M] [CutOK N]

lemma crop_left_aux {C : FlagChain N p}
    (c : ∀ k, Corner P (A.le (r.i k)) (B.le (r.j k)) (C.le k)) (k x) :
    RankIcc.cut (C.le k) (P.left x) =
    (c k).cell.left (RankIcc.cut (A.le (r.i k)) x) := by
  have e : ∑ z, rk ((c z).cell.left (RankIcc.cut (A.le (r.i z)) x)) =
      ∑ z, rk (RankIcc.cut (C.le z) (P.left x)) := by
    rw [C.sum_rk_cut]
    simp only [IndepPair.rk_left, FlagChain.rk_top_cell]
    rw [r.sum (fun i j => rk (RankIcc.cut (A.le i) x) * B.mass j)]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, B.sum_mass, A.sum_rk_cut]
  refine (eq_of_le_of_rk_ge ((c k).crop_left_le x) (le_of_eq ?_)).symm
  symm
  exact (Finset.sum_eq_sum_iff_of_le
    (fun z _ => rk_mono ((c z).crop_left_le x))).mp e k (Finset.mem_univ k)

lemma crop_left (k x) :
    RankIcc.cut ((r.loom P A B).le k) (P.left x) =
    (r.tooth P A B k).left (RankIcc.cut (A.le (r.i k)) x) :=
  crop_left_aux r P A B (r.corner P A B) k x

lemma crop_right (k y) :
    RankIcc.cut ((r.loom P A B).le k) (P.right y) =
    (r.tooth P A B k).right (RankIcc.cut (B.le (r.j k)) y) :=
  crop_left_aux r.swap P.swap B A (C:=r.loom P A B)
    (fun z => (r.corner P A B z).turn) k y

end Reading

end OAI.NumberTheory.Langlands.BlochKato.Crossover
