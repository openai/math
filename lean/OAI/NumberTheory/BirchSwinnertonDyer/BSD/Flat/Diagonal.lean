module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Words

/-! Diagonal price, width, wire price. Derived by the Archimedean
sandwich of diagonal powers by powers of the binary diagonal. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

variable {s : Finset P}

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_card_nonneg (L : Type*) : 0 ≤ Real.log (Nat.card L) := by
  rcases Nat.eq_zero_or_pos (Nat.card L) with e|h
  · simp [e]
  · exact Real.log_nonneg (by exact_mod_cast h)

namespace Ten

section
variable [CommMonoidWithZero K]

def Iso.piOne (P K L : Type) [CommMonoidWithZero K] [Finite L] :
    Iso (Ten.pi (fun _ : L => (1 : Ten P K))) 1 :=
  ⟨⟨Equiv.ofUnique (α := L → Unit) (β := Unit), iff_of_true trivial (fun _ => trivial)⟩,
    fun _ => (finprod_one (M := K) (α := L)).symm⟩

@[simp] theorem diag_const (s : Finset P) (L : Type) [Finite L] (l) :
    (diag K s L).val (fun _ => l) = 1 := by classical rw [diag_val,_root_.ite_eq_left ⟨l,rfl⟩]

variable [Nontrivial K]

@[simp] theorem diag_nz (s : Finset P) (L : Type) [Finite L] [Nonempty L] :
    (diag K s L).NZ := (nz_iff _).mpr ⟨fun _ => Classical.ofNonempty, by simp⟩

theorem diag_nz_iff (s : Finset P) (L : Type) [Finite L] :
    (diag K s L).NZ ↔ Nonempty L := by
  classical
  refine ⟨fun h => ?_, fun _ => diag_nz _ _⟩
  obtain ⟨i,h⟩ := (nz_iff _).mp h
  rw [diag_val] at h
  split at h
  · exact ⟨‹∃ _, _›.choose⟩
  · contradiction

theorem wire_nz_iff (p q : P) (L : Type) [Finite L] :
    (wire K p q L).NZ ↔ Nonempty L := by
  classical
  rw [(isStack_wire K p q L).nz_iff]
  simp

@[simp] theorem wire_nz (p q : P) (L : Type) [Finite L] [Nonempty L] : (wire K p q L).NZ :=
  (wire_nz_iff ..).mpr inferInstance

end
end Ten

namespace TF

variable [Field K] (F : TF P K)

theorem real_le {t u : Ten P K} (ht : t.NZ) (h : F t ≤ F u) : F.real t ≤ F.real u := by
  have hu := (F.ne_bot_iff u).mp (ne_bot_of_le_ne_bot ((F.ne_bot_iff t).mpr ht) h)
  rwa [← WithBot.coe_le_coe,F.coe_real ht,F.coe_real hu]

theorem gate_le {t u : Ten P K}
    (h : ∃ f : Ker u.toBox t.toBox K, f.In F.logVal.gate ∧ f.act u.val = t.val) :
    F t ≤ F u := by
  obtain ⟨f,hf,e⟩ := h
  change F (t.tensor t.val) ≤ _
  rw [← e]
  exact F.act_le _ hf _

section
variable [Finite L] {t : L → Ten P K} {u v : Ten P K}

theorem stack_le (hu : Ten.IsStack s t u) (hv : Ten.IsStack s t v) : F u ≤ F v :=
  F.gate_le (hv.exists_ker hu _ fun _ => ⟨_,Ker.In.id _ _,by simp⟩)

theorem stack_eq (hu : Ten.IsStack s t u) (hv : Ten.IsStack s t v) : F u = F v :=
  le_antisymm (F.stack_le hu hv) (F.stack_le hv hu)

theorem stack_le_of_subset {s' : Finset P} (hu : Ten.IsStack s t u)
    (hv : Ten.IsStack s' t v) (e : s ⊆ s') : F u ≤ F v := by
  apply F.gate_le
  obtain ⟨B,eu⟩ := hu
  obtain ⟨D,ev⟩ := hv
  obtain ⟨k,hk,h⟩ := D.exists_ker_stack (B.on.mono e) F.logVal.gate
    (fun l => (B.emb l).ker K) (fun _ => Ker.In.emb _ _)
  refine ⟨k,hk,?_⟩
  rw [ev,h,eu,B.stack_sum]
  simp

theorem substack_le (hv : Ten.IsStack s t v) (f : M ↪ L)
    (hu : Ten.IsStack s (fun m => t (f m)) u) : F u ≤ F v := by
  have : Finite M := Finite.of_injective _ f.injective
  obtain ⟨k,hk,h⟩ := hv.exists_substack F.logVal.gate f f.injective
  exact (F.stack_le hu h).trans (F.act_le _ hk _)

end

section
variable (s : Finset P) (L : Type) [Finite L] [Nonempty L]

theorem diag_nonneg : 0 ≤ F (Ten.diag K s L) := by
  simpa using F.entry_le (Ten.diag K s L) (fun _ => Classical.ofNonempty)

theorem diag_small (hs : (s : Set P).Subsingleton) :
    F (Ten.diag K s L) = 0 := by
  classical
  refine le_antisymm ?_ (F.diag_nonneg ..)
  rw [← F.apply_one]
  change F ((Ten.diag K s L).tensor (Ten.diag K s L).val) ≤ _
  have e : (Ten.diag K s L).val = fun _ => 1 := by
    funext x
    rw [Ten.diag_val,_root_.ite_eq_left]
    have : Subsingleton s := hs.coe_sort
    cases isEmpty_or_nonempty s
    · exact ⟨Classical.ofNonempty,funext isEmptyElim⟩
    · exact ⟨x Classical.ofNonempty,funext fun _ => congrArg x (Subsingleton.elim ..)⟩
  rw [e]
  exact F.read_le (1 : Ten P K).val (fun _ => ()) (fun _ _ _ _ => trivial)

theorem real_diag_small (hs : (s : Set P).Subsingleton) :
    F.real (Ten.diag K s L) = 0 :=
  WithBot.coe_eq_coe.mp ((F.coe_real (Ten.diag_nz _ _)).trans (F.diag_small s L hs))

theorem width_nonneg : 0 ≤ F.width s := by
  refine div_nonneg ?_ log_two_pos.le
  rw [← WithBot.coe_le_coe,F.coe_real (Ten.diag_nz _ _)]
  exact F.diag_nonneg ..

theorem width_small (hs : (s : Set P).Subsingleton) : F.width s = 0 := by
  rw [width,real_diag_small _ _ _ hs,zero_div]

end

@[simp] theorem width_empty : F.width ∅ = 0 := F.width_small _ (by simp)

@[simp] theorem width_singleton (p : P) : F.width {p} = 0 := F.width_small _ (by simp)

theorem width_mono : Monotone F.width := by
  intro s t h
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simpa using F.width_nonneg t
  exact div_le_div_of_nonneg_right (F.real_le (Ten.diag_nz _ _)
    (F.stack_le_of_subset (Ten.isStack_diag K hs Bool)
      (Ten.isStack_diag K (hs.mono h) Bool) h)) log_two_pos.le

end TF

theorem embedding_of_card_le {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α ≤ Nat.card β) : Nonempty (α ↪ β) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)

theorem eq_zero_of_nat_bound {x b : ℝ} (h : ∀ n : ℕ, |n * x| ≤ b) : x = 0 := by
  by_contra hx
  obtain ⟨n,hn⟩ := exists_nat_gt (b / |x|)
  have he := h n
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)] at he
  exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge he

private theorem sandwich {x y t w : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (hw : 0 ≤ w)
    (lo : ∀ m n : ℕ, m * t ≤ n * y → m * (w*t) ≤ n * x)
    (hi : ∀ m n : ℕ, n * y ≤ m * t → n * x ≤ m * (w*t)) :
    x = w*y := by
  apply sub_eq_zero.mp
  refine eq_zero_of_nat_bound (b := w*t) fun n => ?_
  let m := ⌊n*y/t⌋₊
  have ha : (m:ℝ) * t ≤ n*y := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hb : n*y ≤ ((m:ℝ)+1)*t := (div_le_iff₀ ht).mp (Nat.lt_floor_add_one _).le
  have hlo := lo _ _ ha
  have hhi := hi (m+1) n (by simpa)
  push_cast at hhi
  exact abs_le.mpr ⟨by linarith only [hlo,mul_le_mul_of_nonneg_left hb hw],
    by linarith only [hhi,mul_le_mul_of_nonneg_left ha hw]⟩

namespace TF

variable [Field K] (F : TF P K)

private theorem diag_sandwich (hs : s.Nonempty)
    (L M : Type) [Finite L] [Finite M] [Nonempty L] [Nonempty M] (m n : ℕ)
    (h : m * Real.log (Nat.card L) ≤ n * Real.log (Nat.card M)) :
    m * F.real (Ten.diag K s L) ≤ n * F.real (Ten.diag K s M) := by
  rw [← real_pow,← real_pow]
  have hL := Nat.card_pos (α := L)
  have hM := Nat.card_pos (α := M)
  have e : (Nat.card L : ℝ)^m ≤ (Nat.card M : ℝ)^n := by
    rwa [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have ec : Nat.card (Fin m → L) ≤ Nat.card (Fin n → M) := by
    simp only [Nat.card_fun, Nat.card_fin]
    exact_mod_cast e
  obtain ⟨f⟩ := embedding_of_card_le ec
  exact F.real_le ((Ten.diag_nz _ _).pow m) <|
    F.substack_le (((Ten.isStack_diag K hs M).pow n).ofIso (fun _ => .piOne P K _)) f
      (((Ten.isStack_diag K hs L).pow m).ofIso (fun _ => .piOne P K _))

theorem real_diag (s : Finset P) (L : Type) [Finite L] :
    F.real (Ten.diag K s L) = F.width s * Real.log (Nat.card L) := by
  cases isEmpty_or_nonempty L
  · rw [real_eq_zero _ (by simp [Ten.diag_nz_iff]; assumption)]
    simp
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [width_empty,zero_mul]
    exact F.real_diag_small _ _ (by simp)
  have h2 : Real.log (Nat.card Bool) = Real.log 2 := by simp [Nat.card_eq_fintype_card]
  have he : F.width s * Real.log 2 = F.real (Ten.diag K s Bool) :=
    div_mul_cancel₀ _ log_two_pos.ne'
  apply sandwich (log_card_nonneg _) log_two_pos (F.width_nonneg s)
  · intro m n h; rw [he]
    exact F.diag_sandwich hs _ _ _ _ (by rwa [h2])
  · intro m n h; rw [he]
    exact F.diag_sandwich hs _ _ _ _ (by rwa [h2])

theorem diag (s : Finset P) (L : Type) [Finite L] [Nonempty L] :
    F (Ten.diag K s L) = ↑(F.width s * Real.log (Nat.card L)) := by
  rw [← real_diag, F.coe_real (Ten.diag_nz _ _)]

theorem width_pair [DecidableEq P] (p q : P) : F.width {p,q} = F.dist p q := by
  unfold width dist real
  rw [F.stack_eq (Ten.isStack_diag K (by simp : ({p,q} : Finset P).Nonempty) Bool)
    (Ten.isStack_wire K p q Bool)]

theorem real_wire (p q : P) (L : Type) [Finite L] :
    F.real (Ten.wire K p q L) = F.dist p q * Real.log (Nat.card L) := by
  classical
  rw [← width_pair, ← real_diag]
  unfold real
  rw [F.stack_eq (Ten.isStack_wire K p q L) (Ten.isStack_diag K (by simp) L)]

theorem wire (p q : P) (L : Type) [Finite L] [Nonempty L] :
    F (Ten.wire K p q L) = ↑(F.dist p q * Real.log (Nat.card L)) := by
  rw [← real_wire, F.coe_real (Ten.wire_nz _ _ _)]

theorem dist_nonneg (p q : P) : 0 ≤ F.dist p q := by
  classical rw [← width_pair]; exact F.width_nonneg _

@[simp] theorem dist_self (p : P) : F.dist p p = 0 := by
  classical rw [← width_pair]; simp

theorem dist_comm (p q : P) : F.dist p q = F.dist q p := by
  classical rw [← width_pair,← width_pair, Finset.pair_comm]

theorem dist_le_width {p q : P} (hp : p ∈ s) (hq : q ∈ s) : F.dist p q ≤ F.width s := by
  classical
  rw [← width_pair]
  exact F.width_mono (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))

theorem dist_le_full [Finite P] (p q : P) : F.dist p q ≤ F.width (full P) :=
  F.dist_le_width (mem_full _) (mem_full _)

theorem pull_width [DecidableEq P] (f : Q → P) (s : Finset Q) :
    (F.pull f).width s = F.width (s.image f) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have h := (Ten.isStack_diag K hs Bool).push f
  simp only [Ten.push_one] at h
  unfold width real
  rw [pull_apply, F.stack_eq h (Ten.isStack_diag K (hs.image _) Bool)]

end TF

section
variable [Field K] [Field L]

@[simp] theorem Ten.mapCoeff_diag (f : K →+* L) (s : Finset P) (M : Type) [Finite M] :
    (diag K s M).mapCoeff f = diag L s M := by
  classical
  refine congrArg (diag K s M).tensor
    (show (fun i => f ((diag K s M).val i)) = (diag L s M).val from ?_)
  funext
  rw [diag_val,diag_val]
  split <;> simp

@[simp] theorem TF.pullCoeff_width (F : TF P K) (f : L →+* K) (s : Finset P) :
    (F.pullCoeff f).width s = F.width s := by simp [width]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
