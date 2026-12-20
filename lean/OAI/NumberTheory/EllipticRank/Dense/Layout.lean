module
public import OAI.NumberTheory.EllipticRank.Dense.Shrink
public import OAI.NumberTheory.RankCircuits.Glaze.Trim

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Glaze Matrix
open scoped Classical
set_option synthInstance.maxSize 4096

/-- Partial permutation widget. -/
structure Mic (I : Type) where
  picks : I → Prop
  point : I → I
  inj {i j} : picks i → picks j → point i = point j → i = j

variable {I : Type}
namespace Mic
variable (m n : Mic I)
def mat : Matrix I I ℤ := .of fun i j => if m.picks i ∧ j = m.point i then 1 else 0

variable [Fintype I]

lemma left (A : Matrix I I ℤ) (i j) :
    (m.mat * A) i j = if m.picks i then A (m.point i) j else 0 := by
  by_cases h : m.picks i <;> simp [mat,mul_apply,h]

lemma right (A : Matrix I I ℤ) (i j) :
    (A * m.matᵀ) i j = if m.picks j then A i (m.point j) else 0 := by
  by_cases h : m.picks j <;> simp [mat,mul_apply,h]

lemma sandwich (A : Matrix I I ℤ) (i j) :
    (m.mat * A * n.matᵀ) i j = if m.picks i ∧ n.picks j then A (m.point i) (n.point j) else 0 := by
  rw [right,left]; split_ifs <;> grind

lemma mat_guard : Guard 0 (pushZ m.mat) := by
  rw [Guard.iff]; intro i
  by_cases h : m.picks i <;> simp [pushZ,mat,h]
  rw [Finset.sum_eq_single (m.point i)]
  · simp [weight]
  · intros; simp_all
  · simp

lemma mat_guard' : Guard 0 (pushZ m.matᵀ) := by
  rw [Guard.iff]; intro i
  simp only [pushZ,map_apply,transpose_apply,mat,of_apply]
  by_cases h : ∃ j, m.picks j ∧ i = m.point j

  · obtain ⟨j,hj,rfl⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj,weight]
    · intro k _ ne
      rw [ite_eq_right (fun g => ne (m.inj g.1 hj g.2.symm))]; simp
    · simp
  · have n (j) : ¬(m.picks j ∧ i = m.point j) := fun p => h ⟨j,p⟩
    simp [n]

end Mic

/-- Label the coordinates by sector (false for primary) and word of `k` bits; primary sector
full. -/
structure Layout (I : Type) (k : ℕ) where
  side : I → Bool
  code : I → List Bool
  len (i) : (code i).length = k
  inj {i j} : side i = side j → code i = code j → i = j
  find (w : List Bool) : I
  found (w : List Bool) : w.length = k → side (find w) = false ∧ code (find w) = w

namespace Layout
variable {k : ℕ}

lemma exists_layout [Finite I] [Nonempty I] :
    Nonempty (Layout I (Nat.log 2 (Nat.card I))) := by
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  generalize hk : Nat.log 2 (Fintype.card I) = k
  let W := List.Vector Bool k
  have c : Fintype.card W = 2^k := by simp [W]
  have a : 2^k ≤ Fintype.card I := hk ▸ Nat.pow_log_le_self _ Fintype.card_ne_zero
  have b : Fintype.card I < 2^k*2 := by
    rw [← pow_succ,← hk]
    exact Nat.lt_pow_succ_log_self (by decide) _
  let t := Fintype.card I - 2^k
  let e : I ≃ W ⊕ Fin t := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,c,Fintype.card_fin]; omega)

  obtain ⟨f⟩ : Nonempty (Fin t ↪ W) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,c]; omega)
  refine ⟨⟨fun i => (e i).isRight, fun i => ((e i).elim id f).1,
    fun i => ((e i).elim id f).2, ?_,
    fun w => if h : w.length = k then e.symm (.inl ⟨w,h⟩) else Classical.ofNonempty, ?_⟩⟩
  · intro i j eq c
    apply e.injective
    revert eq c
    cases e i <;> cases e j <;> simp
    · exact fun h => Subtype.ext h
    · exact fun h => f.injective (Subtype.ext h)
  · intro w hw
    simp [hw]

variable (l : Layout I k)

def tone (d : ℕ) (i : I) := (l.code i)[d]?.getD false
def low (d : ℕ) (i : I) := ((l.code i).take d).reverse
def high (d : ℕ) (i : I) := (l.code i).drop d

lemma low_succ {d} (hd : d < k) (i) :
    l.low (d+1) i = l.tone d i :: l.low d i := by
  have h : d < (l.code i).length := (l.len i).symm ▸ hd
  unfold low tone
  rw [List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h,List.reverse_append]; rfl

/-- Use `A` as matrix on the low `d` bits, primary sector only, copied for each high-bit
string. -/
def run (d : ℕ) (A : Letter) : Matrix I I ℤ := .of fun i j =>
  if l.side i = false ∧ l.side j = false ∧ l.high d i = l.high d j
  then A (l.low d i) (l.low d j) else 0

lemma run_add (d) (A B) : l.run d (A+B) = l.run d A + l.run d B := by
  ext; simp [run]; split <;> simp

lemma run_smul (d) (x : ℤ) (A) : l.run d (x • A) = x • l.run d A := by
  ext; simp [run]

/-- Matrix matches primary indices to sector `s` by code. -/
def endMic (s : Bool) : Mic I where
  picks i := l.side i = s
  point i := l.find (l.code i)
  inj {i j} hi hj eq := l.inj (hi.trans hj.symm) (by
    rw [← (l.found _ (l.len i)).2, eq, (l.found _ (l.len j)).2])

lemma run_zero (A) :
    l.run 0 A = (A [] []) • (l.endMic false).mat := by
  ext i j
  by_cases hi : l.side i = false
  · have f : l.find (l.code i) = i := l.inj ((l.found _ (l.len i)).1.trans hi.symm)
      (l.found _ (l.len i)).2
    have : (l.side j = false ∧ l.code i = l.code j) ↔ j = i :=
      ⟨fun h => (l.inj (hi.trans h.1.symm) h.2).symm, by rintro rfl; exact ⟨hi,rfl⟩⟩
    simp [run,high,low,endMic,Mic.mat,hi,f,this]
  · simp [run,endMic,Mic.mat,hi]

/-- Matrix unit `(s,a)` on bit `d`, primary sector (for `d < k`). -/
def flipMic (d : ℕ) (s a : Bool) : Mic I where
  picks i := l.side i = false ∧ l.tone d i = s
  point i := l.find ((l.code i).set d a)
  inj {i j} hi hj eq := by
    apply l.inj (hi.1.trans hj.1.symm)
    have g u : ((l.code u).set d a).length = k := by simp [l.len]
    have e : (l.code i).set d a = (l.code j).set d a := by
      rw [← (l.found _ (g i)).2,eq,(l.found _ (g j)).2]
    have b u (hu : l.tone d u = s) : ((l.code u).set d a).set d s = l.code u := by
      rw [List.set_set]
      rcases lt_or_ge d (l.code u).length with h | h
      · rw [← hu,tone,List.getElem?_eq_getElem h]
        exact List.set_getElem_self h
      · rw [List.set_eq_of_length_le h]
    rw [← b i hi.2,e,b j hj.2]

lemma flipped {d} (hd : d < k) (s a) (i) :
    let j := (l.flipMic d s a).point i
    l.side j = false ∧ l.high d j = a :: l.high (d+1) i ∧ l.low d j = l.low d i := by
  have h := l.found ((l.code i).set d a) (by simp [l.len])
  simp only [flipMic,high,low,h.1,true_and,h.2]
  have n : d < ((l.code i).set d a).length := by simpa [l.len]
  rw [List.drop_eq_getElem_cons n,List.getElem_set_self,List.drop_set,List.take_set,
    List.set_eq_of_length_le (l := (l.code i).take d) (by simp)]
  simp

variable [Fintype I]

lemma child {d} (hd : d < k) (s t a b) (A) (i j) :
    ((l.flipMic d s a).mat * l.run d (bit A s t) * (l.flipMic d t b).matᵀ) i j =
      if l.tone d i = s ∧ l.tone d j = t ∧ a = b then l.run (d+1) A i j else 0 := by
  rw [Mic.sandwich]
  simp only [run,of_apply,l.low_succ hd,l.flipped hd,List.cons.injEq,bit,true_and]
  simp only [flipMic]
  split_ifs <;> grind

/-- Bit swap identity: split along bit `d` then recover two copies of the original. -/
lemma recovery {d} (hd : d < k) (a b) (A) :
    let f := fun s t =>
      (l.flipMic d s a).mat * l.run d (bit A s t) * (l.flipMic d t b).matᵀ
    (f false false + f false true) + (f true false + f true true) =
      if a = b then l.run (d+1) A else 0 := by
  ext i j
  simp only [Matrix.add_apply,l.child hd]
  cases l.tone d i <;> cases l.tone d j <;> by_cases h : a = b <;> simp [h]

def input (s : Bool) (w : List Bool) : I :=
  if h : ∃ i, l.side i = s ∧ l.code i = w.reverse then h.choose else l.find []

lemma input_eq (i) : l.input (l.side i) (l.code i).reverse = i := by
  rw [input]; split_ifs with h
  · exact l.inj h.choose_spec.1 (h.choose_spec.2.trans (by simp))
  · exact (h ⟨i,rfl,by simp⟩).elim

def spanLetter (M : Matrix I I ℤ) (s t : Bool) : Letter :=
  fun u v => M (l.input s u) (l.input t v)

/-- Compose arbitrary matrix from the letters of its four sector blocks. -/
lemma span (M : Matrix I I ℤ) :
    let f := fun s t =>
      (l.endMic s).mat * l.run k (l.spanLetter M s t) * (l.endMic t).matᵀ
    (f false false + f false true) + (f true false + f true true) = M := by
  ext i j
  have take (i) : (l.code i).take k = l.code i := List.take_of_length_le (l.len i).le
  have drop (i) : (l.code i).drop k = [] := List.drop_of_length_le (l.len i).le
  have g s t :
      ((l.endMic s).mat * l.run k (l.spanLetter M s t) * (l.endMic t).matᵀ) i j =
        if l.side i = s ∧ l.side j = t then M i j else 0 := by
    rw [Mic.sandwich]; simp only [endMic]
    split <;> try rfl
    next h =>
      obtain ⟨rfl,rfl⟩ := h
      simp [run,l.found _ (l.len i),l.found _ (l.len j),low,high,drop,take,
        spanLetter,input_eq]
  simp only [Matrix.add_apply,g]
  cases l.side i <;> cases l.side j <;> simp

end Layout
end OAI.NumberTheory.RankCircuits.HX.Dense
