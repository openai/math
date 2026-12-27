module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd

/-!
# Pulling out the earliest reinsertion

Clean by a parallel product of complementary resets, without
changing the value after applying latch. On input with root r,
split the result into chamber pieces. In a chamber t ≠ r
(strictly earlier), necessarily that reinsertion t happened.
So we can carry it out first and continue in that chamber.
This local factorization, and switching between cleaning
with two different attachments, will give the recursion.

Right-to-left multiplication.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory P3.Stars P4

def door (s : Scene) (p) (a : s.Slot) (r t) :=
  s.first t r ∩ s.on p a t

namespace Booth

variable {s : Scene} {C : Type*} [Category* C] [Preadditive C]
  (b : s.Booth C)

variable {i j r t q : s.Node}

def filterOne (r j : s.Node) := 1 - b.reset r j

def rinse (r : s.Node) (J : Finset s.Node) : b.Op :=
  nprod J (b.filterOne r)

def wash (r) := b.rinse r Finset.univ

lemma filter_comm (r) : NComm (b.filterOne r) :=
  fun _ _ ne => Commute.sub_left (.one_left _) (.sub_right (.one_right _) (b.reset_pair r ne))

lemma rinse_empty (r) : b.rinse r ∅ = 1 := nprod_empty

lemma rinse_insert (r) {J} (hj : j ∉ J) :
    b.rinse r (insert j J) = b.filterOne r j * b.rinse r J :=
  nprod_insert (b.filter_comm r) hj

lemma rinse_union (r) {I J} (d : Disjoint I J) :
    b.rinse r (I ∪ J) = b.rinse r I * b.rinse r J :=
  nprod_union (b.filter_comm r) d

lemma rinse_insert' (r) {J} (hj : j ∉ J) :
    b.rinse r (insert j J) = b.rinse r J * b.filterOne r j := by
  rw [b.rinse_insert r hj]
  have c : Commute (b.filterOne r j) (b.rinse r J) :=
    Commute.nprod_right fun _ hi => b.filter_comm r (ne_of_mem_of_not_mem hi hj).symm
  exact c.eq

lemma clean_wash (r) : b.Clean r (b.wash r) := by
  intro j
  rw [wash,← Finset.insert_erase (Finset.mem_univ j),b.rinse_insert _ (Finset.notMem_erase _ _),
    ← mul_assoc,filterOne,mul_sub,mul_one,b.reset_idem,sub_self,zero_mul]

lemma latch_rinse (r J) : b.latch * b.rinse r J = b.latch := by
  induction J using Finset.induction with
  | empty => rw [b.rinse_empty,mul_one]
  | insert j J ne ih =>
    rw [b.rinse_insert _ ne,← mul_assoc,filterOne,mul_sub,b.latch_reset,mul_one,sub_zero,ih]

lemma latch_wash (r) : b.latch * b.wash r = b.latch := b.latch_rinse ..

lemma commute_rinse (r J) {A : s.Region} (h : ∀ i ∈ J, A.Away i) :
    Commute (b.cut A) (b.rinse r J) :=
  .nprod_right fun i hi => .sub_right (.one_right _) (b.commute_cut r (h i hi))

variable {b} {x : b.Op} {I J : Finset s.Node}
variable {p : Page} {a d : s.Slot}

lemma filter_fix (h : b.reset r j * x = 0) :
    b.filterOne r j * x = x := by rw [filterOne,sub_mul,h,sub_zero,one_mul]

lemma rinse_fix (h : ∀ j ∈ J, b.reset r j * x = 0) :
    b.rinse r J * x = x := by
  induction J using Finset.induction with
  | empty => rw [b.rinse_empty,one_mul]
  | insert j J ne ih =>
    rw [b.rinse_insert _ ne,mul_assoc,ih (fun _ hi => h _ (Finset.mem_insert_of_mem hi)),
      filter_fix (h _ (Finset.mem_insert_self ..))]

lemma skip (le : I ⊆ J) (h : ∀ j ∈ J, j ∉ I → b.reset r j * x = 0) :
    b.rinse r J * x = b.rinse r I * x := by
  rw [← Finset.union_sdiff_of_subset le, b.rinse_union _ Finset.disjoint_sdiff,
    mul_assoc,rinse_fix (fun _ hj => h _ (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)]

lemma wash_skip (h : ∀ j, j ∉ I → b.reset r j * x = 0) :
    b.wash r * x = b.rinse r I * x :=
  skip (Finset.subset_univ _) fun _ _ => h _

lemma At.spares (hq : b.At (s.on p a q) x) (hr : b.At (s.on p d r) x) :
    b.wash q * x = b.rinse q (Finset.univ.erase r) * x := by
  refine wash_skip fun j hj => ?_
  simp at hj
  rw [hj]
  exact hq.timely hr

lemma At.kept (hq : b.At (s.on p a q) x) (hr : b.At (s.on p d r) x) :
    b.At (s.on p d r) (b.wash q * x) := by
  rw [hq.spares hr]
  exact hr.through (b.commute_rinse q _ fun _ hj => on_away (Finset.mem_erase.mp hj).1.symm)

variable (b)

/-- One sector of a washing. -/
def wave (p) (q) (u : s.Addr) :=
  b.cut (s.rect p u) * b.wash q

lemma wave_at (p q) (u : s.Addr) (x) :
    b.At (s.rect p u) (b.wave p q u * x) := by
  rw [wave,mul_assoc]
  exact b.at_mul ..

variable {b}

lemma At.after_wave (hq : b.At (s.on p a q) x) (hr : b.At (s.on p d r) x)
    (u : s.Addr) :
    b.At (s.on p d r) (b.wave p q u * x) := by
  rw [wave, mul_assoc]
  exact (hq.kept hr).clip _

lemma At.clean_wave (hq : b.At (s.on p a q) x) (u : s.Addr) :
    b.Clean q (b.wave p q u * x) := by
  rw [wave,mul_assoc]
  exact ((b.clean_wash q).mul_right x).flag (hq.kept hq) _ _

lemma At.fix_wave {u : s.Addr} (h : b.At (s.on p a u.2) x) :
    b.latch * (b.wave p u.2 u * x) = b.wave p u.2 u * x :=
  (b.wave_at ..).fix (h.clean_wave u)


/-! ### Recursion on a page -/

variable (b)

/-- Projection already computed on earlier pages. -/
def done (c) := b.latch * b.cut (s.read c)

/-- Wash and retain a new root in this page. -/
def jump (p) (u v : s.Addr) :=
  if u.2 = v.2 then 0 else b.wave p u.2 v

/-- Pay on earlier pages; stop with a clean piece in the old-root chamber. -/
def stop (p : Page) (u : s.Addr) :=
  b.done p.val * b.wash u.2 +
    ∑ v : s.Addr, if u.2 = v.2 then b.wave p u.2 v else 0

def column (p : Page) (f : s.Addr → b.Op) :=
  ∑ u, f u * b.cut (s.rect p u)

def step (p) := b.column p (fun u => ∑ v, b.jump p u v)
def finish (p) := b.column p (b.stop p)

lemma jump_at (p u v x) :
    b.At (s.rect p v) (b.jump p u v * x) := by
  rw [jump]
  split
  · rw [zero_mul]; exact At.zero
  exact b.wave_at ..

variable {b} {u : s.Addr}

lemma At.column (h : b.At (s.rect p u) x) (f) :
    b.column p f * x = f u * x := by
  rw [Booth.column, Finset.sum_mul, Finset.sum_eq_single_of_mem u (Finset.mem_univ _),
    mul_assoc,h.eq]
  intro v _ ne
  have k := (b.at_mul (s.rect p v) x).inter (h.clip _)
  rw [mul_assoc,k.bot (fun _ _ m => Set.disjoint_left.mp (s.disjoint_rect p ne) m.1 m.2),mul_zero]

lemma At.step (h : b.At (s.rect p u) x) :
    b.step p * x = ∑ v, b.jump p u v * x := by
  rw [Booth.step,h.column,Finset.sum_mul]

lemma At.split (h : b.At (s.rect p u) x) :
    b.latch * x = b.finish p * x + b.latch * (b.step p * x) := by
  have e : b.At (s.read (p.val+1)) (b.wash u.2 * x) :=
    (h.right.kept h.right).imp fun _ => read_on
  have eq : b.latch * x = b.latch * (b.wash u.2 * x) := by rw [← mul_assoc, b.latch_wash]
  rw [eq, ← e.eq, b.cut_more p, add_mul,mul_add, finish, h.column,h.step,stop,
    add_mul,done,mul_assoc,mul_assoc,add_assoc,add_right_inj,
    Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc (b.cut _)]
  change b.latch * (b.wave p u.2 v * x) = _
  rw [jump]
  split
  · next e =>
      have h' : b.At (s.on p u.1 v.2) x := e ▸ h.right
      rw [zero_mul,mul_zero,add_zero,e,h'.fix_wave]
  rw [zero_mul,zero_add]

variable (b)
lemma done_zero : b.done 0 = 0 := by rw [done,cut,s.read_zero,Setting.Venue.pr_empty b.laws]; exact mul_zero _

lemma done_all : b.done 3000 = b.latch := by
  rw [done,b.cut_eq (fun _ => read_all),b.latch_cut]


end Booth

/-- Reverse order. Index zero is current. -/
abbrev Path (s : Scene) (d : ℕ) := Fin (d+1) → s.Addr

namespace Booth
variable {s : Scene} {C : Type*} [Category* C] [Preadditive C] (b : s.Booth C)

/-- A term of the root-path expansion. -/
def walk (p : Page) : {d : ℕ} → s.Path d → b.Op
  | 0, w => b.cut (s.rect p (w 0))
  | _+1, w => b.jump p (w 1) (w 0) * walk p (Fin.tail w)

def block (p d) := ∑ w : s.Path d, b.walk p w

lemma walk_at (p) {d} (w : s.Path d) :
    b.At (s.rect p (w 0)) (b.walk p w) := by
  cases d with
  | zero => exact b.at_cut _
  | succ d => rw [walk]; exact b.jump_at ..

lemma walk_cons (p) {d} (w : s.Path d) (v) :
    b.walk p (Fin.cons v w) = b.jump p (w 0) v * b.walk p w := by
  rw [walk,Fin.tail_cons]
  rfl

lemma block_zero (p) : b.block p 0 = ∑ u, b.cut (s.rect p u) :=
  (Equiv.funUnique (Fin 1) s.Addr).sum_comp fun u => b.cut (s.rect p u)

lemma done_more (p) :
    b.done (p.val+1) = b.done p.val + b.latch * b.block p 0 := by
  rw [done,b.cut_more p,b.block_zero,mul_add]
  rfl

lemma block_succ (p d) : b.block p (d+1) = b.step p * b.block p d := by
  let e : s.Addr × s.Path d ≃ s.Path (d+1) := Fin.consEquiv fun _ => s.Addr
  rw [block, ← e.sum_comp, Fintype.sum_prod_type_right, block, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(b.walk_at ..).step]
  exact Finset.sum_congr rfl fun v _ => b.walk_cons ..

lemma latch_block (p d) :
    b.latch * b.block p d =
      b.finish p * b.block p d + b.latch * b.block p (d+1) := by
  rw [b.block_succ, block, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => (b.walk_at p w).split

lemma advance (p d) :
    b.done (p.val+1) = b.done p.val +
      (∑ k ∈ Finset.range d, b.finish p * b.block p k) + b.latch * b.block p d := by
  induction d with
  | zero => rw [b.done_more,Finset.range_zero,Finset.sum_empty,add_zero]
  | succ d ih => rw [ih,b.latch_block,← add_assoc,Finset.sum_range_succ,add_assoc (b.done _)]

end Booth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
