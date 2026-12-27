module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Leaf


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Booth

open CategoryTheory P3.Stars P4
open Setting.Venue SharedCat

variable {s : Scene} {d : ℕ} {w : s.Path d}
  {C : Type*} [Category* C] [Preadditive C] {b : s.Booth C}
  {x : b.Op} {p : Page}
  {r t i : s.Node}

/-- Retraction holds on attachment sector. -/
lemma reset_reset (b : s.Booth C) (ne : r ≠ i) (t : s.Node) :
    b.reset r i * b.reset t i = b.cut (s.wet r) * b.reset t i := by
  by_cases h : s.job t i
  swap; · rw [b.reset_no h,mul_zero,mul_zero]
  let e := Adds.of_mem i.property
  rw [b.reset_eq ⟨h.1,ne⟩ e (erased ne), b.reset_eq h e (erased h.2)]
  change (b.Y.pay e _ ≫ _) ≫ _ =
    (b.Y.pay e _ ≫ _) ≫ b.Y.pr _ (s.g.wet r)
  rw [Category.assoc,add_pay_assoc b.laws,
    Category.assoc,add_pr b.laws e (s.g.rect_wet (erased ne)).isSector]

lemma At.reset_first (h : b.At (w.trace p) x) (k i) :
    b.reset (w.r 0) i * (b.cut (s.first (w.r k) i) * x) =
      b.reset (w.r 0) i * x := by
  have t : b.At (s.first (w.r k) i) (b.cut (s.late (w.r 0) i) * x) :=
    ((h.clip _).inter (b.at_mul _ _)).imp fun _ _ m => first_of_lt
      (lag (run (Path.on_trace m.1 k)) (run (Path.on_trace m.1 0)) m.2)
  rw [← b.reset_late, mul_assoc,mul_assoc,(b.cut_comm ..).left_comm,t.eq]

lemma At.reset_after (h : b.At (w.trace p) x) (hi : i ∈ w.todo) (t : s.Node) :
    b.reset (w.r 0) i * (b.reset t i * x) = b.reset t i * x := by
  rw [← mul_assoc,b.reset_reset (Path.fresh hi 0),mul_assoc]
  exact ((h.reset t (Path.trace_away p hi)).imp
    (B := s.wet (w.r 0)) (fun _ _ hz => running_wet (run (Path.on_trace hz 0)))).eq

variable (b)

def keep (w : s.Path d) (k i) :=
  b.cut (s.first (w.r k) i)

def weigh (r t i) :=
  1 - b.cut (s.first t i) * b.reset r i

def prev (w : s.Path d) (i) :=
  if d = 0 then 0 else b.reset (w.r 1) i

def dock (w : s.Path d) (i) :=
  ∑ k ∈ Finset.range (d-1),
    (b.keep w k i - b.keep w (k+1) i) * b.reset (w.r (k+2)) i

def buoy (w : s.Path d) (i) :=
  1 - b.keep w 0 i * b.prev w i + b.dock w i

variable {J : Finset s.Node}

lemma weigh_grove (hr : r ∉ J) (ht : t ∉ J) :
    b.Grove J (b.weigh r t) :=
  fun _ _ => .sub .one (.mul (.first ht) (.reset hr))

lemma keep_grove (w : s.Path d) (k) :
    b.Grove w.todo (b.keep w k) := fun _ _ => .first (w.has k)

lemma prev_grove (w : s.Path d) :
    b.Grove w.todo (b.prev w) := fun _ _ => by
  rw [prev]; split
  · exact .zero
  · exact .reset (w.has _)

lemma dock_grove (w : s.Path d) :
    b.Grove w.todo (b.dock w) :=
  fun _ hi => .sum fun k _ =>
    ((b.keep_grove w k _ hi).sub (b.keep_grove w (k+1) _ hi)).mul (.reset (w.has _))

lemma buoy_grove (w : s.Path d) :
    b.Grove w.todo (b.buoy w) := fun _ hi =>
  .add (.sub .one ((b.keep_grove w _ _ hi).mul (b.prev_grove w _ hi))) (b.dock_grove w _ hi)

lemma buoy_zero (u : s.Path 0) (i) : b.buoy u i = 1 := by simp [buoy,dock,prev]

lemma dock_push (w : s.Path d) (v i) :
    b.dock (w.push v) i = b.dock w i +
      (b.cut (s.first v.2 i) - b.keep w 0 i) * b.prev w i := by
  cases d
  · simp [dock,prev]
  rw [prev,_root_.ite_eq_right (Nat.succ_ne_zero _),dock,Nat.add_sub_cancel,Finset.sum_range_succ']
  simp only [keep, Path.here_push]
  simp only [show ∀ k, k+1+2=k+2+1 from fun _ => rfl, Path.r_push]
  rfl

lemma buoy_push (w : s.Path d) (v i) :
    b.buoy (w.push v) i = b.buoy w i -
      b.cut (s.first v.2 i) * (b.reset (w.r 0) i - b.prev w i) := by
  rw [buoy,keep,w.here_push,prev,_root_.ite_eq_right (Nat.succ_ne_zero _), w.r_push v 0,
    dock_push, buoy,sub_mul, mul_sub]
  abel

variable {b}

lemma At.reset_dock (h : b.At (w.trace p) x) (hi : i ∈ w.todo) :
    b.reset (w.r 0) i * (b.dock w i * x) = 0 := by
  rw [dock,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have t := h.reset (w.r (k+2)) (Path.trace_away p hi)
  rw [mul_assoc,keep,keep,sub_mul,mul_sub,t.reset_first,t.reset_first,sub_self]

lemma At.reset_buoy (h : b.At (w.trace p) x) (hi : i ∈ w.todo) :
    b.reset (w.r 0) i * (b.buoy w i * x) =
      (b.reset (w.r 0) i - b.prev w i) * x := by
  have t := h.through ((b.prev_grove w _ hi).commute_cut (Path.trace_away p hi))
  rw [buoy, add_mul, mul_add,h.reset_dock hi,add_zero,sub_mul,one_mul,mul_sub,
    mul_assoc,keep,t.reset_first,sub_mul,prev]
  split
  · rw [zero_mul,mul_zero]
  rw [h.reset_after hi]

def fleet (b : s.Booth C) (w : s.Path d) := nprod w.todo (b.buoy w)

lemma fleet_zero (b : s.Booth C) (u : s.Path 0) : b.fleet u = 1 := by
  rw [fleet,funext (b.buoy_zero u), nprod_const, one_pow]

lemma At.weigh_buoy (h : b.At (w.trace p) x) (hi : i ∈ w.todo) (v) :
    (b.weigh (w.r 0) v.2 i * b.buoy w i) * x = b.buoy (w.push v) i * x := by
  rw [weigh,mul_assoc,sub_mul,one_mul,mul_assoc,h.reset_buoy hi,
    buoy_push,sub_mul (b.buoy w i),mul_assoc]

lemma At.fleet_push (h : b.At (w.trace p) x) (v) :
    b.fleet (w.push v) * x =
      nprod (w.todo.erase v.2) (b.weigh (w.r 0) v.2) *
        (nprod (w.todo.erase v.2) (b.buoy w) * x) := by
  have le := Finset.erase_subset v.2 w.todo
  have f := b.weigh_grove (fun h => w.has 0 (le h)) (Finset.notMem_erase v.2 w.todo)
  have g := (b.buoy_grove w).mono le
  have k := b.buoy_grove (w.push v)
  rw [Path.todo_push] at k
  rw [fleet,Path.todo_push,← mul_assoc,← f.separate g]
  exact ((f.mul g).congr k (fun _ hi => h.weigh_buoy (le hi) v)).symm

/-! ### The sum over all batches -/

variable {a : s.Slot}

lemma At.weigh (h : b.At (s.flag p a t) x) (ne : t ≠ i) (r) :
    b.At (s.flag p a t) (b.weigh r t i * x) := by
  have k : b.At (s.ahead t i ∩ s.on p a t) x :=
    (h.left.imp (fun _ _ m => room_ahead m _)).inter h.right
  rw [Booth.weigh,sub_mul,one_mul,mul_assoc]
  apply h.sub
  have q := (k.reset r ((ahead_away ne).inter (on_away ne))).clip (s.first t i)
  exact ((b.at_mul _ _).inter q).imp (fun _ _ m => ⟨room_back m.2.1 m.1,m.2.2⟩)

lemma At.weigh_eq (h : b.At (s.flag p a t) x) (r i) :
    b.cut (s.first t i) * (b.filterOne r i * x) = b.weigh r t i * x := by
  have k : b.At (s.first t i) x := h.left.imp fun _ _ m => room_first m _
  rw [filterOne,Booth.weigh,sub_mul,sub_mul,one_mul,mul_sub,k.eq,mul_assoc]

lemma At.flag_rinse (h : b.At (s.flag p a t) x) (hr : r ∉ J) (ht : t ∉ J) :
    b.cut (s.flag p a t) * (b.rinse r J * x) = nprod J (b.weigh r t) * x := by
  induction J using Finset.induction generalizing x with
  | empty => rw [rinse_empty,nprod_empty,one_mul,h.eq]
  | insert i J hi ih =>
    obtain ⟨ne,t'⟩ := show t ≠ i ∧ t ∉ J by simpa using ht
    have r' : r ∉ J := fun m => hr (Finset.mem_insert_of_mem m)
    have c := b.commute_rinse r J (A := s.first t i) fun _ hj =>
      first_away (ne_of_mem_of_not_mem hj t').symm (ne_of_mem_of_not_mem hj hi).symm
    have ee : b.cut (s.flag p a t) * b.cut (s.first t i) = b.cut (s.flag p a t) := by
      rw [cut_mul]
      exact b.cut_eq fun _ _ => ⟨fun m => m.2,fun m => ⟨room_first m.1 _,m⟩⟩
    rw [rinse_insert' _ _ hi,(b.weigh_grove hr ht).self.last hi,← ee,mul_assoc,mul_assoc,
      c.left_comm,h.weigh_eq,ih (h.weigh ne r) r' t',mul_assoc]

def leap (b : s.Booth C) (p) (w : s.Path d) (v : s.Addr) :=
  b.cut (s.door p v.1 (w.r 0) v.2) * (-b.reset (w.r 0) v.2)

variable {v : s.Addr}

lemma Local.leap (b : s.Booth C) (p) (w : s.Path d) (v) :
    b.Local w.todo v.2 (b.leap p w v) :=
  .mul (.cut (fun _ hi ne => (first_away ne (Path.fresh hi 0)).inter (on_away ne)))
    (.neg (.reset (w.has 0)))

lemma At.leap (h : b.At (s.room (w.r 0)) x) (hv : v.2 ∈ w.todo) (p) :
    b.At (s.rect p v) (b.leap p w v * x) := by
  rw [Booth.leap,mul_assoc,neg_mul]
  have k : b.At (s.ahead (w.r 0) v.2) x := h.imp fun _ _ m => room_ahead m _
  have q := k.reset (w.r 0) (ahead_away (Path.fresh hv 0))
  exact ((b.at_mul _ _).inter (q.neg.clip _)).imp
    fun _ _ m => ⟨room_move m.2 m.1.1,m.1.2⟩

lemma At.leap_eq (h : b.At (s.room (w.r 0)) x) (hv : v.2 ∈ w.todo) (p) :
    b.cut (s.door p v.1 (w.r 0) v.2) * (b.filterOne (w.r 0) v.2 * x) =
      b.leap p w v * x := by
  have k := (h.clip _).inter (b.at_mul (s.door p v.1 (w.r 0) v.2) x)
  rw [filterOne, sub_mul, one_mul,mul_sub,
    k.bot (fun _ _ m => Path.fresh hv 0 (first_anti (room_first m.1 _) m.2.1)),
    zero_sub,Booth.leap,mul_assoc,neg_mul,mul_neg]

lemma walk_leap (hv : v.2 ∈ w.todo) (b : s.Booth C) (p) :
    b.walk p (w.push v) =
      nprod (w.todo.erase v.2) (b.weigh (w.r 0) v.2) * (b.leap p w v * b.walk p w) := by
  have h : b.At (s.room (w.r 0)) (b.walk p w) := (b.walk_at p w).left
  have e : b.cut (s.rect p v) * b.cut (s.door p v.1 (w.r 0) v.2) = b.cut (s.rect p v) := by
    rw [cut_mul]
    exact b.cut_eq fun _ _ => ⟨fun m => m.2,fun m => ⟨⟨room_first m.1 _,m.2⟩,m⟩⟩
  have c := b.commute_rinse (w.r 0) (w.todo.erase v.2) (A := s.door p v.1 (w.r 0) v.2)
    fun _ hi => by
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
      exact (first_away ne.symm (Path.fresh hi 0)).inter (on_away ne.symm)
  rw [walk_push, jump, ← Path.here, _root_.ite_eq_right (Path.fresh hv 0), wave, mul_assoc,
    (b.trace_walk p w).wash_trim]
  conv_lhs => rw [← Finset.insert_erase hv, rinse_insert' _ _ (Finset.notMem_erase _ _)]
  rw [← e,mul_assoc,mul_assoc,c.left_comm,h.leap_eq hv]
  exact (h.leap hv p).flag_rinse
    (fun m => w.has 0 (Finset.mem_erase.mp m).2) (Finset.notMem_erase _ _)

lemma leap_job (h : b.walk p (w.push v) ≠ 0) :
    s.job (w.r 0) v.2 := by
  by_contra e
  apply h
  rw [walk_leap (fresh h),leap,b.reset_no e,neg_zero,mul_zero,zero_mul,mul_zero]

variable (b)

/-- Task paid only at leap. -/
def fare (p) (w : s.Path d) (v : s.Addr) :=
  b.cut (s.door p v.1 (w.r 0) v.2) * (b.prev w v.2 - b.reset (w.r 0) v.2)

/-- Root transitions alone. -/
def root (p : Page) : {d : ℕ} → s.Path d → b.Op
  | 0, u => b.walk p u
  | _+1, u => b.fare p (Fin.tail u) (u 0) * root p (Fin.tail u)

lemma root_push (p) (w : s.Path d) (v) :
    b.root p (w.push v) = b.fare p w v * b.root p w := by
  rw [root,Path.push,Fin.tail_cons]
  rfl

lemma tail_simple (h : (w.push v).Simple) : w.Simple := by
  intro i j e
  exact Fin.succ_inj.mp (h (a₁ := i.succ) (a₂ := j.succ) e)

lemma root_at (h : w.Simple) :
    b.At (w.trace p) (b.root p w) := by
  induction d with
  | zero => exact b.trace_walk p w
  | succ d ih =>
    obtain ⟨w,v,rfl⟩ := Path.cases_push w
    have a := Path.trace_away p h.fresh
    rw [root_push,fare,mul_assoc,Path.trace_push]
    exact (b.at_mul _ _).inter
      (((ih (tail_simple h)).through
        (.sub_right ((b.prev_grove w _ h.fresh).commute_cut a) (b.commute_cut _ a))).clip _)

lemma At.leap_fare {b : s.Booth C} {z : b.Op} (h : b.At (w.trace p) z) (hv : v.2 ∈ w.todo) :
    b.leap p w v * (b.buoy w v.2 * z) = b.fare p w v * z := by
  rw [Booth.leap,mul_assoc,neg_mul,h.reset_buoy hv,← neg_mul,neg_sub,fare,mul_assoc]

/-- Sum over all batches, with singleton/difference moves
for the roots, collapsed buffers for nonroots. -/
theorem collapse (h : w.Simple) :
    b.walk p w = b.fleet w * b.root p w := by
  induction d with
  | zero => rw [fleet_zero,one_mul]; rfl
  | succ d ih =>
    obtain ⟨w,v,rfl⟩ := Path.cases_push w
    have t := b.root_at (p := p) h
    rw [Path.trace_push] at t
    rw [walk_leap h.fresh, ih (tail_simple h), t.right.fleet_push,
      fleet,(b.buoy_grove w).self.take h.fresh,mul_assoc _ (b.buoy w v.2),
      ((b.buoy_grove w).commute_erase (.leap b p w v) h.fresh).left_comm,
      (b.root_at (tail_simple h)).leap_fare h.fresh,root_push]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Booth
