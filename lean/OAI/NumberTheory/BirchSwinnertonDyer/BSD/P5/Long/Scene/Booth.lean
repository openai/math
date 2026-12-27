module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.LatchMap

/-!
# Operator kit

Cuts, resets (gated at attachment's absolute time), and
defining properties of the latch on this scene.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4

open Setting Venue SharedCat

structure Booth (s : Scene) (C : Type*) [Category* C] [Preadditive C] where
  Y : s.g.Venue C
  laws : Y.Laws

/-- Resets to perform. Excludes the fixed last vertex,
and excludes the attachment. -/
def job (s : Scene) (r j : s.Node) : Prop :=
  (j.val : ℤ) < s.n-1 ∧ r ≠ j

instance (s : Scene) (r j : s.Node) : Decidable (s.job r j) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace Booth

variable {s : Scene} {C : Type*} [Category* C] [Preadditive C]
  (b : s.Booth C)

abbrev X := b.Y.spot s.floor
abbrev Op := End b.X

def cut (A : s.Region) : b.Op := b.Y.pr s.floor A.set

def latch : b.Op := (packet b.laws).latch s.g.clock s.n

/-- Input or output condition on ordinary times. -/
def At (A : s.Region) (x : b.Op) : Prop := b.cut A * x = x

lemma cut_mul (A B) :
    b.cut A * b.cut B = b.cut (B ∩ A) :=
  fuse b.laws B.sec A.sec

lemma cut_comm (A B) :
    Commute (b.cut A) (b.cut B) :=
  Venue.swap b.laws B.sec A.sec

lemma cut_idem (A) : b.cut A * b.cut A = b.cut A :=
  pr_idem b.laws A.sec

variable {A B : s.Region}

lemma cut_eq (h : ∀ z ∈ s.times, z ∈ A ↔ z ∈ B) :
    b.cut A = b.cut B := pr_eq b.laws A.sec B.sec h

lemma cut_void (h : ∀ z ∈ s.times, z ∉ A) :
    b.cut A = 0 :=
  (pr_eq b.laws A.sec .empty (fun z hz => iff_of_false (h z hz) id)).trans (pr_empty b.laws _)

lemma at_cut (A) : b.At A (b.cut A) := b.cut_idem A

variable {b} {x y f : b.Op}

namespace At

lemma eq (h : b.At A x) : b.cut A * x = x := h

lemma zero : b.At A 0 := mul_zero _

lemma neg (h : b.At A x) : b.At A (-x) := by rw [At, mul_neg, h.eq]

lemma add (h : b.At A x) (k : b.At A y) : b.At A (x+y) := by rw [At,mul_add,h.eq,k.eq]

lemma sub (h : b.At A x) (k : b.At A y) : b.At A (x-y) := by rw [At,mul_sub,h.eq,k.eq]

lemma mul_right (h : b.At A x) (f) : b.At A (x*f) := by rw [At,← mul_assoc,h.eq]

lemma bot (h : b.At A x) (k : ∀ z ∈ s.times, z ∉ A) :
    x = 0 := by rw [← h.eq,b.cut_void k,zero_mul]

lemma inter (h : b.At A x) (k : b.At B x) : b.At (A ∩ B) x := by
  rw [At, ← b.cut_mul, mul_assoc, h.eq, k.eq]

lemma imp (h : b.At A x) (k : ∀ z ∈ s.times, z ∈ A → z ∈ B) : b.At B x := by
  have e : b.cut (A ∩ B) = b.cut A :=
    b.cut_eq fun z hz => ⟨fun p => p.1,fun p => ⟨p,k z hz p⟩⟩
  rw [At, ← h.eq, ← mul_assoc, b.cut_mul,e]

lemma left (h : b.At (A ∩ B) x) : b.At A x :=
  h.imp fun _ _ m => m.1

lemma right (h : b.At (A ∩ B) x) : b.At B x :=
  h.imp fun _ _ m => m.2

lemma through (h : b.At A x) (c : Commute (b.cut A) f) : b.At A (f*x) := by
  rw [At,c.left_comm,h.eq]

lemma clip (h : b.At A x) (B) : b.At A (b.cut B * x) :=
  h.through (b.cut_comm A B)

lemma cut_congr (h : b.At A x) {D : s.Region}
    (k : ∀ z ∈ s.times, z ∈ A → (z ∈ B ↔ z ∈ D)) :
    b.cut B * x = b.cut D * x := by
  have e : b.cut (A ∩ B) = b.cut (A ∩ D) :=
    b.cut_eq fun z hz => and_congr_right (k z hz)
  rw [← h.eq, ← mul_assoc, ← mul_assoc,b.cut_mul,b.cut_mul,e]

end At

variable (b)

lemma at_mul (A x) : b.At A (b.cut A * x) :=
  (b.at_cut A).mul_right x

lemma cut_more (p : Page) :
    b.cut (s.read (p.val+1)) =
      b.cut (s.read p.val) + ∑ x : s.Addr, b.cut (s.rect p x) := by
  let P := boolean b.laws s.floor
  change P.cut _ = P.cut _ + ∑ x : s.Addr, P.cut (s.rect p x).set
  have hs := fun x (_ : x ∈ (Finset.univ : Finset (s.Addr))) => (s.rect p x).sec
  rw [s.read_more p, P.union (s.read p.val).sec (.biUnion hs), P.biUnion hs]
  · intro x _ y _ ne; exact s.disjoint_rect p ne
  · simp only [Set.disjoint_iUnion_right]; exact fun x _ => disjoint_read x

lemma unit : (packet b.laws).unit s.floor = b.cut s.active :=
  b.Y.keep_univ _

lemma latch_cut : b.latch * b.cut s.active = b.latch :=
  ((congrArg (· ≫ b.latch) b.unit).symm.trans ((packet b.laws).unit_latch s.n s.g.clock))

def reset (r j : s.Node) : b.Op :=
  if h : s.job r j then
    b.Y.pay (.of_mem j.property) (erased h.2) ≫ b.Y.add (.of_mem j.property)
  else 0

variable {i j r t : s.Node}

lemma reset_no (h : ¬ s.job r j) : b.reset r j = 0 :=
  _root_.dite_eq_right h

lemma reset_self (r) : b.reset r r = 0 :=
  b.reset_no fun h => h.2 rfl

lemma reset_eq (h : s.job r j) {I} (e : Adds j.val I s.floor) (hr : r.val ∈ I) :
    b.reset r j = b.Y.pay e hr ≫ b.Y.add e := by
  obtain rfl := e.erase_eq
  exact _root_.dite_eq_left h

lemma reset_late (r j) :
    b.reset r j * b.cut (s.late r j) = b.reset r j := by
  unfold reset
  split
  · exact late_pay_assoc b.laws ..
  · exact zero_mul _

lemma commute_cut (r) (h : A.Away j) :
    Commute (b.cut A) (b.reset r j) := by
  unfold reset
  split
  · change (b.Y.pay _ _ ≫ b.Y.add _) ≫ b.Y.pr _ A.set =
      b.Y.pr _ A.set ≫ b.Y.pay _ _ ≫ b.Y.add _
    rw [Category.assoc,add_pr b.laws _ h,pay_pr_assoc b.laws _ _ h]
  · exact .zero_right _

lemma reset_idem (r j) :
    b.reset r j * b.reset r j = b.reset r j := by
  unfold reset
  split
  · change (b.Y.pay _ _ ≫ _) ≫ _ = _
    rw [Category.assoc,add_pay_assoc b.laws,pay_wet_assoc b.laws]
  · exact zero_mul _

lemma reset_comm (ne : i ≠ j) (hr : r ≠ j) (ht : t ≠ i) :
    Commute (b.reset r i) (b.reset t j) := by
  by_cases hi : s.job r i
  swap; · rw [b.reset_no hi]; exact .zero_left _
  by_cases hj : s.job t j
  swap; · rw [b.reset_no hj]; exact .zero_right _
  let e' := Adds.of_mem j.property
  let e := Adds.of_mem (erased ne)
  obtain ⟨K,f,f'⟩ := e.swap e'
  have u := e.pred_mem_iff.mpr ⟨Subtype.coe_injective.ne hi.2,erased hr⟩
  have v := e.pred_mem_iff.mpr ⟨Subtype.coe_injective.ne ht,erased hj.2⟩
  have sq : b.Y.pay e' (e.subset v) ≫ b.Y.pay e u =
      b.Y.pay f' (f.subset u) ≫ b.Y.pay f v :=
    Rack.Chain.run_run b.laws
      (s.g.market_job f v) (s.g.market_job e' (e.subset v))
      (s.g.market_job e u) (s.g.market_job f' (f.subset u))
      (s.g.aux.injective.ne (Subtype.coe_injective.ne ne.symm))
      (s.g.market_graft f) (s.g.market_graft e')
      (s.g.market_graft e) (s.g.market_graft f')
  rw [b.reset_eq hi f' (f.subset u), b.reset_eq hj e' (e.subset v)]
  change (b.Y.pay e' _ ≫ _) ≫ _ = _ ≫ (_ ≫ _)
  rw [Category.assoc,Category.assoc]
  rw [← Category.assoc (b.Y.add e'), ← Category.assoc (b.Y.add f'),
    add_pay_square b.laws e e' f f' u,
    add_pay_square b.laws f f' e e' v,
    Category.assoc, Category.assoc,
    ← Category.assoc (b.Y.pay e' _),← Category.assoc (b.Y.pay f' _),sq]
  simp only [Venue.add,b.laws.toLaws.arr_arr]

lemma reset_pair (r) (ne : i ≠ j) :
    Commute (b.reset r i) (b.reset r j) := by
  by_cases hi : r = i
  · rw [hi,b.reset_self]; exact .zero_left _
  by_cases hj : r = j
  · rw [hj,b.reset_self]; exact .zero_right _
  exact b.reset_comm ne hj hi

lemma latch_reset (r j) :
    b.latch * b.reset r j = 0 := by
  by_cases h : s.job r j
  swap; · rw [b.reset_no h,mul_zero]
  let e := Adds.of_mem j.property
  rw [b.reset_eq h e (erased h.2)]
  have kill : b.Y.enter e ≫ b.latch = 0 :=
    (packet b.laws).ins_latch (fits b.laws) e h.1
  change (b.Y.pay e _ ≫ _) ≫ _ = _
  rw [Category.assoc, ← pay_open b.laws e (erased h.2),
    Category.assoc, ← Category.assoc (b.Y.pr _ _)]
  change _ ≫ b.Y.enter e ≫ b.latch = _
  rw [kill,Limits.comp_zero]

/-- Killed by resets using a particular attachment. -/
def Clean (r : s.Node) (x : b.Op) : Prop :=
  ∀ i, b.reset r i * x = 0

variable {b}

lemma Clean.fix (h : b.Clean r x) (act : b.At s.active x) (hr : b.At (s.room r) x) :
    b.latch * x = x := by
  let R := packet b.laws
  have xr : x ≫ R.root s.floor r = x := by
    rw [show R.root s.floor r =
      b.cut s.active ≫ b.cut (s.room r) from keep_sep b.laws (Relay.sector_chamber ..)]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ b.cut (s.room r)) act.eq).trans hr.eq)
  apply R.comp_latch s.g.clock x
  · rw [show R.unit _ = _ from b.unit]; exact act.eq
  · intro j I e hj
    rw [← xr,Category.assoc]
    by_cases ne : r.val = j
    · subst j; rw [R.root_rm_zero, Limits.comp_zero]
    have m := e.pred_mem_iff.mpr ⟨ne,r.property⟩
    rw [show R.root s.floor r ≫ R.rm e =
      R.root s.floor r ≫ b.Y.pay e m from (basis b.laws).root_packet_rm e m,
      ← Category.assoc, xr]
    let i : s.Node := ⟨j,e.mem⟩
    have z := h i
    rw [b.reset_eq (j := i) ⟨hj, fun h => ne (congrArg Subtype.val h)⟩ e m] at z
    have z' : x ≫ b.Y.pay e m ≫ b.Y.add e = 0 := z
    calc
      _ = (x ≫ b.Y.pay e m ≫ b.Y.add e) ≫ b.Y.pay e m := by
        rw [Category.assoc,Category.assoc,add_pay b.laws,pay_wet b.laws]
      _ = _ := by rw [z',Limits.zero_comp]

lemma At.reset (h : b.At A x) (r) (k : A.Away j) :
    b.At A (b.reset r j * x) :=
  h.through (b.commute_cut r k)

lemma At.no_late (h : b.At A x) (k : ∀ z ∈ s.times, z ∈ A → z ∉ s.late r j) :
    b.reset r j * x = 0 := by
  rw [← b.reset_late, mul_assoc]
  have y := (h.clip _).inter (b.at_mul (s.late r j) x)
  rw [y.bot (fun _ hz m => k _ hz m.1 m.2),mul_zero]

variable {p : Page} {a d : s.Slot}

lemma At.timely (h : b.At (s.on p a r) x) (k : b.At (s.on p d i) x) :
    b.reset r i * x = 0 :=
  (h.inter k).no_late fun _ _ m => Scene.timely m.1 m.2

lemma At.persists (h : b.At (s.on p a r) x) (k : b.At (s.on p d i) x) (j) :
    b.At (s.on p d i) (b.reset r j * x) := by
  by_cases e : i = j
  · subst j; rw [h.timely k]; exact .zero
  exact k.reset r (on_away e)

namespace Clean

lemma zero : b.Clean r 0 := fun _ => mul_zero _

lemma neg (h : b.Clean r x) : b.Clean r (-x) := by intro _; rw [mul_neg,h,neg_zero]

lemma mul_right (h : b.Clean r x) (y) : b.Clean r (x*y) := by
  intro _; rw [← mul_assoc,h,zero_mul]

/-- Flagging a clean piece leaves it clean (same page as attachment). -/
lemma flag (h : b.Clean r x) (hr : b.At (s.on p a r) x) (d : s.Slot) (t : s.Node) :
    b.Clean r (b.cut (s.flag p d t) * x) := by
  intro j
  by_cases e : t = j
  · subst j
    exact (hr.clip _).timely ((b.at_mul (s.flag p d t) _).imp (B := s.on p d t)
      fun _ _ m => m.2)
  let D := s.ahead t j ∩ s.on p d t
  have c := b.commute_cut (A := D) r ((ahead_away e).inter (on_away e))
  let u := b.cut (s.late r j)
  have eq : b.cut (s.flag p d t) * (u * x) = b.cut D * (u * x) := by
    refine At.cut_congr ((hr.clip _).inter (b.at_mul _ _)) fun z _ m => ?_
    refine ⟨fun l => ⟨room_ahead l.1 _,l.2⟩, fun l => ⟨room_back l.1 ?_,l.2⟩⟩
    exact first_of_lt (lag (run l.2) (run m.1) m.2)
  dsimp only [u] at eq
  rw [← b.reset_late,mul_assoc,(b.cut_comm ..).left_comm,eq,c.symm.left_comm,
    ← mul_assoc _ (b.cut (s.late r j)), b.reset_late,h,mul_zero]

end Clean

lemma At.fix (h : b.At (s.flag p a r) x) (k : b.Clean r x) : b.latch * x = x :=
  k.fix (h.imp (fun _ _ l => wet_active (running_wet (run l.2)))) (h.imp (fun _ _ l => l.1))

end Booth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
