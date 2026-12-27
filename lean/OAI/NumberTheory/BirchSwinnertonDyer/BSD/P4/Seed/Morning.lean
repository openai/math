module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Encore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Spark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Sense _root_.CategoryTheory CategoryTheory Category Preadditive Limits Filter Sample
open scoped NNRat

variable {R : Realization} {p : Nat.Primes} {β B : ℝ}

namespace Take

variable (k : Take R p β B)

abbrev left := k.low - k.len
abbrev center := k.low + k.len
abbrev right := k.center + k.len
lemma first : k.left ≤ k.low := sub_le_self _ k.len_nonneg
lemma second : k.low ≤ k.center := le_add_of_nonneg_right k.len_nonneg
lemma third : k.center ≤ k.right := le_add_of_nonneg_right k.len_nonneg

abbrev rank := Knee.length p k.c
lemma rank_le : scorch p k.rank ≤ k.L := (Knee.length_le ..).trans k.budget
lemma rank_mul : scorch p (k.rank*k.n) ≤ k.len := by
  unfold scorch
  push_cast
  rw [mul_comm _ (k.n : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left k.rank_le (Nat.cast_nonneg _)

abbrev rep := k.P.obj.matRep p
abbrev page := Matrix k.v.m k.v.m (Kit p)
abbrev N : k.page := Frame.N k.rep k.c
abbrev scan (s : Sample p) := k.w.scanAt k.c s

variable [R.World]
abbrev op (s : Sample p) (r : ℚ≥0) (X : k.page) := (k.scan s).op k.n r X
abbrev box := k.w.twig.box k.v.m


abbrev front := k.box k.low k.center
abbrev back := k.box k.center k.right
abbrev full := k.box k.low k.right
abbrev other := k.box k.left k.center

lemma kernel {g : k.front ⟶ k.front} {s} (hg : Spark (k.op s 0 k.N) g)
    (tuned : Frame.Tuned k.rep k.c k.n (Frame.song k.rep k.c s)) :
    Voice.KernelOf k.pinch ((R.eye p k.n).map (k.flag ≫ g)) := by
  refine Chord.kernel k.v k.short tuned ⟨_,k.len_nonneg⟩ k.fee (k.fin _) k.depth g ?_
  intro i j
  rw [op,Scan.op_zero] at hg
  exact (hg i j).unique (k.w.twig.acts_sap k.n k.len_nonneg _ _)

lemma dark_back {x : k.back ⟶ k.front} {s X} (h : Spark (k.op s k.rank X) x) :
    (R.eye p k.n).map (x ≫ k.glance) = 0 :=
  (h.post le_rfl (show k.lip ≤ k.center from sub_le_self _ k.cash)).vanishes
    ((k.scan s).loss_op _ _ _) (by rw [lip,sub_sub_cancel]; exact k.rank_le)


def Lit {a b c d} (r : ℚ≥0) (X : k.page) (f : k.box a b ⟶ k.box c d) : Prop :=
  ∀ᶠ s in fine p, Spark (k.op s r X) f

abbrev F (X Y) (s) := splitOp (k.scan s) k.n k.rank X Y (ι := k.v.m)

def Page (X Y : k.page) : Prop :=
  ∀ s,
    k.F X Y s * k.op s 0 k.N = 1 ∧ k.op s 0 k.N * k.F X Y s = 1

lemma page_exists : ∃ X Y, k.Page X Y := by
  obtain ⟨X,Y,h⟩ := shard (R := R) k.rep (weight k.P k.short p) k.c k.n k.level
  exact ⟨X,Y,fun s => h (k.scan s)⟩

abbrev roll (g' : k.full ⟶ k.full) (x y : k.back ⟶ k.front) : k.W ⟶ k.W :=
  k.tune (morning g' (x+p.val • y))

lemma van_back {g' : k.full ⟶ k.full}
    {x y : k.back ⟶ k.front} (e : (R.eye p k.n).map (x ≫ k.glance) = 0) :
    Van p.val ((R.eye p k.n).map (morning g' (x+p.val • y) ≫ k.glance)) := by
  have t : Van p.val ((R.eye p k.n).map ((x+p.val • y) ≫ k.glance)) := by
    rw [add_comp,nsmul_comp,Functor.map_add,e,zero_add,Functor.map_nsmul]
    exact Van.multiple _ _
  erw [morning,assoc]
  rw [assoc,assoc,Functor.map_comp,Functor.map_comp,Functor.map_comp]
  apply Van.pre
  apply Van.pre
  exact Van.pre t _

lemma project {X Y} (page : k.Page X Y)
    {g : k.front ⟶ k.front} {g' : k.full ⟶ k.full}
    {x y : k.back ⟶ k.front} {x' y' : k.full ⟶ k.other}
    (hg : k.Lit 0 k.N g) (hg' : k.Lit 0 k.N g')
    (hx : k.Lit k.rank X x) (hx' : k.Lit k.rank X x')
    (hy : k.Lit (k.rank*k.n) Y y) (hy' : k.Lit (k.rank*k.n) Y y') :
    Projects (k.u.V R k.P p k.n)
      ((R.eye p k.n).map (Spindle.roll k.n (k.roll g' x y) k.read k.rewind)) := by
  have t := Frame.past k.rep k.c (weight k.P k.short p) k.n
  unfold Lit at *
  obtain ⟨s,⟨⟨⟨⟨⟨t,G⟩,G'⟩,a⟩,b⟩,c⟩,d⟩ :=
    ((((((t.and hg).and hg').and hx).and hx').and hy).and hy').exists
  have F : Spark (k.F X Y s) (x+p.val • y) := a.add (c.nsmul _)
  have F' : Spark (k.F X Y s) (x'+p.val • y') := b.add (d.nsmul _)
  have K := k.kernel G t
  refine cylinder _ _ _ (k.flag ≫ g) _ _ _ k.pinch K k.range ?_ ?_ ?_
  · apply k.tune_fix
    rw [Functor.map_comp,← assoc]
    refine Morning.fix k.first k.second k.third G G' F F' (page s).1 _ ?_
    erw [assoc,← Functor.map_comp]
    exact K.1
  · erw [roll,← assoc,k.tune_flag,assoc,Functor.map_comp,
      Morning.hit k.second k.third G F (page s).2,comp_zero]
  · exact k.short_tune _ (k.van_back (k.dark_back a))

end Take

namespace Show
open Batch
variable (S : Show R p β B)

abbrev left (i) := (S.take i).left
abbrev low (i) := (S.take i).low
abbrev center (i) := (S.take i).center
abbrev right (i) := (S.take i).right
abbrev c (i) := (S.take i).c

lemma small_low : Low S.low := by
  have t : Low (fun i => (S.take i).u.bg.vals (.finite p)) := by
    refine (small_of Request.exp_size).of_le' (fun i => ?_)
    obtain ⟨x⟩ : Nonempty (PlaceOver (.finite p)) := inferInstance
    have h := i.1.bg.pole.boundedBy_cost.depth (.inl x)
    rw [P3.Odd.Backdrop.pole,Pole.uniform_inl,x.property] at h
    exact h
  exact (t.add S.small_len).neg

lemma small_center : Low S.center := S.small_low.add S.small_len

abbrev double (i : Batch β B) : Loom R p :=
  (S.take i).w.twig.w (add_nonneg (S.take i).len_nonneg (S.take i).len_nonneg)

lemma large : Stage size Batch.pool S.double level :=
  ⟨⟨(S.small_len.add S.small_len).scaled _,S.stage.mem⟩,S.stage.spare,S.stage.pos,poly⟩

lemma right_double (i) : S.right i = S.low i + (S.double i).d :=
  add_assoc ..

lemma center_double (i) : S.center i = S.left i + (S.double i).d := by
  change _ = S.low i - (S.take i).len + ((S.take i).len+_)
  rw [← add_assoc,sub_add_cancel]


lemma small_rate {r : Batch β B → ℚ≥0} (h : ∀ i, scorch p (r i) ≤ (S.take i).len) :
    Low (fun i => r i) := by
  refine (S.small_len.mul (.const _ (Phase.period p)⁻¹)).of_le' (fun i => ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ (r i : ℝ))]
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (Phase.period_pos p)).mpr (h i)


variable [R.World] (clear : Clear R p)
include clear

lemma lifts {r : Batch β B → ℚ≥0} (h : ∀ i, scorch p (r i) ≤ (S.take i).len)
    (X : ∀ i, (S.take i).page) :
    ∃ (x : ∀ i, (S.take i).back ⟶ (S.take i).front)
      (y : ∀ i, (S.take i).full ⟶ (S.take i).other),
      Safe x ∧ (∀ i, (S.take i).Lit (r i) (X i) (x i)) ∧
        (∀ i, (S.take i).Lit (r i) (X i) (y i)) := by
  have hr := S.small_rate h
  obtain ⟨x,u,v⟩ := S.stage.lift (m := S.P.obj.ι) clear S.c hr S.small_center
    (t := S.low) (fun i => by rw [center,low,Take.center,add_sub_cancel_left]; exact h i)
    X (fun i => rfl) (fun i => rfl)
  obtain ⟨y,-,z⟩ := S.large.lift (m := S.P.obj.ι) clear S.c hr S.small_low
    (t := S.left) (fun i => by rw [left,low,Take.left,sub_sub_cancel]; exact h i)
    X S.right_double S.center_double
  exact ⟨x,y,u,v,z⟩


omit clear in
lemma roll {g x y} (a : Safe g) (b : Safe x) (d : Safe y) :
    Safe (fun i => (S.take i).roll (g i) (x i) (y i)) := by
  have w : WidthOK bd (fun i => (Twig.pane p (S.low i) (S.right i)).τ) := by
    simp only [S.right_double]
    exact S.large.ok.width _
  exact S.tune ((S.crop (S.win_width S.low) w).comp
    (a.comp ((S.crop w (S.win_width S.center)).comp (b.add (d.nsmul (.const ..))))))

theorem patch : Nonempty (Patch R S.P p β B) := by
  have h : Low (fun _ : Batch β B => ((0:ℚ≥0) : ℝ)) := .const ..
  have le (i) : scorch p 0 ≤ S.low i - S.low i := by simp [scorch]
  obtain ⟨g,-,hg⟩ := S.stage.lift (m := S.P.obj.ι) clear S.c h S.small_low le
    (fun i => (S.take i).N) (fun i => rfl) (fun i => rfl)
  obtain ⟨g',u,hg'⟩ := S.large.lift (m := S.P.obj.ι) clear S.c h S.small_low le
    (fun i => (S.take i).N) S.right_double S.right_double
  choose X Y e using fun i => (S.take i).page_exists
  obtain ⟨x,x',a,hx,hx'⟩ := S.lifts clear (fun i => (S.take i).rank_le.trans (S.take i).tall) X
  obtain ⟨y,y',b,hy,hy'⟩ := S.lifts clear (fun i => (S.take i).rank_mul) Y
  exact Batch.finish S.P p S.pos _ _ _ (S.roll u a b) S.read S.rewind
    (fun i => (S.take i).tail)
    (fun i => (S.take i).tune_head _)
    (fun i => (S.take i).echo)
    (fun i => (S.take i).project (e i) (hg i) (hg' i) (hx i) (hx' i) (hy i) (hy' i))

end Show
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
