module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Conic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type*}

namespace Conic

variable (c : Conic s S) [Length.Complete (LengthInf.Fin Q.RAb)]

lemma recover {U} {z r : s.X U} {I i t}
    (hz : (s.piece I c.V).part z)
    (eq : s.low 2 (z*z) = s.low 2 (r*z))
    (hr : (c.level i t).part r)
    (hi : (c.level i t).part (z - s.low 1 z)) :
    (c.level i t).part z := by
  let y := s.low 1 z
  let h := z-y
  have yl : s.Below 1 y := s.below_low ..
  have sq : s.Below 2 (y*y) := by
    rw [← one_add_one_eq_two]; exact s.below_mul yl yl
  have vy : (s.piece I c.V).part y := (c.radial.piece I).low _ hz
  have split : y*y = s.low 2 (r*z - h*z - h*y) := by
    have e : y*y = z*z - h*z - h*y := by
      dsimp only [h]
      rw [sub_mul,sub_mul,mul_comm y z]
      abel
    have l := congrArg (fun v ↦ s.low 2 v) e
    simpa [sq.eq,eq] using l
  let ok := {v | v ≤ t ∧ (c.level i v).part z}
  have ne : ok.Nonempty := by
    obtain ⟨b,_,l⟩ := c.floor
    exact ⟨_,min_le_left ..,part_mono ((l i I).trans (c.anti _ (min_le_right ..))) hz⟩
  let v := sSup ok
  have bv : v ≤ t := csSup_le ne fun _ h ↦ h.1
  have atV : (c.level i v).part z := by
    rw [c.left,part_iInf, Part.iInf_apply]
    intro u
    obtain ⟨_,h,l⟩ := exists_lt_of_lt_csSup ne u.prop
    exact part_mono (c.anti _ l.le) h.2
  have ny : (c.level i ((t+v)/2)).part y := by
    apply c.reflect vy (l := 2) (by decide)
    rw [power_succ y (le_refl 1),power_one,split]
    push_cast
    rw [show 2*((t+v)/2)=t+v by ring]
    apply (c.radial_level _ _).low
    exact (c.level ..).isGroup_part.sub ((c.level ..).isGroup_part.sub
      (c.product_level _ _ _ hr atV) (c.product_level _ _ _ hi atV))
      (c.product_level _ _ _ hi ((c.radial_level _ _).low _ atV))
  have u : (t+v)/2 ≤ t := by linarith
  have nz : (t+v)/2 ∈ ok := ⟨u,by
    rw [← sub_add_cancel z y]
    exact (c.level ..).isGroup_part.add (part_mono (c.anti _ u) hi) ny⟩
  have m : (t+v)/2 ≤ v := le_csSup ⟨t,fun _ h ↦ h.1⟩ nz
  rwa [show t=v by linarith]

end Conic

namespace Radiant

variable {U} {x : s.X U} {a : ℝ}

lemma Above.low (h : s.Above a x) (b) : s.Above a (s.low b x) := by
  rw [Above,s.commute,h.eq]; simp

variable (s)

lemma low_cancel (a) (x y : s.X U) :
    s.low a (s.low a x * y) = s.low a (x*y) := by
  have h := s.ideal (s.above_high a x) y
  rw [sub_mul] at h
  exact (sub_eq_zero.mp (by simpa using h)).symm

lemma low_cancel' (a) (x y : s.X U) :
    s.low a (x * s.low a y) = s.low a (x*y) := by
  rw [mul_comm,s.low_cancel,mul_comm]

end Radiant

namespace Conic

variable (c : Conic s S)

/-- Algebra of sections on a band with multiplication truncated at
the upper end. -/
def Stage (I : Span) (U : Q.C) := {x : s.X U // (s.piece I c.V).part x}

variable {c} {U W : Q.C} {I : Span}

namespace Stage

instance : AddCommGroup (c.Stage I U) :=
  inferInstanceAs (AddCommGroup ((s.piece I c.V).isGroup_part.subgroup U))

def val (z : c.Stage I U) := z.1

variable (x y : c.Stage I U)

@[ext] lemma ext (h : x.val = y.val) : x = y := Subtype.ext h

lemma mem : (s.piece I c.V).part x.val := x.2
lemma here : s.Here I x.val := (piece_mem.mp x.mem).1
lemma inV : c.V.part x.val := (piece_mem.mp x.mem).2

instance : Mul (c.Stage I U) where
  mul x y := ⟨s.low I.hi (x.val*y.val), piece_mem.mpr
    ⟨⟨Above.low (s.ideal x.here.above y.val) _,s.below_low ..⟩,
      c.radial.low _ (c.product x.inV y.inV)⟩⟩

@[simp] lemma val_zero : (0 : c.Stage I U).val = 0 := rfl
@[simp] lemma val_add : (x+y).val = x.val+y.val := rfl
@[simp] lemma val_sub : (x-y).val = x.val-y.val := rfl
@[simp] lemma val_mul : (x*y).val = s.low I.hi (x.val*y.val) := rfl

instance : NonUnitalCommRing (c.Stage I U) where
  mul_zero _ := by ext; simp
  zero_mul _ := by ext; simp
  mul_assoc _ _ _ := by ext; simp [s.low_cancel,s.low_cancel',mul_assoc]
  mul_comm _ _ := by ext; rw [val_mul,val_mul,mul_comm]
  left_distrib _ _ _ := by ext; simp [mul_add]
  right_distrib _ _ _ := by ext; simp [add_mul]

lemma val_power (n : ℕ) (hn : 1 ≤ n) :
    (power x n).val = s.low I.hi (power x.val n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [power_one,power_one,x.here.below.eq]
  | succ n hn ih => rw [power_succ _ hn,power_succ _ hn,val_mul,ih,s.low_cancel']

def res (f : W ⟶ U) : c.Stage I U →ₙ+* c.Stage I W where
  toFun z := ⟨_, (s.piece ..).part.res f z.mem⟩
  map_zero' := ext _ _ (s.X.res_zero f)
  map_add' _ _ := ext _ _ (s.X.res_add ..)
  map_mul' x y := ext _ _ (show s.X.res f (s.low _ (x.val*y.val)) = _
    by rw [(s.low _).natural,s.res_mul]; rfl)

def high : s.X U := x.val - s.low 1 x.val

lemma high_res (f : W ⟶ U) :
    (res f x).high = s.X.res f x.high := by
  rw [high,high,s.X.res_sub,(s.low _).natural]
  rfl

def Good (i : S) (t : ℝ) (x : c.Stage I U) := (c.level i t).part x.val

variable {x y} {i : S} {t : ℝ}

lemma Good.high (h : x.Good i t) : (c.level i t).part x.high :=
  (c.level ..).isGroup_part.sub h ((c.radial_level _ _).low _ h)

def gate (h : x.Good i t) : Gate x where
  ok d := Good i (d*t)
  unit := by simpa using h
  add _ _ _ hz hw := (c.level ..).isGroup_part.add hz hw
  sub _ _ _ hz hw := (c.level ..).isGroup_part.sub hz hw
  mul _ _ _ _ hz hw := by
    rw [Good,val_mul,Nat.cast_add,add_mul]
    exact (c.radial_level _ _).low _ (c.product_level _ _ _ hz hw)

lemma high_mem (x : c.Stage I U) (hi : I.hi = 2) :
    (s.piece octave c.V).part x.high := by
  have e : x.high = s.cut octave x.val := by
    rw [high,s.cut_apply,octave_hi,← hi,x.here.below.eq]; rfl
  rw [e,piece_mem]
  exact ⟨s.here_cut ..,c.radial.cut _ x.inV⟩

lemma from_high [Length.Complete (LengthInf.Fin Q.RAb)]
    (hi : I.hi = 2) (eq : x*x = y*x)
    (hy : y.Good i t) (h : (c.level i t).part x.high) :
    x.Good i t := by
  apply c.recover x.mem _ hy h
  simpa only [val_mul,hi] using congrArg val eq

end Stage
end Conic

/-!
# Mission parameters in the conic packing proof

We fix a bit protocol. Its prediction and recovery degrees are fixed
first, then the frequency margins and bands of the construction.

High variables on `J`, low variables on `L`, roots on subbands of `tiny`.
-/

open Conic
variable {c : Conic s S} {I O : Type} [Fintype I] [Fintype O] [LinearOrder O]

structure Mission (c : Conic s S) (I O : Type) [Fintype I] [LinearOrder O] where
  A : I → Finset S
  B : O → Finset S
  y : (I → Bool) → O → Bool
  injective : Function.Injective y
  predict (o s) : s ∈ B o → ∀ α β, (∀ i, s ∈ A i → α i = β i) →
    (∀ j, j < o → y α j = y β j) → y α o = y β o
  d : O → ℕ
  dtop : ℕ
  after {i j : O} : i < j → Cube.stage I (d i) ≤ d j
  top (o) : Cube.stage I (d o) ≤ dtop
  t : ℝ
  u : ℝ
  nonpos : u ≤ 0
  slack : t ≤ Cube.stage I dtop * u
  vanish : ∃ i, s.piece octave (c.level i (Cube.stage I dtop * u)) = ⊥
  J : Span
  j : J ≤ octave
  tiny : Span
  tiny_low : tiny.hi ≤ 1
  cheap (i) : s.piece tiny c.V ≤ c.level i u
  shift_lo : (steps (Cube.stage I dtop - 1)).r * tiny.hi + 1 ≤ J.lo
  shift_hi : (steps (Cube.stage I dtop - 1)).r * tiny.hi + J.hi ≤ 2
  k : I → ℕ
  pos (i) : 1 ≤ k i
  root : I → Span
  small (i) : root i ≤ tiny
  dil (i) : steps (k i) • root i = J
  separates {i j : I} : i ≠ j →
    (root i).hi ≤ (root j).lo ∨ (root j).hi ≤ (root i).lo

namespace Mission

private def budget (I : Type) [Fintype I] : ℕ → ℕ
  | 0 => 0
  | n+1 => Cube.stage I (budget I n)

private lemma times (I O : Type) [Fintype I] [Fintype O] [LinearOrder O] :
    ∃ (d : O → ℕ) (t : ℕ), (∀ i j, i < j → Cube.stage I (d i) ≤ d j) ∧
      ∀ i, Cube.stage I (d i) ≤ t := by
  let rank (i : O) := Finset.univ.filter (· < i)
  have m : Monotone (budget I) :=
    monotone_nat_of_le_succ fun _ ↦ (Cube.stage_big ..).2.le
  refine ⟨fun i ↦ budget I (rank i).card, budget I (Fintype.card O+1), ?_, ?_⟩
  · intro i j h
    apply m (a := (rank i).card+1)
    apply Finset.card_lt_card
    constructor
    · simp only [rank,Finset.subset_iff,Finset.mem_filter]
      exact fun _ h' ↦ ⟨h'.1,h'.2.trans h⟩
    · intro e
      have : i ∈ rank i := e (by simp [rank,h])
      simp [rank] at this
  · exact fun _ ↦ m (Nat.add_le_add_right (Finset.card_le_univ _) 1)

private lemma roots {J : Span} (hj : J ≤ octave) {n : ℕ} (hn : 1 ≤ n)
    (I : Type) [Fintype I] :
    ∃ (l : ℝ) (k : I → ℕ) (R : I → Span), 0 < l ∧ l ≤ 1 / n ∧
      (∀ i, 1 ≤ k i ∧ steps (k i) • R i = J ∧ l ≤ (R i).lo ∧ (R i).hi ≤ 1 / n) ∧
      ∀ i j, i ≠ j → (R i).hi ≤ (R j).lo ∨ (R j).hi ≤ (R i).lo := by
  let e := Fintype.equivFin I
  let k (m : ℕ) := 2^m * n
  have nh : 0 < n := hn
  have kp m : 1 ≤ k m := Nat.succ_le_of_lt (by unfold k; positivity)
  have rp m : (0:ℝ) < k m := by exact_mod_cast (kp m)
  let a (m : ℕ) : ℝ := 1 / k m
  have am : Antitone a := by
    intro i j h
    apply one_div_le_one_div_of_le (rp i)
    exact_mod_cast Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have a0 : a 0 = 1 / n := by simp [a,k]
  let R (m : ℕ) := (steps (k (m+1)))⁻¹ • J
  have sup (m) : a (m+1) ≤ (R m).lo ∧ (R m).hi ≤ a m := by
    simp only [R,Span.lo_smul,Span.hi_smul,Rate.inv,steps_r (kp _)]
    constructor
    · simpa [a] using mul_le_mul_of_nonneg_left hj.1 (inv_nonneg.mpr (rp (m+1)).le)
    exact (mul_le_mul_of_nonneg_left hj.2 (inv_nonneg.mpr (rp (m+1)).le)).trans
      (le_of_eq (by simp [a,k,pow_succ]; field_simp))
  have sep {i j : ℕ} (h : i < j) : (R j).hi ≤ (R i).lo :=
    (sup j).2.trans ((am h).trans (sup i).1)
  rw [← a0]
  refine ⟨a (Fintype.card I),fun i => k ((e i).val+1),fun i => R (e i).val,
    one_div_pos.mpr (rp _),am (Nat.zero_le _),fun i =>
      ⟨kp _,smul_inv_smul ..,(am (e i).isLt).trans (sup _).1,
        (sup _).2.trans (am (Nat.zero_le _))⟩,fun i j ne => ?_⟩
  rcases lt_or_gt_of_ne (e.injective.ne ne) with h|h
  · exact .inr (sep h)
  · exact .inl (sep h)

private lemma margins {J : Span} (lo : 1 < J.lo) (hi : J.hi < 2)
    {t : ℝ} (nt : t < 0) (p D C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ 1/(n:ℝ) ≤ 1 ∧ t ≤ D * (-C*(1/n)) ∧
      p*(1/n)+1 ≤ J.lo ∧ p*(1/n)+J.hi ≤ 2 := by
  have z : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n : ℕ ↦ D*(-C*(1/(n:ℝ)))) atTop (𝓝 0) := by
    simpa using (z.const_mul (-C)).const_mul D
  have s (a : ℝ) : Tendsto (fun n : ℕ ↦ p*(1/(n:ℝ))+a) atTop (𝓝 a) := by
    simpa using (z.const_mul p).add_const a
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1,z.eventually (gt_mem_nhds zero_lt_one),
    u.eventually (lt_mem_nhds nt),(s _).eventually (gt_mem_nhds lo),
    (s _).eventually (gt_mem_nhds hi)] with n hn e w l r
  exact ⟨hn,e.le,w.le,l.le,r.le⟩

lemma exists_mission (c : Conic s S) {A : I → Finset S} {B : O → Finset S}
    (code : BitCode A B) {J : Span} (lo : 1 < J.lo) (hi : J.hi < 2)
    {t} (nt : t < (0:ℝ)) :
    ∃ m : Mission c I O, m.A = A ∧ m.B = B ∧ m.J = J ∧ m.t = t := by
  obtain ⟨y,hy,pre⟩ := code
  obtain ⟨d,D,after,top⟩ := times I O
  let N := Cube.stage I D
  obtain ⟨C,Cpos,f⟩ := c.floor
  obtain ⟨e,v,nv,van⟩ := c.tail
  obtain ⟨n,hn,hl,bu,ml,mr⟩ := margins lo hi (max_lt nt nv) (steps (N-1)).r N C
  obtain ⟨l,k,R,lp,lh,rb,dis⟩ := roots (J := J) ⟨lo.le,hi.le⟩ hn I
  exact ⟨{
    A := A
    B := B
    y := y
    injective := hy
    predict := pre
    d := d
    dtop := D
    after := after _ _
    top := top
    t := t
    u := -C*(1/n)
    nonpos := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Cpos.le) (by positivity)
    slack := (le_max_left ..).trans bu
    vanish := ⟨e,bot_unique ((s.piece_mono _ (c.anti _ ((le_max_right ..).trans bu))).trans van.le)⟩
    J := J
    j := ⟨lo.le,hi.le⟩
    tiny := ⟨l,1/n,lp,lh⟩
    tiny_low := hl
    cheap i := f i _
    shift_lo := ml
    shift_hi := mr
    k := k
    pos i := (rb i).1
    root := R
    small i := (rb i).2.2
    dil i := (rb i).2.1
    separates := dis _ _
  },rfl,rfl,rfl,rfl⟩

variable (m : Mission c I O) {U : Q.C}

def L : Span := ⟨m.tiny.lo,1,m.tiny.pos,m.tiny.valid.trans m.tiny_low⟩
def total : Span := ⟨m.tiny.lo,2,m.tiny.pos,m.L.valid.trans octave.valid⟩
def p : ℕ := Cube.stage I m.dtop - 1

omit [Fintype O]

lemma p_pos : 1 ≤ m.p := Nat.le_sub_one_of_lt (Cube.stage_big I m.dtop).1
lemma L_le : m.L ≤ m.total := ⟨le_rfl,octave.valid⟩
lemma octave_le : octave ≤ m.total := ⟨m.L.valid,le_rfl⟩
lemma tiny_le : m.tiny ≤ m.total := ⟨le_rfl,m.tiny_low.trans octave.valid⟩

def word (o : O) : Cube.Fn I := fun α ↦ m.y α o

section

variable (X : Cube I (c.Stage m.total U))

def out (o) := X.output (m.d o) (m.word o)

structure Valid : Prop where
  mask (e : S) : X.m.Good e m.u
  high (i e) : e ∈ m.A i → (c.level e 0).part (X.x i).high

variable [Length.Complete (LengthInf.Fin Q.RAb)] {m X}

namespace Valid

variable (v : m.Valid X)
include v

lemma knows_input {i e} (ie : e ∈ m.A i) :
    X.Can (X.m.gate (v.mask e)) 1 (fun α ↦ α i) := by
  refine ⟨le_rfl,_,X.input _,?_⟩
  change (X.x i).Good _ ((1:ℕ)*_)
  rw [Nat.cast_one,one_mul]
  exact Stage.from_high rfl (X.bit i) (v.mask e)
    (part_mono (c.anti _ m.nonpos) (v.high i e ie))

lemma knows_output {o} (h : (m.out X o).high = 0) (e) :
    X.Can (X.m.gate (v.mask e)) (Cube.stage I (m.d o)) (m.word o) := by
  have d : 1 ≤ Cube.stage I (m.d o) := le_trans (by decide) (Cube.stage_big I (m.d o)).1
  exact ⟨d,m.out X o,X.sends _ _,Stage.from_high rfl (X.boolean ..)
    ((X.m.gate (v.mask e)).powers d) (by rw [h]; simp)⟩

lemma target (o) (done : ∀ j < o, (m.out X j).high = 0) :
    (c.slot octave m.t (m.B o)).part (m.out X o).high := by
  obtain ⟨a,b⟩ := piece_mem.mp ((m.out X o).high_mem rfl)
  rw [c.slot_mem]
  refine ⟨a,b,fun e he ↦ ?_⟩
  have pred : X.Separates (X.m.gate (v.mask e)) (m.d o) (m.word o) := by
    intro α β ne
    by_contra! h
    exact ne (m.predict o e he α β
      (fun i ie ↦ h _ ((v.knows_input ie).resize (by omega)))
      (fun j jh ↦ h _ ((v.knows_output (done j jh) e).resize ((m.after jh).trans (by omega)))))
  have g : (m.out X o).Good e (Cube.stage I (m.d o) * m.u) := Cube.predicts pred
  refine part_mono (c.anti _ (m.slack.trans ?_)) g.high
  apply mul_le_mul_of_nonpos_right _ m.nonpos
  exact_mod_cast (m.top o).trans (Cube.stage_big I m.dtop).2.le

lemma decoded (done : ∀ j, (m.out X j).high = 0) (i : I) :
    s.Below 1 (power X.m m.p * X.x i).val := by
  obtain ⟨e,van⟩ := m.vanish
  have sep : X.Separates (X.m.gate (v.mask e)) m.dtop (fun α ↦ α i) := by
    intro α β ne
    by_contra! h
    have eq : α = β := m.injective (funext fun o ↦
      h _ ((v.knows_output (done o) e).resize ((m.top o).trans (by omega))))
    exact ne (congrFun eq i)
  let z := power X.m m.p * X.x i
  have g : z.Good e (Cube.stage I m.dtop * m.u) := by
    have := Cube.predicts sep
    rw [X.literal] at this
    exact this
  have w := piece_mem.mpr ⟨(piece_mem.mp (z.high_mem rfl)).1,g.high⟩
  rw [van,part_bot,Part.bot_apply] at w
  exact (sub_eq_zero.mp w).symm

end Valid
end

end Mission
end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
