module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Program
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Supply
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Sequence
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Fee

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter

namespace Pair

def read (r : Dir) : Axis →ₗ[ℝ] ℝ :=
  let x := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let y := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  ![x,y,x+y] r

def arg (m : Mode) (i : Bool) : Axis →ₗ[ℝ] Axis :=
  m.elim .id fun r => cond i ((read r).smulRight 1) 0

lemma whole (m x) (h : Whole x) : Whole (arg m true x) := by
  cases m with
  | none => exact h
  | some r =>
    intro j
    change ∃ z : ℤ, read r x * 1 = (z : ℝ)
    rw [mul_one]
    fin_cases r
    · exact h _
    · exact h _
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h 1
    exact ⟨a+b, by rw [Int.cast_add, ← ha, ← hb]; rfl⟩

lemma dir (v : ℝ) {r r' : Dir} (h : r ≠ r') :
    coord (fun x => read r x ^ 2 * v) r' = 0 := by
  let mat (u v w : ℝ) :=
    let z := (w-u-v)/2
    ![u-z,v-z,z]
  have c (f : Axis → ℝ) (j) :
      coord f j = mat (f (Pi.single 0 1)) (f (Pi.single 1 1)) (f 1) j := by
    fin_cases j <;> rfl
  rw [c]
  fin_cases r <;> fin_cases r' <;> first | exact (h rfl).elim | skip
  all_goals simp [mat,read] <;> ring

lemma pulse {α} (h : 0 < α) (r : Dir) :
    α < moment α (arg (some r) true (test 2)) (arg (some r) true (test 2)) := by
  have e : arg (some r) true (test 2) = read r 1 • (1 : Axis) := rfl
  have aux (s : ℝ) (hs : s = 1 ∨ s = 1+1) : α < moment α (s • 1) (s • 1) := by
    rcases hs with rfl|rfl <;> norm_num [moment] <;> linarith
  rw [e]; apply aux
  fin_cases r
  · left; rfl
  · left; rfl
  · right; rfl

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] (b : Pair C) (β : Beta)

namespace Sub

variable {D : Desk C} (p : Ticket D) (m : Mode)

def tick : Ticket D :=
  { p with X := p.X.comp (arg m false), Y := p.Y.comp (arg m true) }

omit [C.Length] [C.Complete] in
lemma h (x) : (tick p m).h x = p.h (arg m false x) := rfl

omit [C.Complete] in
lemma d (x) : (tick p m).d x = p.d (arg m true x) := rfl

omit [C.Length] [C.Complete] in
lemma e (x y) : (tick p m).e x y = p.e (arg m false x) (arg m false y) := rfl

lemma label (i x) : (tick p m).lot.g i x = p.lot.g i (arg m i x) := by
  cases i
  · rw [Ticket.g_false, Ticket.g_false,h]; rfl
  · rw [Ticket.g_true, Ticket.g_true,d]; rfl

lemma gram (i j x y) : (tick p m).lot.gram i j x y =
    p.lot.gram i j (arg m i x) (arg m j y) := by
  simp only [Lot.gram,label,Lot.avg]
  rfl

lemma vh (x) : (tick p m).vh x = p.vh (arg m false x) := by
  rw [Ticket.vh,h]; rfl

lemma vd (x) : (tick p m).vd x = p.vd (arg m true x) := by
  rw [Ticket.vd,d]; rfl

lemma defect (i x y) : (tick p m).defect β i x y =
    p.defect β i (arg m i x) (arg m i y) := by
  cases i <;> simp [Ticket.defect,e,Lot.corr,polar,gram]

lemma valid (hp : p.Valid) : (tick p m).Valid where
  strict := hp.strict
  h x := by rw [h]; exact hp.h _
  d := hp.d
  flat _ := hp.flat (arg m true _)
  rational y hy := hp.rational _ (whole m y hy)

end Sub

def program : Program C where
  D := b.D
  p s := Sub.tick (b.p s.2) s.1
  fee s i x := b.fee β s.2 i (arg s.1 i x)

lemma label (s i x) : ((b.program β).menu s).g i x =
    (b.p s.2).lot.g i (arg s.1 i x) :=
  Sub.label (b.p s.2) s.1 _ _

lemma gram (s i j x y) : ((b.program β).menu s).gram i j x y =
    (b.p s.2).lot.gram i j (arg s.1 i x) (arg s.1 j y) :=
  Sub.gram (b.p s.2) s.1 _ _ _ _

variable [C.Rectangle] {G : Guard C} {β b}

lemma Valid.program (h : b.Valid β G) : (b.program β).Valid β G where
  desk := h.desk
  valid s := Sub.valid _ _ (h.valid s.2)
  atlas _ i j := h.atlas i j
  X m i j := congrArg (·.comp (arg m false)) (h.X i j)
  Y m i j := congrArg (·.comp (arg m true)) (h.Y i j)
  h s x := by
    simp only [Pair.program,Sub.vh,Sub.e,Sub.gram]
    exact h.h_bound _ _
  d s x := (Sub.vd (b.p s.2) s.1 x).trans_le (h.d_bound _ _)

lemma Valid.menu [C.Ab] [SectionBasic] (h : b.Valid β G) : (b.program β).menu.Valid where
  lot s := ((h.program).valid s).lot (h.program).desk
  safe m x a := by rw [label]; exact h.quiet _ _
  quiet r k x a := by rw [label]; exact (b.p k).g_at_zero false _
  dir r r' a ne := by
    change (b.p true).lot.ι at a
    have g (x) : ((b.program β).menu (some r,true)).g true x a =
        read r x ^ 2 * (b.p true).lot.g true 1 a := by
      rw [label]
      change (b.p true).lot.g true (arg (some r) true x) a = _
      rw [show arg (some r) true x = read r x • (1 : Axis) from rfl]
      exact (b.p true).g_smul true (read r x) 1 a
    simp only [Lot.c,g]
    exact dir _ ne

lemma Valid.idle (h : b.Valid β G) {s} (hs : ¬ Live s) :
    ((b.program β).p s).e = 0 ∧ (b.program β).fee s = 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, s = (some r,false) := by
    rcases s with ⟨_|r,_|_⟩ <;> simp [Live] at hs ⊢
  constructor
  · funext x y
    simp only [Pair.program, Sub.e]
    exact (b.p false).e_at_zero
  · funext i x
    cases i
    · exact h.fee_idle
    · rfl

variable [C.Ab] [SectionBasic] {α : ℝ} {f : Filter ℕ} {p : ℕ → Pair C}

lemma Sequence.input (v : Sequence f β G α p) :
    Market.Input f (fun n => ((p n).program β).menu) where
  valid n := (v.valid n).menu
  bounds := by
    choose M h using fun s : Bool × Bool × Dir => v.bound s.1 s.2.1 (test s.2.2)
    obtain ⟨N,hn⟩ := Finite.exists_le M
    have lo (r) := (v.d _ _).eventually (lt_mem_nhds (pulse v.pos r))
    refine ⟨N, α, v.pos, ?_⟩
    filter_upwards [eventually_all.mpr h, eventually_all.mpr lo] with n up lo
    constructor
    · intro k i r
      rw [gram]
      exact le_trans (up (k,i,r)) (hn _)
    · intro r
      rw [gram]
      exact le_of_lt (lo r)

lemma Sequence.prepared (v : Sequence f β G α p) :
    Prepared β G f α (fun n => (p n).program β) where
  valid n := (v.valid n).program
  input := v.input
  fee s i x := v.fee s.2 i (arg s.1 i x)
  defect s i x y := by
    simp only [program, Sub.defect]
    exact v.defect ..
  idle _ hs n := (v.valid n).idle hs
  pos := v.pos
  mix x y := by
    simp only [gram]
    exact v.mix x y

end Pair

public theorem planes [SectionBasic] [Supply]
    [FrameBridge.Extraction.{1}] : Planes where
  prepare hu ha hg := by
    obtain ⟨α,b,v⟩ := pairs hu ha hg
    exact ⟨_,_,v.prepared⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
