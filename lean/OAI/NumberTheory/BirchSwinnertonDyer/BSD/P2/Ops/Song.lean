module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Recital.Vow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Playlist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Compression.API

/-!
# Both systems on the same letters

Take an arithmetic playlist on a recital. Extend to the score with
rigidity still holding. In the operator algebra choose the principal
operators and corrections once and for all. For every mesh denominator
assign values, solving all equations. We isolate freedom to replace
residuals; we next exploit this on finite batches with the binomial theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open _root_.CategoryTheory CategoryTheory SharedCat Compression

universe u v
variable {I K : Type} [Fintype I] [Fintype K] {P : K → Pencil} {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] {m : Medium C}

namespace Recital
variable (s : Recital P z I m) (i : I)

/-- Space of choices at a single axis. -/
structure Answer where
  residual (a : Chord P) : Fin a.m → s.A
  eqn (a : Chord P) : a.Eqn (s.T i) (residual a)

lemma starter :
    ∃ w : s.Answer i, ∀ a j, s.board.Bounds (w.residual a j) (onAxis i (a.flat j)) := by
  choose w h b using s.chord i
  exact ⟨⟨w,h⟩,b⟩

lemma modify (q : Finset (Chord P)) (good : (a : Chord P) → (Fin a.m → s.A) → Prop)
    (h : ∀ a ∈ q, ∃ w, a.Eqn (s.T i) w ∧ good a w) :
    ∃ w : s.Answer i,
      ∀ a ∈ q, good a (w.residual a) := by
  have ex (a) : ∃ w, Chord.Eqn a (s.T i) w ∧ (a ∈ q → good a w) := by
    by_cases ha : a ∈ q
    · obtain ⟨_,h,g⟩ := h a ha
      exact ⟨_,h,fun _ => g⟩
    · obtain ⟨v,_⟩ := s.starter i
      exact ⟨_,v.eqn a,by simp [ha]⟩
  choose w e g using ex
  exact ⟨⟨w,e⟩,g⟩

structure Payment (c : Correction P) where
  pick : Bool → s.A
  bounds b : s.board.Bounds (pick b) 0
  unit : pick false * pick true = 1
  pays : c.lhs.mult (s.T i) = c.rhs.mult (s.T i) * pick false

lemma exists_payment (c) : Nonempty (s.Payment i c) := by
  obtain ⟨x,y,b,d,u,e⟩ := s.correct i c.clears
  exact ⟨fun a => cond a y x,fun a => by cases a; exact b; exact d,u,e⟩

def pay (c) : s.Payment i c :=
  (s.exists_payment i c).some

variable {s} {i}

def Answer.val (w : s.Answer i) : Verse P → s.A
  | .principal x r => s.T i x r
  | .unit c b => (s.pay i c).pick b
  | .residual a j => w.residual a j

end Recital

/-- Playlist on a recital. -/
structure Song (s : Recital P z I m) where
  book : Playlist.{u,v} s.toMaster

namespace Song
variable {s : Recital P z I m} (g : Song.{u,v} s)

abbrev pre : Prelude P I z where
  base := g.book.P
  tone := g.book.score
  quiet j := g.book.silence j (s.home j)

lemma unison {q : Quartet} (h : q.Snapshot s.dial.read s.dial.size) :
    g.pre.kanon.arithmetic.Unison.{u,v} q := by
  intro D A L _ _ _ M
  change (g.pre.kanon.dial M).Meets ∧ (g.pre.kanon.dial M).Displays q
  rw [← g.pre.dial_backward]
  obtain ⟨a,b⟩ := g.book.transfer (g.pre.backward M)
  exact ⟨a,b.displays h⟩

open MvPolynomial

def value (N : ℕ) (w : ∀ i, s.Answer i) : g.pre.Letter → s.A :=
  Sum.elim (g.book.val N) fun x => (w x.1).val x.2

variable (N : ℕ) (w : ∀ i, s.Answer i)

lemma eval_old (f : g.book.P.Poly) :
    aeval (g.value N w) (rename g.pre.old f) = aeval (g.book.val N) f := by
  rw [aeval_rename]
  rfl

lemma eval_verse (i v) :
    aeval (g.value N w) (g.pre.verse i v) = (w i).val v :=
  aeval_X ..

lemma eval_prin (i x r) :
    aeval (g.value N w) (g.pre.prin i x r) = s.T i x r :=
  g.eval_verse ..


lemma eval_twist (i) (t : Twist P) :
    aeval (g.value N w) (t.mult (g.pre.prin i)) = t.mult (s.T i) := by
  induction t using Twist.induction <;> simp [*,eval_prin]

variable {N} (hN : 0 < N)
include hN

lemma eval_signal (j p) :
    aeval (g.value N w) (g.pre.signal j p) = s.tick j p :=
  (aeval_X ..).trans (g.book.val_signal hN j p)

lemma law {i l r} (h : g.pre.Law i l r) : aeval (g.value N w) l = aeval (g.value N w) r := by
  cases h with
  | clear c =>
    rw [map_mul,eval_twist,eval_twist,eval_verse]
    exact (s.pay i c).pays
  | unit c =>
    rw [map_mul,map_one,eval_verse,eval_verse]
    exact (s.pay i c).unit
  | add a =>
    simp only [eval_prin,map_sum,map_mul,eval_verse]
    exact (w i).eqn a
  | zero => rw [eval_prin,map_one,s.T_zero]
  | scalar =>
    rw [eval_prin,g.eval_signal w hN]
    exact s.T_scalar ..
  | monomial x y r t ht =>
    simp only [eval_prin,map_prod,g.eval_signal w hN,s.T_monomial]
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro k _ hk
    simp [ht k hk,s.home]

lemma relations (e : g.pre.score.EqIdx) :
    aeval (g.value N w) (g.pre.score.rel e) = 0 := by
  rcases e with e|e
  · exact (g.eval_old N w _).trans (g.book.rel hN e)
  · change aeval _ (e.lhs - e.rhs) = _
    rw [map_sub,g.law w hN e.law,sub_self]

end Song

/-!
## The combined finite bill

One arithmetic batch, one section batch on each axis.
Merge in the **same Laurent subalgebra**, using basic generators on both sides.
Keep arithmetic direct formulas and certificates (signal letters use only basic).
Section letters, including residuals after the changes, have power formulas;
identifications thus use power formulas only.
-/

open Filter

variable [Linear ℚ C]

namespace Recital

variable (s : Recital P z I m) (i : I)

private def selected (v : Verse P) : Finset (TSec P × ℚ≥0) :=
  match v with
  | .principal x r => {(x,r)}
  | _ => ∅

private def complete (v : Verse P) : Finset (Chord P) :=
  match v with
  | .residual a _ => {a}
  | _ => ∅

private def units (v : Verse P) : Finset s.A :=
  match v with
  | .unit c b => {(s.pay i c).pick b}
  | _ => ∅

/-- Quote on additional generators for one axis. -/
lemma binomial_axis (t : Finset (Verse P)) {ε} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ hN : 0 < N,
      Offer (s.g hN) N (N * gauge K N) 0 (gauge K N) fun _ D =>
        ∃ w : s.Answer i, ∀ v ∈ t,
          Powered (s.strideStep hN) D ε (w.val v) (onAxis i v.shift) := by
  classical
  let p := t.biUnion selected
  let q := t.biUnion complete
  let U := t.biUnion (s.units i)
  filter_upwards [binomial i 1 U.card hε p q] with N h hN
  have hu (y) (hy : y ∈ U) : (s.g hN).Has y (window N 1) := by
    obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp hy
    cases v <;> simp [units] at hy
    rename_i c b
    subst y
    simpa using s.g_add_window hN ((s.pay i c).bounds b)
  apply (h (s.strideStep hN) (s.dime i hN) U le_rfl hu).mp
  rintro G D ⟨pr,split,unit⟩
  let good (a : Chord P) (w : Fin a.m → s.A) := ∀ j, Powered (s.strideStep hN) D ε (w j)
    (onAxis i (a.sharp j))
  obtain ⟨w,e⟩ := s.modify i q good split
  refine ⟨w,?_⟩
  intro v hv
  cases v with
  | principal x r => exact pr (x,r) (Finset.mem_biUnion.mpr ⟨_,hv,by simp [selected]⟩)
  | residual a j => exact e a (Finset.mem_biUnion.mpr ⟨_,hv,by simp [complete]⟩) j
  | unit c b =>
    simpa [Answer.val,Verse.shift] using
      unit ((s.pay i c).pick b) (Finset.mem_biUnion.mpr ⟨_,hv,by simp [units]⟩)

end Recital


namespace Song

open Spectrum (Poly)

variable {s : Recital P z I m} (g : Song.{u,v} s)

/-- Finite bill of generators. -/
structure Bill (S : Finset g.pre.score.Letter) (E : Finset g.pre.score.EqIdx)
    (c N : ℕ) (hN : 0 < N) (ε : ℝ) where
  G : Type
  [finite : Finite G]
  D : Dictionary G s.A
  count_basic : Nat.card D.basic ≤ c*N + Fintype.card I * (N * gauge K N)
  count : Nat.card G ≤ (c*N + Fintype.card I * (N * gauge K N)) + c*N^2
  local_gen (x) : (s.g hN).Has (D.gen x) (window N (max c (gauge K N)))
  answer : ∀ i, s.Answer i
  power (i v) (hv : .inr (i,v) ∈ S) :
    Powered (s.strideStep hN) D ε ((answer i).val v) (onAxis i v.shift)
  formula : g.book.P.Letter → Poly (Coord I K) G
  direct (l) (hl : .inl l ∈ S) :
    D.eval (s.strideStep hN) (formula l) = g.book.val N l ∧
      D.Profile N (g.book.P.shift l + window N c) c 1 (formula l) ∧
      (l ∈ g.book.score.soft → (formula l).LinearLE D.basic 0)
  cert (e) (he : .inl e ∈ E) :
    MvPolynomial.aeval formula (g.book.P.rel e) ∈ D.thin (s.strideStep hN) c

attribute [instance] Bill.finite

lemma bill (S : Finset g.pre.score.Letter) (E : Finset g.pre.score.EqIdx) :
    ∃ c, ∀ ε, 0 < ε → ∀ᶠ N in atTop,
      ∀ hN, Nonempty (g.Bill S E c N hN ε) := by
  classical
  obtain ⟨c,f⟩ := g.book.batch (Finset.toLeft S) (Finset.toLeft E)
  refine ⟨c,fun ε hε => ?_⟩
  let t := (Finset.toRight S).image Prod.snd
  filter_upwards [eventually_all.mpr fun i => s.binomial_axis i t hε] with N h hN
  have section_offer := Offer.count (fun i => h i hN)
  rw [mul_zero] at section_offer
  have arith_offer := (f N hN).change_filtration (fun _ => s.g_window hN)
  obtain ⟨G,_,D,hG,hb,l,⟨F,d,e⟩,a⟩ := (arith_offer.and_max section_offer).realize
  choose w hw using a
  exact ⟨⟨_,D,hb,by simpa using hG,l,w,
    fun i _ hv => hw i _ (Finset.mem_image.mpr ⟨_,Finset.mem_toRight.mpr hv,rfl⟩),
    F,fun _ h => d _ (Finset.mem_toLeft.mpr h),
    fun _ h => e _ (Finset.mem_toLeft.mpr h)⟩⟩

end Song
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
