module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MaskFace
import OAI.NumberTheory.Langlands.Tensor.Calc
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Simple
-- For the single witness lemma choose_bg: atoms in the scene are trials.
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

/-!
# Boundedness, sums and faces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

namespace Env

open Analysis.Langlands CategoryTheory.Langlands
open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)
variable [Finite L]
variable {f : Entries F L A B T}


lemma choose_bg (bg : e.q.data.Fam L) :
    ∃ x, ∀ z : Probe e.q.data L, z.eval bg = (z * e.q.ofTrial x).price :=
  ⟨bg,fun _ => (Probe.price_mul_atom ..).symm⟩

variable (x : Trial (RayStar N) g L)

abbrev background (f : Entries F L A B T) (i : T.Val × x.I) :=
  ∑ᶠ l, e.link (.any A) (.any B) (f l i.1) ⊗ₐ x.f l i.2

abbrev plus (A) (Y : Ports R) := (e.mp (.any A)).pair Y

variable (bg : e.q.data.Fam L)
variable (hx : ∀ z : Probe e.q.data L, z.eval bg = (z * e.q.ofTrial x).price)

include hx in
lemma eval_bare (h : Valid e.p A B T f) :
    (e.bare A B T f).eval bg =
    wExtend (e.q.val (e.plus A x.A) (e.plus B x.B) (T.fmt.prod x.F)
      (fun i => T.score i.1 + x.s i.2) (e.background x f)) :=
  (hx _).trans (e.q.price_token_bg (e.legal _ _ h) x)

lemma read_lt_top (h : Valid e.p A B T f) : (e.reader.read A B T f).eval bg < ⊤ := by
  obtain ⟨x,hx⟩ := e.choose_bg bg
  obtain ⟨_,a⟩ := Ink.exists_fine e A zero_lt_one
  obtain ⟨_,b⟩ := Ink.exists_fine e B zero_lt_one
  refine lt_of_le_of_lt (Probe.le_iff.mp (e.upper h a b) bg) ?_
  rw [Probe.eval_shift, swatch, e.eval_bare x bg hx (e.valid h a.toPermit b.toPermit)]
  exact EReal.add_lt_top (wExtend_lt_top _).ne (EReal.coe_ne_top _)


omit [Finite L] in
lemma window (w : Finset (Book N)) :
    ∃ v, w ⊆ v ∧ x.A.On v ∧ x.B.On v ∧ x.F.On v := by
  let s (Y : Ports R) := (Set.finite_range (fun i => ((0,Y.time i) : Book N))).toFinset
  refine ⟨w ∪ s x.A ∪ s x.B ∪ x.F.finite.toFinset, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => by simp [h]
  · intro i
    have : (0,x.A.time i) ∈ s x.A := (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
    simp [this]
  · intro i
    have : (0,x.B.time i) ∈ s x.B := (Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩
    simp [this]
  · intro y hy i j
    by_contra k
    exact hy (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨i,j,k⟩))

lemma plus_on {Y : Ports R} {w : Finset (Book N)} (a : A.On w) (y : Y.On w) :
    (e.plus A Y).On w := by
  rintro (i | i)
  · change (0,(ofSlots (Mount.any A).X).time i) ∈ w
    exact (Mount.any A).j.time i ▸ a _
  · exact y i


include hx in
lemma bare_sum {J : Type} [Finite J] [Nonempty J]
    (w) (a : A.On w) (b : B.On w) (t : T.fmt.On w)
    (u : x.A.On w) (v : x.B.On w) (z : x.F.On w)
    (f : J → Entries F L A B T) (h : ∀ j, Valid e.p A B T (f j)) :
    ∃ j, (e.bare A B T (fun l i n y c => ∑ᶠ j, f j l i n y c)).eval bg ≤
      (e.bare A B T (f j)).eval bg + ↑(e.q.width w * Real.log (Nat.card J) : ℝ) := by
  let val := e.q.val (e.plus A x.A) (e.plus B x.B) (T.fmt.prod x.F)
    (fun i => T.score i.1 + x.s i.2)
  obtain ⟨j,k⟩ := Tensor.soft_exists (e.q.law.width_nonneg w)
    (fun j => val (e.background x (f j)))
  have leg i := ((e.legal (.any _) (.any _) (h i)).tensor x.legal).total
  have k' : val (fun i => ∑ᶠ j, e.background x (f j) i) ≤ _ :=
    (e.q.law.sum_le (fun i => e.background x (f i)) w (leg j).source (leg j).target
      (leg j).scores (fun i => (leg i).runs) (e.plus_on a u) (e.plus_on b v)
      (fun _ g _ _ => ⟨t g _ _,z g _ _⟩)).trans k
  refine ⟨j,?_⟩
  rw [e.eval_bare x bg hx (.sum (h j).grade _ h), e.eval_bare x bg hx (h j),
    ← wExtend_coe, ← wExtend_add, wExtend_le]
  refine Eq.trans_le (congrArg val ?_) k'
  funext i
  unfold background
  rw [flip_finsum]
  refine finsum_congr fun l => ?_
  rw [← finsum_tMap, e.link_sum _ _ (h j).grade _ (fun j => ((h j).runs l i.1).allowed)]


lemma low {p : Ink N A} {q : Ink N B}
    (a : p.Permit e) (ap : p.Low) (b : q.Permit e) (bq : q.Low) :
    e.swatch p q T f ≤ e.reader.read A B T f :=
  le_iSup_of_le p (le_iSup_of_le a (le_iSup_of_le ap
    (le_iSup_of_le q (le_iSup_of_le b (le_iSup_of_le bq le_rfl)))))

lemma read_sum (s' : Finset (Book N)) (bg : e.q.data.Fam L) :
    ∃ c : ℝ, ∀ {A B T} {J : Type} [Finite J] (f : J → Entries F L A B T),
      A.grade = B.grade → A.On s' → B.On s' → T.fmt.On s' →
      (∀ j, Valid e.p A B T (f j)) →
      (e.reader.read A B T (fun l t n y a => ∑ᶠ j, f j l t n y a)).eval bg ≤
        (⨆ j, (e.reader.read A B T (f j)).eval bg) + ↑(c * Real.log (Nat.card J) : ℝ) := by
  obtain ⟨x,hx⟩ := e.choose_bg bg
  obtain ⟨w,r,u,v,z⟩ := window x s'
  refine ⟨e.q.width w, ?_⟩
  intro A B T J _ f grade a b t h
  cases isEmpty_or_nonempty J
  · simp only [finsum_of_isEmpty]
    rw [e.read_zero T grade, Probe.eval_bot]
    exact bot_le
  conv_lhs => simp only [reader, Probe.eval_iSup]
  refine iSup_le fun p => iSup_le fun g => iSup_le fun ap =>
    iSup_le fun q => iSup_le fun k => iSup_le fun bq => ?_
  have kw : (dye p q T).fmt.On w := fun _ m _ _ =>
    let l := mt (@r _) m
    ⟨g.on _ a l _ _, t l _ _, k.on _ b l _ _⟩
  obtain ⟨j,s⟩ := e.bare_sum x bg hx w (fun i => r (a i)) (fun i => r (b i))
    kw u v z (fun j => spot p q T (f j)) (fun j => e.valid (h j) g k)
  refine Eq.trans_le ?_ (s.trans (add_le_add (le_iSup_of_le j
    (Probe.le_iff.mp (e.low g ap k bq) bg)) le_rfl))
  unfold swatch
  congr 2
  funext l i n y a
  simp only [spot]
  split <;> simp


lemma read_face (h : Valid e.p A B T f)
    (v : T.Val → ℝ) (c : ℝ) (hv : T.fmt.LocalSum v)
    (k : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n y x ≠ 0 → c ≤ v t) :
    e.reader.read A B T (fun l t n y x => if c = v t then f l t n y x else 0)
      ≤ e.reader.read A B T f := by
  refine e.read_le fun p a ap q b bq => le_trans ?_ (e.low a ap b bq)
  have z := e.valid h a b
  have g : (dye p q T).fmt.LocalSum (fun i => v i.2.1) :=
    hv.comp (B := (dye p q T).fmt) (fun i => i.2.1) fun x => ⟨x,fun _ _ h => h.2.1⟩
  refine Eq.trans_le (congrArg (e.q.token _ _ _ _) ?_) (e.q.token_face
    (e.legal _ _ z) g c (fun l i hi => e.link_support _ _ (z.runs l i).allowed hi
      ((k l i.2.1).mono fun _ u y x h => u y x (spot_ne h).2.2)))
  funext l i
  by_cases u : c = v i.2.1
  · rw [Set.indicator_of_mem (show i ∈ {i | v i.2.1 = c} from u.symm)]
    congr 1
    funext n y x
    rw [spot, spot, ite_eq_left u]
  · rw [Set.indicator_of_notMem (show i ∉ {i | v i.2.1 = c} from Ne.symm u)]
    refine Eq.trans (congrArg _ ?_) (e.link_zero _ _ h.grade)
    funext n y x
    simp [spot,u]

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
