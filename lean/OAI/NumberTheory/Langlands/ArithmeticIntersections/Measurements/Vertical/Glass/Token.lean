module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.SupplyEstimate

/-!
Tokens as gates. Availability of polynomial expressions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Token as a vertical gate (not necessarily legal). -/
abbrev cell (t b : ℝ) (v : Waves s p L) : Gate s p L where
  time := t
  src := .one
  dst := .one
  I := Bool
  score a := if a then b else 0
  val l a i _ _ := (if a then v l else 1) i

theorem tame_cell [Finite L] (t b) {v : Waves s p L}
    (h : ∀ l, Tame s (fun i ↦ {v l i})) : Tame s (cell t b v).range := by
  apply ((tame_iUnion h).union (tame_const 1)).subset
  rintro i _ ⟨l,_|_,_,_,rfl⟩
  · exact .inr rfl
  · exact .inl (Set.mem_iUnion.mpr ⟨l,rfl⟩)

variable [Finite L] [Process] [Helpers]
  {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L} {t b : ℝ}

theorem paid_cell {v : Waves c.s p L} (h : K.Good) (hp : Proper K.osc v)
    (le : ∀ T : Stamp c.s p N L, T.Legal K.osc →
      P * c.frame.quoteGate c.reader K.osc T (cell t b v) ≤ total c P K T) :
    Paid c P K (Offer.mk (0,t) b v).token := by
  let U := (Offer.mk ((0,t) : Book N) b v).token
  have hu : U.Legal K.osc := (Offer.token_legal ..).mpr hp
  have eq (T : Stamp c.s p N L) (ht : T.Legal K.osc) :
      c.frame.quoteGate c.reader K.osc T (cell t b v) =
      c.frame.quote c.reader K.osc (T.pair U) := by
    refine Eq.trans ?_ (Frame.damp_same c.readerLaw noPenalty h.toValid
      (hu.pair ht) (.comm ..))
    refine iSup_congr fun q ↦ ?_
    refine (Helpers.iso c.readerLaw (Process.valid _ noPenalty q h.toValid (hu.pair ht))
      (.right _) (.right _) (Equiv.prodComm _ _) (fun _ _ _ ↦ and_comm) (fun _ ↦ add_comm ..)
      ?_).2
    intro l a
    refine Eventually.of_forall fun i y x => ?_
    erw [Frame.entriesGate, mul_comm, Stamp.tile, ← mul_assoc]
    rfl
  refine ⟨h,hu,fun {T} ht ↦ ?_⟩
  rw [total_same h (hu.pair ht) (.comm ..)]
  refine total_le_iff.mpr fun w hw ↦ ?_
  have ht' := hw.roll_legal h.legal ht
  have eq' := Frame.damp_same c.readerLaw noPenalty h.toValid
    (hw.roll_legal h.legal (ht.pair hu)) (roll_pair ..)
  change c.frame.quote _ _ _ = c.frame.quote _ _ _ at eq'
  rw [eq', ← eq _ ht']
  exact (le _ ht').trans (total_roll_le hw)

variable [Nontrivial N] {J : Type} [Finite J] {Z : J → Signal p L} {d : J → ℝ}
  {Q : L → c.s.ι → Poly p J}

open MvPolynomial

private theorem poly_cell (h : K.Good)
    (live : ∀ j, K.Live t (Z j))
    (supply : ∀ j, Supply c P K (0,t) (Z j) (d j))
    (control : K.Control (0,t) Q)
    (tame : ∀ l, Tame c.s (fun i ↦ {Q l i}))
    (gauss : ∀ l, ∀ b' < b, ∀ᶠ i in c.s.U, Gauss d (Q l i) (b' * c.frame.k i)) :
    Paid c P K (Offer.mk (0,t) b
      (fun l i ↦ bind₁ (fun j ↦ Z j l) (Q l i))).token := by
  let v (l) (i) := bind₁ (fun j ↦ Z j l) (Q l i)
  let G := cell t b v
  let S : Script G J := fun l a i _ _ ↦ if a then Q l i else 1
  have fed : Fed K G Z S := by
    refine ⟨fun i ↦ Empty.elim i,fun i ↦ Empty.elim i,rfl,live,?_,?_,?_⟩
    · apply ((tame_iUnion tame).union (tame_const 1)).subset
      rintro i _ ⟨l,_|_,_,_,rfl⟩
      · exact .inr rfl
      · exact .inl (Set.mem_iUnion.mpr ⟨l,rfl⟩)
    · intro l l' hr
      unfold S
      rw [control hr]
    · rintro _ (_|_) _ _ _
      · exact (map_one _).symm
      · rfl
  have paid : PaidScript c.frame G S d := by
    intro ε he
    filter_upwards [eventually_all.mpr (fun l ↦ gauss l _ (sub_lt_self b he))] with i hi l
    rintro (_|_) y x <;> simp only [Gate.total,G,cell,Bundle.score_one,zero_add]
    · exact gauss_one.mono (mul_nonpos_of_nonpos_of_nonneg
        (show 0 - ε ≤ 0 by linarith) (by positivity))
    · exact hi l
  refine paid_cell h ?_ (fun _ ht ↦ supply_estimate h ht fed paid supply)
  intro l
  refine Osc.legal_here (t := t) (fun i ↦ (fed.live_val true i () ()).here l)
    (fed.legal.tame.subset ?_)
  rintro i _ rfl
  exact ⟨l,true,(),(),rfl⟩

theorem poly (h : K.Good)
    (live : ∀ j, K.Live t (Z j))
    (supply : ∀ j, Supply c P K (0,t) (Z j) (d j))
    (control : K.Control (0,t) Q)
    (tame : ∀ l, Tame c.s (fun i ↦ {Q l i}))
    (gauss : ∀ l, ∀ b' < b, ∀ᶠ i in c.s.U, Gauss d (Q l i) (b' * c.frame.k i)) :
    Available c P K ⟨(0,t), b, fun l i ↦ bind₁ (fun j ↦ Z j l) (Q l i)⟩ :=
  .of_paid h fun g _ hg hs ↦
    poly_cell (Q := Q ∘ g) hg
      (fun j ↦ ((live j).pull g).extend hs (h.pull g) hg)
      (fun j ↦ ((supply j).pull g).extend hs hg)
      (fun _ _ hr ↦ control (Kit.pull_rel (hs.rel hr)))
      (fun l ↦ tame (g l)) (fun l ↦ gauss (g l))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
