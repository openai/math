module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Broad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab

/-! Finite-width descent: prices through twice the threshold. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable {cap f g : Profile G} {w D a b c : ℝ}

open Filter

def Mature (p : Nat.Primes) (u : G) (D d : ℝ) (f : Profile G) : Prop :=
  D ≤ d ∨ FitsPairs p u d f

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Mature.down {u : G} (m : Mature p u D a f) (le : g ≤ f) : Mature p u D a g := by
  rcases m with m|m
  · exact .inl m
  right
  intro z hz i hi hp
  obtain ⟨h,h'⟩ := m z (hz.trans_le (le z)) i hi (hp.trans_le (le _))
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (le _) (le _)) (logPrime_pos p).le)
      (TimeGroup.scale_pos z).le) h
  · exact fun k hk => ((le _).trans_eq (h' k hk)).antisymm (g.nonneg _)

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma Mature.later {u : G} (m : Mature p u D a f) (le : a ≤ b) : Mature p u D b f := by
  rcases m with m|m
  · exact .inl (m.trans le)
  right
  intro z hz i hi hp
  obtain ⟨h,h'⟩ := m z hz i hi hp
  exact ⟨h.trans le,h'⟩

structure Reservoir (l : t.Label G) (h : P.Eval p → G) (e : P.Eval p)
    (cap : Profile G) (w D : ℝ) : Prop where
  v : l.ValidAt p h
  hw : 0 ≤ w
  pos : 0 < D
  sp {a b : ℝ} {f : Profile G} (ab : a ≤ b) (le : f ≤ cap) :
    e.gap ⊤ (l.spKernel p w a b f) = t.mult * ((b-a) * f.mass)
  close {a b : ℝ} {f : Profile G} (ab : a ≤ b) (le : f ≤ cap) (short : b-a ≤ 2*D)
      (pay : Mature p (h e) D (b-a) f) :
    e.gap ⊤ (l.actual p w a b f) = t.mult * ((b-a)*f.mass - contact p (h e) f)

private lemma year_div {x y P : ℝ} (lt : x < y) {N : ℕ}
    (hi : y ≤ x + N * P) :
    ∃ i ≤ N, y - (i : ℝ) * P ∈ Ioc x (x+P) := by
  induction N with
  | zero => simp at hi; exact (lt.not_ge hi).elim
  | succ N ih =>
    by_cases e : y ≤ x + N * P
    · obtain ⟨i,le,h⟩ := ih e
      exact ⟨i, Nat.le_succ_of_le le,h⟩
    push_cast at hi
    exact ⟨N,Nat.le_succ _, by linarith, by linarith⟩

variable [LengthComplete R.G] [EvalRank] [HaveTapeDepth]

/-- Uniform finite-width reservoir given generic interpolation. -/
lemma ValidAt.reservoir_of (v : l.ValidAt p h)
    {x y C : ℝ} (C0 : 0 < C) (fit : cap ≤ slab x y C)
    {N : ℕ} (hN : y-x < N * logPrime p)
    (pos : 0 < D) (lag : Track.lag p x C N ≤ D)
    (wide' : Track.mast p x C (2*D) * logPrime p ≤ w)
    (interp : ∀ f : Profile G, f ≤ cap → l.Interp w f) :
    Reservoir l h e cap w D := by
  have nn : 0 ≤ 2*D := by positivity
  let H := Track.mast p x C (2*D)
  have H0 : 0 ≤ H := C0.le.trans (Track.mast_ge nn)
  refine ⟨v, (mul_nonneg H0 (logPrime_pos p).le).trans wide', pos, ?_, ?_⟩
  · intro a b f ab le
    have i := interp f le
    rw [v.col_sp e i,width,max_eq_left (sub_nonneg.mpr ab)]
    ring
  intro a b f ab le short pay
  let r := v.testTrack e
  let U : Cell G := strip x (x + logPrime p)
  have floor := (le_slab C0.le).mp (le.trans fit)
  have bd (z) : f z ≤ C := by
    rcases (f.nonneg_apply z).eq_or_lt with eq|lt
    · exact eq ▸ C0.le
    exact (floor z lt).2
  have hf : Based p (h e) U N f := by
    intro z hz
    obtain ⟨lo,hi⟩ := (floor z ((f.nonneg_apply z).lt_of_ne hz.symm)).1
    change x < _ at lo
    obtain ⟨i,le',h'⟩ := year_div lo (hi.trans (show y ≤ x + N * logPrime p by linarith))
    let shift := annual p (h e) ^ i
    refine ⟨i,le',z * shift⁻¹,?_, (inv_mul_cancel_right z shift).symm⟩
    change (z * shift⁻¹).1.toAdd ∈ Ioc _ _
    simpa [shift,annual,sub_eq_add_neg] using h'
  have d0 := sub_nonneg.mpr ab
  have cover := r.carrier (x := x) (U := U) (fun _ hz => hz.1.le) hf bd nn short
  have root : U.layer H ≤ slab x (x + logPrime p) H := (strip_layer ..).le
  rw [r.rank_carried_slab rfl d0 (by linarith) H0 wide' root cover]
  exact r.broad le_rfl hf bd d0 (pay.imp_left (le_trans lag))

lemma ValidAt.reservoir (v : l.ValidAt p h) (cap : Profile G) :
    ∃ D > 0, ∀ᶠ w in atTop, ∀ e, Reservoir l h e cap w D := by
  obtain ⟨y,_,C,C0,fit⟩ := exists_slab cap
  let x := -y
  obtain ⟨q,hq,qy⟩ := v.tape.exists_large (y-x)
  obtain ⟨N,hN⟩ := exists_nat_gt ((y-x) / logPrime p)
  rw [div_lt_iff₀ (logPrime_pos p)] at hN
  let D := max (Track.lag p x C N) 1
  have pos : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  let H := Track.mast p x C (2*D)
  refine ⟨D,pos,?_⟩
  filter_upwards [eventually_ge_atTop (C * logPrime q),
      eventually_ge_atTop (H * logPrime p)] with w wide wide' e
  exact v.reservoir_of C0 fit hN pos (le_max_left ..) wide' fun _ le =>
    v.label.interp_slab v.tape hq qy.le C0.le wide (le.trans fit)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
