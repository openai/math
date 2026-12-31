module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book.Plays
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book.Moves
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ScoreCutLimit
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Degree.HN

/-! Common optimum visibility for the display. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book

open _root_.MeasureTheory
open scoped Ac
open ArithmeticIntersections Arith Spindle Var

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}] [U.CI]
variable {l : ALim U (fun _ => R) m} [R.NeutralTensor]
variable {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}
variable {M : ModeAlg} {w : Tree} {X : Clear U R}
variable {G : Ac.{0}} [Abel G] [Measured G]
variable {S : Atelier G (Ticket M w)} {g : AF G (Clear U R)}
variable (b : Book p X S g)
variable {t : Preset D X M w}

variable {b}
variable {Y Y' : G} {B B' : Clear U R}
variable {y : S.M Y} {i : Lens g Y B} {a : Port D B}
variable {y' : S.M Y'} {i' : Lens g Y' B'} {a' : Port D B'}
variable {r : Track l} {x : r.Visit B} {x' : r.Visit B'}

def gain (a : Port D B) (u : ℝ) (K : Sb (amber U R B)) : EReal :=
  a.d K - ↑(u * rk K)

structure Best (a : Port D B) (u : ℝ) (K) (v : ℝ) : Prop where
  eq : gain a u K = v
  strict (J) : K ≠ J → gain a u J < gain a u K

omit [Serre.Available] in
private theorem profit {T : Arith} [T.Coherent] (A : T.Bundle) (u : ℝ) :
    (A.degree.profit u : EReal) = A.tiltSup [] u := by
  rw [Degree.coe_profit, Bundle.tiltSup]
  refine iSup_congr fun K => ?_
  simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero,
    Degree.net, Bundle.degree_apply]
  rfl

private theorem ae_best [T.Coherent] [L.Coherent] (b : Book p X S g)
    (hx : r.Fit p a x) :
    ∀ᵐ u, Best a u (x.lens.cut (x.bundle.hn.gt u)) (x.bundle.dPlus u) := by
  let A := m.bundle x.bundle
  let j : Lens l.under.toAF (amber U R B) A.gen := ⟨(r.boat x).e.symm⟩
  have jgood : TightAF l.under.toAF := ⟨l.under_exact,l.under_scales.len_eq⟩
  have xt : TightAF r.g.toAF := ⟨r.tight.exact,r.tight.len_eq⟩
  filter_upwards [A.hn.ae_ge_eq_gt] with u un
  let K := x.lens.cut (x.bundle.hn.gt u)
  have high : gain a u K = x.bundle.degree.profit u := by
    rw [gain, degree hx _ b, xt.cut_rk x.lens, ← Bundle.degree_apply]
    exact x.bundle.degree.net_hn_gt _
  constructor
  · rw [high, Bundle.dPlus, ← profit, EReal.toReal_coe]
  intro J ne
  by_contra! ge
  have must (J) (ge : gain a u K ≤ gain a u J) : j.cut J = A.hn.gt u := by
    have h : A.degree.IsOpt u (j.cut J) := by
      refine (A.degree.net_le_profit ..).antisymm ?_
      rw [profit]
      erw [l.strong x.bundle [] u, ← profit, ← high]
      apply ge.trans
      rw [Degree.net, Bundle.degree_apply, jgood.cut_rk, gain,
        ← b.hp.degree a hx.1, ← hx.2, Boat.form, Form.d_reframe, Bundle.d_form,
        Lens.cut, IsoA.push_eq_pull]
      exact le_rfl
    exact le_antisymm (h.le_hn_ge.trans un.le) h.hn_gt_le
  exact ne (j.cut_injective jgood.faithful ((must K le_rfl).trans (must J ge).symm))

private theorem plain_of_best (b : Book p X S g)
    (ha : a.Valid) {u K d} (hi : Best a u K d) : Plain D K := by
  have plain (V) : Plain D ((amber U R).sub (X := B) V) :=
    ((b.law.moved 1 _ _).mp (b.law.fixed _ ⟨_,rfl⟩)).1
  apply b.law.unique ha ⊥ ⊤ K u bot_le le_top
    (by simpa using plain ⊥) (by simpa using plain ⊤)
  · rw [← b.hp.degree _ ha, AF.sub_bot]
    simp
  · rw [b.hp.total ha]; simp
  · intro J _ hk
    simpa only [Degree.net, Port.degree_apply (h := b.law.degree ha), gain]
      using hi.strict J hk

omit [Serre.Available] in
private theorem rk_pull {C : Ac} [Abel C] [Measured C] {A B : C}
    (q : Sq A B) (V) : rk (q.pull V) = rk q.lo + rk V := by
  simp only [Sq.lo, q.pull_eq, Sb.rk_eq, Length.sb_push_monic _ q.hi.incl_monic]
  rw [Mor.pull_bot, Length.sb_pull, q.proj_epic.range, inf_top_eq, add_comm]

variable {c : Col} (i) (q : Sq (c.eval b.Z) Y)

/-- Raw presentation. -/
def wide :=
  (amber_exact U R).sq (route b.tight.exact (b.o.col c) i q)

/-- Interval in studio coordinates. -/
def sendUp (K) :=
  (Spindle.compare X w c).inv.push ((wide i q).pull K)

private theorem compare_up (K) :
    (Spindle.compare X w c).hom.push (sendUp i q K) = (wide i q).pull K := by
  rw [sendUp, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

private theorem sendUp_clear (K) (ck : ClearCut K) :
    ClearCut ((Spindle.compare X w c).hom.push (sendUp i q K)) := by
  obtain ⟨V,rfl⟩ := ck
  rw [compare_up, wide, ← (amber_exact U R).sub_sq_pull]
  exact ⟨_,rfl⟩

private theorem sendUp_model (V) :
    sendUp i q ((amber U R).sub (i.cut V)) = b.seatCut c (q.pull V) := by
  rw [sendUp, wide, ← (amber_exact U R).sub_sq_pull, route_pull, ← seatCut_push,
      ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

private theorem cmp_lo :
    (Spindle.compare X w c).hom.push (b.seatCut c q.lo) = (wide i q).lo := by
  rw [seatCut_push, wide, AF.Exact.sq_lo, route_lo]

private theorem interval (K) :
    K ∈ Set.Icc (b.seatCut c q.lo) (b.seatCut c q.hi) ↔ ∃ J, K = sendUp i q J := by
  have hi : (Spindle.compare X w c).hom.push (b.seatCut c q.hi) = (wide i q).hi := by
    rw [seatCut_push, wide, AF.Exact.sq_hi, route_hi]
  have le := (Spindle.compare X w c).hom_monic
  rw [Set.mem_Icc, ← le.push_le_push, cmp_lo i q, ← le.push_le_push (S := K), hi]
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨(wide i q).push ((Spindle.compare X w c).hom.push K),?_⟩
    rw [sendUp, (wide i q).pull_push_of_mem lo hi,
        ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  · rintro ⟨J,rfl⟩
    rw [compare_up]
    exact ⟨Sq.lo_le_pull ..,Sq.pull_le_hi ..⟩

private theorem regular_row (K) (mem : K ∈ Set.Icc (b.seatCut c q.lo) (b.seatCut c q.hi))
    (reg : b.s.reg w c K) :
    ∃ V, K = b.seatCut c (q.pull V) := by
  obtain ⟨J,rfl⟩ := (b.ill.shell.iff_range ..).mp reg
  have lo := (Lens.cut_le _ b.ill.shell.faithful).mp mem.1
  have hi := (Lens.cut_le _ b.ill.shell.faithful).mp mem.2
  exact ⟨q.push J, congrArg _ (q.pull_push_of_mem lo hi).symm⟩

def bill (t : Preset D X M w) (u : ℝ) :=
  S.d t.hit (S.col c b.z) q.lo - u * rk ((wide i q).lo)

variable {i q}

private theorem shift (ht : b.Active t) (la : b.Lot t i q a)
    (u K) : Cabinet.ask w c t.a u (sendUp i q K) = ↑(bill i q t u) + gain a u K := by
  have pr := b.hp.sat_pull b.law (col_valid ht c) la.ha
    ((Port.col_c ..).trans la.fee.symm) la.sat K
  rw [route_lo,raw_price ht] at pr
  have rank : rk (sendUp i q K) = rk ((wide i q).lo) + rk K := by
    rw [← rk_pull, sendUp]
    exact Length.sb_push_monic _ (Spindle.compare ..).inv_monic _
  rw [Cabinet.ask, Cabinet.price, compare_up, rank]
  erw [pr]
  rw [bill,gain,mul_add,sub_eq_add_neg, ← EReal.coe_neg, neg_add, EReal.coe_add,
      sub_eq_add_neg, sub_eq_add_neg, EReal.coe_add, ← EReal.coe_neg, add_add_add_comm]

variable {t' : Preset D X M w}

private theorem model_score (ht : b.Active t) (pres : S.Presentation b.z y q)
    (la : b.Lot t i q a) (V) (u : ℝ) :
    let K := b.seatCut c (q.pull V)
    (b.s.d w c t.phase).deg K (Entangle.probe 0 t.x) - u * rk K =
      bill i q t u + (S.d t.hit y V - u * rk V) := by
  intro K
  have price := (b.hk.realize _ _ _ _ _ ht).2 K (b.reg ..)
  have rv : rk ((amber U R).sub (i.cut V)) = rk V := by
    have tt : TightAF (amber U R).toAF := ⟨amber_exact ..,amber_len U R⟩
    rw [← b.tight.cut_rk i V]
    simpa [Lens.cut] using tt.cut_rk (X := B) ⟨.refl _⟩ (i.cut V)
  rw [← EReal.coe_eq_coe_iff, EReal.coe_sub, ← price, ← Cabinet.ask]
  dsimp only [K]
  rw [← sendUp_model i q,
    shift ht la, gain, rv, (la.own pres).price ht, EReal.coe_add, EReal.coe_sub]

private theorem vis (ht : b.Active t) (ht' : b.Active t')
    (pair : t.Duo b.k t') {a' : Port D B} {u K v v'}
    (pres : S.Presentation b.z y q) (la : b.Lot t i q a) (la' : b.Lot t' i q a')
    (hi : Best a u K v) (hi' : Best a' u K v') (ck : ClearCut K) (top : ℝ)
    (bound : ∀ V, S.d t.hit y V - u * rk V ≤ top) : v ≤ top := by
  have upper : Cabinet.ask w c t.a u (sendUp i q K) ≤ ↑(bill i q t u + top) := by
    refine b.hk.visible _ _ _ _ _ _ pair.2 _ _ (b.reg c q.lo) (b.reg c q.hi)
      _ _ ((interval i q _).mpr ⟨_,rfl⟩) (sendUp_clear i q K ck) ?_ _ ?_
    · intro Z hz ne
      obtain ⟨J,rfl⟩ := (interval i q Z).mp hz
      have h : K ≠ J := fun e => ne (by rw [e])
      simp only [shift ht la, shift ht' la']
      exact ⟨EReal.add_lt_add_left_coe (hi.strict J h) _,
        EReal.add_lt_add_left_coe (hi'.strict J h) _⟩
    · intro Z hz reg
      obtain ⟨V,rfl⟩ := regular_row q Z hz reg
      rw [model_score ht pres la]
      exact add_le_add le_rfl (bound V)
  rwa [shift ht la, hi.eq, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_add_iff_left] at upper

/-- Working display. A common optimizer which is clear can be lifted
to a common presentation interval; visibility there reduces its
price to a bound over regular cuts. -/
theorem working [T.Coherent] [L.Coherent] (b : Book p X S g) (r : Track l) :
    (b.display r).Working p b.z b.o b.k b.ρ where
  plays := fun h => plays h
  seat := by
    intro t ht Y B y i
    obtain ⟨a,h⟩ := seat r (b := b) ht y i
    exact ⟨a,fun ζ hz t' _ => h ζ hz t'⟩
  visible := by
    intro t t' ht ht' pair Y B y i x x' hx hx'
    obtain ⟨_,q,pres⟩ := b.ill.generate y
    obtain ⟨_,la⟩ := lot (b := b) ht i q
    obtain ⟨_,la'⟩ := lot (b := b) ht' i q
    apply Measure.dense_of_ae (μ := volume)
    filter_upwards [ae_best b (fits ht hx (la.own pres)),
      ae_best b (fits ht' hx' (la'.own pres))] with u hi hi'
    intro K same
    rw [← same] at hi'
    exact ⟨plain_of_best b la.ha hi,vis ht ht' pair pres la la' hi hi'⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book
