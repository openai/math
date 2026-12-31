module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Reference
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Anchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling.Fog
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Radius.RadiusVertex

/-! # Shared calibration -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open Weather ArithmeticIntersections
open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {L : T.Lock} {J I : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J} {U : UFrame I}
    {s : Sampling L M J U} (h : s.Good A x y)
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
    [A.Valid]
    (anchor : Anchored A s.song)
    (ne : x ≠ some y)

include h anchor ne

private theorem visit {i j : Box (1/50)}
    {t} (lt : j.age < t) {c} (hc : (t+i.age)*i.band.upper < c)
    {d} (hd : 0 < d) {m} (hm : 0 ≤ m)
    (fits : i.mass + t*s.song.d.P ≤ m) (fit : j.mass ≤ m) :
    ∀ᶠ u in U.f,
      cost (s.breeze.site u) d (L.axis x (plate L A hm i)) (L.axis (some y) (plate L A hm j))
        ≤ c*i.mass := by
  obtain ⟨_,_,f⟩ := h.song
  let P l Q (z : Cyc.Pt s.song.d.p) :=
    lint (Q*d) (s.song.r.swing (s.post x l) (L.shift (s.a y) (plate L A hm i)))
               (s.song.r.swing z (L.shift (s.a y) (plate L A hm j))) ≤ (c*i.mass)*Q
  have freq : ∀ᶠ u in U.f, P (s.index u) (s.Q u) (s.z u) := by
    refine h.fog P (Eventually.of_forall fun l => ?_)
    filter_upwards [eventually_gt_atTop 0] with Q hq
    exact fun _ r => lift f (s.a y) anchor hm lt fits fit _ hd hq r.vertex hc
  filter_upwards [freq, h.earlier (plate L A hm i) ne, h.later (plate L A hm j)]
    with u hu a b
  unfold cost
  apply (div_le_iff₀ (s.pos u)).mpr
  change lint _ (s.pickup u _) (s.pickup u _) ≤ _
  rw [a,b]
  exact hu

variable [Serre.Available.{0}] [Brew] {J' : Type} [Finite J']
    {G H : Stock B.R.N.op (Slots.store κ)}
    {g : Console M.op (L.prod (Option J)).op G}
    {k : Console M.op (L.prod J').op H}
    {r : (L.prod (Option J)).Spec (L.prod J')} {ι : J' ↪ Option J}
    {w : s.breeze.Air G H} (fw : s.breeze.Forecast g k r (L.reindex ι) w)

variable [A.Unit] [G.Sound]

include fw

private theorem mimic {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    {i j : Box (1/50)} (p : Pitch i j a ε)
    {t} (lt : j.age < t) (costs : (t+i.age)*i.band.upper < a+ε)
    {m} (hm : 0 ≤ m) (fits : i.mass + t*s.song.d.P ≤ m) (fit : j.mass ≤ m) :
    w.Caliber (chord A g hm x i) (chord A g hm (some y) j) a b ε := by
  have enough : s.song.d.P * j.age < m := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_right lt s.song.d.P_pos).trans_le
      (le_trans (le_add_of_nonneg_left i.mass_pos.le) fits)
  have enough' : i.mass ≤ m :=
    le_trans (le_add_of_nonneg_right (mul_pos (j.pos.trans lt) s.song.d.P_pos).le) fits
  apply caliber _ _ _ _ hb (edge h fw ne p.band p.lt enough hm ha p.short)
  change _ ≤ (a+ε)*(len _).sb (chord A g hm x i)
  rw [gauge _ _ _ _ _ enough']
  exact le_of_tendsto (cost_limit fw hb ..)
    (visit h anchor ne lt costs hb hm fits fit)

variable [BandContactAPI] [HaveDiagLength]
    {E : Cloud} {F : TFun B.R.N.op E.N} {W : Weather G H E F}
    (hr : TrueNorth x (some y) g W)
include hr

theorem vouch : W.Vouched w := by
  intro a b ε ha hab he
  obtain ⟨i,j,p⟩ := reeds ha he
  obtain ⟨t,lt,costs⟩ := p.long
  obtain ⟨m,fit,fits⟩ : ∃ m, i.mass + j.mass < m ∧ i.mass + t*s.song.d.P ≤ m :=
    let m := max (i.mass+j.mass+1) (i.mass+t*s.song.d.P)
    ⟨m,(lt_add_one _).trans_le (le_max_left ..), le_max_right ..⟩
  have hm := ((add_pos i.mass_pos j.mass_pos).trans fit).le
  refine ⟨_, _, _, ?_, reference A hr ne hm ha (ha.trans hab) p fit,
    mimic h anchor ne fw ha (ha.trans hab) p lt costs hm fits (by linarith [i.mass_pos])⟩
  rw [gauge _ _ _ _ _ (by linarith [j.mass_pos])]
  exact i.mass_pos

omit h anchor fw [GenericKit] [Evaluators T.K] [Serre.Available] [Brew] in
theorem itself (A : T.Atlas) [A.Valid] [A.Unit] : W.Vouched W := by
  intro a b ε ha hab he
  obtain ⟨i,j,p⟩ := reeds ha he
  obtain ⟨m,fit⟩ := exists_gt (i.mass + j.mass)
  have hm := ((add_pos i.mass_pos j.mass_pos).trans fit).le
  have ref := reference A hr ne hm ha (ha.trans hab) p fit
  refine ⟨_, _, _, ?_, ref, ref⟩
  rw [gauge _ _ _ _ _ (by linarith [j.mass_pos])]
  exact i.mass_pos

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
