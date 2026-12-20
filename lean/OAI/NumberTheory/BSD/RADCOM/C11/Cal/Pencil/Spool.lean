module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Atlas
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.GridNull
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Sheet C11EC OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {V : C.Ob}

private def integralRing {c : Chart V.columnShell ℝ} (hc : c.Law) : Subring V.End where
  carrier := {a | Integral c a}
  zero_mem' := hc.integral_zero trivial trivial
  add_mem' ha hb := Chart.Integral.add ha hc hb
  neg_mem' ha := Chart.Integral.neg ha hc
  one_mem' := hc.integral_id trivial
  mul_mem' ha hb := Chart.Integral.comp ha hc hb

namespace Pencil
variable [C.Linear KB] {I Λ : Type} [Fintype I] [DecidableEq I]

/-- Data to run the bidegree pencil. -/
structure Spool (V : C.Ob) (I Λ : Type) where
  grid : Grid V ((I × Bool) ⊕ Unit) Λ
  π : Λ → Equiv.Perm I
  h : Chart V.columnShell ℝ

namespace Spool

variable (s : Spool V I Λ)

def g := s.grid.select Grid.Selection.inl

def slots : Grid.Slots (Bits I) := (Grid.nonempty_slots _).some

def P : Probe V I Λ (I × Bool → Γ) KB where
  B := s.g.B
  μ := s.grid.dummy (.inr ()) slots
  commute i j := (s.grid.commutes_dummy slots (Grid.Selection.spare_inr ()) i j).B

lemma P_B : s.P.B = s.g.B := rfl

def beam (o) := s.P.theta s.π o

lemma commute_units (i a b) :
    s.g.Commutes ((s.P.wireUnits i).e a b) where
  B _ := s.P.commute_B ..
  σ t := by
    rw [s.P.wireUnits_e]
    refine (s.P.lift_commutes _ ?_ _ ?_).symm
    · intro i j
      exact ((s.grid.commutes_dummy slots (Grid.Selection.spare_inr ()) i j).σ t).symm
    · intro i j
      rw [P_B]
      exact ((s.g.commutes_color (fun _ => _)).σ t).symm

lemma mark (t j) : s.P.mark s.π t j = s.g.tint (marks s.π t j) := by
  classical
  ext : 1
  rw [Probe.mark_p, P_B, Grid.tint_p, Grid.lane_apply, Grid.color_apply]
  refine congrArg s.g.B (funext fun w => ?_)
  simp only [Set.indicator, marks, Set.mem_ofPred_eq, Pi.one_apply]
  cases tag s.π t j w.1 <;> simp

structure Sound : Prop where
  law : s.h.Law
  integral : s.grid.Integral s.h

lemma integral_lift (hs : s.Sound) (M) : Integral s.h (s.P.lift M) := by
  refine s.P.lift_mem (integralRing hs.law) ?_ _ (fun _ _ => hs.integral.B _)
  intro i j
  change (s.grid.dummy (.inr ()) slots).e i j ∈ integralRing hs.law
  rw [s.grid.dummy_e]
  exact (integralRing hs.law).mul_mem (hs.integral.σ _) (hs.integral.B _)

lemma h_gain (hs : s.Sound) (o i) :
    ((s.beam o).fork i).Gain s.h.single (fun _ => s.h.single) := by
  refine Fork.gain _ hs.law ?_ (fun _ => s.integral_lift hs _) (fun _ => s.integral_lift hs _)
  rw [Beam.fork_m, Mask.compl_p, Beam.mask_p, ← map_one s.P.lift, ← map_sub]
  exact s.integral_lift hs _

omit [Fintype I] [DecidableEq I] in
lemma h_tint (hs : s.Sound) (L) : (s.g.tint L).Positive s.h.single := by
  refine mask_positive hs.law ?_
  rw [← Grid.tint_compl]
  exact hs.integral.B _

variable [C.Length] [C.Complete]

lemma seed {x} (hz : s.grid.ZonedF x) (hs : ∀ a, StableF (s.grid.σ a) x) :
    s.P.Seed x where
  zone f t := hz t (fun z => f (z ∘ Sum.inl))
  bits i j t := by
    change Stable ((s.grid.dummy (.inr ()) slots).e i j) _
    rw [s.grid.dummy_e]
    exact Stable.mul (hs _ t) (hz t _)

private def sectionK (o i) (a : Fin 2) (l : Λ) :=
  (row 0 (root s.π o i l)).comap (kum a)

omit [C.Length] [C.Complete] in
private lemma evalK (o i a l x) :
    evalTs (s.sectionK o i a l) x =
      kum a (torpt (x (i,false) + direction o • x (s.π l i,true))) := by
  rw [sectionK, evalTs_row, Function.comp_apply, rowT_root, evalT_apply]

variable [Fintype Λ] [C.Ab] [SectionPencil]

private lemma fork_cut (o i) (A : Atlas (I × Bool) Λ)
    {Y} (hy : (s.g.dLat A).Reg Y) :
    let W := ((s.beam o).fork i).out
    let D := s.g.dLat (A - J s.π o i)
    let E := s.g.dLat (A + J s.π o i)
    D.Reg (W false Y) ∧ E.Reg (W true Y) ∧
      (2 : ℝ) • (s.g.dLat A).deg Y ≤ D.deg (W false Y) + E.deg (W true Y) := by
  let f := (s.beam o).fork i
  have mem (a l) : s.sectionK o i a l ∈ ((J s.π o i).L l).sects :=
    AG.Line.comap_mem _ _ (kum_mem a)
  refine SectionPencil.fork s.g A (J s.π o i) (s.P.wireUnits i) (s.commute_units i)
    (s.sectionK o i 0) (s.sectionK o i 1) (mem _) (mem _) ?_
    (p := s.P.B fun w => ((s.beam o).f i w).p)
    (q := s.P.B fun w => ((s.beam o).f i w).q) ?_ ?_ hy
    (f.out false Y).2 (f.out true Y).2 ?_ ?_ (f.lengths Y)
  · intro l
    exact kum_coprime.map ((row 0 (root s.π o i l)).comap.toRingHom)
  · refine s.g.B_eq_of_avoid_collision _ _ fun w hw _ => ?_
    rw [evalK]
    exact (thetaFrame_pair o (hw _) (hw _)).1
  · refine s.g.B_eq_of_avoid_collision _ _ fun w hw _ => ?_
    rw [evalK]
    exact (thetaFrame_pair o (hw _) (hw _)).2
  · intro Z hZ k
    change (⟨Z,hZ⟩ : Lat V) ≤ f.out false Y
    refine f.le_out_false.mpr fun a => ?_
    rw [(s.beam o).fork_lo_arrow]
    exact k a
  · intro a
    rw [← (s.beam o).fork_hi_arrow]
    change act (f.hi.i a) Y ≤ f.out true Y
    exact (by cases a; exact le_sup_left; exact le_sup_right :
      act (f.hi.i a) Y ≤ act (f.hi.i false) Y ⊔ act (f.hi.i true) Y)

variable [SectionBasic]

def d (o u t) := s.g.price (path s.π o u t) (audit I)

omit [SectionPencil] in
lemma base (o u t) : (s.d o u t).EBase := s.g.price_base _ audit_nonneg

lemma d_gain (o) {u : Finset I} (t) {i} (hi : i ∈ u) :
    ((s.beam o).fork i).Gain (s.d o u t)
      (fun b => s.d o (u.erase i) (Function.update t i b)) := by
  simp_rw [d, path_erase _ _ hi, add_comm _ (path s.π o u t)]
  generalize path s.π o u t = A
  have l : A + sign false • J s.π o i = A - J s.π o i := by simp [sign, sub_eq_add_neg]
  have r : A + sign true • J s.π o i = A + J s.π o i := by simp [sign]
  constructor
  · intro Y hy
    obtain ⟨hl,hr,_⟩ := s.fork_cut o i A hy
    rintro (_|_)
    · rw [l]
      exact hl
    · rw [r]
      exact hr
  · intro Y hy
    rw [l, r]
    have k := Energy.Form.monotone_dot audit_nonneg (s.fork_cut o i A hy).2.2
    rw [map_smul, map_add, smul_eq_mul] at k
    exact k
  · rw [l, r]
    simp [Grid.price_top, map_sum, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

variable (W : V.Flag → ℝ) (L : ℝ)

structure Legal (o : Bool) (u : Finset I) (t : I → Bool) (x : V.Flag) : Prop where
  cap : InCap (-L) L x
  zone : s.g.ZonedF x
  h : s.h.single.FinReg x
  reg : (s.d o u t).FinReg x

def game : Game s.P s.π where
  D := s.beam
  W := W
  legal := s.Legal L
  score o u t x := s.h.single.fd x + (s.d o u t).fd x

def Charges : Prop :=
  ∀ o i x, StableF ((s.beam o).mask i).p x →
    let f := (s.beam o).fork i
    W (f.outF false x) + W (f.outF true x) = 2 * W x

lemma law (hs : s.Sound) (hw : s.Charges W) : (s.game W L).Law where
  opposite := s.P.theta_opposite s.π
  width o i := hw o i _
  step {o u t x i} hx hi := by
    change s.Legal _ _ _ _ _ at hx
    have h := s.h_gain hs o i
    have k := s.d_gain o t hi
    dsimp only [game]
    refine ⟨fun b => ⟨Fork.cap_outF _ hx.cap b, ?_, h.finReg hx.h b, k.finReg hx.reg b⟩, ?_⟩
    · intro a r
      rw [Fork.cut_outF]
      exact Fork.stable_out _ ((s.beam o).keeps_B _ _) (hx.zone a r) _
    · rw [mul_add, add_add_add_comm _ ((s.d _ _ _).fd _)]
      have bot := (single_law hs.law).deg_bot
      exact add_le_add (h.le_fd hx.h bot (fun _ => bot))
        (k.le_fd hx.reg (s.base ..).deg_bot (fun _ => (s.base ..).deg_bot))
  finish {o t x} hx j := by
    rw [s.mark]
    change s.Legal _ _ _ _ _ at hx
    have h := s.h_tint hs (marks s.π t j)
    have k : (s.g.tint (marks s.π t j)).Positive (s.d o ∅ t) :=
      s.g.positive_tint _ audit_nonneg _
    have l := single_law hs.law
    have l' := (s.base o ∅ t).toLaw
    refine ⟨⟨Mask.cap_gradeF _ hx.cap, ?_, h.finReg l hx.h, k.finReg l' hx.reg⟩,
      add_le_add (h.le_fd l hx.h) (k.le_fd l' hx.reg)⟩
    intro a r
    rw [Mask.cut_gradeF]
    exact Mask.stable_grade_comm _ (s.g.commute_B ..) (hx.zone a r)

def dispersion := s.P.disp s.π

theorem play (hs : s.Sound) (hw : s.Charges W) (hmass : V.rk = 1)
    {x : V.Flag} (hcap : InCap (-L) L x) (hz : s.grid.ZonedF x)
    (hσ : ∀ a, StableF (s.grid.σ a) x) (hx : s.h.single.FinReg x)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ b)
    (lip : ∀ y z, W z ≤ W y + b * dist y z) :
    ∃ (p : Scheme I Λ) (y : V.Flag),
      p.Hits s.π ∧ InCap (-L) L y ∧ s.h.single.FinReg y ∧ (s.g.dLat p.atlas).FinReg y ∧
      W x + c * s.h.single.fd x -
        b * ((2 * (thetaCost : ℝ)^2 + 1) * s.dispersion x + 2) ≤
      W y - b * s.dispersion y + c * (s.h.single.fd y + (s.g.price p.atlas p.tr).fd y) := by
  have start (o t) :
      (s.game W L).legal o Finset.univ t x ∧
      s.h.single.fd x ≤ (s.game W L).score o Finset.univ t x := by
    obtain ⟨hd,he⟩ := s.g.zero_flag (audit I) hx.simple (fun a => hσ _)
    have hu : s.d o Finset.univ t = s.g.price 0 (audit I) := by rw [d, path_univ]
    refine ⟨⟨hcap, fun u f => hz u (fun w => f (w ∘ Sum.inl)), hx, hu.symm ▸ hd⟩, ?_⟩
    simp only [game, hu, he, add_zero, le_refl]
  obtain ⟨o,t,y,hy,hmark,h⟩ :=
    Game.play (sigma I) (s.law W L hs hw) hb hc hc' hmass sigma_le lip
      (s.P.theta_lowCost s.π) (s.seed hz hσ) start
  change s.Legal _ _ _ _ _ at hy
  simp only [s.mark] at hmark
  obtain ⟨hr,he⟩ := s.g.twist_flag audit_nonneg (twist s.π o t) hy.reg hy.zone hmark
  refine ⟨create s.π o t, y, create_hits .., hy.cap, hy.h, hr, ?_⟩
  rw [create_tr, show (create s.π o t).atlas = paint s.π o t from rfl,
    he, ← add_assoc (s.h.single.fd _), neg_mul, ← sub_eq_add_neg]
  exact h

end Spool
end Pencil
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
