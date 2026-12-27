module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Beat

/-!
# Building the charged cochain
-/

@[expose] public noncomputable section

/-! ## Integration on the total reader -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Sing Dia Function

variable {X B B' : TopCat.{0}} {x y : X} {d : ℕ}
variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

lemma columns (d : ℕ) : ∀ i, (spans d).D.deg i ≤ 0 := by
  induction d with
  | zero => exact fun _ ↦ le_rfl
  | succ d ih =>
    change ∀ i, (spans d).step.tip.D.deg i ≤ 0
    rw [Span.step_eq]
    rintro (i | i | i)
    · change (spans d).D.deg i + 1 + -1 ≤ 0
      specialize ih i; omega
    · exact le_rfl
    · change (spans d).D.deg i + -1 ≤ 0
      specialize ih i; omega

abbrev sheet (x : X) := std (TopCat.const x) (𝟙 X)

lemma total_sheet (x : X) : (sheet x).Total := ⟨rfl, fun _ _ ↦ rfl⟩

lemma Ends.sheetReach {S : Reader B X} (h : S.Ends x y) : S.Reach (sheet x) :=
  ⟨total_sheet x, TopCat.ext h.a⟩

namespace Sheet

abbrev origin (x : X) (d : ℕ) : (stand x x).root ⟶ᵈ (sheet x).W d :=
  (stand x x).ev (stands x x).eq d ≫ᵈ (stands x x).sheetReach.res.w d

lemma origin_i (x : X) (d : ℕ) :
    origin x (d+1) ≫ᵈ (sheet x).i d = origin x d := by
  rw [origin, Hom.post_assoc, ← Link.i_w, ← Hom.post_assoc, ev_i]

lemma origin_k (x : X) (d : ℕ) :
    (origin x (d+1)).mat ≫ₘ (sheet x).k d = 0 := by
  have dg := (origin x (d+1)).deg.seq ((sheet x).kdeg d)
  funext i
  refine (dg i).eq_zero (fun a ha ↦ ?_)
  change 0 = (spans d).D.deg a.1 + (-1) at ha
  have := columns d a.1
  omega

local notation "T" => sheet x

def pen : (T).ink d M →+ (T).ink (d+1) M :=
  ((T).lift (Sing M) d).comp
    (((total_sheet x).reach.er d).eval (Sing M)).toAddMonoidHom

lemma pen_deg {a} (h : ((T).ink d M).Deg 1 a) :
    ((T).ink (d+1) M).Deg 0 (pen a) :=
  let e := (((total_sheet x).reach.er d).eval (Sing M)).deg₀ h
  (T).lift_deg (Sing M) d e

lemma pen_origin (a : (T).ink d M) :
    (origin x (d+1)).eval (Sing M) (pen a) = 0 := by
  rw [pen, AddMonoidHom.comp_apply, lift, Hom.eval_apply, ← pull_seq, origin_k]
  simp

lemma pen_dye (f : M →+ N) (a : (T).ink d M) :
    pen ((T).dye d f a) = (T).dye (d+1) f (pen a) := by
  simp only [pen, dye, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom]
  rw [lift_natural, Theory.Hom.eval_natural]

lemma low_pen {J : AddSubgroup M} {b : (T).ink d M}
    (h : Low J b) : Low J (pen b) := by
  obtain ⟨a,rfl⟩ := h
  rw [pen_dye]
  exact ⟨_,rfl⟩

lemma dot_zero (hb : IsDot B) {a} (h : (Co B M).Deg 1 a) : a = 0 :=
  letI := hb.uniq
  (Co_single B M a).eq.symm.trans (h.eq_zero (by decide))

lemma g_void {a} (h : ((T).ink d M).Deg 1 a) :
    ((T).g d ≫ᵈ (total_sheet x).reach.er d).eval (Sing M) a = 0 := by
  obtain ⟨l,hl⟩ := (total_sheet x).reach.g_er_factors (stands x x).sheetReach d
    (TopCat.const isDot.pt) (stands x x).eq
  have e : (origin x d).eval (Sing M) a = 0 :=
    dot_zero (stands x x).rootDot (((origin x d).eval (Sing M)).deg₀ h)
  rw [hl, Hom.eval_post, DG.Hom.composeRight_apply, e, map_zero]

lemma d_pen {a} (h : ((T).ink d M).Deg 1 a) :
    ((T).ink (d+1) M).d (pen a) =
      (T).iInk d M a - pen (((T).ink d M).d a) := by
  have hz := g_void h
  let er := (total_sheet x).reach.er d
  have hf : ((T).f d ≫ᵈ er).eval (Sing M) a = a := by
    rw [Reach.f_er_self]
    simp
  rw [Hom.eval_post, DG.Hom.composeRight_apply] at hz hf
  simp only [pen, AddMonoidHom.comp_apply, DG.Hom.coe_toAddMonoidHom, lift]
  rw [Dia.d_pull _ _ _ ((T).kdeg d), tw_neg_apply, tw_one, DG.Hom.d_apply₀,
    δk, sg_neg, sg_one, neg_one_smul, sub_neg_eq_add, sub_add_cancel, ← Hom.eval_apply,
    sub_eq_add_neg ((T).iInk d M a), add_comm (-_)]
  congr 1
  simp [hz, hf, er, iInk]

def score (g : Gauge X R) (x : X) : (n : ℕ) → (sheet x).ink n R
  | 0 => cnst X R 1
  | n+1 =>
    let b := score g x n
    (sheet x).iInk n R b - pen ((sheet x).accent n g.A b)

lemma score_deg (g : Gauge X R) (x : X) (d : ℕ) :
    ((sheet x).ink d R).Deg 0 (score g x d) := by
  induction d with
  | zero => rw [score]; exact deg_cnst X _
  | succ d ih =>
    rw [score]
    exact (((sheet x).iInk d R).deg₀ ih).sub
      (pen_deg ((sheet x).accent_deg d g.deg_A ih))

lemma score_origin (g : Gauge X R) (x : X) (d : ℕ) :
    (origin x d).eval (Sing R) (score g x d) =
      cnst ((stand x x).read.obj Ar.empty) R 1 := by
  induction d with
  | zero =>
    rw [score]
    let L := (stands x x).sheetReach.res
    have e : origin x 0 = L.rt := by
      have eo : origin x 0 ≫ᵈ (sheet x).u 0 = L.rt := by
        rw [origin, Hom.post_assoc, ← Link.u_rt, ← Hom.post_assoc, ev_u]
        simp [L]
      rw [u_zero] at eo
      erw [Hom.post_id] at eo
      exact eo
    rw [e]
    exact pull_cnst (L.nat.app Ar.empty).hom.continuous 1
  | succ d ih =>
    rw [score, map_sub, pen_origin, sub_zero, iInk, ← DG.Hom.composeRight_apply,
      ← Hom.eval_post, origin_i, ih]

lemma accent_start (g : Gauge X R) (x : X) :
    (sheet x).accent 0 g.A (score g x 0) = g.A := by
  rw [score, accent_eq]
  change (Co X R).d (cnst X R 1) + cupWith X .mul
    (Sing.pull continuous_id R g.A) (cnst X R 1) = g.A
  rw [cupWith_cnst_right, show AddMonoidHom.mul.flip 1 = .id R by ext; exact mul_one _]
  simp

lemma accent_step (g : Gauge X R) (d : ℕ) :
    let r := (T).accent d g.A (score g x d)
    (T).accent (d+1) g.A (score g x (d+1)) =
      pen (-(T).beat d .mul g.A r) + -(T).beat (d+1) .mul g.A (pen r) := by
  dsimp only
  have h := d_pen ((T).accent_deg d g.deg_A (score_deg g x d))
  rw [score, map_sub, accent_i, accent_eq _ _ _ (pen _), h, d_accent, ← sub_sub,
    sub_sub_cancel, sub_eq_add_neg]

lemma accent_zero (g : Gauge X R) (x : X) (d : ℕ)
    (J : ℕ → AddSubgroup R)
    (mul : ∀ i, ∀ a∈J 1, ∀ b∈J i, a*b ∈ J (i+1))
    (nil : J (d+1) = ⊥)
    (h : ∀ (x y) (p : PathQ x y), g.hol p - 1 ∈ J 1) :
    (sheet x).accent d g.A (score g x d) = 0 := by
  apply Low.bot
  rw [← nil]
  clear nil
  have ha := g.A_mem _ h
  induction d with
  | zero =>
    rw [accent_start]
    exact ha
  | succ d ih =>
    rw [accent_step]
    exact (low_pen (ih.beat _ (mul _) ha).neg).add
      ((low_pen ih).beat _ (mul _) ha).neg

end Sheet
end Bar.Reader
end BSD.Plate

/-! ## Reading the integrated bar cochain -/

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Sing Dia Function

variable {X B B' : TopCat.{0}} {x y : X} {d : ℕ}
variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

namespace Sheet
open scoped unitInterval
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

variable {S : Reader B X}
variable {g : Gauge X R} {b : (sheet x).ink d R}
variable (hb : (sheet x).accent d g.A b = 0)

include hb in
lemma cut_cycle (s : S.Ends x y) :
    (S.ink d R).Cycle (s.sheetReach.res.wInk d R b) := by
  have a : Sing.pull s.sheetReach.res.b.hom.continuous R g.A = 0 :=
    dot_zero s.dot ((Sing.pull _ _).deg₀ g.deg_A)
  have e := S.accent_link d s.sheetReach.res g.A b
  rw [hb, a, accent_eq] at e
  unfold DG.Cycle
  simpa using e

/-- Restriction to endpoints, now an ordinary class. -/
def cut (s : S.Ends x y) : (S.W d).B R := (S.ink d R).cl _ (cut_cycle hb s)

/- Interval plot with map to total reader. -/
variable {Q : Reader B' X} (h : Q.Reach (sheet x)) [SimplyConnectedSpace B']
variable (u : B')

def strip_co (h : Q.Reach (sheet x)) (g : Gauge X R) (u : B') (b) :=
  Q.beat d .mul (co₀ (g.shift Q.z.hom.continuous u)) (h.res.wInk d R b)

include hb in
lemma strip_cycle : (Q.ink d R).Cycle (strip_co h g u b) := by
  have e := Q.accent_link d h.res g.A b
  rw [hb, map_zero] at e
  exact Q.beat_cycle d _ _ e _ (deg_co₀ _) (g.shift_A _ _)

def strip : (Q.W d).B R := (Q.ink d R).cl _ (strip_cycle hb h u)

lemma strip_link (s : S.Ends x y)
    (v : B') (L : S.Link Q) (hv : ∀ t, L.b t = v) (hL : L.x = 𝟙 X) (p : PathQ x y) :
    s.evArc d R p ((L.w d).B R (strip hb h u)) =
      g.shift Q.z.hom.continuous u v * s.evArc d R p (cut hb s) := by
  let c := g.shift Q.z.hom.continuous u v
  have e : (L.w d).B R (strip hb h u) =
      (S.W d).coeff (AddMonoidHom.mul c) (cut hb s) := by
    change (L.wInk d R).H ((Q.ink d R).cl _ _) = (S.dye d _).H ((S.ink d R).cl _ _)
    rw [DG.Hom.H_cl, DG.Hom.H_cl]
    refine DG.cl_congr ?_
    have el : L.wInk d R (h.res.wInk d R b) = s.sheetReach.res.wInk d R b := by
      simp only [Link.wInk]
      rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, ← Link.w_comp,
        s.sheetReach.link_res h L hL]
    rw [strip_co, Link.beat, Sing.pull_congr _ continuous_const R hv, pull_const,
      atPt_co₀, beat_cnst, el]
  rw [e, s.evArc_coeff]; rfl

lemma cut_hol (s : S.Ends x y) (p : PathQ x y) :
    s.evArc d R p (cut hb s) =
      g.hol p.symm * (stands x x).mark d R (cut hb (stands x x)) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    let Q : Reader (TopCat.of I) X := std (TopCat.const x)
      (TopCat.ofHom p.toContinuousMap)
    have a : ∀ t, Q.a t = x := fun _ ↦ rfl
    have h : Q.Reach (sheet x) := ⟨total_sheet x, rfl⟩
    let s₀ := stands x x
    let L₀ : (stand x x).Link Q := ⟨TopCat.const 0, 𝟙 X, TopCat.ext s₀.a, TopCat.ext
      (fun _ ↦ (s₀.z _).trans p.source.symm)⟩
    let L₁ : S.Link Q := ⟨TopCat.const 1, 𝟙 X, TopCat.ext s.a, TopCat.ext
      (fun _ ↦ (s.z _).trans p.target.symm)⟩
    let q : PathQ (0 : I) 1 := .mk ⟨.id _,rfl,rfl⟩
    have e := Ends.evArc_plot Q a p.source p.target s₀ s L₀ (fun _ ↦ rfl) rfl
      L₁ (fun _ ↦ rfl) rfl (.refl x) q (strip hb h 1)
    rw [strip_link _ _ _ _ 1 _ (fun _ ↦ rfl) rfl, strip_link _ _ _ _ 0 _ (fun _ ↦ rfl) rfl,
      g.shift_self, one_mul, s₀.evArc_refl, refl_trans, Gauge.shift,
      Subsingleton.elim (PathQ.some (1 : I) 0) q.symm, ← g.hol_cast _ p.target.symm p.source.symm] at e
    exact e

lemma read_hol (s : S.Ends x y) (g : Gauge X R) (d : ℕ) (J : ℕ → AddSubgroup R)
    (mul : ∀ i, ∀ a∈J 1, ∀ b∈J i, a*b ∈ J (i+1))
    (nil : J (d+1) = ⊥)
    (h : ∀ (x y) (p : PathQ x y), g.hol p - 1 ∈ J 1) :
    ∃ c : (S.W d).B R, ((S.W d).B R).Deg 0 c ∧
      ∀ p : PathQ x y, s.evArc d R p c = g.hol p.symm := by
  have hb := accent_zero g x d J mul nil h
  refine ⟨cut hb s, ((s.sheetReach.res.wInk d R).deg₀ (score_deg g x d)).cl _, ?_⟩
  intro p
  let t := stands x x
  have e : ((stand x x).ev t.eq d).B R (cut hb t) =
      bCnst ((stand x x).read.obj Ar.empty) R 1 := by
    unfold cut bCnst
    erw [DG.Hom.H_cl]
    refine DG.cl_congr ?_
    have h := score_origin g x d
    rw [origin, Hom.eval_post, DG.Hom.composeRight_apply] at h
    exact h
  rw [cut_hol, Ends.mark_eq, e, bAtPt_bCnst, mul_one]

end Sheet
end Bar.Reader
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
