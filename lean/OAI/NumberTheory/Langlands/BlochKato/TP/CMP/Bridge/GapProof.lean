module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Gaps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Brokers

/-!
# The fee for a pair of sibling cuts

Outside S the displacement in the stabilizer would have to have
zero time; then separation applies. Inside S use a pail for the
time-only windows at jet cost.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


namespace Bridge

open TimeGroup Cello
open Real (exp)
open scoped NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {S : Finset VPlace} {h L T : ℝ} {w u v : Win}

private lemma off_period (s : Scene S h) {z : VPlace} (n : z ∉ S) :
    h ≤ z.period := by
  cases z with
  | finite q =>
    exact (s.avoids q n).trans (Real.log_le_log
      (by exact_mod_cast q.p.property.pos) (by exact_mod_cast q.p_le_q))
  | infinite z => exact (n (s.arch z)).elim

variable (K) in
private def pos (u : Win) : Profile K :=
  (u.run K).profile (u.run_nonneg K) (Seam.exists_box (u.run_compact K))

private structure Pair (h L T : ℝ) (w u v : Win) : Prop where
  short : w.Short h
  box : Boxed w L
  left : u ≤ w
  right : v ≤ w
  sep (x) : u x = 0 ∨ v x = 0
  ju : Jet 1 T u
  jv : Jet 1 T v

private lemma Pair.gap (p : Pair h L T w u v)
    {x y : ℝ} (hx : 0 < u x) (hy : 0 < v (x+y)) :
    |y| < h := by
  simpa [Real.dist_eq] using p.short.dist (hy.trans_le (p.right _)) (hx.trans_le (p.left _))

private lemma off (s : Scene S h) (p : Pair h L T w u v)
    {x : PlacePt K} (n : x.rational ∉ S) (d : ℝ) :
    SealAt (pos K u) (pos K v) x d := by
  apply SealAt.miss
  intro a z hz hu hv
  change 0 < u a.1.toAdd at hu
  change 0 < v (a.1.toAdd + z.1.toAdd) at hv
  have nz : z.1.toAdd ≠ 0 := fun e =>
    hv.ne' (by rw [e,add_zero]; exact (p.sep _).resolve_left hu.ne')
  have hp := off_period s n
  exact (p.gap hu hv).not_ge (hp.trans
    (grid_dist (s.pos.trans_le hp) (x.hasPeriod.mem_grid ⟨_,hz⟩) nz))

private lemma lip (p : Pair h L T w u v) {x y}
    (hx : 0 < u x) (hy : 0 < v (x+y)) :
    u x + v (x+y) ≤ 2*T*|y| := by
  rw [mul_assoc, two_mul]
  have a := p.ju.lipschitz le_rfl x (x+y)
  have b := p.jv.lipschitz le_rfl (x+y) x
  rw [(p.sep _).resolve_right hy.ne'] at a
  rw [(p.sep _).resolve_left hx.ne'] at b
  exact add_le_add (by simpa using le_of_abs_le a) (by simpa using le_of_abs_le b)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma sep (p : Pair h L T w u v) (hl : 1 ≤ L) (hh : 0 < h) :
    Separated (⊥ : LieQuotient K) (exp (h+L)) T 1 (pos K u) (pos K v) := by
  have bd (a : TimeGroup K) (hu : 0 < u a.1.toAdd) : TimeGroup.scale a ≤ exp (h+L) :=
    Real.exp_le_exp.mpr ((le_of_abs_le (p.box _ (hu.trans_le (p.left _)))).trans (by linarith))
  have := p.ju.nonneg
  constructor
  · exact fun a z hu hv => Real.exp_le_exp.mpr
      ((p.gap (x:=a.1.toAdd) (y:=z.1.toAdd) hu hv).le.trans (by linarith))
  · intro a z hu hv
    rw [mul_comm 2, mul_assoc,two_mul]
    exact mul_le_mul (bd a hu)
      (add_le_add (le_of_abs_le (p.ju.abs _)) (le_of_abs_le (p.jv.abs _)))
      (add_nonneg hu.le hv.le) (by positivity)
  · intro a z hu hv X _
    rw [mul_comm 2, mul_assoc,mul_assoc]
    refine mul_le_mul (bd a hu) ((lip p (x:=a.1.toAdd) (y:=z.1.toAdd) hu hv).trans ?_)
      (add_nonneg hu.le hv.le) (by positivity)
    rw [mul_assoc]
    gcongr
    exact le_trans (le_add_of_nonneg_right (norm_nonneg X))
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num)))

private lemma blanket_price (R : Rates K) [R.Valid] (s : Scene S h) (hl : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ w u v,
      Pair h L (M+M) w u v →
        Shield ((2:ℝ≥0) • pos K u) ((2:ℝ≥0) • pos K v)
          (jet (blanket S (C*M))) := by
  let a := exp (h+L)
  have ha : 1 ≤ a := Real.one_le_exp (by linarith [s.pos])
  obtain ⟨b,bnd⟩ := (R.pail ⊥ a 1 1).bdd
  refine ⟨max 1 (4*b), le_max_left ..,fun M hm w u v p x => ?_⟩
  rw [jet_apply,blanket_apply]
  change ShieldAt _ _ _ (if x.rational ∈ S then _ else _)
  split
  · have g := R.pail_seal ha p.ju.nonneg le_rfl (sep p hl s.pos) x
    refine (g.smul 2).shield.increase ?_
    rw [show R.pail ⊥ a (M+M) 1 = (M+M) • (R.pail ⊥ a 1 1) by
      simp [Rates.pail,smul_add,smul_smul]]
    change _ * ((M+M) * _) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
    push_cast
    rw [show 4*b*M = 2*((M+M)*b) by ring]
    gcongr
    exact le_of_abs_le (bnd _)
  · simpa only [mul_zero] using ((off s p ‹_› 0).smul 2).shield

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private lemma chip_diff (i j : ℕ) (le : v ≤ u) :
    chip K i j u - chip K i j v = chip K i j (u.diff v le) := by
  rw [chip,chip,← map_sub]
  rfl

lemma gaps {R : Type} [Ring R] {F : Fabric R (Paint K)}
    (r : Rates K) [r.Valid] (el : F.Elite) (rc : Pixel.ReceiptAPI K) :
    Gaps F := by
  intro S h s L hL
  obtain ⟨C,hC,pay⟩ := blanket_price r s hL
  refine ⟨C,hC,?_⟩
  intro M hM i j ne w u v m sp sh box ju jv jm
  rw [chip_diff _ _ sp.le_l,chip_diff _ _ sp.le_r]
  let a := u.diff m sp.le_l
  let b := v.diff m sp.le_r
  have p : Pair h L (M+M) w a b := by
    refine ⟨sh,box,
      fun x => (sub_le_self _ (m.nonneg x)).trans (sp.l_le x),
      fun x => (sub_le_self _ (m.nonneg x)).trans (sp.r_le x),
      ?_,ju.sub jm,jv.sub jm⟩
    intro x
    rw [show a x = _ from Win.diff_apply u m sp.le_l x,
      show b x = _ from Win.diff_apply v m sp.le_r x,sp.meet]
    rcases le_total (u x) (v x) with l|l <;> simp [l]
  have ap := a.run_nonneg K
  have bp := b.run_nonneg K
  have ac := a.run_compact K
  have bc := b.run_compact K
  have d (z : TimeGroup K) : a.run K z = 0 ∨ b.run K z = 0 := p.sep _
  have nn : 0 ≤ C*M := by positivity
  refine ⟨el.disjoint ne bp ap bc ac (fun z => (d z).symm),
    blanket S (C*M), fun k n => by simp [n],
    fun k => by rw [blanket_apply]; split; exact le_rfl; exact nn,
    el.guard (seam_nonneg ap) (seam_nonneg bp) (el.disjoint ne ap bp ac bc d)
      (rc.split (a:=2⁻¹) (b:=2⁻¹) ne ap (Seam.exists_box ac) bp (Seam.exists_box bc)
        (jet_nonneg ?_) d (by positivity) (by positivity) (by norm_num) ?_)⟩
  · intro k
    rw [blanket_apply]
    split
    · exact nn
    exact le_rfl
  · rw [inv_inv]
    exact pay M hM w a b p

end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
