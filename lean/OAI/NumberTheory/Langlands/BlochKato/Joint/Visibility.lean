module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Post
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Capture
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Strip
import OAI.NumberTheory.Langlands.BlochKato.Joint.Ratio
import OAI.NumberTheory.Langlands.BlochKato.Joint.Export
import OAI.NumberTheory.Langlands.BlochKato.Joint.Ray

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section

variable {D : DivSys} {F : Fam D} [F.Sound] {x y : F.Generic}

namespace Page

variable (P : Page x y) {n : F} {w : Width}

private def mark (h : n ≤ P.top) : RankIcc P.le :=
  ⟨x ⊔ F.gen n, le_sup_left, sup_le P.le
    ((F.gen_gc _ _).mpr (h.trans (P.M.sect_upper ..)))⟩

private lemma cost (h : n ≤ P.top) (g : F.Generated w n) (i) {z : RankIcc P.le}
    (hz : F.Good z.val) :
    (P.lot i).ask (w i) z + (F.band i (w i) n (F.rep z.val)).toReal ≤
      (P.lot i).ask (w i) (z ⊔ P.mark h) := by
  have k : n ≤ P.M.sect z.val ⊤ :=
    h.trans (Fam.Model.sect_mono le_rfl z.lower le_top)
  have b := (g.span i).gain g.small k le_rfl hz.1
  rw [← hz.charge P.M i, ← (hz.sup g.good).charge P.M i,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  change ((P.M.charge i z.val).toReal - _ + _ * rk z) + _ ≤
    (P.M.charge i (z ⊔ P.mark h).val).toReal - _ + _ * rk (z ⊔ _)
  have e : (z ⊔ P.mark h).val = z.val ⊔ F.gen n := by
    change z.val ⊔ (x ⊔ F.gen n) = _
    rw [← sup_assoc, sup_eq_left.mpr z.lower]
  rw [RankIcc.rk_eq, RankIcc.rk_eq, e]
  linarith

private lemma sight (h : n ≤ P.top) (g : F.Generated w n) (i) :
    (P.lot i).Sight (w i) (P.mark h) :=
  ⟨P.left.sup g.good, fun _ hz =>
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (P.cost h g i hz)⟩

private lemma bill (h : n ≤ P.top) (g : F.Generated w n) {p : D.pr} {i r}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (e : D.deg p = wp i 0 r) :
    (F.ell w n (F.cut p P.top)).toReal ≤ r * (P.lot i).ask (w i) (P.mark h) := by
  let m := F.cut p (P.M.sect x ⊤)
  have lg : F.Large m := Fam.Large.cut (P.M.large.mono (by
    rw [Fam.Model.sect_top]
    exact le_sup_left.trans (F.le_bd _))) p
  have cl : F.bd m = m := by unfold m; rw [← F.cut_bd, Fam.Model.bd_sect]
  have rp : F.rep x ≤ m := by
    rw [← F.cut_rep p]
    exact (F.cut p).monotone (P.M.sect_lower le_top)
  have k : n ≤ P.M.sect x ⊤ := h.trans (Fam.Model.sect_mono le_rfl le_rfl le_top)
  rw [top, ← P.M.sect_inf_of_le _ (show y ≤ ⊤ from le_top),
    OrderIso.map_inf, F.cut_rep, Gap.trim_inf _ (h.trans (P.M.sect_upper ..))]
  refine (Fam.loss g.small lg cl rp hp e ((F.cut p).monotone k) _).trans
    (mul_le_mul_of_nonneg_left ?_ hr)
  have b := P.cost h g i (z := ⊥) P.left
  simpa using b

private lemma seats_le {i a b} {d : RankIcc P.le} {c : ℝ≥0∞}
    (k : ∀ n, F.Generated (wp i a b) n → n ≤ P.top →
      F.ell (wp i a b) n (F.rep d.val) ≤ c) : P.seats d i a b ≤ c := by
  change F.ell _ P.top _ ≤ _
  rw [← F.exhaust_inf P.top, F.lower _ (F.inf_pr_dir P.top)]
  refine iSup_le fun p => ?_
  obtain ⟨m,h,e,g⟩ := ((F.small_scalar p).mono
    (show P.top ⊓ F.scalar p ≤ _ from inf_le_right)).generate (wp i a b)
  refine ((F.ell _).triangle _ m _).trans ?_
  simpa only [e, zero_add] using k m g (h.trans inf_le_left)

private lemma both {i a b} (h : n ≤ P.top) (g : F.Generated (wp i a b) n) :
    P.eligible i a b (P.mark h) :=
  ⟨by simpa using P.sight h g i, by simpa using P.sight h g (!i)⟩

public theorem dispatch : P.Dispatch where
  vanishes d i a b k := by
    refine le_bot_iff.mp (P.seats_le fun n g h => (Gap.zero _ ?_).le)
    have t : x ⊔ F.gen n ≤ d.val := k _ (P.both h g)
    exact (F.gen_gc _ _).mp (LE.le.trans le_sup_right t)
  step d i a b {u v c} hu hv k := by
    obtain ⟨p,hp,dp⟩ := D.axis (!i) hv
    obtain ⟨q,hq,j,dq⟩ := D.fresh i (d := p) hp hu
    rw [wp_flip] at dp
    let w := wp i a b
    have s : F.ell w (F.cut (p+q) P.top) (F.rep d.val) = P.seats d i (a-u) (b-v) := by
      dsimp [w]
      rw [P.ell_cut, Submodule.coe_add, map_add, dp, dq, wp_add, zero_add, add_zero, wp_sub]
      rfl
    refine P.seats_le fun n g h =>
      ((F.ell w).triangle _ (F.cut (p+q) P.top) _).trans ?_
    rw [s,add_comm, ← P.koszul j]
    refine add_le_add le_rfl (((F.ell w).inf_right ..).trans ?_)
    rw [← wp_flip] at dq
    have z := add_le_add (P.bill h g hp hv dp) (P.bill h g hq hu dq)
    have ub : v * (P.lot i).ask ((wp i a b) i) (P.mark h) +
        u * (P.lot (!i)).ask ((wp i a b) (!i)) (P.mark h) ≤ c := by
      simpa using k _ (P.both h g)
    have zz := ENNReal.ofReal_le_ofReal (z.trans ub)
    rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (g.small.finite _ _).ne,
      ENNReal.ofReal_toReal (g.small.finite _ _).ne] at zz

end Page

/-- Joint activation, given the Sections and Rank API. -/
public theorem activation [Degree.EnergyAPI.{0}]
    (rr : F.RRFacts) (recog : ∀ M : F.Model, Raw.Recognition M) :
    Laws F ∧ Supplement F ∧ AxisFormulas F :=
  ⟨export_laws rr recog (fun P => P.dispatch.stages),
   supplement rr recog (fun P => P.dispatch.stages),
   axes Page.dispatch⟩

end OAI.NumberTheory.Langlands.BlochKato.Joint
