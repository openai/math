module

public import OAI.NumberTheory.Langlands.BlochKato.Joint.Stage
public import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper

/-!
# Actual intervals as sheets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Joint

open Filter MeasureTheory Topology
open scoped ENNReal

open Section
open scoped NNReal

variable {D : DivSys} {F : Fam D} {x y : F.Generic}
namespace Page

variable [F.Sound] (P : Page x y)

def house : House (RankIcc P.le) where
  good z := F.Good z.val
  bot := P.left
  top := P.right
  sup := Fam.Good.sup
  inf := Fam.Good.inf

def lot (i : Bool) : Lot P.house where
  bill z := (P.M.charge i z.val).toReal - (P.M.charge i x).toReal
  zero := sub_self _
  super {z w} g k := by
    change F.Good _ at g k
    have : (P.M.charge i z.val).toReal + (P.M.charge i w.val).toReal ≤
        (P.M.charge i (z ⊔ w).val).toReal + (P.M.charge i (z ⊓ w).val).toReal := by
      rw [← EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,g.charge,k.charge,
        (show F.Good (z ⊔ w).val from g.sup k).charge,
        (show F.Good (z ⊓ w).val from g.inf k).charge]
      exact P.M.charge_super i g.1 k.1
    linarith only [this]
  fence {ε} he := by
    have s : P.M.charge i y < ↑((P.M.charge i y).toReal + ε) := by
      exact (P.right.charge P.M i).symm.trans_lt
        (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ he))
    obtain ⟨t,u⟩ := iInf_lt_iff.mp ((P.M.charge_def i y).symm.trans_lt s)
    refine ⟨t,fun z g => ?_⟩
    change F.Good z.val at g
    have v := EReal.coe_le_coe_iff.mp ((g.charge P.M i).trans_le (P.M.charge_le i _ t))
    have w : P.M.ribbon i z.val t ≤ P.M.ribbon i y t :=
      ENNReal.toReal_mono (P.M.band_fin _ _ _ _) ((F.band i t).mono_left
        (inf_le_inf le_rfl (F.rep_mono z.upper)))
    rw [RankIcc.rk_eq, RankIcc.rk_eq, RankIcc.val_top]
    linarith only [EReal.coe_lt_coe_iff.mp u,v,w]

lemma echo (i) : Echo (P.axis i) (P.lot i) :=
  ⟨fun _ => .rfl, fun _ => rfl⟩

def seats (d : RankIcc P.le) (i : Bool) (a b : ℝ) :=
  F.ell (wp i a b) (P.M.sect x y) (F.rep d.val)

def eligible (i a b) (z) :=
  (P.lot i).Sight a z ∧ (P.lot (!i)).Sight b z

/-- The section-geometric input. -/
structure Dispatch : Prop where
  step (d i a b) {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (bound : ∀ z, P.eligible i a b z →
      q * (P.lot i).ask a z + p * (P.lot (!i)).ask b z ≤ c) :
    P.seats d i a b ≤ P.seats d i (a-p) (b-q) + ENNReal.ofReal c
  vanishes (d i a b)
    (h : ∀ z, P.eligible i a b z → z ≤ d) : P.seats d i a b = 0

omit [F.Sound] in
lemma all {d : ℕ → RankIcc P.le} (ad : Antitone d) (e : ⨅ n, d n = ⊥) (i a b) :
    P.seats ⊥ i a b ≤ ⨆ n, P.seats (d n) i a b := by
  let g n := (d n).val
  have l : x ≤ ⨅ n, g n := le_iInf fun n => (d n).lower
  have u : ⨅ n, g n ≤ y := iInf_le_of_le 0 (d 0).upper
  have v : (⟨_,l,u⟩ : RankIcc P.le) ≤ ⨅ n, d n := le_iInf fun n => iInf_le g n
  rw [e] at v
  have eq : (⊥ : RankIcc P.le).val = ⨅ n, g n := l.antisymm v
  have dir : Antitone (fun n => F.rep (g n)) := fun _ _ h => F.rep_mono (ad h)
  rw [seats,eq,F.gen_gc.u_iInf]
  exact (F.upper _ dir.directed_ge _).le

lemma Dispatch.stages {P : Page x y} (h : P.Dispatch) : ∃ W, P.Stages W := by
  let W : Sheet (RankIcc P.le) := {
    S := P.house
    lot := P.lot
    seats := P.seats
    symm := fun d i a b => by rw [seats,seats,wp_flip]
    step := fun d i a b _ _ _ hp hq k =>
      h.step d i a b hp hq (fun z e => k z e.1 e.2)
    vanishes := fun d i a b k =>
      h.vanishes d i a b (fun z e => k z e.1 e.2)
    all := P.all }
  exact ⟨W,fun _ _ _ => rfl,P.echo⟩

namespace Dispatch

variable {P} (h : P.Dispatch)
include h

lemma hilb_step (i a b) {p : ℝ} (hp : 0 ≤ p) :
    P.hilb (wp i a b) ≤ P.hilb (wp i (a-p) b) +
      ENNReal.ofReal (p * (P.axis (!i)).call x y b) := by
  have := h.step ⊥ i a b hp (le_refl 0)
    (c := p * (P.lot (!i)).call.A b)
    (fun z e => by simpa using
      mul_le_mul_of_nonneg_left ((P.lot (!i)).test b e.2.good) hp)
  rwa [sub_zero,(P.echo (!i)).call] at this

lemma horizontal (fin : ∀ w, P.hilb w < ∞) (i) {a b} (s : a ≤ b) (c) :
    (P.hilb (wp i b c)).toReal - (P.hilb (wp i a c)).toReal ≤
      (b-a) * (P.lot (!i)).call.A c := by
  have := ENNReal.toReal_mono (by simp [(fin _).ne]) (h.hilb_step i b c (sub_nonneg.mpr s))
  rwa [sub_sub_cancel, ENNReal.toReal_add (fin _).ne ENNReal.ofReal_ne_top,
    ← (P.echo (!i)).call, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr s)
      ((P.lot (!i)).call.nonneg _)), ← sub_le_iff_le_add'] at this

end Dispatch


abbrev top := P.M.sect x y

omit [F.Sound] in
lemma ell_cut (w) (p : D.pr) (v : F.Generic) :
    F.ell w (F.cut p P.top) (F.rep v) =
      F.ell (w - D.deg p) P.top (F.rep v) := by
  simpa [F.cut_rep] using F.ell_cut w p P.top (F.rep v)

lemma koszul {p q : D.pr} (h : (p : D) ⊓ q = 0) :
    F.cut p P.top ⊓ F.cut q P.top = F.cut (p+q) P.top := by
  have d : -(p : D) ⊓ -(q : D) = -(p + (q : D)) := by
    calc
      _ = -(p + (q : D)) + ((q : D) ⊓ p) := by rw [add_inf]; congr 1 <;> abel
      _ = _ := by rw [inf_comm,h,add_zero]
  simp only [top,Fam.Model.cut_sect,Fam.Model.koszul,d]
  rfl

omit [F.Sound] in
lemma cut_contains (p : D.pr) : F.rep x ≤ F.cut p P.top := by
  rw [← F.cut_rep p x]
  exact (F.cut p).monotone (P.M.sect_lower P.le)

lemma convex_step {p q : D.pr} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : (p : D) ⊓ q = 0) (w) :
    P.hilb (w - D.deg p) + P.hilb (w - D.deg q) ≤
      P.hilb w + P.hilb (w - (D.deg p + D.deg q)) := by
  rw [← map_add]
  change F.ell _ P.top _ + F.ell _ P.top _ ≤ _ + F.ell (w - D.deg (p+q : D.pr)) P.top _
  rw [← P.ell_cut, ← P.ell_cut, ← P.ell_cut, ← P.koszul h,
    (F.ell w).split _ (P.cut_contains q), add_right_comm]
  have : F.ell w (F.cut p P.top) (F.cut q P.top) ≤
      F.ell w P.top (F.cut q P.top) := (F.ell w).mono_left (F.cut_le hp _)
  refine add_le_add ((add_le_add_left this _).trans ?_) le_rfl
  exact ((F.ell w).add (F.cut_le hq _) (P.cut_contains q)).le

lemma midpoint (i) {a b : ℝ} (ab : a ≤ b) (c) :
    let f t := P.hilb (wp i t c)
    f ((a+b)/2) + f ((a+b)/2) ≤ f b + f a := by
  have u : 0 ≤ (b-a)/2 := by linarith
  obtain ⟨p,hp,e⟩ := D.axis i u
  obtain ⟨q,hq,d,g⟩ := D.fresh i (d := p) hp u
  have v := P.convex_step hp hq d (wp i b c)
  rwa [e,g,wp_sub,wp_add,wp_sub,zero_add,sub_zero,
    show b-(b-a)/2 = (a+b)/2 by ring,
    show b-((b-a)/2+(b-a)/2) = a by ring] at v

omit [F.Sound] in
lemma mono (i) {a b : ℝ} (ab : a ≤ b) (c) :
    P.hilb (wp i a c) ≤ P.hilb (wp i b c) := by
  obtain ⟨p,hp,e⟩ := D.axis i (sub_nonneg.mpr ab)
  have v : F.ell (wp i b c) (F.cut p P.top) (F.rep x) ≤ _ :=
    (F.ell _).mono_left (F.cut_le hp _)
  rwa [P.ell_cut,e,wp_sub,sub_sub_cancel,sub_zero] at v

end Page
end OAI.NumberTheory.Langlands.BlochKato.Joint
