module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Admissible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Stencil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormGenerate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# Admissibility implies modelability
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

section
variable {C : Ac} [Abel C] {x y : C} {U V : Sb x} (c : U ≤ V)
  (e : IsoA y (V.incl ≫ₐ U.proj).range.obj)

private theorem adjSub :
    ShortExactA (Sb.ofLE c) ((V.incl ≫ₐ U.proj).factor ≫ₐ e.inv) := by
  refine ⟨Sb.ofLE_monic c, ?_, (Mor.factor_epic _).seq e.inv_epic⟩
  rw [ExactA.iff_range, e.inv_monic.ker_seq, Mor.ker_factor, Mor.ker_seq, Sb.ker_proj]
  apply V.incl_monic.push_injective
  rw [← Mor.range_seq, Sb.ofLE_incl, Sb.range_incl, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr c]

private theorem adjQuot :
    ShortExactA (e.hom ≫ₐ (V.incl ≫ₐ U.proj).range.incl) (Sb.quotOfLE c) := by
  refine ⟨e.hom_monic.seq (Sb.incl_monic _), ?_, Sb.quotOfLE_epic c⟩
  rw [ExactA.iff_range, e.hom_epic.range_seq, Sb.range_incl, Mor.range_seq, Sb.range_incl]
  apply U.proj_epic.pull_injective
  rw [Mor.pull_push, Sb.ker_proj, ← Mor.ker_seq, Sb.proj_quotOfLE, Sb.ker_proj,
    sup_eq_left.mpr c]
end

variable {R : Arith} [Compatible R] {W : Set R.Place} {x : R.Bundle} {F : Badge x}

private theorem trivialCuts (x : R.Bundle)
    (h : (⊤ : x.Cut) ≤ ⊥) : x.BoundedSlopes :=
  ⟨0,0,Bundle.slopesIn_iff_inRange.mpr ⟨fun _ => le_top.trans (h.trans bot_le),
    fun _ => le_top.trans (h.trans bot_le)⟩⟩

-- stock induction
private def SES (R : Arith) : Prop :=
  ∀ {A B C : R.Bundle}, A.BoundedSlopes → C.BoundedSlopes →
    ∀ {i : Mor A.obj B.obj} {p : Mor B.obj C.obj}, ShortExactA i p → B.BoundedSlopes

private theorem stocks (ses : SES R)
    {n : ℕ} {U : ℕ → x.Cut} (h : Stocks F n U) : AptCuts F := by
  have nested (i) (l : i < n) : x.sat (U i) ≤ x.sat (U (i+1)) :=
    ((h.rational _ l.le).sat_le_sat (h.rational _ l)).mpr (h.chain _ l)
  have sub (i) (l : i ≤ n) : (h.rational i l).subbundle.BoundedSlopes := by
    induction i with
    | zero =>
      apply trivialCuts
      change (⊤ : Sb (U 0).obj) ≤ ⊥
      rw [← (U 0).incl_monic.push_le_push, Mor.push_top, Mor.push_bot, Sb.range_incl, h.bot]
    | succ i ih =>
      obtain ⟨_,b,⟨e⟩⟩ := h.slices i l
      exact ses (ih (by omega)) b (adjSub (nested i l) e)
  have quot (i) (l : i ≤ n) : (h.rational i l).quotBundle.BoundedSlopes := by
    induction l using Nat.decreasingInduction with
    | self =>
      apply trivialCuts
      change (⊤ : Sb (U n).quot) ≤ ⊥
      rw [← (U n).proj_epic.pull_le_pull, Mor.pull_top, Mor.pull_bot, Sb.ker_proj, h.top]
    | of_succ i l ih =>
      obtain ⟨_,b,⟨e⟩⟩ := h.slices i l
      exact ses b ih (adjQuot (nested i l) e)
  have both (s : ℝ) : ∃ r : x.Rational (F.ge s),
      r.subbundle.BoundedSlopes ∧ r.quotBundle.BoundedSlopes := by
    obtain ⟨i,l,e⟩ := h.covers s
    rw [e]
    exact ⟨_, sub i l, quot i l⟩
  choose r a b using both
  exact ⟨h.bounded,r,a,b⟩

private theorem rat (x : R.Bundle) (s : ℝ) : x.Rational (x.hn.ge s) :=
  x.rational_geE s

private theorem upper (x : R.Bundle) (s t : ℝ) :
    (rat x s).subbundle.hn.ge t = (x.hn.ge s).incl.pull (x.hn.ge t) := by
  have h := x.hn_high s t
  rw [Bundle.map_highι] at h
  exact h

private theorem lower (x : R.Bundle) (s t : ℝ) :
    (rat x s).quotBundle.hn.ge t = (x.hn.ge s).proj.push (x.hn.ge t) := by
  rw [← (rat x s).quotBundle_map]
  exact x.hn_of_tight_ker (rat x s).quotBundle (Sb.proj_epic _)
    (by rw [(rat x s).quotBundle_map,Sb.ker_proj]; exact x.tight_geE s) t

private theorem orth {A B : R.Bundle} {t}
    (ah : A.hn.ge t = ⊤) (bl : B.hn.ge t = ⊥) (f : Mor A.obj B.obj) : f = 0 := by
  have h := A.map_hn B f t
  rwa [ah, bl, Mor.push_top, ← Mor.ker_aid,
    Mor.range_le_ker_iff, Mor.seq_aid, Bundle.map_eq_zero] at h

section
variable {A B C : R.Bundle} {i : Mor A.obj B.obj} {p : Mor B.obj C.obj}
  (h : ShortExactA i p) {t : ℝ}
include h

private theorem extLow (a : A.hn.ge t = ⊥) (c : C.hn.ge t = ⊥) :
    B.hn.ge t = ⊥ := by
  have hi : (rat B t).subbundle.hn.ge t = ⊤ := B.hn_high_top t
  let f : Mor (rat B t).subbundle.obj B.obj := (B.sat (B.hn.ge t)).incl
  have z : f = 0 := by
    rw [← h.exact.lift_seq h.monic f (orth hi c _), orth hi a (h.exact.lift ..), Mor.zero_seq]
  calc
    _ = ((rat B t).subbundle.map B f).range := by
      rw [(rat B t).subbundle_map, Sb.range_incl]
    _ = _ := by rw [z, Bundle.map_zero, Mor.range_zero]

private theorem extHigh (a : A.hn.ge t = ⊤) (c : C.hn.ge t = ⊤) :
    B.hn.ge t = ⊤ := by
  have lo : (rat B t).quotBundle.hn.ge t = ⊥ := by
    rw [lower, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
  let f : Mor B.obj (rat B t).quotBundle.obj := (B.sat (B.hn.ge t)).proj
  have z : f = 0 := by
    rw [← h.exact.seq_desc h.epic f (orth a lo _), orth c lo (h.exact.desc ..), Mor.seq_zero]
  calc
    _ = (B.map (rat B t).quotBundle f).ker := by
      rw [(rat B t).quotBundle_map, Sb.ker_proj]
    _ = _ := by rw [z, Bundle.map_zero, Mor.ker_zero]

end

private theorem trap (x : R.Bundle) (a b : ℝ)
    (hi : ∀ t, t ≤ a → x.hn.ge t = ⊤) (lo : ∀ t, b < t → x.hn.ge t = ⊥) :
    x.BoundedSlopes := by
  refine ⟨a,b, Bundle.slopesIn_iff_inRange.mpr ?_⟩
  constructor <;> intro t <;> rw [Score.ge_constant] <;> split
  · exact (hi _ ‹_›).ge
  · exact bot_le
  · exact le_top
  · exact (lo _ (lt_of_not_ge ‹_›)).le

private theorem ses : SES R := by
  rintro A B C ⟨a,b,ha⟩ ⟨c,d,hc⟩ i p h
  apply trap B (min a c) (max b d)
  · intro t k
    rw [le_min_iff] at k
    exact extHigh h (ha.hn_ge_top k.1) (hc.hn_ge_top k.2)
  · intro t k
    rw [max_lt_iff] at k
    exact extLow h (ha.hn_ge_bot k.1) (hc.hn_ge_bot k.2)

theorem Stocks.apt {n : ℕ} {U : ℕ → x.Cut} (h : Stocks F n U) : AptCuts F :=
  stocks ses h

theorem apt (hx : x.BoundedSlopes) : AptCuts x.hn := by
  refine ⟨Bundle.boundedSlopes_iff_bounded.mp hx, rat x, ?_, ?_⟩
  · obtain ⟨a,b,hx⟩ := hx
    intro s
    apply trap _ a b
    · intro t k; rw [upper,hx.hn_ge_top k,Mor.pull_top]
    · intro t k; rw [upper,hx.hn_ge_bot k,Mor.pull_bot,(Sb.incl_monic _).ker]
  · obtain ⟨a,b,hx⟩ := hx
    intro s
    apply trap _ a b
    · intro t k; rw [lower,hx.hn_ge_top k,Mor.push_top,(Sb.proj_epic _).range]
    · intro t k; rw [lower,hx.hn_ge_bot k,Mor.push_bot]

theorem slideReady : SlideHN R := ⟨Bundle.hn_twist⟩

variable [Complete R] {v : R.Place}

omit [Compatible R] in
theorem span : Span R := by
  intro X L I _ A f low high
  let d (i) : Form.Dart X.gen := ⟨(A i).gen,(A i).form,f i⟩
  have c : L.bundle.form ≤ X.form :=
    (Form.le_iff ..).mpr ((L.bundle.integral_form X _).mpr low)
  obtain ⟨K,h⟩ := Form.exists_spans (d := d) c (fun i => ((A i).integral_form ..).mpr (high i))
  refine ⟨K.represented.choose, (L.bundle.integral_form K.rep _).mp ?_,
    fun i => ((A i).integral_form K.rep _).mp ?_, fun B g hom mem =>
    (K.rep.integral_form B _).mp ?_⟩
  · rw [Form.form_rep]
    exact (Form.le_iff ..).mp h.floor
  · rw [Form.form_rep]
    exact h.mem i
  · rw [Form.form_rep]
    exact h.test ((L.bundle.integral_form B _).mpr hom) (fun i =>
      ((A i).integral_form B _).mpr (mem i))

theorem models_hn (hv : Suitable W v) (hx : x.BoundedSlopes) : Modelable W x.hn :=
  letI : SlideHN R := slideReady
  (apt hx).modelable span hv

theorem Admissible.modelable (h : Admissible F) (hv : Suitable W v) : Modelable W F := by
  let : SlideHN R := slideReady
  apply Modelable.closed
  intro ε hε
  obtain ⟨_,_,_,k,d⟩ := h ε hε
  exact ⟨_, k.apt.modelable span hv, d⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
