module

public import OAI.NumberTheory.Langlands.AddEnv.Atlas.Cut
import OAI.NumberTheory.Langlands.AddEnv.Shift
import OAI.NumberTheory.Langlands.AFExact

/-! # Action through charts, coprimeness -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {I : Type} {n : I → ℝ} {G : Ac.{0}} [Abel G] [Measured G]
variable {P : ProtoAdd G} {W : World G} (S : Atlas P W) (A : Stamp n P)

lemma sorted_degree {B : G} (x : P.Sym B) (a b : I →₀ ℝ) :
    P.deg (A.t x a) + P.deg (A.t x b) =
    P.deg (A.t x (a ⊓ b)) + P.deg (A.t x (a ⊔ b)) := by
  have d (r) : P.deg (A.t x r) = P.deg x + weight n r * len G B := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, P.coe_deg, P.coe_deg,
      A.d, Sb.rk_eq, Length.sb_top]
  rw [d,d,d,d, add_add_add_comm, ← add_mul, weight_sort, add_mul, add_add_add_comm]

variable {S} {X Y : W.C} {B D : G}

private lemma sorted {x : P.Sym B} {a b} {e : IsoA (W.η X) B}
    (c : S.Charts e (A.t x (a ⊔ b))) {U V : Sb X}
    (s : S.Slice e U (A.t x a)) (t : S.Slice e V (A.t x b)) :
    U ⊔ V = ⊤ := by
  have h := c.bundle
  obtain ⟨T,r⟩ := Atlas.Slice.some_slice c
    (A.grows x ((inf_le_left : a ⊓ b ≤ a).trans le_sup_left))
  have eq : T = U ⊓ V := by
    refine le_antisymm (le_inf ((r.le_iff s h).mpr (A.grows x inf_le_left))
      ((r.le_iff t h).mpr (A.grows x inf_le_right))) ?_
    have full : W.η.sub (U ⊓ V) = ⊤ := by rw [S.exact.sub_inf, s.full, t.full, inf_idem]
    obtain ⟨y,w⟩ := Atlas.Slice.some_symbol S e h full
    exact (w.le_iff r h).mpr (A.meet ((w.le_iff s h).mp inf_le_left)
      ((w.le_iff t h).mp inf_le_right))
  apply S.basic.no_increase
  · have d := S.basic.degree_modular U V
    rw [← eq, r.degree, s.degree, t.degree, sorted_degree, ← c.degree] at d
    exact (add_right_cancel (d.trans (add_comm _ _))).ge
  · rw [S.exact.sub_sup, s.full, t.full, sup_idem]

variable (S)

/-- A valid shift action through charts. -/
structure Motion (M : Game I W) : Prop extends M.Valid n where
  chart (a) {X : W.C} {B : G} {e : IsoA (W.η X) B} {x} :
    S.Charts e x → S.Charts (((M.frame a).app X).trans e) (A.t x a)

private lemma coprime (L : (a : I →₀ ℝ) → Shift S A a)
    (a b : I →₀ ℝ) (X : W.C) :
    (((L a).rise (L (a ⊔ b)) le_sup_left).app X).range ⊔
    (((L b).rise (L (a ⊔ b)) le_sup_right).app X).range = ⊤ := by
  obtain ⟨y,p,h⟩ := S.res.resolves.cover X
  let K := L (a ⊔ b)
  have slice (m : I →₀ ℝ) (le : m ≤ a ⊔ b) :
      S.Slice ((K.frame.app _).trans (S.genIso y))
        ((((L m).rise K le).app (S.i y)).range) (A.t (P.sym y) m) := by
    refine ⟨_, _, _, rfl, (L m).chart (S.charts_i y), ?_⟩
    rw [AF.Carries, IsoA.trans_hom, ← Mor.seq_assoc, Shift.frame_rise, Mor.seq_aid]
    rfl
  have top := sorted A (K.chart (S.charts_i y)) (slice a le_sup_left) (slice b le_sup_right)
  have pay (m : I →₀ ℝ) (le : m ≤ a ⊔ b) :
      (K.F.map p).push (((L m).rise K le).app (S.i y)).range =
      (((L m).rise K le).app X).range := by
    rw [← Mor.range_seq, ← AT.natural, Mor.range_seq, ((L m).exact.map_epic h).range,
      Mor.push_top]
  have up := congrArg (K.F.map p).push top
  rw [Mor.push_sup, pay, pay, Mor.push_top, (K.exact.map_epic h).range] at up
  exact up

lemma exists_motion (pos : ∀ v, 0 < n v) : ∃ M, Motion S A M := by
  let L (a) := (Shift.exists_shift S A a).some
  let M : Game I W := {
    shift a := (L a).F
    frame a := (L a).frame
    unit := (Shift.base S A).compare (L 0) rfl
    glue a b c h := ((L a).seq (L b)).compare (L c) h
    rise {a b} h := (L a).rise (L b) h
  }
  exact ⟨M, {
    pos := pos
    exact a := (L a).exact
    bundle a _ := (L a).bundle
    degree a := (L a).degree
    unit := (Shift.base S A).frame_rise (L 0) le_rfl
    glue a b c h := ((L a).seq (L b)).frame_rise (L c) h.le
    rise {a b} := (L a).frame_rise (L b)
    separate a b := (L a).separate (L b)
    monic {a b} := (L a).monic (L b)
    coprime := coprime S A L
    chart a := (L a).chart
  }⟩

variable (M : Game I W)

/-- Generic frame after shift. -/
@[implicit_reducible]
def lens (a : I →₀ ℝ) (e : IsoA (W.η X) B) : IsoA (W.η (M.shift a X)) B :=
  ((M.frame a).app X).trans e

variable {e : IsoA (W.η X) B} {d : IsoA (W.η Y) D}

omit [Measured G] in
lemma move_carries (a : I →₀ ℝ) {f : Mor X Y} {g : Mor B D} (h : W.η.Carries e d f g) :
    W.η.Carries (lens M a e) (lens M a d) ((M.shift a).map f) g := by
  change ((M.shift a).seq W.η).map f ≫ₐ _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  rw [(M.frame a).natural_seq, h.comm, Mor.seq_assoc]

namespace Motion

variable {S A M} (m : Motion S A M)
include m

lemma viewed (a : I →₀ ℝ) {x} (c : S.Charts e x) :
    S.Charts (lens M a e) (A.t x a) := m.chart a c

lemma carries_rise {a b : I →₀ ℝ} (h : a ≤ b) (e : IsoA (W.η X) B) :
    W.η.Carries (lens M a e) (lens M b e) ((M.rise h).app X) (aid _) := by
  rw [AF.Carries, lens, IsoA.trans_hom, Mor.seq_aid]
  rw [lens, IsoA.trans_hom, ← Mor.seq_assoc, m.rise]

lemma rise_slice {a b : I →₀ ℝ} (h : a ≤ b) {x} (c : S.Charts e x) :
    S.Slice (lens M b e) ((M.rise h).app X).range (A.t x a) :=
  ⟨_, _, _, rfl, m.viewed a c, m.carries_rise h e⟩

lemma advance (a b c : I →₀ ℝ) (h : a + b = c)
    {U x} (s : S.Slice (lens M a e) U x) :
    S.Slice (lens M c e)
      (((M.glue a b c h).app X).hom.push ((M.shift b).sub U)) (A.t x b) := by
  obtain ⟨_,i,_,rfl,g,k⟩ := s
  rw [(m.exact b).sub_range, ← Mor.range_seq]
  refine ⟨_,_,_,rfl,m.viewed b g,?_⟩
  have t : W.η.Carries (lens M b (lens M a e)) (lens M c e)
      (((M.glue a b c h).app X).hom) (aid _) := by
    simp only [AF.Carries, lens, IsoA.trans_hom, Mor.seq_aid]
    rw [← Mor.seq_assoc, m.glue, Mor.seq_assoc]
  simpa using (move_carries M b k).seq t

lemma saturation (a : I →₀ ℝ) {U : Sb B} {V : Sb X}
    (h : W.Saturation (e.inv.push U) V) :
    W.Saturation ((lens M a e).inv.push U) ((M.shift a).sub V) := by
  have p : W.η.sub ((M.shift a).sub V) = (lens M a e).inv.push U := by
    apply ((M.frame a).app X).hom_monic.push_injective
    rw [← (m.exact a).seq_sub, (M.frame a).push_sub, ← Mor.seq_push,
      lens, IsoA.trans_inv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, h.1]
  exact (S.basic.saturation_iff_bundle p).mpr (S.basic.bundle_of_monic
    ((m.exact a).rightExact.quotComp_isIso _).monic
    (m.bundle _ _ ((S.basic.saturation_iff_bundle h.1).mp h)))

end Motion
end OAI.NumberTheory.Langlands.AddEnv
