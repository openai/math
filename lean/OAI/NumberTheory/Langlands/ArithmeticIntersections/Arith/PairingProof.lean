module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.Sq.SqLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Extending pairings of forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith} {X Y : R.G} {L : Form X} {M : Form Y}

theorem Form.Segment.reframe {q : Sq X Y} (h : L.Segment M q)
    {X' Y' : R.G} {q' : Sq X' Y'} (e : IsoA X X') (d : IsoA Y Y')
    (he : q.Square q' e.hom d.hom) (hi : q'.Square q e.inv d.inv) :
    (L.reframe e).Segment (M.reframe d) q' := by
  apply (L.segment_reframe e).seq_iff.mp
  have hq : (Sq.epi _ e.hom_epic).seq q' = q.seq (Sq.epi _ d.hom_epic) := by
    ext x y
    simp only [Sq.seq_has, Sq.epi_has]
    constructor
    · rintro ⟨_, rfl, hxy⟩
      exact ⟨d.inv y, by simpa using hi hxy, by simp⟩
    · rintro ⟨_,hxy,rfl⟩
      exact ⟨_,rfl,he hxy⟩
  rw [hq]
  exact h.seq (M.segment_reframe d)

namespace Pairing

variable {g : AF R.G S.G} (hg : g.Exact) {P : Pairing R S g} {a b : ℝ}
  {L' : Form (g X)} {M' : Form (g Y)}


theorem sameDegree_iff (P : Pairing R S g) : P.SameDegree ↔ P.Degree 1 0 := by
  unfold SameDegree Degree
  refine forall_congr' fun _ => forall_congr' fun L => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun U => forall_congr' fun hu => ?_
  simp only [zero_mul, one_mul, add_zero, EReal.coe_toReal (L.d_ne_top U) hu]

theorem Degree.ne (hd : P.Degree a b) (hl : P X L L')
    {U : Sb X} (hu : L.d U ≠ ⊥) :
    L'.d (g.sub U) ≠ ⊥ := by
  rw [hd hl U hu]
  exact EReal.coe_ne_bot _

theorem Degree.deg (hd : P.Degree a b) (hl : P X L L') :
    L'.deg = a * L.deg + b * R.rank X := by
  have r : R.rank (⊤ : Sb X).obj = R.rank X := (len R.G).sb_top X
  apply EReal.coe_eq_coe_iff.mp
  simpa [r] using hd hl ⊤ (by simp)

theorem Degree.integral (hd : P.Degree a b) (ha : P.Additive)
    (hl : P X L L') (hm : P Y M M')
    {f} (hf : L.Integral M f) : L'.Integral M' (g.map f) := by
  have he := Form.d_graph_eq.mpr hf
  have h := hd (ha hl hm) f.graph (by simp [he])
  have hr : R.rank f.graph.obj = R.rank X := f.rk_graph
  rw [he, EReal.toReal_coe, hr, ← hd.deg hl] at h
  apply Form.d_graph_eq.mp
  rw [← g.sub_graph]
  rwa [Form.d_reframe, IsoA.pull_eq_push] at h


theorem Degree.unique (hd : P.Degree a b) (ha : P.Additive)
    (hl : P X L L') {L''} (hl' : P X L L'') : L' = L'' := by
  rw [le_antisymm_iff, Form.le_iff, Form.le_iff, ← g.map_aid]
  exact ⟨hd.integral ha hl hl' L.integral_aid, hd.integral ha hl' hl L.integral_aid⟩

include hg

theorem extend_iff :
    P.extend Y M M' ↔ ∃ X L L' q, P X L L' ∧ L.Segment M q ∧ L'.Segment M' (hg.sq q) := by
  constructor
  · rintro ⟨X,L,L',q,q',hl,hs,hs',e⟩
    exact ⟨X,L,L',q,hl,hs,by rwa [Sq.rel_inj.mp ((hg.sq_rel _).trans e)]⟩
  · rintro ⟨X,L,L',q,hl,hs,hs'⟩
    exact ⟨_,_,_,_,_,hl,hs,hs',(hg.sq_rel _).symm⟩

theorem le_extend (hl : P X L L') : P.extend X L L' :=
  (extend_iff hg).mpr ⟨_, _, _, _, hl, L.segment_refl,
    by rw [hg.sq_refl]; exact L'.segment_refl⟩

theorem Additive.extend (ha : P.Additive) : P.extend.Additive := by
  intro _ _ _ _ _ _
  rw [extend_iff hg, extend_iff hg, extend_iff hg]
  rintro ⟨_,_,_,q,hl,hs,hs'⟩ ⟨_,_,_,r,hm,ht,ht'⟩
  exact ⟨_,_,_,_,ha hl hm,hs.bip ht,
    (hs'.bip ht').reframe _ _ (hg.square_sq_prod_inv q r) (hg.square_sq_prod_hom q r)⟩


theorem Monoidal.extend {t} (h : P.Monoidal t) : P.extend.Monoidal t where
  unit := le_extend hg h.unit
  tensor := by
    intro _ _ _ _ _ _
    rw [extend_iff hg, extend_iff hg, extend_iff hg]
    rintro ⟨_,_,_,q,hl,hs,hs'⟩ ⟨_,_,_,r,hm,ht,ht'⟩
    exact ⟨_,_,_,_,h.tensor hl hm,hs.tensor ht, (hs'.tensor ht').reframe _ _
      (hg.square_sq_tensor_hom (F := t.promote.toSTFun) q r)
      (hg.square_sq_tensor_inv (F := t.promote.toSTFun) q r)⟩

theorem Degree.extend_dom (hd : P.Degree a b)
    (hl : P.dom X L) (hs : L.Interval M) : P.extend.dom Y M := by
  obtain ⟨L',hl⟩ := hl
  obtain ⟨q,hs⟩ := hs
  obtain ⟨M',hs'⟩ := L'.exists_segment (hg.sq q)
    (by rw [hg.sq_lo]; exact hd.ne hl hs.lo)
    (by rw [hg.sq_hi]; exact hd.ne hl hs.hi)
  exact ⟨_,(extend_iff hg).mpr ⟨_,_,_,_,hl,hs,hs'⟩⟩

theorem Degree.extend (hd : P.Degree a b) : P.extend.Degree a b := by
  intro Y M M' hm V hv
  obtain ⟨X,L,L',q,hl,hs,hs'⟩ := (extend_iff hg).mp hm
  have h := hd hl (q.pull V) (by rw [hs.d_pull, EReal.add_ne_bot_iff]; exact ⟨hs.lo,hv⟩)
  have hr : R.rank (q.pull V).obj = R.rank V.obj + R.rank q.lo.obj := q.rk_pull V

  rw [hg.sub_sq_pull, hs'.d_pull, hg.sq_lo, hs.d_pull, hr,
    EReal.toReal_add (by simp) hs.lo (by simp) hv, hd hl q.lo hs.lo] at h
  apply ((EReal.addLECancellable_coe (a * (L.d q.lo).toReal + b * R.rank q.lo.obj)).inj_right).mp
  rw [h, ← EReal.coe_add]
  congr 1
  ring

end Pairing

/-- The pairing API. -/
theorem PairingAPI.proved : PairingAPI where
  le_extend _ hg := fun _ _ _ => Pairing.le_extend hg
  extend_additive := fun hg ha => ha.extend hg
  extend_degree := fun hg hd => hd.extend hg
  extend_dom := fun hg hd => fun _ _ _ _ => hd.extend_dom hg
  extend_monoidal := fun hg h => h.extend hg
  sameDegree_iff := Pairing.sameDegree_iff
  integral := fun _ ha hd => fun _ _ _ _ _ _ hl hm _ => hd.integral ha hl hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing

variable {R S : Arith} {g : AF R.G S.G}
    {X Y : R.G} {L : Form X} {M : Form Y}
    {L' : Form (g X)} {M' : Form (g Y)}
    {P : Pairing R S g} {a b : ℝ} (hg : g.Exact)
    {q : Sq X Y}

include hg

theorem extend_segment (h : P.extend X L L')
    (hs : L.Segment M q) (ht : L'.Segment M' (hg.sq q)) :
    P.extend Y M M' := by
  rw [extend_iff hg] at *
  obtain ⟨_,_,_,_,h,hs₀,ht₀⟩ := h
  exact ⟨_,_,_,_,h,hs₀.seq hs,by rw [hg.sq_seq]; exact ht₀.seq ht⟩

theorem Degree.segment (hd : P.Degree a b) (ha : P.Additive)
    (hl : P X L L') (hm : P Y M M') (hs : L.Segment M q) :
    L'.Segment M' (hg.sq q) := by
  obtain ⟨N,ht⟩ := L'.exists_segment (hg.sq q)
    (by rw [hg.sq_lo]; exact hd.ne hl hs.lo)
    (by rw [hg.sq_hi]; exact hd.ne hl hs.hi)
  have h := (extend_iff hg).mpr ⟨_,_,_,_,hl,hs,ht⟩
  rwa [(hd.extend hg).unique (ha.extend hg) h (le_extend hg hm)] at ht

theorem Degree.extend_all (hd : P.Degree a b) (hs : P.Spans)
    (L : Form X) : ∃ L', P.extend X L L' := by
  obtain ⟨_,_,hm,hs⟩ := hs L
  exact hd.extend_dom hg hm hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing
