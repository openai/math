module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMore
import OAI.NumberTheory.Langlands.BundleSize

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TagGrid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
public import OAI.NumberTheory.Langlands.TFun.TIso
import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ProtoSaturation

/-!
# A wide ultralimit by relaxed degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


theorem Form.Segment.compareIso {T : Arith} {P Q S : T.G} {X : Form P}
    {Y : Form Q} {Z : Form S} {p : Sq P Q} {q : Sq P S}
    (h : X.Segment Y p) (g : X.Segment Z q) (l : p.lo = q.lo) (r : p.hi = q.hi) :
    ∃ e : IsoA Q S, Y.reframe e = Z := by
  have h₁ : p.Carries q (aid P) := ⟨by simp [l],by simp [r]⟩
  have h₂ : q.Carries p (aid P) := ⟨by simp [l],by simp [r]⟩
  let e : IsoA Q S := ⟨h₁.map,h₂.map,
    p.square_aid.unique (by simpa using h₁.square.seq h₂.square) |>.symm,
    q.square_aid.unique (by simpa using h₂.square.seq h₁.square) |>.symm⟩
  refine ⟨e,(Form.reframe_eq_iff ..).mpr ?_⟩
  exact ⟨h.descend g h₁.square X.integral_aid,g.descend h h₂.square X.integral_aid⟩

namespace Found

open FSeed

variable [U.CI] [∀ i, Coherent (R i)] {D : Found U R} {c : UIClosed U R}
    (E : Envelope (D.data c).proto) {P Q S : D.gen.G}
    {x : Tag (D.F c) P} {y : Tag (D.F c) Q} {z : Tag (D.F c) S}

theorem degree (x : Tag (D.F c) P) (u) : (E.form x).d u = x.d u := E.d_eq x u

theorem segment_left (k : Tag.Chain x y z) :
    (E.form y).Segment (E.form x) (.mono _ k.short.monic) := by
  rw [Form.segment_iff_sat, ProtoAdd.sat_mono]
  constructor
  · rw [Form.intg]
    exact Data.integral E x y k.l
  · change (E.form x).d ⊤ = (E.form y).d _ + (E.form x).d _
    rw [degree, degree, degree, k.short.monic.ker, x.bot, add_zero,
      k.d_range, x.coe_total]

theorem segment_right (k : Tag.Chain x y z) :
    (E.form y).Segment (E.form z) (.epi _ k.short.epic) := by
  rw [Form.segment_iff_sat, ProtoAdd.sat_epi]
  constructor
  · rw [Form.intg]
    exact Data.integral E y z k.r
  · change (E.form y).d ⊤ = (E.form z).d _ + (E.form y).d _
    rw [degree, degree, degree, k.short.epic.range, ← k.short.exact.range, k.d_range,
      x.coe_total, add_comm, ← k.d_pull]
    simp

theorem surj (Y : Form (R := E.R) Q) : ∃ x, E.form x = Y := by
  obtain ⟨P,x,q,h⟩ := E.interval Y
  change Tag (D.F c) P at x
  obtain ⟨_,_,z,_,k,r⟩ := x.exists_chain (by rw [← degree E]; exact h.hi)
  have f : k.left.push (k.left.pull q.lo) = q.lo := by
    rw [Mor.push_pull,r,inf_eq_left.mpr q.lo_le_hi]
  obtain ⟨_,S,_,w,m,l⟩ := z.exists_chain (p := k.left.pull q.lo)
    (by rw [← k.d_push, f, ← degree E]; exact h.lo)

  obtain ⟨e,he⟩ := ((segment_left E k).seq (segment_right E m)).compareIso h
    (by rw [Sq.seq_lo, Sq.epi_lo, Sq.mono_pull, ← m.short.exact.range, l, f])
    (by simp [Sq.seq_hi,Sq.epi_hi,Sq.mono_hi,r])
  let w' : Tag (D.F c) Q := ⟨w.src,w.iso.trans e⟩
  refine ⟨w', ?_⟩
  obtain ⟨b⟩ := Data.exists_realization E
  rw [← b.tag_eq w', ← he, ← b.tag_eq w, ← Form.reframe_trans, IsoA.trans_assoc]

theorem bundleD (A : E.R.Bundle) :
    ∃ x : Tag (D.F c) A.gen, A.d = x.d := by
  obtain ⟨x,h⟩ := surj E A.form
  refine ⟨x,funext fun u => ?_⟩
  rw [← degree E,h,Bundle.d_form]

theorem coherent : Coherent E.R where
  complete := D.complete.complete
  bounded A := by
    obtain ⟨x,h⟩ := bundleD E A
    rw [h]; exact x.bound
  usc A := by
    obtain ⟨x,h⟩ := bundleD E A
    rw [h]; exact x.usc

private theorem bundleIso {T : Arith} (A B : T.Bundle)
    {e} (h : A.form.reframe e = B.form) :
    Nonempty (IsoA A.obj B.obj) := by
  rw [Form.reframe_eq_iff,Bundle.integral_form,Bundle.integral_form] at h
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := h
  exact ⟨⟨f,g,A.map_injective A (by rw [A.map_seq B,hf,hg]; simp),
    B.map_injective B (by rw [B.map_seq A,hg,hf]; simp)⟩⟩

variable {E} (r : Data.Realization E)

theorem cover : r.b.toAF.EssSurj := by
  intro A
  obtain ⟨x,h⟩ := surj E A.form
  obtain ⟨e⟩ := bundleIso _ _ ((r.tag_eq x).trans h)
  exact ⟨_,⟨isoObj e⟩⟩


@[instance_reducible]
def limData : ALimData U R (Map.id E.R) where
  closed := c
  g := D.q
  b := r.b
  fiber := (TFun.TIso.seqId _).trans r.fiber

variable {A : ∀ i, (R i).Bundle} (u : UI U A)

theorem wideCut (X) :
    (limData r).wideCut u X = (r.fiber.app (UISeq.of _ u)).hom.pull
      ((Tag.atSrc (D.F c) (UISeq.of _ u)).atCut X) := by
  erw [Tag.atCut_eq]
  change _ = (r.fiber.app (UISeq.of _ u)).hom.pull (D.q.atSub (.refl _) _)
  erw [AF.atSub_refl]
  unfold ALimData.wideCut
  change (aid _ ≫ₐ (r.fiber.app (UISeq.of _ u)).hom).pull _ = _
  rw [Mor.aid_seq]
  rfl

theorem deg : Tendsto (fun i => (A i).deg) U.f (𝓝 ((limData r).bundle u).deg) := by
  have e : ((limData r).bundle u).deg = (Tag.atSrc (D.F c) (UISeq.of _ u)).total := by
    rw [← EReal.coe_eq_coe_iff,Tag.coe_total,← Bundle.d_top]
    have h := r.d (UISeq.of _ u) ⊤
    rw [Mor.pull_top] at h
    exact h
  rw [e]; exact Tag.tendsto_deg _

private theorem dId {T : Arith} (A : T.Bundle) (X : A.Cut) :
    ((Map.id T).bundle A).d X = A.d X :=
  congrArg (fun i => (Bundle.mk A.obj A.gen i A.isBundle).d X) (Map.id_bundle_iso A)

theorem upper (X) : (limData r).Upper u X := by
  intro _ h
  rw [dId]
  change _ ≤ (r.b (UISeq.of _ u)).d _
  rw [wideCut,r.d]
  exact Tag.le _ h

theorem lower (Y) : (limData r).Lower u Y := by
  let b := UISeq.of c u
  let e := r.fiber.app b
  obtain ⟨X,h,t⟩ := (Tag.atSrc (D.F c) b).lower (e.hom.push Y)
  refine ⟨X, ?_, ?_⟩
  · erw [wideCut, h]
    exact e.hom_monic.pull_push Y
  · rw [dId, ← e.hom_monic.pull_push Y]
    change Tendsto _ _ (𝓝 ((r.b b).d _))
    rw [r.d]
    exact t

theorem exists_lim (E : Envelope (D.data c).proto) :
    Nonempty (ALim U R (Map.id E.R)) := by
  obtain ⟨r⟩ := Data.exists_realization E
  have := coherent E
  exact ⟨{
    toALimData := limData r
    reg_src i := reg_of_coherent _
    reg := reg_of_coherent _
    reg_wide := reg_of_coherent _
    exact := D.exact
    rank := D.rank
    eso := D.eso
    cuts := D.cuts
    strong := Map.id_strong _
    same := AF.IsEquiv.id _
    deg := deg r
    upper := upper r
    lower := lower r
    cover := cover r
  }⟩

open Cardinal

theorem powSize (U : UFrame I) {κ} (hi : ℵ₀ ≤ κ) : ℵ₀ ≤ κ ^ #I := by
  have : Nonempty I := U.f.nonempty_of_neBot
  exact hi.trans (Cardinal.self_le_power _ (Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero I)))

variable (D) (c) [EnvelopeAPI]

include D c in
theorem wide :
    ∃ (L : Arith) (_ : ALim U R (Map.id L)),
      ∀ κ, ℵ₀ ≤ κ → (∀ i, (R i).SizeLE κ) → L.SizeLE (κ ^ #I) := by
  obtain ⟨e,he⟩ := EnvelopeAPI.exists_envelope (D.data c).proto
  obtain ⟨l⟩ := exists_lim e
  refine ⟨_,l,fun κ hi h => ⟨he _ (powSize U hi) (D.size κ hi h) ?_, D.size κ hi h⟩⟩
  have h₀ : #(UISeq c) ≤ κ ^ #I := (mk_le_of_injective Subtype.val_injective).trans
    (smallPi fun i => ((h i).bdl hi).obj)
  intro X
  let f (p : Σ b, IsoA (D.F c b) X) : Tag (D.F c) X := ⟨p.1,p.2⟩
  refine le_trans (mk_le_of_surjective (f := f) ?_)
    (smallSigma (powSize U hi) h₀ (fun _ => smallIso (D.size κ hi h) _ X))
  exact fun x => ⟨⟨x.src,x.iso⟩,rfl⟩

end Found
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
