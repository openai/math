module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Palette
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormSlice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Old decks: Split

Part of P1 realization:F:comparison.

Tuned palettes transported across isomorphism or assembled along
a split direct sum. Each operation is mirrored on decks, lattices,
and the solar specialization. Hence it suffices to construct
palettes on scalar shifts of zero (carry an extra shift through
the induction on split flags).
-/

@[expose] public section

noncomputable section

/-! ## Sums and isomorphisms of palettes -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

section
variable {R : Arith} {A D : R.Bundle} {v : R.Place}
    {x : v.Lat A} {y : v.Lat D} {z : ℝ}

abbrev Palette.sum (d e : Palette R) : Palette R where
  I := d.I ⊕ e.I
  P := Sum.elim d.P e.P
  score := Sum.elim d.score e.score
  good := by rintro (i|j); exact d.good i; exact e.good j

lemma Palette.Trust.sum {d e : Palette R} (h : d.Trust A) (k : e.Trust D) :
    (d.sum e).Trust (A.bip D) := by
  let := Fintype.ofFinite d.I
  let := Fintype.ofFinite e.I
  change (∑ᶠ i : d.I ⊕ e.I, (d.sum e |>.P i).rank) = R.rank (bip A.gen D.gen)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype, R.rank_bip]
  exact congrArg₂ _ h k

lemma Palette.Trust.act {d : Palette R} (h : d.Trust A) (e : IsoA A.inB D.inB) :
    d.Trust D :=
  Eq.trans h (R.rank_iso (R.gen.iso e))

namespace Inks

abbrev act (d : Inks A) (e : IsoA A.inB D.inB) : Inks D :=
  ⟨d.toPalette, fun i => d.leg i ≫ₐ e.hom⟩

lemma Print.act {d : Inks A} (h : d.Print z x) (e : IsoA A.inB D.inB) :
    (d.act e).Print z (Place.Lat.act e x) := by
  let g := R.gen.iso e
  have key (i : d.I) {X} (f : Mor D.gen X) :
      R.gen.map ((d.act e).leg i) ≫ₐ f = R.gen.map (d.leg i) ≫ₐ g.hom ≫ₐ f := by
    simp [Inks.act, g]
  constructor
  · intro X f hf
    apply g.hom_epic.cancel.mp
    erw [Mor.seq_zero]
    exact h.joint _ (fun i => (key i f).symm.trans (hf i))
  · intro X N f
    refine ((x.form.isQuot_reframe g).test N f).trans ((h.test _ _).trans ?_)
    refine forall_congr' fun i => ?_
    erw [key]

abbrev sum (d : Inks A) (e : Inks D) : Inks (A.bip D) where
  toPalette := d.toPalette.sum e.toPalette
  leg := Sum.rec (fun i => d.leg i ≫ₐ bip.inl)
    (fun i => e.leg i ≫ₐ bip.inr)

lemma Print.sum {d : Inks A} {e : Inks D} (h : d.Print z x) (k : e.Print z y) :
    (d.sum e).Print z (x.bip y) := by
  have left (i : d.I) {X} (f : Mor (bip A.gen D.gen) X) :
      R.gen.map ((d.sum e).leg (.inl i)) ≫ₐ f =
        R.gen.map (d.leg i) ≫ₐ bip.inl ≫ₐ f := by
    change (d.P i).map (A.bip D) ((d.leg i) ≫ₐ bip.inl) ≫ₐ f = _
    erw [Bundle.map_seq _ A _, Bundle.map_inl, Mor.seq_assoc]
    rfl
  have right (i : e.I) {X} (f : Mor (bip A.gen D.gen) X) :
      R.gen.map ((d.sum e).leg (.inr i)) ≫ₐ f =
        R.gen.map (e.leg i) ≫ₐ bip.inr ≫ₐ f := by
    change (e.P i).map (A.bip D) ((e.leg i) ≫ₐ bip.inr) ≫ₐ f = _
    erw [Bundle.map_seq _ D _, Bundle.map_inr, Mor.seq_assoc]
    rfl
  constructor
  · intro X f hf
    apply bip.ext_out (X := A.gen) (Y := D.gen)
    · erw [Mor.seq_zero]
      exact h.joint _ fun i => (left i f).symm.trans (hf _)
    · erw [Mor.seq_zero]
      exact k.joint _ fun i => (right i f).symm.trans (hf _)
  · intro X N f
    refine (Form.integral_from_bip_iff x.form y.form N f).trans
      ((and_congr (h.test _ _) (k.test _ _)).trans ?_)
    refine Iff.trans ?_ (Sum.forall).symm
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · erw [left]; rfl
    · erw [right]; rfl

end Inks

namespace Dyes

abbrev act (d : Dyes A) (e : IsoA A.inB D.inB) : Dyes D :=
  ⟨d.toPalette, fun i => e.inv ≫ₐ d.leg i⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Print.act {d : Dyes A} (h : d.Print z x) (e : IsoA A.inB D.inB) :
    (d.act e).Print z (Place.Lat.act e x) := by
  let g := R.gen.iso e
  have key (i : d.I) {X} (f : Mor X D.gen) :
      f ≫ₐ R.gen.map ((d.act e).leg i) = (f ≫ₐ g.inv) ≫ₐ R.gen.map (d.leg i) := by
    simp [Dyes.act, g]
  constructor
  · intro X f hf
    apply g.inv_monic.cancel.mp
    erw [Mor.zero_seq]
    exact h.joint _ (fun i => (key i f).symm.trans (hf i))
  · intro X N f
    refine ((x.form.isSub_reframe g).test N f).trans ((h.test _ _).trans ?_)
    refine forall_congr' fun i => ?_
    erw [key]

abbrev sum (d : Dyes A) (e : Dyes D) : Dyes (A.bip D) where
  toPalette := d.toPalette.sum e.toPalette
  leg := Sum.rec (fun i => bip.fst ≫ₐ d.leg i)
    (fun i => bip.snd ≫ₐ e.leg i)

lemma Print.sum {d : Dyes A} {e : Dyes D} (h : d.Print z x) (k : e.Print z y) :
    (d.sum e).Print z (x.bip y) := by
  have left (i : d.I) {X} (f : Mor X (bip A.gen D.gen)) :
      f ≫ₐ R.gen.map ((d.sum e).leg (.inl i)) =
        (f ≫ₐ bip.fst) ≫ₐ R.gen.map (d.leg i) := by
    change f ≫ₐ (A.bip D).map (d.P i) (bip.fst ≫ₐ d.leg i) = _
    erw [Bundle.map_seq _ A _, Bundle.map_fst, Mor.seq_assoc]
    rfl
  have right (i : e.I) {X} (f : Mor X (bip A.gen D.gen)) :
      f ≫ₐ R.gen.map ((d.sum e).leg (.inr i)) =
        (f ≫ₐ bip.snd) ≫ₐ R.gen.map (e.leg i) := by
    change f ≫ₐ (A.bip D).map (e.P i) (bip.snd ≫ₐ e.leg i) = _
    erw [Bundle.map_seq _ D _, Bundle.map_snd, Mor.seq_assoc]
    rfl
  constructor
  · intro X f hf
    apply bip.ext_in (X := A.gen) (Y := D.gen)
    · erw [Mor.zero_seq]
      exact h.joint _ fun i => (left i f).symm.trans (hf _)
    · erw [Mor.zero_seq]
      exact k.joint _ fun i => (right i f).symm.trans (hf _)
  · intro X N f
    refine (Form.integral_to_bip_iff x.form y.form N f).trans
      ((and_congr (h.test _ _) (k.test _ _)).trans ?_)
    refine Iff.trans ?_ (Sum.forall).symm
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · erw [left]; rfl
    · erw [right]; rfl

end Dyes

private lemma pre {X Y W Z : R.B} (f : Mor X Y) {g : Mor Y Z} {p : Mor Y W} {q : Mor W Z}
    (e : g = p ≫ₐ q) : f ≫ₐ g = (f ≫ₐ p) ≫ₐ q := by rw [e, Mor.seq_assoc]
private lemma post {X Y W Z : R.B} (f : Mor Y Z) {g : Mor X Y} {p : Mor X W} {q : Mor W Y}
    (e : g = p ≫ₐ q) : g ≫ₐ f = p ≫ₐ q ≫ₐ f := by rw [e, Mor.seq_assoc]
end

variable {B : Base} {A D : B.R.Bundle}

abbrev Stereo.sum (s : Stereo A) (t : Stereo D) : Stereo (A.bip D) where
  bass p z := (s.bass p z).bip (t.bass p z)
  plain p z := (s.plain p z).bip (t.plain p z)

abbrev Stereo.act (s : Stereo A) (e : IsoA A.inB D.inB) : Stereo D where
  bass p z := Place.Lat.act e (s.bass p z)
  plain p z := Place.Lat.act e (s.plain p z)

variable [Coherent B.R] {s : Stereo A} {t : Stereo D} {Z : ℝ}

namespace Inks
variable {d d' : Inks A}

lemma Tuned.act (h : d.Tuned d' Z s) (e : IsoA A.inB D.inB) :
    (d.act e).Tuned (d'.act e) Z (s.act e) := by
  refine ⟨?_, fun p z hz => (h.bass p hz).act e,
    fun p z hz => (h.plain p hz).act e, h.trust.act e⟩
  intro i
  obtain ⟨j, f, m, n⟩ := h.factor i
  exact ⟨j, f, post e.hom m, n⟩

lemma Tuned.sum {e e' : Inks D} (h : d.Tuned d' Z s) (k : e.Tuned e' Z t) :
    (d.sum e).Tuned (d'.sum e') Z (s.sum t) := by
  refine ⟨?_, fun p z hz => (h.bass p hz).sum (k.bass p hz),
    fun p z hz => (h.plain p hz).sum (k.plain p hz), h.trust.sum k.trust⟩
  rintro (i|i)
  · obtain ⟨j, f, m, n⟩ := h.factor i
    exact ⟨.inl j, f, post (bip.inl (Y := D.inB)) m, n⟩
  · obtain ⟨j, f, m, n⟩ := k.factor i
    exact ⟨.inr j, f, post (bip.inr (X := A.inB)) m, n⟩

end Inks

namespace Dyes
variable {d d' : Dyes A}

lemma Tuned.act (h : d.Tuned d' Z s) (e : IsoA A.inB D.inB) :
    (d.act e).Tuned (d'.act e) Z (s.act e) := by
  refine ⟨?_, fun p z hz => (h.bass p hz).act e,
    fun p z hz => (h.plain p hz).act e, h.trust.act e⟩
  intro i
  obtain ⟨j, f, m, n⟩ := h.factor i
  exact ⟨j, f, pre e.inv m, n⟩

lemma Tuned.sum {e e' : Dyes D} (h : d.Tuned d' Z s) (k : e.Tuned e' Z t) :
    (d.sum e).Tuned (d'.sum e') Z (s.sum t) := by
  refine ⟨?_, fun p z hz => (h.bass p hz).sum (k.bass p hz),
    fun p z hz => (h.plain p hz).sum (k.plain p hz), h.trust.sum k.trust⟩
  rintro (i|i)
  · obtain ⟨j, f, m, n⟩ := h.factor i
    exact ⟨.inl j, f, pre (bip.fst (Y := D.inB)) m, n⟩
  · obtain ⟨j, f, m, n⟩ := k.factor i
    exact ⟨.inr j, f, pre (bip.snd (X := A.inB)) m, n⟩

end Dyes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

/-! ## Reduction of palette construction to scalar flag -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

variable {B : Base}
    [Full B.R] [B.R.BsClosed] [LMS.CompletionTheory.{0}]
    {σ : ∀ p, Specialization (B.prime p)} [∀ p, (σ p).Good]
    {Z ε : ℝ}
    {A D : Row B.R.Bs}

variable {f : B.R.generic A.asB} {g : B.R.generic D.asB}
    {s : Stereo A.asB.bdl} {t : Stereo D.asB.bdl}

private lemma Hits.act (h : Hits σ s Z ε f) (i : A.Iso D) :
    Hits σ (A := D) (s.act (B.R.bs.inclR.rowIso i).toIsoA) Z ε
      (B.R.generic.act (B.R.bs.inclR.rowIso i) f) := by
  let e : A.asB.Iso D.asB := B.R.bs.inclR.rowIso i
  have hn : B.R.generic.act e (B.R.hnFlag A) = B.R.hnFlag D :=
    B.R.hnSection.act i
  have corr : corrected (A := D) Z (B.R.generic.act e f) =
      B.R.generic.act e (corrected (A := A) Z f) := by
    simp only [corrected, coneAdd, LMS.act_dilate, LMS.act_interp, hn]
  constructor
  · intro p z hz
    dsimp only [Stereo.act]
    rw [← Place.Lat.act_pt _ e, h.plain _ hz, ← LMS.act_dilate, LMS.Solar.map_act]
  · intro p z hz
    dsimp only [Stereo.act]
    rw [corr, ← LMS.act_dilate, LMS.Solar.map_act,
      ← Place.Lat.act_pt _ e, ← LMS.act_shift, ← LMS.act_shift]
    obtain ⟨l, u⟩ := h.bass p hz
    exact ⟨LMS.act_mono _ e l, LMS.act_mono _ e u⟩

private lemma Hits.sum (h : Hits σ s Z ε f) (k : Hits σ t Z ε g) (i : A.Same D) :
    Hits σ (A := i.sum) (s.sum t) Z ε
      (B.R.generic.sum (B.R.bs.inclR.same i) f g) := by
  let j : A.asB.Same D.asB := B.R.bs.inclR.same i
  have hn : B.R.hnFlag i.sum =
      B.R.generic.sum j (B.R.hnFlag A) (B.R.hnFlag D) := by
    have eq := B.R.hnSection.sum i
    rw [LMS.pull_sum, FullSub.inclR_sumIso, LMS.act_refl] at eq
    exact eq
  have corr : corrected (A := i.sum) Z (B.R.generic.sum j f g) =
      B.R.generic.sum j (corrected (A := A) Z f) (corrected (A := D) Z g) := by
    simp only [corrected, coneAdd, LMS.sum_dilate, LMS.sum_interp, hn]
  constructor
  · intro p z hz
    dsimp only [Stereo.sum]
    rw [← Place.Lat.sum_pt _ _ j, h.plain _ hz, k.plain _ hz,
      ← LMS.sum_dilate, LMS.Solar.map_sum]
  · intro p z hz
    dsimp only [Stereo.sum]
    rw [corr, ← LMS.sum_dilate, LMS.Solar.map_sum,
      ← Place.Lat.sum_pt _ _ j, ← LMS.sum_shift, ← LMS.sum_shift]
    obtain ⟨l, u⟩ := h.bass p hz
    obtain ⟨l', u'⟩ := k.bass p hz
    exact ⟨LMS.sum_mono _ j l l', LMS.sum_mono _ j u u'⟩

variable (σ Z ε) in
def Filled (f : B.R.generic A.asB) : Prop :=
  (∃ s : Stereo A.asB.bdl, Hits σ s Z ε f ∧ ∃ d d' : Inks A.asB.bdl, d.Tuned d' Z s) ∧
  (∃ s : Stereo A.asB.bdl, Hits σ s Z ε f ∧ ∃ d d' : Dyes A.asB.bdl, d.Tuned d' Z s)

namespace Filled

private lemma act (h : Filled σ Z ε f) (i : A.Iso D) :
    Filled σ Z ε (A := D) (B.R.generic.act (B.R.bs.inclR.rowIso i) f) := by
  obtain ⟨⟨_, p, _, _, m⟩, ⟨_, q, _, _, n⟩⟩ := h
  exact ⟨⟨_, p.act i, _, _, m.act _⟩, ⟨_, q.act i, _, _, n.act _⟩⟩

private lemma sum (h : Filled σ Z ε f) (k : Filled σ Z ε g) (i : A.Same D) :
    Filled σ Z ε (A := i.sum) (B.R.generic.sum (B.R.bs.inclR.same i) f g) := by
  obtain ⟨⟨_, p, _, _, m⟩, ⟨_, q, _, _, n⟩⟩ := h
  obtain ⟨⟨_, p', _, _, m'⟩, ⟨_, q', _, _, n'⟩⟩ := k
  exact ⟨⟨_, p.sum p' i, _, _, m.sum m'⟩, ⟨_, q.sum q' i, _, _, n.sum n'⟩⟩

theorem split
    (atom : ∀ (A : Row B.R.Bs) (s : ℝ), Filled σ Z ε (A := A) (shift 0 s))
    {x : (B.R.generic.pull B.R.bs.inclR) A}
    (h : (B.R.generic.pull B.R.bs.inclR).Split x) :
    Filled σ Z ε (A := A) x := by
  suffices ∀ s, Filled σ Z ε (A := A) (shift x s) by simpa using this 0
  induction h with
  | zero => exact atom _
  | shift _ _ ih =>
      intro s
      rw [shift_shift]
      exact ih _
  | act _ i ih =>
      intro s
      rw [← LMS.act_shift, LMS.pull_act]
      exact (ih s).act i
  | sum _ _ i ih k =>
      intro s
      rw [← LMS.sum_shift, LMS.pull_sum, FullSub.inclR_sumIso, LMS.act_refl]
      exact (ih s).sum (k s) i

end Filled
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
