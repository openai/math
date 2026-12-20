module

public import OAI.NumberTheory.BSD.C15.Pencil.AlignDefs
public import OAI.NumberTheory.BSD.C15.Pencil.Tensor
public import OAI.NumberTheory.BSD.C15.Pencil.Divisibility
public import OAI.NumberTheory.BSD.C15.Pencil.Section

/-!
# Basic alignment rules

Symmetry and monotonicity, including persistence under shortening. The diagonal
section test implies bracket alignment by algebraic divisibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Bank
open C15.PK

variable {X : Case} {S : ArithSys} {F : Bank X S}
  {s t r : Shape} {i j : Axis} {e : ℚ}
  {U : (F.obj s).DCut} {V : (F.obj t).DCut} {Q : ShaFiniteness.Algebraic X.E}

theorem Aligned.symm [SplitAPI] (ha : F.Aligned s t i j U V e) (h : s.Join t r) :
    F.Aligned t s j i V U e := by
  rw [aligned_iff h.symm.sum, F.rect_comm h.symm]
  exact fun c => (ha.at_join h c).swap

theorem Aligned.mono (ha : F.Aligned s t i j U V e)
    {U' : (F.obj s).DCut} {V' : (F.obj t).DCut} (hu : U' ≤ U) (hv : V' ≤ V) :
    F.Aligned s t i j U' V' e :=
  fun c => (ha c).thin (F.rect_mono _ _ _ hu hv)

theorem Support.mono (hs : F.Support s i U Q e) {U' : (F.obj s).DCut} (hu : U' ≤ U) :
    F.Support s i U' Q e :=
  fun c => (hs c).thin hu

theorem Aligned.of_delta [Weier.Divisibility] (h : s.Join t r)
    (hi : i ∈ s.z) (hj : j ∈ t.z)
    (hk : (F.gen r (F.rect s t r U V)).Kill (FMat.outer (i.row - j.row))
      (rowZ X.E .E (i.row - j.row)) e) :
    F.Aligned s t i j U V e := by
  rw [aligned_iff h.sum]
  intro c
  obtain ⟨g, hg, eq⟩ := c.bracket_div X.E (h.z_left hi) (h.z_right hj)
    (h.left.unif_z.1 hi) (h.right.unif_z.1 hj)
  exact (hk.mul hg).congr (add_sub_cancel ..) eq.symm

section Shorten

variable [SplitAPI] [TestAPI] {w : Width} {f : MarkVal} {u : ℚ}

theorem Aligned.shorten_left (ha : F.Aligned s t i j U V e) (h : s.Join t r)
    {s' : Shape} (hs : s'.Step s (u • w))
    (hf : (sectionsPK X.E s.z none).Sec w f) (hu : 0 ≤ u) :
    F.Aligned s' t i j ((F.actPow s' s f u).dmap U) V e := by
  intro c
  have h' := h.step_left_add hs
  rw [← F.actPow_dmap_rect_left h h' hs hf hu]
  exact (ha.at_join h c).shorten_gen (h.step_left h' hs) (hf.mono h.z_left) hu

theorem Aligned.shorten_right (ha : F.Aligned s t i j U V e) (h : s.Join t r)
    {t' : Shape} (ht : t'.Step t (u • w))
    (hf : (sectionsPK X.E t.z none).Sec w f) (hu : 0 ≤ u) :
    F.Aligned s t' i j U ((F.actPow t' t f u).dmap V) e :=
  ((ha.symm h).shorten_left h.symm ht hf hu).symm (h.symm.step_left_add ht)

omit [SplitAPI] in
theorem Support.shorten (hk : F.Support s i U Q e)
    {s' : Shape} (hs : s'.Step s (u • w))
    (hf : (sectionsPK X.E s.z none).Sec w f) (hu : 0 ≤ u) :
    F.Support s' i ((F.actPow s' s f u).dmap U) Q e :=
  fun c => (hk c).shorten_gen hs hf hu

end Shorten

theorem Aligned.dspec [SplitAPI] [TestAPI] [MarkAPI] [SupOrdAPI]
    (ha : F.Aligned s t i j U V e)
    {P : S.A.Point} {q : Option Nat.Primes} (hp : PlaceOK S P q)
    (hq : ∀ p, q = some p → X.E.Good p)
    (h : s.Join t r) (hi : i ∈ s.z) (hj : j ∈ t.z) (c : Weier) :
    (F.test P q r (F.prect P s t r (P.dspec (F.obj s) U) (P.dspec (F.obj t) V))).Kill
      (c.weight i + c.weight j) (bracket (c.pencil X.E i) (c.pencil X.E j)) e := by
  rw [← F.dspec_rect P h]
  exact (ha.at_join h c).dspec hp h.valid
    ((c.pairPK X.E (h.z_left hi) hq).bracket (c.pairPK X.E (h.z_right hj) hq))

end OAI.NumberTheory.BSD.Mixed.Bank
