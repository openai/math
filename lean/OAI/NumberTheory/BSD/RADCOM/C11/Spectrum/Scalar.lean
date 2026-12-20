module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.CutMass
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Scalar degree on flats

We use one scalar coordinate of the mass, given by a definite
lens test. This is itself a degree on the flats. It is nonnegative,
and on a flat interval it gives the corresponding degree for a new
scene after subtracting its value at the lower endpoint.

We normalize with a factor 2 to exploit pencils later.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR C11EC

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB]
variable {S : Shell C} {β : Beta} {I : Type} [Fintype I] [DecidableEq I]
variable {D : Scene S β I}

namespace Scene

variable (l : Lens I) (a : Channel I)

@[expose] public def scalar (D : Scene S β I) (l : Lens I) (a : Channel I) :
    Deg D.W.Lat ℝ where
  Reg x := D.Flat x
  deg x := 2 * l.value (D.mass x) (FreeAbelianGroup.of a)

public theorem Flat.scalar_nonneg [MassTheorem] {x : D.W.Lat} (hx : D.Flat x) :
    0 ≤ (D.scalar l a).deg x := by
  have h := hx.hasMass.isMass
  apply mul_nonneg (by norm_num)
  rw [Lens.value_apply]
  simp only [monoScore_of]
  exact add_nonneg (h.nonneg ..) (mul_nonneg l.pos.le
    (Finset.sum_nonneg fun _ _ => h.nonneg ..))

@[expose] public def signed (a : Channel I) (i : Bool) : MonoWord I :=
  if i then 2 • FreeAbelianGroup.of a else -(2 • FreeAbelianGroup.of a)

public theorem Flat.lens [MassTheorem] {x} (hx : D.Flat x) (B : BiDir) (U V) :
    (D.lens l B.z).deg (D.line (B.pureLine U V)) x = l.value (D.mass x) U := by
  rw [hx.hasMass.lens, hx.test, add_zero]

public theorem Flat.signed_lens [MassTheorem] {x : D.W.Lat} (hx : D.Flat x) (B : BiDir) (i V) :
    (D.lens l B.z).deg (D.line (B.pureLine (signed a i) V)) x =
      Split.sign i * (D.scalar l a).deg x := by
  rw [hx.lens]
  cases i <;> simp [signed, Split.sign, scalar, two_mul]

private theorem pos_realization [MassTheorem] {x : D.W.Lat} (hx : D.Flat x) (B : BiDir) :
    (D.scalar l a).deg x =
      (D.lens l B.z).deg (D.line (B.pureLine (signed a true) 0)) x := by
  rw [hx.signed_lens]
  simp [Split.sign]

/-! ## Interval scene -/

variable [StrongTheory]

private theorem comap_flat (h : D.Centered) {x y} (hx : D.Flat x) (hy : D.Flat y) (le : x ≤ y) :
    (D.sub hy.toInvariant).Flat ((D.W.incl y).comap x) := by
  have g := hy.toInvariant.sub 1 Form.pd_one.nonneg
  have law := D.law 1 Form.pd_one.nonneg
  have r := g.comap law hx.reg
  have e := Arr.map_comap_of_le (show x ≤ (D.W.incl y).im from le.trans_eq (Ob.im_incl hy.le).symm)
  refine (h.sub hy).flat 1 Form.pd_one ⟨r, ?_⟩ ?_
  · refine (D.op.sub_stable_iff hy.stable ((D.W.incl y).comap_le_full _)).mpr ?_
    rw [e]; exact hx.stable
  · refine le_trans ?_ (g.deg_map_mono law (Ob.mono_incl ..) r).le
    rw [e, hx.test]

public theorem Centered.interval [MassTheorem] (h : D.Centered)
    {x y : D.W.Lat} [Fact (x ≤ y)] (hx : D.Flat x) (hy : D.Flat y) :
    ∃ (E : Scene S β I) (e : Set.Icc x y ≃o E.W.Lat),
      E.Centered ∧ (∀ z, len (e z) = len z) ∧
      ((D.scalar l a).interval x y).Same ((E.scalar l a).comap e) := by
  have le : (x : C.Cut) ≤ y := Fact.out (p := x ≤ y)
  let s := D.W.slice x y
  have v : s.Valid := Ob.valid_slice ..
  have lo : s.lo = x := Ob.lo_slice le hy.le
  have hi : s.hi = y := Ob.hi_slice hy.le
  let Y := D.sub hy.toInvariant
  have g := comap_flat h hx hy le
  let E := Y.quot g.toInvariant
  have hE : E.Centered := (h.sub hy).quot g
  let f : E.W.Lat ≃o Set.Icc x y :=
    { toFun z := ⟨⟨s.pull z, v.pull_le _⟩, lo.ge.trans (s.lo_le_pull z), (s.pull_le_hi z).trans hi.le⟩
      invFun z := ⟨s.push z.1.1, v.push_le _⟩
      left_inv z := Subtype.ext (v.push_pull z.2)
      right_inv z := Subtype.ext (Subtype.ext (v.pull_push (lo.symm ▸ z.2.1) (hi.symm ▸ z.2.2)))
      map_rel_iff' {z _} := v.pull_le_pull_iff z.2 }
  refine ⟨E, f.symm, hE, ?_, ?_⟩
  · rintro z
    obtain ⟨z, rfl⟩ := f.surjective z
    rw [f.symm_apply_apply]
    change len z.val = len (s.pull z) - len x.val
    rw [v.len_pull z.2, lo, add_sub_cancel_right]
  have flat (z : E.W.Lat) : D.Flat (s.pull z) ↔ E.Flat z := by
    have k := s.p.comap_le_full z
    rw [v.p.src] at k
    have stable : E.op.Stable z ↔ D.op.Stable (s.pull z) :=
      (Y.op.quot_stable_iff g.stable z.2).trans (D.op.sub_stable_iff hy.stable k)
    have G : (D.test 1 1).Sliced D.base s E.base := ⟨v, Y.base,
      hy.toInvariant.sub _ Form.pd_one.nonneg, g.toInvariant.quot _ Form.pd_one.nonneg⟩
    have law := D.law 1 Form.pd_one.nonneg
    constructor
    · intro b
      have r := (G.pull_iff law z.2).mp b.reg
      refine hE.flat 1 Form.pd_one ⟨r, stable.mpr b.stable⟩ ?_
      change 0 ≤ (D.test 1 1).deg E.base _
      rw [G.deg law r, b.test, lo, hx.test, sub_self]
    · intro b
      refine h.flat 1 Form.pd_one ⟨G.pull law b.reg, stable.mp b.stable⟩ ?_
      rw [G.deg_pull law b.reg, lo, hx.test, zero_add]
      exact (b.test _ _).ge
  constructor
  · intro z
    obtain ⟨z, rfl⟩ := f.surjective z
    change D.Flat (s.pull z) ↔ E.Flat (f.symm (f z))
    rw [f.symm_apply_apply]
    apply flat
  · intro z
    obtain ⟨z, rfl⟩ := f.surjective z
    intro b
    have hz := (flat z).mp b
    let B := BiDir.std
    change (D.scalar l a).deg (f z).val - (D.scalar l a).deg x =
      (E.scalar l a).deg (f.symm (f z))
    rw [f.symm_apply_apply, pos_realization l a hx B, pos_realization l a hz B,
      pos_realization l a (x := (f z).val) b B]
    have G (L) : (D.lens l B.z).Sliced (D.line L) s (E.line L) := ⟨v, Y.line L,
      hy.toInvariant.sub_line _ (l.nonneg β B.z) L, g.toInvariant.quot_line _ (l.nonneg β B.z) L⟩
    have p := (G (B.pureLine (signed a true) 0)).deg (D.law _ (l.nonneg β B.z))
      ((E.reg_line _).mpr hz.reg)
    rw [lo] at p
    exact p.symm

/-! ## Fullness and regularity -/

variable [MassTheorem]

private theorem mono (h : D.Centered)
    {x y : D.W.Lat} (hx : D.Flat x) (hy : D.Flat y) (le : x ≤ y) :
    (D.scalar l a).deg x ≤ (D.scalar l a).deg y := by
  have : Fact (x ≤ y) := ⟨le⟩
  obtain ⟨E,e,_,_,t⟩ := h.interval l a hx hy
  let z : Set.Icc x y := ⟨y,le,le_rfl⟩
  apply sub_nonneg.mp
  change 0 ≤ ((D.scalar l a).interval x y).deg z
  rw [t.eq (x := z) hy]
  exact Flat.scalar_nonneg l a (x := e z) ((t.iff z).mp hy)

omit [StrongTheory] in
private theorem full (h : D.Centered) (f : ℝ → ℝ) (i) (hf : ∀ r, f r = Split.sign i * r) :
    ((D.scalar l a).map f).Full := by
  let B := BiDir.std
  let X := l.test β B.z + l.test β B.w
  let q := probePhase l.x
  let c := D.test q X
  let L := B.pureLine (signed a i) 0
  let F := D.line L
  have ok := D.ok_line L
  have pd := l.pd β B
  have law := D.law q pd.nonneg
  have reg {x : D.W.Lat} (hx : D.Flat x) : c.Reg F x := (D.reg_line _).mpr hx.reg
  have eq {x : D.W.Lat} (hx : D.Flat x) :
      ((D.scalar l a).map f).deg x = c.deg F x := by
    have fst := hx.signed_lens l a B i 0
    have snd := hx.lens l B.swap 0 (signed a i)
    rw [BiDir.swap_pureLine, map_zero] at snd
    change f _ = (D.test q (l.test β B.z + l.test β B.w)).deg F x
    rw [hf, Chart.deg_test, Form.dot_comm, map_add, Form.dot_comm _ (l.test β B.z),
      Form.dot_comm _ (l.test β B.w)]
    change _ = (D.lens l B.z).deg (D.line (B.pureLine (signed a i) 0)) x +
      (D.lens l B.swap.z).deg (D.line (B.pureLine (signed a i) 0)) x
    rw [fst, snd, add_zero]
  refine
    { bot := D.flat_bot
      top := h.full
      sup := fun hx hy => h.sup hx hy
      inf := fun hx hy => h.inf hx hy
      deg_bot := (eq (x := ⊥) D.flat_bot).trans (law.deg_bot ok)
      supermod := ?_
      closed := ?_
      bdd := ?_ }
  · intro x y hx hy
    rw [eq hx, eq hy, eq (x := x ⊓ y) (h.inf hx hy), eq (x := x ⊔ y) (h.sup hx hy)]
    exact law.supermod (reg hx) (reg hy)
  · have val : Continuous (fun p : D.W.Lat × ℝ => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    refine Eq.mp (congrArg IsClosed ?_) ((h.closed.preimage val).inter
      (((D.setup q).closed pd ok).closed.preimage (val.prodMk continuous_snd)))
    ext ⟨x,t⟩
    change D.Flat x.val ∧ (c.Reg F x.val ∧ t ≤ c.deg F x.val) ↔
      D.Flat x.val ∧ t ≤ ((D.scalar l a).map f).deg x
    exact ⟨fun ⟨hx,_,le⟩ => ⟨hx, le.trans_eq (eq hx).symm⟩,
      fun ⟨hx,le⟩ => ⟨hx,reg hx,le.trans_eq (eq hx)⟩⟩
  · obtain ⟨u,hu⟩ := (D.setup q).bdd pd.nonneg ok
    exact ⟨u, fun _ hx => (eq hx).trans_le (hu _ (reg hx))⟩

public theorem Centered.scalar_regular (h : D.Centered) :
    Split.Regular (D.scalar l a) := by
  have pos : (D.scalar l a).Full :=
    Scene.full l a h id true (by simp [Split.sign])
  have neg := Scene.full l a h (-·) false (by simp [Split.sign])
  refine ⟨pos, mono l a h, neg, h.closed.preimage continuous_subtype_val, ?_⟩
  let s := {x | (D.scalar l a).Reg x}
  have c (t : ℝ) : Continuous (fun x : s => (x.val, t)) :=
    continuous_subtype_val.prodMk continuous_const
  rw [continuousOn_iff_continuous_domRestrict, OrderTopology.continuous_iff]
  intro t
  constructor
  · rw [← isClosed_compl_iff]
    refine Eq.mp (congrArg IsClosed ?_) (neg.closed.preimage (c (-t)))
    ext x
    change x.val ∈ s ∧ -t ≤ -(D.scalar l a).deg x.val ↔ ¬ t < (D.scalar l a).deg x.val
    rw [neg_le_neg_iff, not_lt, and_iff_right x.property]
  · rw [← isClosed_compl_iff]
    refine Eq.mp (congrArg IsClosed ?_) (pos.closed.preimage (c t))
    ext x
    change x.val ∈ s ∧ t ≤ (D.scalar l a).deg x.val ↔ ¬ (D.scalar l a).deg x.val < t
    rw [not_lt, and_iff_right x.property]

end Scene
end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
