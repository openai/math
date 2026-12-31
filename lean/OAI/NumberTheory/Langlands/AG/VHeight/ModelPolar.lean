module

public import OAI.NumberTheory.Langlands.AG.ModelLift
import OAI.NumberTheory.Langlands.AG.ByList
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Bears
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Polarized heights descend as verdant -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

namespace VHeight

variable {k : Type} [Field k] {Y : Space k}

section Affine

variable {R : CommAlgCat.{0} k} {G : GD (Spec R)} {t : Parameter G} {f : Y ⟶ Spec R}
variable {ι : Type} [Finite ι]

/-- Coordinates of sections in the generic frame, after clearing denominators. -/
private lemma coordinates (hi : IsoAbove f t.genSet) (L : VLine (t.over f))
    (s : ι → L.Sec) :
    ∃ (m : ℕ) (g : ι → (unit (Spec R)).Sec), ∀ i {A} (y : Y A)
      (hy : IsUnit (t.val (f.app y))),
      t.val (f.app y) ^ m • (s i).eval y =
        ((g i).eval (f.app y) : A) • (L.frame y hy).vec := by
  let b := t.val (𝟙 R)
  let j := toAway b
  have tb {A} (x : (Spec R) A) : x.hom b = t.val x := t.map x _
  have generic {A} (x : (Spec R) A) (hx : IsUnit (t.val x)) (p) : point x p ∈ t.genSet := by
    rw [Parameter.genSet, Set.mem_compl_iff, t.point_zeroSet]
    exact fun e => p.isPrime.1 (p.asIdeal.eq_top_of_isUnit_mem e hx)
  have hj : IsUnit (t.val j) := by erw [← tb]; exact isUnit_toAway b
  obtain ⟨z, ez, -⟩ := hi j (generic _ hj)
  let d := L.frame z (show IsUnit (t.val (f.app z)) from by rwa [ez])
  let c (i) := d.coeff ((s i).eval z)
  obtain ⟨⟨_, m, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers b) c
  choose a ea using h
  let g (i : ι) : (unit (Spec R)).Sec := ⟨fun x => x.hom (a i), by rintro A B x _ φ rfl; rfl⟩
  refine ⟨m, g, ?_⟩
  intro i A y hy
  obtain ⟨φ, e⟩ := exists_liftAway b (f.app y) (show IsUnit ((f.app y).hom b) from (tb _).symm ▸ hy)
  have ey : Y.map φ z = y :=
    (hi _ (generic _ hy)).unique (by rw [f.naturality, ez]; exact e) rfl
  have co : j.hom (b^m) • (s i).eval z = j.hom (a i) • d.vec := by
    apply d.coeff_injective
    rw [d.coeff_smul, d.coeff_smul, d.coeff_vec, mul_one]
    simpa only [Algebra.smul_def] using! (ea i).symm
  have eφ (r) : φ (j.hom r) = (f.app y).hom r := congrArg (fun x => x.hom r) e
  have cg := congrArg (L.line.val.sheaf.map φ ey) co
  unfold d at cg
  erw [QC.map_smul', QC.map_smul', (s i).naturality, L.map φ ey _ hy, eφ, eφ, map_pow, tb] at cg
  exact cg

omit [Finite ι] in
private lemma min_co (A : ValEnv k) (g c : ι → A.R) (u : A.K) (hu : u ≠ 0)
    (m : ℕ) (d : A.K) (hd : d ≠ 0) (v : ℝ) (e : A.val d = -v)
    (co : ∀ i, u^m * A.ι (c i) = A.ι (g i) * d)
    (h : ∃ i, IsUnit (c i)) :
    MinVal A g (v + m • A.val u) := by
  have hp := pow_ne_zero m hu
  have eq (i) (hi : g i ≠ 0) : A.ι (c i) ≠ 0 ∧
      A.val (A.ι (g i)) = v + m • A.val u + A.val (A.ι (c i)) := by
    have hg := A.ι_eq_zero.not.mpr hi
    have hc := (mul_ne_zero_iff.mp ((co i).symm ▸ mul_ne_zero hg hd :
      u^m * A.ι (c i) ≠ 0)).2
    refine ⟨hc, ?_⟩
    have ev := congrArg A.val (co i)
    rw [A.val_mul hp hc, A.val_mul hg hd, ValEnv.Calibrate.pow A hu, e] at ev
    rw [add_assoc, ev]
    abel
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [(eq i hi).2]
    exact le_add_of_nonneg_right (A.val_nonneg (eq i hi).1)
  · obtain ⟨i, hi⟩ := h
    have ne : A.ι (g i) * d ≠ 0 := (co i) ▸ mul_ne_zero hp (A.ι_eq_zero.not.mpr hi.ne_zero)
    have hg := A.ι_eq_zero.not.mp (mul_ne_zero_iff.mp ne).1
    exact ⟨i, hg, by rw [(eq i hg).2, A.val_isUnit hi, add_zero]⟩

private lemma listed {h : VHeight t}
    (hi : IsoAbove f t.genSet) (tr : t.Transport f)
    (L : VLine (t.over f)) (s : ι → L.Sec) (hs : Generates s)
    (n : ℕ) (hn : 0 < n)
    (e : ofDiv (t.over f) L.div = -(n • h.over f)) :
    h.Listed := by
  obtain ⟨m, g, co⟩ := coordinates hi L s
  refine ⟨n, m, hn, ι, inferInstance, g, fun A x hx => ?_⟩
  obtain ⟨y, rfl, -⟩ := tr A x hx
  obtain ⟨b⟩ := Line.Frame.nonempty L.line.val y
  let z := Y.map A.ι y
  have hz : IsUnit (t.val (f.app z)) := (t.over f).unit A rfl hx
  let d := b.map A.ι (rfl : _ = z)
  refine min_co A _ (fun i => b.coeff ((s i).eval y)) _ (A.ι_eq_zero.not.mpr hx)
    m (d.coeff (L.frame z hz).vec)
    (IsUnit.of_mul_eq_one _ (d.coeff_mul_coeff (L.frame z hz))).ne_zero
    (n • h A ⟨_, hx⟩) ?_ ?_ ?_
  · exact (L.height_eq (x := y) (t := t.over f) A hx b rfl).symm.trans (congrFun (congrFun e A) ⟨y, hx⟩)
  · intro i
    have h' := congrArg d.coeff (co i z hz)
    have nat : (Spec R).map A.ι (f.app y) = f.app z := (f.naturality ..).symm
    have g' : A.ι ((g i).eval (f.app y)) = (g i).eval (f.app z) :=
      (g i).naturality A.ι nat
    unfold d at h'
    rw [Line.Frame.coeff_smul, Line.Frame.coeff_smul,
        ← (s i).naturality A.ι (rfl : Y.map _ y = z), b.coeff_map] at h'
    rw [t.map, nat, g']; exact h'
  · obtain ⟨i, hi⟩ := hs.exists_nonvanishing (L := L.line.val) (point y (IsLocalRing.closedPoint _))
    rw [Sec.point_mem_nonvanishing_frame _ b] at hi
    exact ⟨i, not_not.mp hi⟩

lemma Polarized.list_affine [AmpleAPI] {h : VHeight t}
    (p : (h.over f).Polarized f) (hi : IsoAbove f t.genSet) (tr : t.Transport f) :
    h.Listed := by
  obtain ⟨n, L, hn, e, a⟩ := p
  have amp := a.ample (.spec R)
  have := amp.qcSepScheme
  obtain ⟨i, hg, hp⟩ := ((amp.eventually_generated
    (Line.one Y).isLine.isBundle.isFinite).and (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  let M := VDiv.rep (m • L.div)
  have d : M.div = _ := VDiv.div_rep _
  have cl : ((Line.one Y).mul (L.line.val.pow (m:ℤ))).cls = M.line.val.cls := by
    simpa using congrArg (EPic.forget _ ∘ VDiv.cls) d.symm
  obtain ⟨j⟩ := (Line.cls_eq_iff ..).mp cl
  obtain ⟨_, s, hs⟩ := (hg.of_iso j).finite M.line.isLine.isBundle.isFinite
  refine VHeight.listed hi tr M s hs (m*n) (mul_pos (by omega) hn) ?_
  change ofBare (t.over f) M.div = _
  rw [d, map_nsmul, e, smul_neg, mul_smul]

end Affine

variable [AmpleAPI] [ChartedAPI k] [HeightTransportAPI k]

theorem Polarized.isVerdant {X} {G : GD X} {t : Parameter G} {h : VHeight t}
    {f : Y ⟶ X} (p : (h.over f).Polarized f)
    (hx : Charted X) (hy : Charted Y) (hf : PQPProper f) (hi : IsoAbove f t.genSet) :
    h.Verdant where
  regular := ((hf.transport hy hx hi).regular_iff h).mp p.represented.regular
  loc x := by
    obtain ⟨R, a, ca, r⟩ := hx.piece x
    let sq := pb.isPullback f a
    have ha := ca.domain.charted
    have iso : IsoAbove (pb.snd f a) (t.over a).genSet := by
      rw [t.over_gen]; exact hi.base sq
    have pol : Polarized (h.over (pb.fst f a ≫ f)) (pb.snd f a) :=
      p.pulled ((t.over f).over_away (pb.fst f a)) (fun _ m => m.base sq)
    rw [sq.w] at pol
    exact ⟨_, a, ca.etale, r, Polarized.list_affine pol iso
      ((hf.base sq).transport (hy.pb ha hx f a) ha iso)⟩

end VHeight
end OAI.NumberTheory.Langlands.AG
