module
public import OAI.NumberTheory.BSD.AG.Metric.Bridge
public import OAI.NumberTheory.BSD.AG.Unary.CurveDefs
import OAI.NumberTheory.BSD.AG.Metric.SupAPI
import OAI.NumberTheory.BSD.AG.Metric.Extras
import OAI.NumberTheory.BSD.AG.Stage.Split
import OAI.NumberTheory.BSD.AG.Widths.IntegralDiag
import OAI.NumberTheory.BSD.AG.FMat.PDLift
import OAI.NumberTheory.RankCircuits.EC.Reduction
import OAI.NumberTheory.RankCircuits.EC.Kummer
import OAI.NumberTheory.ShaFiniteness.Section.Split

/-!
# A Gauss lemma at good places

At a good place of the curves, sup norms of sections on an ordinary
stage are multiplicative on the matrix lines.

* It suffices to show that each fee cannot decrease when replacing any
  one coordinate by a residual-generic one (meaning: for all values off
  a finite set of reductions).
* On positive diagonal lines this follows from the unary fee factorization,
  after restriction to the slice varying just that coordinate.
* For a general width take a positive multiple and twist up, to reach a
  diagonal. Use a twist made up of double squares of rows; then the twist
  admits sections of norm one at any chosen point and bounded by one
  globally. Thus generic domination still holds.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness Filter

variable {E : Geo} {p : Nat.Primes}
  {A : Type} [CommRing A] {J : Scope}

local notation "S" => stage E A false J

section Unary

variable (hp : E.Good p) (g : ℂ ≃+* Cp p)

/-- Residual genericity. -/
private def gen : Filter Pt :=
  comap (hp.reduce g) cofinite

private lemma gen_neBot : (gen hp g).NeBot := by
  have : Infinite (E.Fiber p) :=
    Infinite.of_surjective hp.fiber.x fun x =>
      (hp.fiber.exists_x x).imp fun _ => And.right
  refine comap_neBot fun t ht => ?_
  obtain ⟨q,hq⟩ := Filter.nonempty_of_mem ht
  obtain ⟨P,rfl⟩ := hp.reduce_surj g q
  exact ⟨P,hq⟩

private lemma gen_delta (Q : Pt) :
    ∀ᶠ P in gen hp g, E.delta (.fin g) (P - Q) = 1 := by
  have hg : Tendsto (hp.reduce g) (gen hp g) cofinite := tendsto_comap
  filter_upwards [hg.eventually (eventually_cofinite_ne (hp.reduce g Q))] with P h
  rw [E.delta_good g hp, ← hp.reduce_ne, map_sub]
  exact sub_ne_zero.mpr h

private lemma gen_feeS {n : ℕ} {f} (hf : f ∈ Sects E 1 n) (P : Pt) :
    ∀ᶠ Q in gen hp g, feeS E 1 n (.fin g) f P ≤ feeS E 1 n (.fin g) f Q := by
  rcases eq_or_ne f 0 with rfl|hne
  · simp [feeS]
  obtain ⟨R,-,c,hc,h⟩ := Sects.factor_one hf hne (.fin g)
  filter_upwards [eventually_all.mpr (fun i => gen_delta hp g (R i))] with Q hQ
  rw [h, h]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  refine Finset.prod_le_prod₀ (fun _ _ => E.delta_nonneg ..) fun i _ => ?_
  rw [hQ]
  exact (E.delta_le ..).trans (E.slack_good g hp).le

end Unary

section Slice

variable (i : Axis)

local notation "r" => resize E A false J (J.erase i)
local notation "c" => coord E A false J i
local notation "G" => i.color.geo E
local notation "T" => stage E A false (J.erase i)

/-- Replace coordinate `i`. -/
private def updatePt (x : S (.of ℂ)) (P : Pt) : S (.of ℂ) :=
  stage.join E A J i (r x, Curve.ofPt G P)

private lemma updatePt_fst (x : S (.of ℂ)) (P : Pt) : (updatePt i x P).1 = x.1 := rfl

private lemma updatePt_self [Curve.PtAPI] (x : S (.of ℂ)) :
    updatePt i x (Curve.toPt G (c x)) = x := by
  rw [updatePt, Curve.ofPt_toPt]
  exact congrArg (fun f => f x) join_comp_split

private lemma updatePt_resize (x : S (.of ℂ)) (P : Pt) :
    r (updatePt i x P) = r x :=
  congrArg (fun f => f (r x, Curve.ofPt G P)) resize_comp_join

private lemma updatePt_coord (hi : i ∈ J) (x : S (.of ℂ)) (P : Pt) :
    c (updatePt i x P) = Curve.ofPt G P :=
  congrArg (fun f => f (r x, Curve.ofPt G P)) (coord_comp_join hi)

private lemma updatePt_coord_ne {j : Axis} (hj : j ∈ J) (hne : j ≠ i)
    (x : S (.of ℂ)) (P : Pt) :
    coord E A false J j (updatePt i x P) = coord E A false J j x := by
  have h : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hne,hj⟩
  rw [← coord_resize h, updatePt_resize, coord_resize h]

variable [MetricAPI] [Curve.PtAPI] [Curve.ToSFAPI]

private lemma gen_fee_slice
    (hp : E.Good p) (g : ℂ ≃+* Cp p) (hi : i ∈ J)
    {M : Line T} (hM : Thetalike M)
    (n : ℕ) {L : Line S}
    (hL : L = M.pull r + n • (Curve.θ G).pull c)
    {s} (hs : L.Section s) (x : S (.of ℂ)) :
    ∀ᶠ P in gen (i.color.geo_good hp) g,
      fee L (.fin g) s x ≤ fee L (.fin g) s (updatePt i x P) := by
  let f : Hom (Curve.over G (Spec ℂ)) S :=
    (stage.join E A J i).comp (((test (r x)).comp (Hom.fst _ _)).pair (Hom.snd _ _))
  have rf : (r).comp f = (test (r x)).comp (Hom.fst _ _) := by
    unfold f
    rw [← Hom.comp_assoc, resize_comp_join]
    rfl
  have cf : (c).comp f = Hom.snd _ _ := by
    unfold f
    rw [← Hom.comp_assoc, coord_comp_join hi]
    rfl
  have hLf : L.pull f = n • Curve.θOver G (Spec ℂ) := by
    rw [hL, Line.add_pull, ← Line.pull_comp, rf, Line.pull_comp, hM.pull_field,
      Line.zero_pull, zero_add, Line.nsmul_pull, ← Line.pull_comp, cf]
    rfl
  have ht := hs.pull f
  rw [hLf] at ht
  have hSF := Curve.ToSFAPI.sect_spec ht
  have val (P : Pt) :
      Curve.toSF G ℂ (f.val s) P = s (updatePt i x P) := by
    change s (R := .of ℂ) (stage.join E A J i (test (r x) (RingHom.id ℂ : Spec ℂ (.of ℂ)), _)) = _
    rw [test_id]
    rfl
  have formula (P : Pt) :
      fee L (.fin g) s (updatePt i x P) =
        metric M (.fin g) (r x) *
          feeS G 1 n (.fin g) (Curve.toSF G ℂ (f.val s)) P := by
    rw [feeS, val, one_smul, fee, hL, metric_add (hM.pull_resize J)
      ((Thetalike.theta_coord i).nsmul n), metric_nsmul (.theta_coord i),
      metric_pull_resize hM, metric_theta_coord,
      updatePt_resize, updatePt_coord i hi, Curve.toPt_ofPt, mul_left_comm]
  filter_upwards [gen_feeS (i.color.geo_good hp) g hSF (Curve.toPt G (c x))] with P hP
  conv_lhs => rw [← updatePt_self i x]
  rw [formula, formula]
  exact mul_le_mul_of_nonneg_left hP (metric_pos ..).le

end Slice

variable {L M : Line (stage E A false J)}

/-- Fees do not decrease when replacing one coordinate generically. -/
private def High (hp : E.Good p) (g : ℂ ≃+* Cp p) (L : Line S) : Prop :=
  ∀ ⦃s⦄, L.Section s → ∀ i ∈ J, ∀ x : S (.of ℂ),
    ∀ᶠ P in gen (i.color.geo_good hp) g,
      fee L (.fin g) s x ≤ fee L (.fin g) s (updatePt i x P)

variable {hp : E.Good p} {g : ℂ ≃+* Cp p}

private lemma high_pair_aux
    (hL : High hp g L) (hM : High hp g M)
    {s t} (hs : L.Section s) (ht : M.Section t)
    (x y : S (.of ℂ))
    (I : Scope) (hi : I ⊆ J) :
    ∃ x' y' : S (.of ℂ), x'.1 = x.1 ∧ y'.1 = y.1 ∧
      fee L (.fin g) s x ≤ fee L (.fin g) s x' ∧
      fee M (.fin g) t y ≤ fee M (.fin g) t y' ∧
      ∀ i ∈ I, coord E A false J i x' = coord E A false J i y' := by
  induction I using Finset.induction_on with
  | empty => exact ⟨x,y,rfl,rfl,le_rfl,le_rfl,by simp⟩
  | @insert i I hn ih =>
    rw [Finset.insert_subset_iff] at hi
    obtain ⟨u,v,hu,hv,fu,fv,e⟩ := ih hi.2
    have := gen_neBot (i.color.geo_good hp) g
    obtain ⟨P,f,g'⟩ := ((hL hs i hi.1 u).and (hM ht i hi.1 v)).exists
    refine ⟨updatePt i u P, updatePt i v P, (updatePt_fst ..).trans hu,
      (updatePt_fst ..).trans hv, fu.trans f, fv.trans g', ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨by rw [updatePt_coord i hi.1, updatePt_coord i hi.1], fun j hj => ?_⟩
    have hne : j ≠ i := by rintro rfl; exact hn hj
    rw [updatePt_coord_ne i (hi.2 hj) hne, updatePt_coord_ne i (hi.2 hj) hne]
    exact e j hj

variable [MetricAPI]

private lemma mul_of_high
    (hL : Thetalike L) (hM : Thetalike M)
    (gl : High hp g L) (gm : High hp g M)
    {s t} (hs : L.Section s) (ht : M.Section t)
    (e : A →+* ℂ) :
    sNorm (L+M) e (.fin g) (s*t) =
      sNorm L e (.fin g) s * sNorm M e (.fin g) t := by
  refine sNorm_mul_of_exists hL hM hs ht e (.fin g) fun x y => ?_
  obtain ⟨u,v,hu,hv,fu,fv,h⟩ := high_pair_aux gl gm hs ht (e,x) (e,y) J (fun _ => id)
  obtain rfl : u = v := ext_false (hu.trans hv.symm) h
  change u.1 = e at hu
  subst e
  exact ⟨u.2, fu, fv⟩

/-- Sections of fee one at a prescribed point. -/
private def Peaked (g : ℂ ≃+* Cp p) (L : Line S) : Prop :=
  Thetalike L ∧ ∀ x : S (.of ℂ), ∃ s, L.Section s ∧ fee L (.fin g) s x = 1 ∧
    ∀ y : S (.of ℂ), fee L (.fin g) s y ≤ 1

private lemma high_of_twist
    (hL : Thetalike L) (hM : Peaked g M)
    {n : ℕ} (hn : 0 < n) (h : High hp g (n • L + M)) :
    High hp g L := by
  intro s hs i hi x
  obtain ⟨t,ht,hx,bt⟩ := hM.2 x
  filter_upwards [h ((hs.pow n).mul ht) i hi x] with P hP
  simp only [fee_mul (hL.nsmul n) hM.1, fee_pow hL, hx, mul_one] at hP
  apply le_of_pow_le_pow_left₀ hn.ne' (fee_nonneg ..)
  exact hP.trans <| mul_le_of_le_one_right (pow_nonneg (fee_nonneg ..) n) (bt _)

private lemma Peaked.zero : Peaked g (0 : Line S) :=
  ⟨.zero, fun _ => ⟨1, .one, fee_one .., fun _ => (fee_one ..).le⟩⟩

private lemma Peaked.add (h : Peaked g L) (k : Peaked g M) :
    Peaked g (L+M) := by
  refine ⟨h.1.add k.1, fun x => ?_⟩
  obtain ⟨s,hs,hx,bs⟩ := h.2 x
  obtain ⟨t,ht,kx,bt⟩ := k.2 x
  refine ⟨s*t, hs.mul ht, ?_, fun y => ?_⟩
  · rw [fee_mul h.1 k.1, hx, kx, mul_one]
  · rw [fee_mul h.1 k.1]
    exact (mul_le_of_le_one_left (fee_nonneg ..) (bs y)).trans (bt y)

private lemma Peaked.sum {ι : Type*} {s : Finset ι} {l : ι → Line S}
    (h : ∀ i ∈ s, Peaked g (l i)) :
    Peaked g (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

private lemma Peaked.of_rel (h : Peaked g L) (k : Thetalike M) (hr : Rel L M) :
    Peaked g M := by
  refine ⟨k,fun x => ?_⟩
  obtain ⟨s,hs,hx,bs⟩ := h.2 x
  refine ⟨_, hr.transport hs, ?_, ?_⟩ <;>
    simpa only [fee_ratio h.1 k hr]

variable [GradeAPI]

private lemma high_diag [Curve.PtAPI] [Curve.ToSFAPI] (u : A) (n : ℕ) :
    High hp g (line E u false J (n • projW J)) := by
  intro s hs i hi x
  let I := J.erase i
  refine gen_fee_slice i hp g hi (thetalike_line E u false I (n • projW I)) n ?_ hs x
  rw [pull_line_resize _ _ _ _ (FMat.In.proj.smul _)]
  have e : projW I + i.sq = projW J := by
    rw [← sum_sq I, ← sum_sq J]
    exact Finset.sum_erase_add _ _ hi
  rw [← line_axis_nsmul E u, ← line_add_right _ _ _ _ _ (i.rawWidth.nsmul n),
    ← smul_add, e]

section Peak
variable [Curve.PtAPI] [Curve.CoordAPI] [Curve.ThetaAPI]

omit [GradeAPI] in
private lemma peaked_theta {G : Geo} (hp : G.Good p) {f : Hom S (Curve G)}
    (hf : f.comp (mul E A false J 2) = (2 : ℤ) • f) :
    Peaked g (2 • (Curve.θ G).pull f) := by
  refine ⟨(Thetalike.theta hf).nsmul _, fun x => ?_⟩
  have h := max_fee_ZX hf (G.slack_good g hp)
  rcases max_choice _ _ |>.imp (fun e => e.symm.trans (h x)) (fun e => e.symm.trans (h x)) with hZ|hX
  · exact ⟨_, (Curve.section_pull_Z f).pow _, hZ,
      fun y => (le_max_left ..).trans (h y).le⟩
  · exact ⟨_, Curve.section_pull_X f, hX,
      fun y => (le_max_right ..).trans (h y).le⟩

private lemma peaked_outer (hp : E.Good p) {u : A} (hu : u^2 = -1)
    {c : Color} {v : MarkRow} (hv : AGRow false c v) :
    Peaked g (2 • line E u false J (FMat.outer v)) := by
  rw [← line_nsmul _ _ _ _ hv.outer]
  exact Peaked.of_rel
    (peaked_theta (c.geo_good hp) (row_comp_mul _)) (thetalike_line ..)
    (rel_line_two_outer E u J hv (.inl hu)).symm

end Peak

variable [Curve.PtAPI] [Curve.ToSFAPI]

private lemma high_complement {W : Width} (hw : RawWidth false W)
    {u : A} {d m : ℕ} (hm : 0 < m)
    (h : Peaked g (line E u false J (m • (d • projW J - W)))) :
    High hp g (line E u false J W) := by
  refine high_of_twist (thetalike_line ..) h hm ?_
  rw [← line_nsmul _ _ _ _ hw, ← line_add_left _ _ _ _ (hw.nsmul m), ← smul_add,
    add_sub_cancel, ← mul_smul]
  exact high_diag ..

open scoped ComplexOrder

variable [Curve.CoordAPI] [Curve.ThetaAPI]

private lemma high_line {u : A} (hu : u^2 = -1)
    {W : Width} (hw : RawWidth false W) (hj : W.In J) :
    High hp g (line E u false J W) := by
  obtain ⟨d, hd⟩ := (tendsto_natCast_atTop_atTop.eventually
    (FMat.PD.proj.eventually_add_big hj.neg hw.neg.herm)).exists
  rw [Nat.cast_smul_eq_nsmul, add_comm, ← sub_eq_add_neg] at hd
  obtain ⟨m,hm,k,v,hv,eq⟩ :=
    ((RawWidth.proj.nsmul d).sub hw).exists_multiple hd.supp hd.nonneg
  choose c hc using fun i => (hv i).1
  refine high_complement hw (d := d) (mul_pos (by decide : 0 < 2) hm) ?_
  rw [mul_smul, eq, line_nsmul _ _ _ _ (.sum (fun i _ => (hc i).outer)),
    line_sum _ _ _ _ (fun i _ => (hc i).outer), Finset.smul_sum]
  exact Peaked.sum fun i _ => peaked_outer hp hu (hc i)

/-- At good places, sup norms are multiplicative on matrix-line sections. -/
public lemma sNorm_mul_line_good {u : A} (hu : u^2 = -1)
    {W V : Width} (hw : RawWidth false W) (hv : RawWidth false V)
    (hj : W.In J) (hj' : V.In J)
    {s t} (hs : (line E u false J W).Section s)
    (ht : (line E u false J V).Section t)
    (e : A →+* ℂ) (hp : E.Good p) (g : ℂ ≃+* Cp p) :
    sNorm (line E u false J W + line E u false J V) e (.fin g) (s*t) =
      sNorm (line E u false J W) e (.fin g) s *
        sNorm (line E u false J V) e (.fin g) t :=
  mul_of_high (hp := hp) (thetalike_line ..) (thetalike_line ..)
    (high_line hu hw hj) (high_line hu hv hj') hs ht e

end OAI.NumberTheory.BSD.AG.stage
