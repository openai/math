module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BiextTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped Analytic

variable {K : Type} [Field K] {S T : Type} [CommRing S] [CommRing T]
  {F Z : Type} [NormedField F] [TopologicalSpace Z]
  {p : K →+* S} {q : K →+* T} {f : K →+* F}

namespace LineBundle

variable {X : Sch K} {L : LineBundle X}

/-- Expressing a bundle as quotient of globally generated ones. -/
structure Fraction (L : LineBundle X) where
  M : LineBundle X
  I : Type
  J : Type
  [iFinite : Fintype I]
  [jFinite : Fintype J]
  s : I → (L*M).Section
  t : J → M.Section
  hs : Generated s
  ht : Generated t

namespace Fraction

attribute [instance] iFinite jFinite

lemma nonempty {A : GS K} [A.IsAV] (L : LineBundle A.space) :
    Nonempty (Fraction L) := by
  obtain ⟨M,hM⟩ := AV.exists_veryAmple ⟨A,inferInstance⟩
  change LineBundle A.space at M
  have ha := veryAmple_affineCover hM
  have hd : Sch.DivisorialFamily (fun _ : Unit => M) := fun x => ⟨(), ha x⟩
  obtain ⟨I,_,_,h⟩ := L.eventually_covered hd
  obtain ⟨m,⟨s,hs⟩,n,t,E,ht⟩ := (h.and ha.eventually_veryAmple).exists
  let := Fintype.ofFinite I
  refine ⟨⟨_,_,_,s,t,generated_iff_cover.mpr (fun x => ?_),ht.generated⟩⟩
  rw [← TopologicalSpace.Opens.mem_iSup, ← Sch.OpenSub.opens_iSup, hs,Sch.OpenSub.opens_top]
  trivial

variable (H : Fraction L)

def num (u : L.Total p) (d : (H.M.fiber u.point).Frame) : (L * H.M).Total p :=
  ⟨u.point, u.frame.mul d⟩

def den (u : L.Total p) (d : (H.M.fiber u.point).Frame) : H.M.Total p :=
  ⟨u.point, d⟩

def val (u : L.Total f) : ℝ :=
  let d : (H.M.fiber u.point).Frame := Classical.ofNonempty
  (H.num u d).fs H.s - (H.den u d).fs H.t

lemma val_eq (u : L.Total f) (d : (H.M.fiber u.point).Frame) :
    H.val u = (H.num u d).fs H.s - (H.den u d).fs H.t := by
  let e : (H.M.fiber u.point).Frame := Classical.ofNonempty
  change (H.num u e).fs _ - (H.den u e).fs _ = _
  let a := d.ratio e
  have he : d = a • e := (d.ratio_smul e).symm
  have h : H.num u (a • e) = a • H.num u e :=
    congrArg (TotalRaw.mk u.point) (u.frame.mul_smul e a)
  rw [he,h,show H.den u (a • e) = a • H.den u e from rfl,
    Generated.fs_smul H.hs, Generated.fs_smul H.ht, add_sub_add_left_eq_sub]

lemma val_smul (u : L.Total f) (a : Fˣ) :
    H.val (a • u) = Real.log ‖(a : F)‖ + H.val u := by
  let d : (H.M.fiber u.point).Frame := Classical.ofNonempty
  have h : H.num (a • u) d = a • H.num u d :=
    congrArg (TotalRaw.mk u.point) (u.frame.smul_mul d a)
  rw [H.val_eq (a • u) d,H.val_eq u d,h,Generated.fs_smul H.hs,add_sub_assoc]
  rfl

lemma val_map (u : L.Total p) (d : (H.M.fiber u.point).Frame) (i : S →+* F)
    (h : i.comp p = f) :
    H.val (L.mapTotal i h u) =
      ((L*H.M).mapTotal i h (H.num u d)).fs H.s - (H.M.mapTotal i h (H.den u d)).fs H.t := by
  have e : (L*H.M).mapTotal i h (H.num u d) =
      H.num (L.mapTotal i h u) ((H.M.map i h rfl).frame d) :=
    congrArg (TotalRaw.mk _) ((L.map i h rfl).frame_tensor (H.M.map i h rfl) u.frame d)
  rw [e,H.val_eq (L.mapTotal i h u) ((H.M.map i h rfl).frame d)]
  rfl

lemma tame (D : Album K) (u : L.Total D.base) :
    D.Tame (fun i => H.val (L.mapTotal (D.ev i) (D.comm i) u)) := by
  obtain ⟨d⟩ := D.frame (H.M.fiber u.point)
  simp_rw [H.val_map u d]
  exact (Generated.tame_fs H.hs D _).sub (Generated.tame_fs H.ht D _)

open Sch

private lemma continuous_fs {I : Type} [Fintype I] {s : I → L.Section} (h : Generated s)
    (u : L.Total (plotRing f Z)) :
    Continuous (fun z : Z => (L.mapTotal (g:=f) (plotEv F z) rfl u).fs s) := by
  refine ((Continuous.norm ?_).log
    (fun _ => norm_ne_zero_iff.mpr (h.vals_ne _))).neg
  simp_rw [Total.vals_map]
  exact continuous_pi fun j => (u.vals s j).continuous

private lemma continuous_frame (u : L.Total (plotRing f Z))
    (d : (H.M.fiber u.point).Frame) :
    Continuous (fun z : Z => H.val (L.mapTotal (g:=f) (plotEv F z) rfl u)) := by
  simp_rw [H.val_map u d]
  exact (continuous_fs H.hs _).sub (continuous_fs H.ht _)

private lemma pair_ne (M : LineMod S) (e : S →+* F) : ∃ d x, e (M.pair d x) ≠ 0 := by
  by_contra! h
  have : e 1 = 0 := M.pair_ind (P := fun a => e a = 0) _ h (map_zero _)
    (by intros; simp [*])
  simp at this

private lemma continuous (u : L.Total (plotRing f Z)) :
    Continuous (fun z : Z => H.val (L.mapTotal (g:=f) (plotEv F z) rfl u)) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨d,x,h⟩ := pair_ne (H.M.fiber u.point) (plotEv F z)
  let t := (H.M.fiber u.point).pair d x
  let U := {z | IsUnit (t z)}
  have hz : z ∈ U := isUnit_iff_ne_zero.mpr h
  let i := plotMap F (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Z))
  have hi : i.comp (plotRing f Z) = plotRing f U := rfl
  obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp (plot_isUnit (i t) (fun z => z.property))
  let v := L.mapTotal i hi u
  let m : LineMod.Trans i (H.M.fiber u.point) (H.M.fiber v.point) := H.M.map i hi rfl
  have one : (H.M.fiber v.point).pair (m.dual d) (b • m x) = 1 := by
    rw [map_smul, smul_eq_mul, mul_comm, m.pair_dual]
    exact hb.symm
  obtain ⟨e,_⟩ := LineMod.Frame.of_pair one
  refine ContinuousWithinAt.continuousAt ?_ ((isOpen_isUnit t).mem_nhds hz)
  rw [_root_.continuousWithinAt_iff_continuousAt_domRestrict _ hz]
  have c := H.continuous_frame (L.mapTotal i hi u) e
  simp_rw [mapTotal_mapTotal] at c
  exact c.continuousAt

end Fraction
end LineBundle

namespace FrameGrid

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (G : FrameGrid S A B)

/-- Simultaneous doubling; homogeneous of degree four on frames. -/
def quad (x : G.E) : G.E := G.v.add (G.h.add x x) (G.h.add x x)

lemma quad_flip (x) : G.flip.quad x = G.quad x :=
  (G.interchange rfl rfl rfl rfl).symm

lemma fst_quad (x) : G.fst (G.quad x) = G.fst x + G.fst x := by simp [quad]

lemma snd_quad (x) : G.snd (G.quad x) = G.snd x + G.snd x := by simp [quad]

lemma quad_h {x y} (h : G.snd x = G.snd y) :
    G.quad (G.h.add x y) = G.h.add (G.quad x) (G.quad y) := by
  have e := G.h.mul_add 2 h
  simp only [Side.two_mul] at e
  unfold quad
  rw [e,G.interchange] <;> simp [h]

lemma quad_smul (a : Sˣ) (x) : G.quad (a • x) = a^4 • G.quad x := by
  rw [quad,G.h_add_smul _ _ rfl,G.v_add_smul _ _ rfl,quad]
  congr 1
  simp [pow_succ,mul_assoc]

end FrameGrid

lemma GS.lift_album (A : GS K) [A.IsAV] (D : Album K) (x : ∀ i, A.pt (D.embed i)) :
    ∃ y, ∀ i, A.map (D.ev i) (D.comm i) y = x i := by
  obtain ⟨L,h⟩ := AV.exists_veryAmple ⟨A,inferInstance⟩
  exact h.lift_album D x

namespace Biext

variable {A B : GS K} (P : Biext A B)

lemma map_quad (i : S →+* T) (e : i.comp p = q) (x) :
    P.map i e ((P.obj p).quad x) = (P.obj q).quad (P.map i e x) := by
  rw [FrameGrid.quad,P.map_v i e rfl,P.map_h i e rfl]
  rfl

open CategoryTheory in
lemma continuous_quad (f : K →+* F) : Continuous (P.obj f).quad :=
  let u : P.space ⟶ P.space :=
    { app := fun _ => FrameGrid.quad _
      naturality := fun i e x => (P.map_quad i e x).symm }
  u.continuous_app f

/-- An initial metric, satisfying scaling, boundedness and continuity. -/
structure Seed where
  val {N : Type} [NormedField N] (g : K →+* N) : (P.obj g).E → ℝ
  smul {N : Type} [NormedField N] (g : K →+* N) (a : Nˣ) (x) :
    val g (a • x) = Real.log ‖(a : N)‖ + val g x
  tame (D : Album K) (x) : D.Tame (fun i => val _ (P.map (D.ev i) (D.comm i) x))
  continuous {N : Type} [NormedField N] (g : K →+* N) : Continuous (val g)

open Sch in
lemma seed_nonempty [A.IsAV] [B.IsAV] : Nonempty P.Seed := by
  obtain ⟨H⟩ := LineBundle.Fraction.nonempty (A := A.prod B) P.line
  change P.line.Fraction at H
  refine ⟨{
    val := fun _ x => H.val (P.frame x)
    smul := fun _ _ _ => by rw [P.frame_smul,H.val_smul]
    tame := fun D x => by simp_rw [P.frame_map]; exact H.tame D _
    continuous := ?_ }⟩
  intro N _ g
  apply (P.space.continuous_iff_plotEval _).mpr
  intro Z _ x
  change Continuous (fun z => H.val (P.frame (P.map (g:=g) (plotEv N z) rfl x)))
  simp_rw [P.frame_map]
  exact H.continuous _

lemma frame_album (D : Album K) (a : A.pt D.base) (b : B.pt D.base) :
    ∃ x, (P.obj _).fst x = a ∧ (P.obj _).snd x = b :=
  P.exists_of_frame _ _ (D.frame _)

lemma scaled_album [A.IsAV] [B.IsAV] (D : Album K) (x : ∀ i, (P.obj (D.embed i)).E) :
    ∃ y, ∀ i, ∃ a : (D.F i)ˣ, x i = a • P.map (D.ev i) (D.comm i) y := by
  obtain ⟨b,hb⟩ := A.lift_album D (fun i => (P.obj _).fst (x i))
  obtain ⟨c,hc⟩ := B.lift_album D (fun i => (P.obj _).snd (x i))
  obtain ⟨y,rfl,rfl⟩ := P.frame_album D b c
  exact ⟨y,fun i => ⟨_, ((P.obj _).ratio_smul (by simp [hb]) (by simp [hc])).symm⟩⟩

namespace Seed

variable {P} (H : P.Seed)

def defect (f : K →+* F) (x : (P.obj f).E) : ℝ :=
  H.val f ((P.obj f).quad x) - 4 * H.val f x

lemma defect_smul (a : Fˣ) (x) : H.defect f (a • x) = H.defect f x := by
  rw [defect, (P.obj _).quad_smul, H.smul, H.smul, Units.val_pow_eq_pow_val, norm_pow,
    Real.log_pow, defect]
  push_cast
  ring

section
variable [A.IsAV] [B.IsAV]

lemma defect_tame (D : Album K) (x : ∀ i, (P.obj (D.embed i)).E) :
    D.Tame (fun i => H.defect _ (x i)) := by
  obtain ⟨y,h⟩ := P.scaled_album D x
  refine ((H.tame D ((P.obj _).quad y)).sub ((H.tame D y).mul 4)).congr (fun i => ?_)
  obtain ⟨a,e⟩ := h i
  rw [P.map_quad,e,H.defect_smul]
  rfl

lemma defect_bound (D : Album K) :
    ∃ c : D.V →₀ ℝ, ∀ i x, |H.defect (D.embed i) x| ≤ c (D.v i) := by
  let M := D.reindex (fun z : Σ i, (P.obj (D.embed i)).E => z.1)
  obtain ⟨c,h⟩ := H.defect_tame M (fun z => z.2)
  exact ⟨c, fun i x => h ⟨i,x⟩⟩

lemma defect_local (f : K →+* F) : ∃ c, ∀ x, |H.defect f x| ≤ c := by
  obtain ⟨_,h⟩ := H.defect_bound (Album.single f Unit)
  exact ⟨_,h ()⟩

end

open Filter Topology

variable (f)

def approx : ℕ → (P.obj f).E → ℝ
  | 0 => H.val f
  | n+1 => fun x => approx n ((P.obj f).quad x) / 4

lemma approx_zero : H.approx f 0 = H.val f := rfl

lemma approx_succ (n x) :
    H.approx f (n+1) x = H.approx f n ((P.obj f).quad x) / 4 := rfl

lemma approx_continuous (n) : Continuous (H.approx f n) := by
  induction n with
  | zero => exact H.continuous f
  | succ n ih => exact (ih.comp (P.continuous_quad f)).div_const 4

lemma approx_smul (n) (a : Fˣ) (x) :
    H.approx f n (a • x) = Real.log ‖(a : F)‖ + H.approx f n x := by
  induction n generalizing a x with
  | zero => exact H.smul f a x
  | succ n ih =>
    rw [approx_succ,approx_succ,(P.obj _).quad_smul,ih,
      Units.val_pow_eq_pow_val,norm_pow,Real.log_pow]
    push_cast
    ring

lemma approx_dist {c : ℝ} (h : ∀ x, |H.defect f x| ≤ c) (x n) :
    dist (H.approx f n x) (H.approx f (n+1) x) ≤ c / 4 * (1 / 4) ^ n := by
  induction n generalizing x with
  | zero =>
    rw [dist_comm,Real.dist_eq,approx_succ,approx_zero,
      show H.val f ((P.obj f).quad x) / 4 - H.val f x = H.defect f x / 4 by rw [defect]; ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),pow_zero,mul_one]
    gcongr
    exact h x
  | succ n ih =>
    rw [approx_succ,approx_succ (n := n+1),pow_succ,Real.dist_eq,
        ← sub_div, abs_div, ← Real.dist_eq,abs_of_pos (by norm_num : (0:ℝ) < 4),
        ← mul_assoc, mul_one_div]
    exact div_le_div_of_nonneg_right (ih _) (by norm_num)

def limit (x : (P.obj f).E) : ℝ := limUnder atTop (fun n => H.approx f n x)

variable [A.IsAV] [B.IsAV]

lemma tendsto (x) : Tendsto (fun n => H.approx f n x) atTop (𝓝 (H.limit f x)) := by
  obtain ⟨c,h⟩ := H.defect_local f
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/4) _ (by norm_num) (H.approx_dist f h x)))

lemma limit_quad (x) : H.limit f ((P.obj f).quad x) = 4 * H.limit f x := by
  have e : H.limit f ((P.obj f).quad x) / 4 = H.limit f x :=
    tendsto_nhds_unique ((H.tendsto f _).div_const 4)
      ((H.tendsto f x).comp (tendsto_add_atTop_nat 1))
  linarith

lemma limit_dist {c : ℝ} (h : ∀ x, |H.defect f x| ≤ c) (n x) :
    dist (H.limit f x) (H.approx f n x) ≤ (1/3) * c * (1/4) ^ n := by
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/4) _ (by norm_num)
    (H.approx_dist f h x) (H.tendsto f x) n).trans_eq (by ring)

lemma uniform : TendstoUniformly (H.approx f) (H.limit f) atTop := by
  obtain ⟨c,h⟩ := H.defect_local f
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_mul ((1/3) * c)
  rw [mul_zero] at e
  exact (e.eventually (gt_mem_nhds hε)).mono fun n hn x =>
    (H.limit_dist f h n x).trans_lt hn

lemma limit_smul (a : Fˣ) (x) :
    H.limit f (a • x) = Real.log ‖(a : F)‖ + H.limit f x :=
  tendsto_nhds_unique (H.tendsto f _) (by
    simp_rw [H.approx_smul]
    exact tendsto_const_nhds.add (H.tendsto f _))

lemma limit_tame (D : Album K) (x) :
    D.Tame (fun i => H.limit _ (P.map (D.ev i) (D.comm i) x)) := by
  obtain ⟨c,h⟩ := H.defect_bound D
  let y (i) := P.map (D.ev i) (D.comm i) x
  have t : D.Tame (fun i => H.limit _ (y i) - H.val _ (y i)) :=
    ⟨(1/3:ℝ) • c, fun i => by
      simpa only [Finsupp.smul_apply, smul_eq_mul, approx_zero, Real.dist_eq, pow_zero, mul_one]
        using H.limit_dist _ (h i) 0 (y i)⟩
  exact (t.add (H.tame D x)).congr fun _ => sub_add_cancel ..

/-- Tate's limiting construction; start from projective metrics as above. -/
def tate : P.Seed where
  val := H.limit
  smul := H.limit_smul
  tame := H.limit_tame
  continuous g := (H.uniform g).continuous
    (Eventually.of_forall (H.approx_continuous g)).frequently

end Seed
end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
