module

public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import OAI.NumberTheory.BSD.C04.Herm.Order
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Wall
public import OAI.NumberTheory.BSD.C05.Var.Mixed
import OAI.NumberTheory.BSD.C04.ColRat
import OAI.NumberTheory.BSD.C04.Herm.Topology
import OAI.NumberTheory.BSD.C04.Wall.Bidiag
import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Generating widths by wall increments

* `Herm.outer_wall`: extend closed properties to real rank-one.
* `Herm.PD.wall_induction` and `DWidth.PD.wall_induction`: generate
positive definite widths exactly.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open Set Filter Topology

private theorem in_of_interior_closure {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set V} (h : Convex ℝ s) {x} (hx : x ∈ interior (closure s)) : x ∈ s := by
  have he := h.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨x,hx⟩
  have hi : (interior s).Nonempty := by
    apply h.interior_nonempty_iff_affineSpan_eq_top.mpr
    apply top_unique
    rw [← he]
    exact affineSpan_le.mpr (closure_minimal (subset_affineSpan ℝ s)
      (affineSpan ℝ s).closed_of_finiteDimensional)
  rw [h.interior_closure_eq_interior_of_nonempty_interior hi] at hx
  exact interior_subset hx

namespace Herm

variable {ι : Type*} [Finite ι] {p : Herm ι ℝ → Prop}

/-- Every closed condition on increments valid on zero and positive wall
increments is valid also on real PSD rank-one (any nonnegative scaling). -/
theorem outer_wall (hc : IsClosed {A | p A}) (hz : p 0)
    (hw : ∀ (w : Wall ι) {t : ℝ}, 0 < t → p (t • w.sq ℝ))
    (v : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    p (r • outer v) := by
  rcases hr.eq_or_lt with e | hr
  · subst r; rwa [zero_smul]
  have hd : DenseRange (fun x : ι → ℚ => fun i => (x i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on v (hc.preimage ((continuous_const (y := r)).smul continuous_outer)) ?_
  intro x
  by_cases hx : x = 0
  · have e : (fun i => (x i : ℝ)) = 0 := funext fun i => by simp [hx]
    rw [e, outer_zero, smul_zero]; exact hz
  obtain ⟨c,hc⟩ := Col.exists_col x hx
  have e : (fun i => (x i : ℝ)) = (Col.content x : ℝ) • c.vec ℝ := by
    funext i
    simpa using congrArg (Rat.cast (K := ℝ)) (congrFun hc.symm i)
  rw [e, outer_smul, ← mul_smul]
  exact hw (c.wall 0) (mul_pos hr (pow_pos (Rat.cast_pos.mpr (Col.content_pos hx)) _))

theorem PD.wall_induction
    (hz : p 0)
    (hadd : ∀ A (w : Wall ι) {t : ℝ}, 0 < t → p A → p (A + t • w.sq ℝ))
    {A} (ha : A.PD) :
    p A := by
  let S : Set (Herm ι ℝ) := {Y | ∀ (r : ℝ), 0 ≤ r → ∀ X, p X → p (X + r • Y)}
  have add (X) (hX : X ∈ S) (Y) (hY : Y ∈ S) : X + Y ∈ S := by
    intro r hr T hT
    rw [smul_add, ← add_assoc]
    exact hY r hr _ (hX r hr T hT)
  have smul {a : ℝ} (h : 0 ≤ a) {X} (hX : X ∈ S) : a • X ∈ S := by
    intro r hr T hT
    rw [← mul_smul]
    exact hX _ (mul_nonneg hr h) T hT
  have convex : Convex ℝ S :=
    fun _ hx _ hy _ _ ha hb _ => add _ (smul ha hx) _ (smul hb hy)
  suffices A ∈ S by simpa using this 1 zero_le_one 0 hz
  -- The closure contains the PSD cone, so every interior point
  -- (in particular every PD) is actually attained.
  apply in_of_interior_closure convex
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (isOpen_PD.mem_nhds ha) ?_
  intro B (hb : B.PD)
  let := Fintype.ofFinite ι
  obtain ⟨d,v,hd,rfl⟩ := exists_eq_sum_outer hb.nonneg
  have zero : (0 : Herm ι ℝ) ∈ closure S :=
    subset_closure (fun _ _ _ hp => by simpa)
  apply Finset.sum_induction _ (· ∈ closure S)
    (fun _ _ hx hy => map_mem_closure₂ continuous_add hx hy add) zero
  intro i _
  refine outer_wall isClosed_closure zero ?_ (v i) (hd i)
  intro w t ht
  apply subset_closure
  intro r hr X hX
  rcases hr.eq_or_lt with e|hr
  · subst r; simpa
  rw [← mul_smul]
  exact hadd X w (mul_pos hr ht) hX

end Herm

namespace C05.DWidth

variable {ι : Bool → Type} [∀ b, Finite (ι b)] {p : DWidth ι → Prop}

omit [∀ b, Finite (ι b)] in
private theorem cont_single (b : Bool) : Continuous (single (ι := ι) b) := by
  apply continuous_pi
  intro c
  rcases eq_or_ne c b with rfl|h
  · simp only [single_same]; exact continuous_id
  · simpa [h] using continuous_const

theorem outer_wall (hc : IsClosed {A | p A}) (hz : p 0)
    (hw : ∀ (w : DWall ι) {t : ℝ}, 0 < t → p (t • w.cost))
    (b : Bool) (v : ι b → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    p (single b (r • Herm.outer v)) := by
  refine Herm.outer_wall (p := fun X => p (single b X))
    (hc.preimage (cont_single b)) (by rwa [single_zero]) ?_ v hr
  intro w t ht
  rw [single_smul]
  exact hw ⟨b,w⟩ ht

theorem PD.wall_induction
    (hz : p 0)
    (hadd : ∀ A (w : DWall ι) {t : ℝ}, 0 < t → p A → p (A + t • w.cost))
    {A} (ha : A.PD) :
    p A := by
  have step (b) (X) (hx : p X) : p (X + single b (A b)) := by
    refine (ha b).wall_induction (p := fun Y => p (X + single b Y))
      (by rwa [single_zero, add_zero]) ?_
    intro Y w t ht h
    rw [single_add, single_smul, ← add_assoc]
    exact hadd _ ⟨b,w⟩ ht h
  have e : A = 0 + single false (A false) + single true (A true) := by
    funext b; cases b <;> simp
  rw [e]
  exact step true _ (step false _ hz)

private theorem pd_op : IsOpen {A : DWidth ι | A.PD} := by
  simp only [PD, ofPred_forall]
  exact isOpen_iInter_of_finite fun b => Herm.isOpen_PD.preimage (show Continuous (fun X : DWidth ι => X b) from continuous_apply b)

omit [∀ b, Finite (ι b)] in
private theorem pd_eps {t : ℝ} (ht : 0 < t) : (t • (1 : DWidth ι)).PD := by
  intro b
  exact Herm.pd_one.smul ht

variable {f : DWidth ι → ℝ}

/-- Monotone along increments coming from walls. -/
def WallMono (f : DWidth ι → ℝ) : Prop :=
  ∀ A (w : DWall ι) {t : ℝ}, 0 < t → f A ≤ f (A + t • w.cost)

theorem WallMono.add_pd (hm : WallMono f) (A) {D} (hd : D.PD) :
    f A ≤ f (A + D) :=
  hd.wall_induction (p := fun X => f A ≤ f (A + X)) (by simp)
    (fun X w _ ht h => by rw [← add_assoc]; exact h.trans (hm _ w ht))

theorem WallMono.of_pd (hm : WallMono f) {A B} (h : (B - A).PD) : f A ≤ f B := by
  simpa using hm.add_pd A h

theorem WallMono.monotone (hm : WallMono f) (hc : Continuous f) : Monotone f := by
  intro A B h
  have tend : Tendsto (fun t : ℝ => f (B + t • 1)) (𝓝[>] 0) (𝓝 (f B)) := by
    have g : Continuous (fun t : ℝ => f (B + t • 1)) := hc.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    simpa [ContinuousWithinAt] using g.continuousWithinAt (x := 0) (s := Ioi 0)
  refine ge_of_tendsto tend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply hm.of_pd
  rw [add_comm, add_sub_assoc]
  exact fun b => (pd_eps (ι := ι) ht b).add_nonneg (sub_nonneg.mpr h b)

def WallMixed (f : DWidth ι → ℝ) : Prop :=
  ∀ A (w v : DWall ι) {t u : ℝ}, 0 < t → 0 < u →
    f (A + t • w.cost) + f (A + u • v.cost) ≤
      f A + f (A + t • w.cost + u • v.cost)

namespace WallMixed

omit [∀ b, Finite (ι b)] in
private theorem wall (h : WallMixed f) (w : DWall ι) {t : ℝ} (ht : 0 < t) :
    WallMono (fun A => f (A + t • w.cost) - f A) := by
  intro A v _ hu
  cash only [h A v w hu ht]

private theorem pd (h : WallMixed f) {D} (hd : D.PD) :
    WallMono (fun A => f (A + D) - f A) := by
  intro A w _ ht
  beta_reduce
  rw [add_right_comm]
  cash only [(h.wall w ht).add_pd A hd]

private theorem psd (h : WallMixed f) (hc : Continuous f) {D} (hd : 0 ≤ D) :
    WallMono (fun A => f (A + D) - f A) := by
  intro A w _ ht
  have h' := (h.wall w ht).monotone
    ((hc.comp (continuous_id.add continuous_const)).sub hc)
    (show A ≤ A + D from le_add_of_nonneg_right hd)
  beta_reduce
  rw [add_right_comm]
  cash

theorem mixed (h : WallMixed f) (hc : Continuous f) : Term.Mixed f := by
  intro A D E hd he
  have h' := (h.psd hc he).monotone
    ((hc.comp (continuous_id.add continuous_const)).sub hc)
    (show A ≤ A + D from le_add_of_nonneg_right hd)
  cash

private theorem double (h : WallMixed f) (A) {D} (hd : D.PD) :
    f (A+D) - f A ≤ f (A+D+D) - f (A+D) :=
  (h.pd hd).add_pd A hd

private theorem small (h : WallMixed f) (A) {ε : ℝ} (he : 0 < ε) :
    ∃ D, D.PD ∧ f (A+D) - f A < ε := by
  by_contra! hn
  have every (n : ℕ) (D) (hd : D.PD) : 2^n * ε ≤ f (A+D) - f A := by
    induction n generalizing D with
    | zero => simpa using hn D hd
    | succ n ih =>
      have hm : ((2⁻¹:ℝ) • D).PD :=
        fun b => (hd b).smul (by norm_num : (0:ℝ)<2⁻¹)
      have g := h.double A hm
      rw [add_assoc, ← add_smul, show (2⁻¹:ℝ)+2⁻¹ = 1 by norm_num, one_smul] at g
      rw [pow_succ]
      cash only [g, ih _ hm]
  have hu := pd_eps (ι := ι) zero_lt_one
  rw [one_smul] at hu
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((f (A+1)-f A)/ε) one_lt_two
  exact ((div_lt_iff₀ he).mp hn).not_ge (every n _ hu)

theorem continuous (h : WallMixed f) (hm : WallMono f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun A => Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨D,hd,hs⟩ := h.small A he
  have plus : ∀ᶠ B in 𝓝 A, (A+D - B).PD :=
    (pd_op.preimage (show Continuous (fun B => A+D - B) from
      continuous_const.sub continuous_id)).mem_nhds
        (show (A+D-A).PD by simpa)
  have minus : ∀ᶠ B in 𝓝 A, (B - (A-D)).PD :=
    (pd_op.preimage (show Continuous (fun B => B - (A-D)) from
      continuous_id.sub continuous_const)).mem_nhds
        (show (A-(A-D)).PD by simpa)
  have hs' := h.double (A-D) hd
  rw [sub_add_cancel] at hs'
  filter_upwards [plus,minus] with B h₁ h₂
  rw [Real.dist_eq]
  cash only [hs, hs', hm.of_pd h₁, hm.of_pd h₂]

end WallMixed

end C05.DWidth
end OAI.NumberTheory.BSD

end

/-!
# Volume variation on diagrams and graded systems

Widths are `DWidth ι`. On a diagram satisfying pencil left exactness,
volume (fixed face) is continuous, monotone and has positive mixed
differences: a `DWidth.Profile`. Also a graded version.

On an arbitrary cut, we still have monotonicity along wall increments
(hence across PD increments; if continuous, across PSD increments).
Also an inequality in rank-one doubling from zero-volume positions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05

variable {ι : Bool → Type} [∀ b, Finite (ι b)] {C : Stage} {M : MarkAlg}

namespace DWidth

structure Profile (f : DWidth ι → ℝ) : Prop where
  continuous : Continuous f
  mono : Monotone f
  mixed : Term.Mixed f

theorem Profile.of_wall {f : DWidth ι → ℝ} (hm : WallMono f) (hd : WallMixed f) :
    Profile f :=
  let c := hd.continuous hm
  ⟨c, hm.monotone c, hd.mixed c⟩

theorem Profile.convex {f : DWidth ι → ℝ} (h : Profile f) (A) {D} (hd : 0 ≤ D) :
    ConvexOn ℝ Set.univ (fun t : ℝ => f (A + t • D)) :=
  h.mixed.convex_line h.continuous A hd

private theorem bound (A : DWidth ι) : A ≤ ‖A‖ • (1 : DWidth ι) :=
  fun b => (A b).le_norm_smul_one.trans
    (smul_le_smul_of_nonneg_right (norm_le_pi_norm A b) (Herm.pd_one.nonneg))

theorem Profile.diff_Ici {f : DWidth ι → ℝ} (h : Profile f) (A) :
    DifferentiableWithinAt ℝ f (Set.Ici A) A :=
  h.mixed.diff_Ici h.continuous A 1 (fun _ => Herm.pd_one.nonneg) bound

theorem Profile.diff_Iic {f : DWidth ι → ℝ} (h : Profile f) (A) :
    DifferentiableWithinAt ℝ f (Set.Iic A) A :=
  h.mixed.diff_Iic h.continuous A 1 (fun _ => Herm.pd_one.nonneg) bound

end DWidth

theorem DWidth.profile_vol {X : DWidth ι → C.Obj}
    (op : FLbl M ι → GOp X X)
    (degree : ∀ a, (op a).deg = a.deg)
    (comm : ∀ a b, Commute (op a) (op b))
    (pencil : ∀ {a b}, a.Pencil b → (op a).Lex (op b)) :
    DWidth.Profile (fun A => (X A).vol) := by
  have deg (w : DWall ι) {t : ℝ} (ht : 0 < t) :
      (op (.wall w t)).deg = t • w.cost :=
    (degree _).trans (FLbl.deg_wall w ht.le)
  have alt {w w' : DWall ι} (h : w.Alt w') {t} (ht : 0 < t) :
      (op (.wall w t)).deg = (op (.wall w' t)).deg := by
    rw [deg w ht, deg w' ht, h.cost]
  apply Profile.of_wall
  · intro A w t ht
    obtain ⟨w',h⟩ := w.exists_alt
    exact (pencil (.wall h ht ht)).joint.vol_mono (comm _ _)
      (by rw [deg w ht]) (by rw [deg w' ht, h.cost])
  · intro A w v t u ht hu
    obtain ⟨w',h⟩ := w.exists_alt
    obtain ⟨v',k⟩ := v.exists_alt
    rw [← deg w ht, ← deg v hu]
    exact (pencil (.wall h ht ht)).mixed (pencil (.wall k hu hu))
      (comm _ _) (comm _ _) (comm _ _) (comm _ _) (alt h ht) (alt k hu) A

namespace Rep

variable {ok : DFace ι → Prop} {d : Diagram M ι ok C}

theorem Pencils.profile (hd : d.Pencils) (f) :
    DWidth.Profile (fun A => (d.cell f A).vol) :=
  DWidth.profile_vol (d.op f) (d.deg_op f) (d.op_commute f) (hd f)

theorem Pencils.wallMono_len (hd : d.Pencils) (U : d.Cut) (f) :
    DWidth.WallMono (fun A => len (U.app ⟨f,A⟩)) := by
  intro A w t ht
  obtain ⟨w',h⟩ := w.exists_alt
  exact (hd f (.wall h ht ht)).joint.len_mono (d.op_commute ..)
    (by rw [deg_op, FLbl.deg_wall w ht.le])
    (by rw [deg_op, FLbl.deg_wall w' ht.le, h.cost])
    (U.closed_op ..) (U.closed_op ..)

private theorem double_lex {I : Type*} [AddCommGroup I] {X : I → C.Obj}
    {a b : GOp X X} (h : a.Lex b)
    {i j k : I} (ha : i + a.deg = j) (hb : i + b.deg = j) (hk : j + b.deg = k)
    {U : (X j).Cut} {V : (X k).Cut}
    (hua : (a.run j k).map U ≤ V) (hub : (b.run j k).map U ≤ V) :
    2 * len U ≤ len V + (X i).vol := by
  let g := (b.run j k ∘ₒ fst _ (X j)) - (a.run j k ∘ₒ snd (X j) _)
  let f := (a.run i j).prod (b.run i j)
  have hkern : g.ker ≤ f.range := by
    rintro ⟨x,y⟩ e
    obtain ⟨z,rfl,rfl⟩ := h.lift ha hb hk (x := x) (y := y) (sub_eq_zero.mp e)
    exact Obj.Hom.mem_range.mpr ⟨z,rfl⟩
  rw [two_mul, ← U.len_prod, ← g.rank]
  apply add_le_add
  · apply len_mono
    exact Obj.Hom.map_le.mpr fun _ hp =>
      V.sub_mem (Obj.Hom.map_le.mp hub hp.1) (Obj.Hom.map_le.mp hua hp.2)
  · exact (len_mono (inf_le_right.trans hkern)).trans (f.len_map_le ⊤)

end Rep

/-- A nonnegative multiple of a rank-one width. -/
def DWidth.Ray (P : DWidth ι) : Prop :=
  ∃ (b : Bool) (v : ι b → ℝ) (r : ℝ), 0 ≤ r ∧ P = DWidth.single b (r • Herm.outer v)

omit [∀ b, Finite (ι b)] in
theorem DWidth.Ray.smul {P : DWidth ι} (hp : P.Ray) {t : ℝ} (ht : 0 ≤ t) :
    (t • P).Ray := by
  obtain ⟨b,v,r,hr,rfl⟩ := hp
  exact ⟨b,v,t*r,mul_nonneg ht hr,by rw [mul_smul, single_smul t]⟩

omit [∀ b, Finite (ι b)] in
theorem DWidth.Ray.nonneg {P : DWidth ι} (hp : P.Ray) : 0 ≤ P := by
  obtain ⟨b,v,r,hr,rfl⟩ := hp
  exact single_nonneg (smul_nonneg hr (Herm.outer_nonneg _))

namespace Rep

variable {ok : DFace ι → Prop} {d : Diagram M ι ok C}

theorem Pencils.double_le (hd : d.Pencils) (U : d.Cut) (f)
    (hc : Continuous (fun A => len (U.app ⟨f,A⟩))) (A : DWidth ι)
    {P} (hp : P.Ray) :
    2 * len (U.app ⟨f,A+P⟩) ≤ len (U.app ⟨f,A+P+P⟩) + (d.cell f A).vol := by
  let F (D : DWidth ι) := len (U.app ⟨f,D⟩)
  change Continuous F at hc
  obtain ⟨b,v,r,hr,rfl⟩ := hp
  have ca : Continuous (fun P => A+P) := continuous_const.add continuous_id
  have cb : Continuous (fun P => F (A+P+P)) := hc.comp (ca.add continuous_id)
  have cc : Continuous (fun P => F (A+P)) := hc.comp ca
  refine DWidth.outer_wall
    (p := fun P => 2 * F (A+P) ≤ F (A+P+P) + (d.cell f A).vol)
    (isClosed_le (continuous_const.mul cc) (cb.add continuous_const))
    ?_ ?_ b v hr
  · rw [add_zero, add_zero, two_mul]
    exact add_le_add le_rfl (show len (U.app ⟨f,A⟩) ≤ len (⊤ : (d.cell f A).Cut) from
      len_mono le_top)
  · intro w t ht
    obtain ⟨w',h⟩ := w.exists_alt
    exact double_lex (hd f (.wall h ht ht))
      (by rw [deg_op, FLbl.deg_wall w ht.le])
      (by rw [deg_op, FLbl.deg_wall w' ht.le, h.cost])
      (by rw [deg_op, FLbl.deg_wall w' ht.le, h.cost])
      (U.closed_op ..) (U.closed_op ..)

end Rep
end OAI.NumberTheory.BSD.C05
