module
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Decouple.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Project.Tangent
import OAI.NumberTheory.BSD.C10.Outer.Visible
import OAI.NumberTheory.BSD.C10.Stability.Reduction
import OAI.NumberTheory.BSD.C10.Stability.Peek
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C10.Loss.Stage

/-!
# Vertical pressure stability under spectators from the supply

We bound the pressure on the joint cube from above by bounding the
score **conditioned on spectator sample**. (Lower bound direct via
cylinder laws.)

* Reduction to template targets and template competitors.
* Express score via limiting caps on a PSD decomposition, hence via
  the sample mean of score with pointwise probe degrees.
* Condition on spectator sample; bound this conditional score
  by capturing the conditioned stage into an active selection.
-/

set_option autoImplicit false

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Transport OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Transport.External Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10
variable [DSL] [QueryAPI] [Decouple]
variable {e : Engine} [e.Good] [e.N.Master] [e.Queryable]
  {E F : e.External} {I J K : Idx} {Ω : Sample}

namespace XStage

variable (s : XStage I Ω)

/-- Score on formulas using probe list u, width t, penalty R. -/
def mark (u : K → QCol I) (t : ℝ) (R : Penalty (Formula e s.cfg E))
    (V : Formula e s.cfg E) : ℝ :=
  (∑ k, -capSup (s.rho 0) (s.W 0 (u k)) V) + t * s.rho 0 V -
    R.sum fun U => s.rho 0 V - s.rho 0 (V ⊓ U)

section
variable (u : K → QCol I) (t : ℝ) (R : Penalty (Formula e s.cfg E))
    (V : Formula e s.cfg E)

def sampleMark (x : Ω) : ℝ :=
  (∑ k, s.p.h (s.X x) (s.B * u k) V) + t * s.p.rank (s.X x) V -
    R.sum fun U => s.p.rank (s.X x) V - s.p.rank (s.X x) (V ⊓ U)

theorem mean_sampleMark :
    Ω.mean (s.sampleMark u t R V) = s.mark u t R V := by
  unfold sampleMark mark
  simp_rw [← varX_zero]
  rw [Sample.mean_sub,Sample.mean_add,Sample.mean_sum,Sample.mean_const_mul,
      Sample.mean_penalty_sum]
  simp_rw [mean_h s s.legal_zero, Sample.mean_sub]
  rfl

theorem integrable_sampleMark :
    MeasureTheory.Integrable (s.sampleMark u t R V) Ω.law :=
  ((MeasureTheory.integrable_finsetSum _ fun k _ => by
      simpa using s.integrable_h s.legal_zero V (u k)).add
    ((Ω.integrable_cont (s.rank_continuous_zero V)).const_mul _)).sub
    (Ω.integrable_cont (R.continuous_summed fun U =>
      (s.rank_continuous_zero V).sub (s.rank_continuous_zero (V ⊓ U))))

end

theorem mark_peek_le (r : XStage .unit Ω) (u : K → QCol I) (t : ℝ)
    (R : Penalty (Formula e (r.pow (I.sum J)).cfg E))
    (V : Formula e (r.pow (I.sum J)).cfg E) {c : ℝ}
    (h : ∀ y, (r.peek I J y).mark u t R V ≤ c) :
    (r.pow (I.sum J)).mark (fun k => Matrix.fromRows (u k) 0) t R V ≤ c := by
  rw [← mean_sampleMark]
  apply Sample.mean_elim_le (integrable_sampleMark ..)
  intro y
  specialize h y
  rw [← mean_sampleMark] at h
  unfold sampleMark at h
  simp_rw [peek_B] at h
  exact h

variable {s} {r : XStage I Ω}

theorem mark_move (f : s.Emb r) (a : E.Slot F) {b : ℝ}
    (hv : F.lim.vol = E.lim.vol * b)
    (u : K → QCol I) (t : ℝ) (R : Penalty (Formula e s.cfg E)) (V : Formula e s.cfg E) :
    r.mark u t (R.push fun U => (U.tr f.hom).grow a) ((V.tr f.hom).grow a)
      = s.mark u t R V * b := by
  have hr (U : Formula e s.cfg E) :
      r.rho 0 ((U.tr f.hom).grow a) = s.rho 0 U * b := by
    rw [r.rho_grow _ _ hv, f.rho_tr r.legal_zero]
  have hw (x : QCol I) (t : ℝ) (R : Penalty (Formula e s.cfg E)) :
      r.W 0 x t (R.push fun U => (U.tr f.hom).grow a) = s.W 0 x t R * b := by
    rw [← Penalty.push_push, r.W_grow r.legal_zero _ _ hv, f.W_tr r.legal_zero]
  have h (x : QCol I) :
      capSup (r.rho 0) (r.W 0 x) ((V.tr f.hom).grow a) =
        capSup (s.rho 0) (s.W 0 x) V * b := by
    refine capSup_eq_of_tendsto (r.W_ok r.legal_zero _) ?_
    refine (((s.capFinite s.legal_zero V x).tendsto (s.W_ok s.legal_zero x)).mul_const b).congr
      fun t => ?_
    exact (capCost_transport_mul _ b hr (hw x) V t t).symm
  simp only [mark, h, Penalty.push_sum, ← Formula.grow_inf, ← Formula.tr_inf, hr,
    ← neg_mul, ← Finset.sum_mul, ← mul_assoc, ← sub_mul, ← add_mul, Penalty.sum_mul]

end XStage

namespace XSystem
variable (X : XSystem e Ω) {i : X.Sel}

/-- Capture principle for score under extension. If we have a bound
at every higher selection, it holds also at split extensions with
extra amplifier from the supply (scaling by volume). -/
theorem mark_extension [Nonempty I]
    (u : K → QCol I) (t : ℝ) (R : Penalty (X.Tpl i I E)) {c : ℝ}
    (bound : ∀ j (h : i ≤ j) (V : X.Tpl j I E),
      (X.space j I).mark u t (R.push (X.lift h)) V ≤ c)
    {r : XStage I (Ω.pow I)}
    (f : (X.space i I).Emb r) (hs : ∃ loc, r.Split (.pow I Ω) loc ∧
      ∀ a, loc (f.anc a) = a.1)
    (hF : X.supply.Has F) (hv : 0 < F.lim.vol)
    {G : e.External} (p : (X.total i I E).Slot G)
    (iso : X.total i I E ⊗ₓ F ≅ₓ G)
    (hiso : (External.Slot.iso iso).comp (.left _ _) = p)
    (V : Formula e r.cfg G) :
    r.mark u t (R.push fun U => (U.tr f.hom).grow p) V ≤ c * F.lim.vol := by
  obtain ⟨loc,hr,hf⟩ := hs
  obtain ⟨w⟩ := X.widen f loc hr hf F hF hv
  let a := (w.slot E).comp (.iso iso.symm)
  have ha : a.comp p = X.liftSlot w.le I E := by
    rw [← hiso, ← w.slot_under]
    unfold a
    rw [External.Slot.comp_assoc, ← External.Slot.comp_assoc
      (.iso iso.symm), ← External.Slot.iso_trans]
    simp
  have hvol : (X.total w.j I E).lim.vol = G.lim.vol * F.lim.vol⁻¹ :=
    (w.vol E).trans (congrArg (· * _) iso.lim.vol_eq)
  rw [← div_le_iff₀ hv, div_eq_mul_inv, ← XStage.mark_move w.emb a hvol,
    Penalty.push_push]
  have hu (U : X.Tpl i I E) :
      (((U.tr f.hom).grow p).tr w.emb.hom).grow a = X.lift w.le U := by
    rw [Formula.tr_grow, ← Formula.grow_comp, Formula.tr_tr,
      ← XStage.Emb.trans_hom, w.emb_under, ha, lift_apply]
  simp_rw [hu]
  apply bound

/-- Score bound on the joint cube for templates, with left penalty.
Reduce to higher selections on the active cube. -/
theorem mark_joint [Nonempty I]
    (u : K → QCol I) (t : ℝ) (R : Penalty (X.Tpl i I E)) {c : ℝ}
    (bound : ∀ j (h : i ≤ j) (V : X.Tpl j I E),
      (X.space j I).mark u t (R.push (X.lift h)) V ≤ c)
    (hF : X.supply.Has F) (hv : 0 < F.lim.vol)
    (V : X.Tpl i (I.sum J) (E ⊗ₓ F)) :
    (X.space i (I.sum J)).mark (fun k => Matrix.fromRows (u k) 0) t
      (R.push (X.push i .inl (.left E F))) V ≤ c * F.lim.vol := by
  apply XStage.mark_peek_le
  intro y
  rw [← X.total_vol i J F]
  exact X.mark_extension u t R bound ((X.stage i).peekEmb I J y)
    ((X.stage i).split_peek I J y) (X.total_mem i J hF) (by rwa [total_vol])
    (X.pushSlot i (J := I.sum J) (I := I) .inl (.left E F))
    (X.totalPair i I J (I.sum J) (.refl _) (.refl (E ⊗ₓ F)))
    (X.iso_totalPair_left i I J (I.sum J) (.refl _) (.refl (E ⊗ₓ F))) V

end XSystem

variable {X : XSystem e Ω}
  {M : Stage} [M.Tensor] [M.Full]
  {P : Carrier e.L M} {O : Outer X P} [O.Good]

namespace Stability
variable [Nonempty I] {π : P.Profile} (h : O.Film π)
include h
open QHerm

omit [DSL] [QueryAPI] [Decouple] [e.Good] [e.N.Master] [e.Queryable] in
theorem mark_eq_score (u : K → QCol I) {Z : QHerm I} (hZ : 0 ≤ Z)
    (hu : Z = ∑ k, rankOne (u k)) (t : ℝ)
    (i : X.Sel) (R : Penalty (X.Tpl i I E)) (V : X.Tpl i I E) :
    (X.space i I).mark u t R V =
      ((π.D I E.lim).scalar Z hZ).d (O.embed i V) + t * len (O.embed i V)
        - (R.push (O.embed i)).cost (O.embed i V) := by
  simp only [XStage.mark, QDegree.d_scalar, hu, inner_sum, inner_rankOne, h.eval_embed,
    Penalty.cost, Penalty.push_sum, gap, ← O.embed_inf, O.len_embed]

omit [DSL] [QueryAPI] [Decouple] [e.Good] [e.N.Master] [e.Queryable] in
theorem bound_active (u : K → QCol I) {Z : QHerm I} (hZ : 0 ≤ Z)
    (hu : Z = ∑ k, rankOne (u k)) (t : ℝ)
    (i : X.Sel) (R : Penalty (X.Tpl i I E))
    (j : X.Sel) (ij : i ≤ j) (V : X.Tpl j I E) :
    (X.space j I).mark u t (R.push (X.lift ij)) V ≤
      ((π.D I E.lim).scalar Z hZ).pressure t (R.push (O.embed i)) := by
  rw [mark_eq_score h u hZ hu, Penalty.push_push]
  simp_rw [O.embed_lift]
  exact Degree.le_pressure _ (h.reg_embed j V) t _

variable [M.TensorFlat] [M.TensorVol] [CubeAPI]

omit [DSL] [QueryAPI] [Decouple] [e.Good] [e.N.Master] [e.Queryable] [Nonempty I] h in
theorem spectator (O : Outer X P) [O.Good]
    (F : e.External) (i : X.Sel) (U : X.Tpl i I E) :
    O.embed i (X.push i (J := I.sum J) .inl (.left E F) U) =
      (P.blk I J E.lim F.lim).left (O.embed i U) := by
  rw [O.embed_push, External.Slot.left_lim, P.ops.slot_block_left,
    Slot.comp_cut, Slot.left_cut, Slot.iso_cut]
  change _ = (P.block I J E.lim F.lim).symm.symm.map (O.embed i U ⊗ₛ ⊤)
  rw [Obj.Iso.symm_symm]

omit h [Nonempty I] [DSL] [QueryAPI] [Decouple] [CubeAPI] in
theorem block_decomp (u : K → QCol I) :
    (∑ k, rankOne (u k)).block 0 (0 : QHerm J) =
      ∑ k, rankOne (Matrix.fromRows (u k) 0) := by
  refine QHerm.ext (Matrix.ext ?_)
  rintro (i|i) (j|j) <;> simp [Matrix.sum_apply, Matrix.mul_apply]

variable [Nonempty J]

theorem bound_joint {Z : QHerm I} (hZ : 0 ≤ Z) (hz)
    (t : ℝ) (i : X.Sel) (R : Penalty (X.Tpl i I E))
    (hF : X.supply.Has F) (hv : 0 < F.lim.vol)
    (V : X.Tpl i (I.sum J) (E ⊗ₓ F)) :
    let D := (π.D I E.lim).scalar Z hZ
    let D' := (π.D (I.sum J) (E.lim ⊗ₒ F.lim)).scalar (Z.block 0 0) hz
    let p := R.push (O.embed i)
    let q := p.push (P.blk I J E.lim F.lim).left
    let a := O.embed i V
    D'.d a + t * len a - q.cost a ≤ D.pressure t p * F.lim.vol := by
  obtain ⟨u,rfl⟩ := exists_sum_rankOne hZ
  have b := X.mark_joint (K := I) u t R
    (bound_active h (K := I) u hZ rfl t i R) hF hv V
  rw [mark_eq_score h _ hz (block_decomp (K := I) u), Penalty.push_push] at b
  simp_rw [spectator] at b
  dsimp only
  rw [Penalty.push_push]
  exact b

variable [P.Good]

theorem pressure_eq (v : π.Vertical) (hF : X.supply.Has F)
    (Z : QHerm I) (hZ : 0 ≤ Z) (hz)
    (t : ℝ) (p : Penalty (P.cube I E.lim).Cut)
    (hp : ∀ a ∈ p, (π.D I E.lim).reg a) :
    ((π.D (I.sum J) (E.lim ⊗ₒ F.lim)).scalar (Z.block 0 0) hz).pressure t
        (p.push (P.blk I J E.lim F.lim).left) =
      ((π.D I E.lim).scalar Z hZ).pressure t p * total (P.cube J F.lim).Cut := by
  refine (v.grid_left I J _ _ Z hZ hz).pressure_left_of_dense
    (by rw [QDegree.d_scalar,inner_zero_right]) (O.image I E) (O.image (I.sum J) (E ⊗ₓ F))
    ?_ t p (fun a ha => (h.vis I E a).mpr (π.visible (hp a ha))) ?_
  · intro a ha
    obtain ⟨i,V,_,_,_,ht,_,hd⟩ := h.approx_seq ⊥ (I.sum J) (E ⊗ₓ F) ha
    exact ⟨_,fun n => O.embed_mem_image (i n) (V n),ht,hd.inner tendsto_const_nhds⟩
  · have hv : total (P.cube J F.lim).Cut = F.lim.vol := P.vol_cube J F.lim
    rw [hv]
    intro hv q hq b hb
    obtain ⟨i,⟨R,rfl⟩,V,rfl⟩ :=
      ((O.exists_penalty q hq).and (O.eventually_mem_range hb)).exists
    exact bound_joint h hZ hz t i R hF hv V

end Stability

public theorem Outer.Film.vertical_stability
    [M.TensorFlat] [M.TensorVol] [CubeAPI] [P.Good]
    {π : P.Profile} (h : O.Film π) (v : π.Vertical) :
    π.Stable X.supply := by
  rintro _ ⟨F,hF,rfl⟩ I J _ _ A
  exact Stability.pressure_eq (E := .ofLim e.ultra A) h v hF

end OAI.NumberTheory.BSD.C10
