module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lands
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
import Mathlib.Topology.Instances.Real.Lemmas
import OAI.MathematicalPhysics.NewtonianGravity.NC.PairsNC
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Encounter data: NC computations, analyticity and open good-point loci
-/

@[expose] public section
noncomputable section

/-! ## NC computations -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

open NC Filter Topology
open scoped FastNormed FastBox FastBoxCLM FastCoord

set_option maxSynthPendingDepth 3

variable {D : Dim}

namespace Weights

lemma ncAt_mu (w : D.Weights) : NCAt mu w :=
  (NCAt.zero.pair (NCAt.id (x := w)).fst).param_mass

namespace Pos

variable {w : D.Weights} (h : w.Pos)
include h

lemma eventually : ∀ᶠ v : D.Weights in 𝓝 w, v.Pos := by
  have m : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v.mu i := eventually_all.mpr fun i =>
    ((ncAt_mu w).apply i).continuousAt.eventually (lt_mem_nhds (h.mu i))
  have b : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v.2 i := eventually_all.mpr fun i =>
    ((NCAt.id (x := w)).snd.apply i).continuousAt.eventually (lt_mem_nhds (h.beta i))
  filter_upwards [m, b] with v hv hv' using ⟨hv, hv'⟩

lemma ncAt_M : NCAt M w := by
  unfold M
  nc
  exact h.den_pos.ne'

lemma ncAt_mass (I : D.Idx) : NCAt (fun v : D.Weights => v.mass I) w := by
  refine NCAt.pi fun i => ?_
  obtain ⟨a | j, rfl⟩ := I.lab.surjective i
  · simp only [show I.lab (.inl a) = I.body a from rfl, mass_body]
    exact h.ncAt_M.mul ((ncAt_mu w).apply a)
  · simp only [show I.lab (.inr j) = I.ext j from rfl, mass_ext]
    exact h.ncAt_M.mul ((NCAt.id (x := w)).snd.apply j)

lemma ncAt_site (I : D.Idx) : NCAt (fun v : D.Weights => v.site I) w := by
  refine NCAt.pi fun i => ?_
  obtain ⟨_ | j, rfl⟩ := I.station.surjective i
  · simp only [site_merged]
    exact h.ncAt_M
  · simp only [site_ext]
    exact h.ncAt_M.mul ((NCAt.id (x := w)).snd.apply j)

end Pos

lemma ncAt_ofMass (I : D.Idx) {m : Mass D.Body} (h : m.Pos) : NCAt (ofMass I) m := by
  have M : NCAt I.M m :=
    NCAt.sum (x := m) (s := Finset.univ) (r := fun p i => p (I.body i))
      (fun i _ => (NCAt.id (x := m)).apply _)
  have pos : 0 < I.M m :=
    Finset.sum_pos (fun a _ => h (I.body a)) Finset.univ_nonempty
  unfold ofMass
  have q i := ((NCAt.id (x := m)).apply i).div M pos.ne'
  exact ((q _).pair (q _)).pair (NCAt.pi fun _ => q _)

end Weights

namespace Inputs

lemma ncAt_B (I : D.Idx) {θ : D.Inputs} {y : D.Stick}
    (hw : θ.w.Pos) (hy : y ∈ Y.dom _ _) :
    NCAt (fun x : D.Inputs × D.Stick => x.1.B I x.2) (θ, y) := by
  have c := NCAt.id (x := (θ, y))
  have site := c.fst.snd.fst.andThen (hw.ncAt_site I)
  have energy := Y.nc_H site c.fst.fst.fst c.snd (hw.site_pos I) hy
  exact energy.sub c.fst.snd.snd

namespace Good

variable {θ : D.Inputs} {I : D.Idx} {b : D.Base} (h : θ.Good I b)
include h

private lemma massNC :
    NCAt (fun x : D.Inputs × D.Stick => x.1.w.M) (θ, b.1) :=
  (NCAt.id (x := (θ, b.1))).fst.snd.fst.andThen h.pos.ncAt_M

lemma eventually : ∀ᶠ x : D.Inputs × D.Base in 𝓝 (θ, b), x.1.Good I x.2 := by
  have p := NCAt.id (x := (θ, b))
  have v := (p.fst.pair p.snd.fst).andThen (ncAt_B I h.pos h.dom)
  filter_upwards [p.fst.snd.fst.continuousAt.eventually h.pos.eventually,
    p.snd.fst.continuousAt.eventually (Y.isOpen_dom.mem_nhds h.dom),
    p.snd.snd.continuousAt.eventually_ne h.spin,
    v.continuousAt.eventually (lt_mem_nhds h.B_pos)]
    with x hw hd hs hB using ⟨hw, hd, hs, hB⟩

lemma ncAt_c :
    NCAt (fun x : D.Inputs × D.Stick => x.1.c I x.2) (θ, b.1) := by
  have z : NCAt (fun _ => (2 : ℝ)) (θ, b.1) := by nc
  exact ((z.mul (ncAt_B I h.pos h.dom)).div h.massNC h.M_pos.ne').sqrt
    (div_pos (mul_pos zero_lt_two h.B_pos) h.M_pos).ne'

lemma ncAt_sc :
    NCAt (fun x : D.Inputs × D.Stick => x.1.sc I x.2) (θ, b.1) :=
  (h.massNC.pow 2).div h.ncAt_c h.c_pos.ne'

lemma ncAt_len :
    NCAt (fun x : D.Inputs × D.Stick => x.1.len I x.2) (θ, b.1) :=
  h.massNC.div (h.ncAt_c.pow 2) (pow_ne_zero _ h.c_pos.ne')

lemma ncAt_time :
    NCAt (fun x : D.Inputs × D.Stick => x.1.time I x.2) (θ, b.1) :=
  h.massNC.div (h.ncAt_c.pow 3) (pow_ne_zero _ h.c_pos.ne')

lemma ncAt_units :
    NCAt (fun x : D.Inputs × D.Stick => x.1.units I x.2) (θ, b.1) :=
  h.massNC.pair h.ncAt_c

lemma ncAt_j :
    NCAt (fun x : D.Inputs × D.Base => x.1.j I x.2) (θ, b) := by
  have p := NCAt.id (x := (θ, b))
  exact p.snd.snd.Spinor_I.div ((p.fst.pair p.snd.fst).andThen h.ncAt_sc) h.sc_pos.ne'

lemma ncAt_α :
    NCAt (fun x : D.Inputs × D.Base => x.1.α I x.2) (θ, b) :=
  h.ncAt_j.pair (NCAt.id (x := (θ, b))).fst.snd.fst.fst

lemma ncAt_cf :
    NCAt (fun x : D.Inputs × D.Base => x.1.cf I x.2) (θ, b) := by
  have p := NCAt.id (x := (θ, b))
  have u := p.fst.pair p.snd.fst
  have l := (u.andThen h.ncAt_len).inv h.len_pos.ne'
  have c := (u.andThen h.ncAt_c).inv h.c_pos.ne'
  have f := (p.snd.snd.Spinor_frame D.hd h.spin).adjoint
  have site := p.fst.snd.fst.andThen (h.pos.ncAt_site I)
  have X := Y.nc_relPos I.visit p.snd.fst
  have T := Y.nc_relVel I.visit site p.snd.fst (h.pos.site_pos I)
  unfold cf
  refine h.ncAt_α.pair (p.fst.snd.fst.snd.pair (NCAt.pair ?_ ?_))
  · exact NCAt.pi fun i => l.smul (f.clm_apply (X.apply i))
  · exact NCAt.pi fun i => c.smul (f.clm_apply (T.apply i))

end Good

lemma isOpen_good (I : D.Idx) : IsOpen {x : D.Inputs × D.Base | x.1.Good I x.2} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h

end Inputs

namespace CF

private lemma weightNC (p : D.CF) : NCAt CF.w p :=
  let c := NCAt.id (x := p)
  c.fst.snd.pair c.snd.fst

namespace Good

variable {p : D.CF} (h : p.Good) (I : D.Idx) (ξ : D.Field)
include h

lemma eventually : ∀ᶠ q : D.CF in 𝓝 p, q.Good := by
  have v : ∀ᶠ q : D.CF in 𝓝 p, q.1.Valid :=
    continuous_fst.continuousAt.eventually
      (Two.Final.Param.isOpen_valid.mem_nhds h.valid)
  have u : ∀ᶠ q : D.CF in 𝓝 p, q.Mem :=
    continuous_snd.continuousAt.eventually h.toMem.eventually
  exact (u.and v).mono fun _ h => ⟨h.1, h.2⟩

lemma ncAt_refSpinor : NCAt refSpinor p := by
  have z : NCAt (fun _ => (2 : ℝ)) p := by nc
  have u : NCAt (fun _ => Spinor.one D.d) p := by nc
  have r := ((NCAt.id (x := p)).fst.fst).sqrt h.j_pos.ne'
  exact ((z.mul r).mul ((weightNC p).andThen h.pos.ncAt_M)).smul u

variable {s : Spinor D.d} (hs : s ≠ 0)
include hs

lemma ncAt_c :
    NCAt (fun x : D.CF × Spinor D.d => x.1.c x.2) (p, s) := by
  have d := NCAt.id (x := (p, s))
  have m := d.fst.andThen ((weightNC p).andThen h.pos.ncAt_M)
  exact (d.fst.fst.fst.mul (m.pow 2)).div d.snd.Spinor_I (Spinor.I_pos hs).ne'

lemma ncAt_len :
    NCAt (fun x : D.CF × Spinor D.d => x.1.len x.2) (p, s) := by
  have d := NCAt.id (x := (p, s))
  have m := d.fst.andThen ((weightNC p).andThen h.pos.ncAt_M)
  exact m.div ((h.ncAt_c hs).pow 2) (pow_ne_zero _ (h.c_pos hs).ne')

lemma ncAt_base :
    NCAt (fun x : D.CF × Spinor D.d => x.1.base I x.2) (p, s) := by
  have d := NCAt.id (x := (p, s))
  have site := d.fst.andThen ((weightNC p).andThen (h.pos.ncAt_site I))
  have f := d.snd.Spinor_frame D.hd hs
  unfold base
  refine NCAt.pair (Y.nc_ofRel I.visit site (NCAt.pair (NCAt.pi ?_) (NCAt.pi ?_))
    (h.pos.site_pos I)) d.snd
  · exact fun i => (h.ncAt_len hs).smul (f.clm_apply (d.fst.snd.snd.fst.apply i))
  · exact fun i => (h.ncAt_c hs).smul (f.clm_apply (d.fst.snd.snd.snd.apply i))

lemma ncAt_inputs :
    NCAt (fun x : D.CF × D.Field × Spinor D.d =>
      x.1.inputs I x.2.1 x.2.2) (p, ξ, s) := by
  have d := NCAt.id (x := (p, ξ, s))
  have w := d.fst.andThen (weightNC p)
  have u := d.fst.pair d.snd.snd
  have ho := Y.nc_H (w.andThen (h.pos.ncAt_site I)) d.snd.fst.fst
    (u.andThen (h.ncAt_base I hs)).fst (h.pos.site_pos I) (h.base_dom I hs)
  have m := w.andThen h.pos.ncAt_M
  have v := m.mul ((u.andThen (h.ncAt_c hs)).pow 2)
  have z : NCAt (fun _ => (2 : ℝ)) (p, ξ, s) := by nc
  exact d.snd.fst.pair (w.pair (ho.sub (v.div_const z)))

end Good

lemma isOpen_good (D : Dim) : IsOpen {p : D.CF | p.Good} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h

end CF

theorem ncAt_slowData (D : Dim) (b : D.Base) : NCAt D.slowData b :=
  NCAt.id.fst.pair (NCAt.id.snd.Spinor_J D.hd)

theorem Inputs.Good.ncAt_recover {θ : D.Inputs} {I} {b} (h : θ.Good I b) :
    NCAt (D.recover I) (θ, D.slowData b) := by
  have hn : b.2.J ≠ 0 := norm_pos_iff.mp ((Spinor.norm_J D.hd b.2).symm ▸ h.I_pos)
  have x := NCAt.id (x := (θ, D.slowData b))
  exact ((x.snd.snd.norm hn).div
    ((x.fst.pair x.snd.fst).andThen h.ncAt_sc) h.sc_pos.ne').pair x.fst.snd.fst.fst

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open NC
open scoped FastCore

variable {D : Dim} {a : D.Args} {I : D.Idx}

theorem nc_loc (ha : a.1.Good I a.2.1) :
    NCAt (fun z : D.Args => z.loc I) a := by
  have x := NCAt.id (x := a)
  exact ((x.fst.pair x.snd.fst).andThen ha.ncAt_α).pair
    (x.snd.snd.andThen (NCConst.pairsPC _).ncAt)

theorem analytic_loc (h : a.1.Good I a.2.1) :
    AnalyticAt ℝ (fun a : D.Args => a.loc I) a :=
  (nc_loc h).analyticAt

end OAI.MathematicalPhysics.NewtonianGravity.Three

namespace OAI.MathematicalPhysics.NewtonianGravity.Spinor

open scoped Real

theorem yaw_period (d) : Function.Periodic (@Spinor.yaw d) (4 * π) := by
  intro y
  rw [show y + 4 * π = y + 2 * π + 2 * π by ring,
    Spinor.yaw_add_two_pi, Spinor.yaw_add_two_pi, neg_neg]

end OAI.MathematicalPhysics.NewtonianGravity.Spinor

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

open scoped FastNormed FastBox FastBoxCLM FastCoord

open Set NC
open scoped Real

variable (D : Dim)

lemma deckBase_involutive : Function.Involutive D.deckBase :=
  fun b => Prod.ext rfl (neg_neg b.2)

lemma deckBox_involutive : Function.Involutive D.deckBox :=
  fun x => Prod.ext (D.deckBase_involutive x.1) rfl

lemma yaw_periodic : Function.Periodic D.yaw (4 * π) := by
  intro θ
  rw [yaw, Spinor.yaw_period]; rfl

lemma yaw_two_pi_mul_int (m : ℤ) :
    D.yaw (2 * π * m) = 1 ∨ D.yaw (2 * π * m) = D.deckBase := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [show 2 * π * ↑(k + k) = 0 + (k : ℝ) * (4 * π) by push_cast; ring,
      D.yaw_periodic.int_mul k, D.yaw_zero]
  · right
    rw [show 2 * π * ↑(2 * k + 1) = 2 * π + (k : ℝ) * (4 * π) by push_cast; ring,
      D.yaw_periodic.int_mul k, D.yaw_two_pi]

lemma ncAt_yaw (θ : ℝ) : NCAt D.yaw θ := by
  unfold yaw; nc

lemma yaw_neg_yaw (θ : ℝ) (b : D.Base) :
    D.yaw (-θ) (D.yaw θ b) = b := by
  rw [← yaw_add, neg_add_cancel, yaw_zero]; rfl

lemma yaw_yaw_neg (θ : ℝ) (b : D.Base) :
    D.yaw θ (D.yaw (-θ) b) = b := by
  rw [← yaw_add, add_neg_cancel, yaw_zero]; rfl

lemma analyticAt_yaw (θ : ℝ) : AnalyticAt ℝ D.yaw θ := (D.ncAt_yaw θ).1

lemma continuous_yaw : Continuous D.yaw :=
  continuous_iff_continuousAt.mpr fun θ => (D.analyticAt_yaw θ).continuousAt

lemma compact_range_yaw : IsCompact (range D.yaw) :=
  D.yaw_periodic.compact_of_continuous (by positivity) D.continuous_yaw

lemma exists_bound_yaw : ∃ C > 0, ∀ θ, ‖D.yaw θ‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := D.compact_range_yaw.isBounded.exists_pos_norm_le
  exact ⟨C, hC, fun θ => h _ ⟨θ, rfl⟩⟩

/-- Saturation of an environment under yaw. -/
def yawImage (K : D.Env) : D.Env :=
  (fun z => (z.2.1, z.1 z.2.2)) '' (range D.yaw ×ˢ K)

lemma mem_yawImage {K : D.Env} {v b} (h : (v, b) ∈ K) (θ : ℝ) :
    (v, D.yaw θ b) ∈ D.yawImage K :=
  ⟨(D.yaw θ, v, b), ⟨⟨θ, rfl⟩, h⟩, rfl⟩

lemma subset_yawImage (K : D.Env) : K ⊆ D.yawImage K := by
  rintro ⟨v, b⟩ h
  have := D.mem_yawImage h 0
  rw [yaw_zero] at this
  exact this

variable {D}

lemma Bounded.yawImage {I : D.Idx} {K} (h : Bounded I K) : Bounded I (D.yawImage K) where
  compact := (D.compact_range_yaw.prod h.compact).image
    (continuous_snd.fst.prodMk (continuous_fst.clm_apply continuous_snd.snd))
  good := by
    rintro _ ⟨⟨_, v, b⟩, ⟨⟨θ, rfl⟩, hb⟩, rfl⟩
    exact (h.good _ hb).yaw θ

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim

end
end

/-! ## Variation of action and time -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.Inputs
open scoped FastCore

variable {D : Dim}

private theorem sc_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (fun x => m ^ 2 / √(2 * x / m)) (-(m / (√(2 * x / m)) ^ 3)) x := by
  have h : 0 < 2 * x / m := by positivity
  have hp := Real.sqrt_pos.mpr h
  have h' := (((hasDerivAt_id' x).const_mul 2).div_const m).sqrt h.ne'
  convert! (hasDerivAt_const x (m ^ 2)).div h' hp.ne' using 1
  field_simp
  ring

/-- Changing energy through sticking data. -/
theorem Good.fderiv_sc {θ : D.Inputs} {I} {b} (h : θ.Good I b) :
    fderiv ℝ (θ.sc I) b.1 = -(θ.time I b.1 • fderiv ℝ (θ.B I) b.1) := by
  have hb : AnalyticAt ℝ (θ.B I) b.1 :=
    ((ncAt_B I h.pos h.dom).analyticAt.comp_of_eq
      ((analyticAt_const (v := θ)).prod (analyticAt_id (z := b.1))) rfl :)
  have hd := (sc_deriv h.pos.M_pos h.B_pos).comp_hasFDerivAt b.1
    hb.differentiableAt.hasFDerivAt
  have hn := neg_smul (θ.time I b.1) (fderiv ℝ (θ.B I) b.1)
  exact hd.fderiv.trans hn

end OAI.MathematicalPhysics.NewtonianGravity.Three.Dim.Inputs

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Dim

variable {D : Dim} {I : D.Idx} {ι : Type} {l : Filter ι} {e : ι → D.Inputs × D.Base}

lemma Lands.env (he : Lands e l (region I)) :
    ∃ K, Bounded I K ∧ ∀ᶠ i in l, e i ∈ K := by
  obtain ⟨K, hk, hg, h⟩ := he.exists_compact (P := fun p => p.1.Good I p.2)
    (fun _ hp => Inputs.Good.eventually hp)
  exact ⟨K, ⟨hk, hg⟩, h⟩

lemma Dim.Bounded.lands {K} (h : Bounded I K) (he : ∀ᶠ i in l, e i ∈ K) :
    Lands e l (region I) :=
  (Lands.of_mem h.compact he).mono fun _ hp => h.good _ hp

end OAI.MathematicalPhysics.NewtonianGravity.Three
