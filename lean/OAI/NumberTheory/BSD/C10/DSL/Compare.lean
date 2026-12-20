module
public import OAI.NumberTheory.BSD.C10.DSL.Rank
import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Matrix.Norms.Frobenius Topology NNReal

namespace OAI.NumberTheory.BSD.C10.Compare

@[expose] public section

/-- A realization without the split requirement. -/
structure Realization (p : PConfig) where
  q : PConfig
  hom : p.cfg.Hom q.cfg

variable {p q r : PConfig}

def ofView (v : p.View q) : Realization p :=
  ⟨q, v.hom⟩

def Realization.cov (u : Realization p) : QHerm p.A :=
  u.q.floor.submatrix u.hom.anc

instance : LE (Realization p) :=
  ⟨fun u v => ∃ h : u.q.cfg.Hom v.q.cfg, u.hom.trans h = v.hom⟩

def Reaches (u z : Realization p) : Prop :=
  ∃ v : Realization p, u ≤ v ∧ z ≤ v ∧ v.cov = z.cov

/-- Two views can reach a common third realization at any prescribed
strictly higher covariance. -/
def Amal (p : PConfig) : Prop :=
  ∀ {q r} (v : p.View q) (w : p.View r) (Z : QHerm p.A),
    (Z - v.cov).PD → (Z - w.cov).PD →
    ∃ z : Realization p, z.cov = Z ∧ Reaches (ofView v) z ∧ Reaches (ofView w) z

def rho {e : Engine} {E : e.P.External}
    (t : Formula e p.cfg E) (u : Realization p) : ℝ :=
  len (t.eval u.hom).lim / (e.sec u.q.cfg).lim.vol

/-- Monotonicity with a quantitative bound. -/
structure Drop (f : Realization p → ℝ) (W L : QHerm p.A → ℝ) : Prop where
  pos (u : Realization p) : 0 < W u.cov
  continuous : ContinuousOn W {X | X.PD}
  lip : LocallyLipschitzOn {X | X.PD} L
  mono {u v : Realization p} (h : u ≤ v) : f v ≤ f u
  bound {u v : Realization p} (h : u ≤ v) : W u.cov * (f u - f v) ≤ L u.cov - L v.cov

end

variable {p q r : PConfig}

public theorem Realization.pd (u : Realization p) : u.cov.PD :=
  u.q.floor_pd.submatrix u.hom.anc.injective

namespace Drop

variable {f : Realization p → ℝ} {W L : QHerm p.A → ℝ}
variable (d : Drop f W L)
include d

theorem eq {u v : Realization p} (h : u ≤ v) (hc : u.cov = v.cov) :
    f u = f v := by
  have j := d.bound h
  rw [← hc, sub_self] at j
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right j (d.pos u))) (d.mono h)

theorem reaches {u z : Realization p} (h : Reaches u z) :
    f z ≤ f u ∧ W u.cov * (f u - f z) ≤ L u.cov - L z.cov := by
  obtain ⟨v,h,g,c⟩ := h
  rw [d.eq g c.symm, ← c]
  exact ⟨d.mono h, d.bound h⟩

theorem compare (a : Amal p) (v : p.View q) (w : p.View r)
    (Z : QHerm p.A) (hv : v.cov ≤ Z) (hw : w.cov ≤ Z) :
    W v.cov * (f (ofView v) - f (ofView w)) ≤ L v.cov - L Z := by
  have hZ : Z.PD := (ofView v).pd.mono hv
  have hc := d.lip.continuousOn.continuousAt (QHerm.isOpen_pd.mem_nhds hZ)
  have ht : Tendsto (fun t : ℝ => Z + t • 1) (𝓝[>] 0) (𝓝 Z) := by
    simpa using ((show Continuous (fun t : ℝ => Z + t • 1) by fun_prop).tendsto 0
      ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto (tendsto_const_nhds.sub (hc.tendsto.comp ht))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hj {X} (h : X ≤ Z) : (Z + t • 1 - X).PD := by
    apply (QHerm.pd_one.smul ht).mono
    rw [add_comm, add_sub_assoc]
    exact le_add_of_nonneg_right (sub_nonneg.mpr h)
  obtain ⟨z,e,h,g⟩ := a v w _ (hj hv) (hj hw)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (d.reaches g).1 _) (d.pos (ofView v)).le).trans
    ((d.reaches h).2.trans_eq (congrArg (L v.cov - L ·) e))

theorem compare_le (a : Amal p) (v : p.View q) (w : p.View r) (h : w.cov ≤ v.cov) :
    f (ofView v) ≤ f (ofView w) := by
  have b := d.compare a v w v.cov le_rfl h
  rw [sub_self] at b
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (d.pos (ofView v)))

theorem local_bound (a : Amal p) (u : Realization p) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 u.cov, ∀ {q r} (v : p.View q) (w : p.View r),
      v.cov ∈ s → w.cov ∈ s →
      dist (f (ofView v)) (f (ofView w)) ≤ C * dist v.cov w.cov := by
  obtain ⟨K,s,hs,hK⟩ := d.lip u.pd
  have nh := QHerm.isOpen_pd.mem_nhds u.pd
  rw [QHerm.isOpen_pd.nhdsWithin_eq u.pd] at hs
  obtain ⟨b,hb,hb'⟩ := exists_between (d.pos u)
  have hw := (d.continuous.continuousAt nh).eventually (lt_mem_nhds hb')
  let up (z : QHerm p.A × QHerm p.A) := z.1 + dist z.1 z.2 • 1
  have hu : Tendsto up (𝓝 (u.cov,u.cov)) (𝓝 u.cov) := by
    have c : Continuous up := by unfold up; fun_prop
    simpa [up] using c.tendsto (u.cov,u.cov)
  obtain ⟨l,hl,r,hr,hh⟩ := mem_nhds_prod_iff.mp (hu hs)
  let t := (s ∩ {Z | b < W Z}) ∩ (l ∩ r)

  let C : ℝ≥0 := ⟨K * ‖(1 : QHerm p.A)‖ / b, by positivity⟩
  refine ⟨C, t, inter_mem (inter_mem hs hw) (inter_mem hl hr), ?_⟩
  have oneSide {q₁ q₂} (v : p.View q₁) (w : p.View q₂) (hv : v.cov ∈ t) (hw : w.cov ∈ t) :
      f (ofView v) - f (ofView w) ≤ C * dist v.cov w.cov := by
    apply le_of_mul_le_mul_left _ (d.pos (ofView v))
    let Z := up (v.cov,w.cov)
    have hvz : v.cov ≤ Z :=
      le_add_of_nonneg_right (smul_nonneg dist_nonneg QHerm.pd_one.nonneg)
    have hwz : w.cov ≤ Z := by
      unfold Z up
      rw [← sub_le_iff_le_add', dist_comm, dist_eq_norm]
      exact QHerm.le_norm_smul _
    apply (d.compare a v w Z hvz hwz).trans
    have hz : Z ∈ s := hh (a := (_, _)) ⟨hv.2.1,hw.2.2⟩
    refine (Real.sub_le_dist ..).trans ((hK.dist_le_mul _ hv.1.1 _ hz).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show b < W v.cov from hv.1.2).le (by positivity))
    dsimp only [Z, up]
    have he : b * C = K * ‖(1 : QHerm p.A)‖ := mul_div_cancel₀ _ hb.ne'
    rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg dist_nonneg,
      ← mul_assoc b, he, ← mul_assoc, mul_right_comm]
  intro q₁ q₂ v w hv hw
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨oneSide v w hv hw, by rw [dist_comm]; exact oneSide w v hw hv⟩

end Drop

variable {e : Engine} {E : e.P.External} {t : Formula e p.cfg E}
variable (a : Amal p) (d : ∃ W L, Drop (p := p) (rho t) W L)
include a d

public theorem rank_cov (v : p.View q) :
    p.rank v.cov t = rho t (ofView v) := by
  obtain ⟨_,_,d⟩ := d
  have h := p.chosen_cov v.cov ⟨⟨q,v,rfl⟩⟩
  exact le_antisymm (d.compare_le a _ _ h.ge) (d.compare_le a _ _ h.le)

variable (m : ∀ {X}, p.OK X → Nonempty (p.Model X))
include m

public theorem rank_antitone {X Y : QHerm p.A} (hX : p.OK X) (h : X ≤ Y) :
    p.rank Y t ≤ p.rank X t := by
  obtain ⟨_,_,d⟩ := d
  apply d.compare_le a (p.chosen Y).2 (p.chosen X).2
  rw [p.chosen_cov X (m hX), p.chosen_cov Y (m (hX.mono h))]
  exact h

public theorem rank_locallyLipschitzOn :
    LocallyLipschitzOn {X | p.OK X} (fun X => p.rank X t) := by
  obtain ⟨_,_,d⟩ := d
  intro X hX
  obtain ⟨⟨_,v,rfl⟩⟩ := m hX
  obtain ⟨C,s,hs,b⟩ := d.local_bound a (ofView v)
  refine ⟨C,_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs),
    lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  rintro Y ⟨hY,hY'⟩ Z ⟨hZ,hZ'⟩
  specialize b (p.chosen Y).2 (p.chosen Z).2
  rw [p.chosen_cov Y (m hY), p.chosen_cov Z (m hZ)] at b
  exact b hY' hZ'

end OAI.NumberTheory.BSD.C10.Compare
