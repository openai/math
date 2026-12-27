module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Results

/-!
# Top prices near the boundary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module Filter Band

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]
variable {w : K}
variable (c : Coord V) (hw : ‖w‖ < 1)
local notation "E" => c.et w hw
local notation "A" => CRep.liveTrio (c.et w hw)


def edgeProj : (A).H1 →ₗ[K] c.coker w (pt d) :=
  (c.cokerRes w (core_d p)).comp (c.etProj w hw)

structure Sharp (η : ℝ) : Prop where
  trim : TrimPoint c hw (η^2)
  to_edge (z : (A).Z) : ∃ y,
    c.qv w (pt d) y = edgeProj c hw ((A).q1 z) ∧ ‖y‖ ≤ η^2 * ‖z.val‖
  of_edge (r : ℝ) (hr : 0 < r) (x y) (h : c.qv w (pt d) y = edgeProj c hw x)
    (hy : ‖y‖ ≤ r) : ∃ z, (A).q1 z = x ∧ ‖z.val‖ ≤ η^3 * r


omit [CompleteSpace K] [IsModuleTopology ℚ_[p] V] in
lemma restrict_le (x) : ‖Box.right p K (c.res (core_d p)) x‖ ≤ ‖x‖ := by
  rw [← one_mul ‖x‖]
  refine Box.right_bound _ _ _ zero_le_one (fun y => ?_) x
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => (B.norm_res _ _).trans (norm_le_pi_norm y.val i))

theorem sharp_event (hc : c.Integral) (η : ℝ) (hη : 1 < η) :
    ∀ᶠ n in atTop, ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (w : K) (hw : ‖w‖ < 1), ‖w‖ = B.radX p d n → Sharp c hw η := by
  filter_upwards [c.boundary hc η hη] with n hn
  intro F _ _ _ _ w hw hr
  obtain ⟨hi,hv,hb,hdetect⟩ := hn F w hr
  obtain ⟨lower,lift,to_rep,of_rep⟩ := c.et_bound hc w hw η hη hv hb
  constructor
  · obtain ⟨h0,h2⟩ := c.cube_acyclic_edges hv.2 hi 1
    exact ⟨one_le_pow₀ hη.le, (c.et_map_quasi w hw).pure_iff.mp ⟨h0,h2⟩, lower, lift⟩
  · intro z
    obtain ⟨y,e,hy⟩ := to_rep z
    rw [edgeProj, LinearMap.comp_apply, e, c.cokerRes_qv]
    exact ⟨_,rfl,(restrict_le ..).trans hy⟩
  · intro r hr x y h hy
    obtain ⟨a,ha⟩ := c.qv_surjective w (core p) (c.etProj w hw x)
    rw [edgeProj, LinearMap.comp_apply, ← ha, c.cokerRes_qv] at h
    obtain ⟨t,ht⟩ := (c.qv_eq w).mp h.symm
    obtain ⟨t',ht'⟩ := hdetect a r hr ⟨t, by rw [ht, sub_sub_cancel]; exact hy⟩
    obtain ⟨z,ez,hz⟩ := of_rep (a - c.v w (core p) t')
    have inj : Function.Injective (c.etProj w hw) :=
      (c.proj_bijective hv 1).1.comp (c.etEquiv w hw).symm.injective
    refine ⟨z, inj ?_, hz.trans ?_⟩
    · rw [ez, map_sub, c.qv_v, sub_zero, ha]
    · rw [pow_succ η 2, mul_assoc]
      exact mul_le_mul_of_nonneg_left ht' (sq_nonneg _)

variable {c hw} {hc : c.Integral} {s : Seed hc}
variable {ι : Type} [Fintype ι] {η : ℝ}

section
variable {V' : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V']
variable {c' : Coord V'} {hc' : c'.Integral} {s' : Seed hc'}
local notation "A'" => CRep.liveTrio (c'.et w hw)

lemma edge_bound
    (b : Model s hw) (b' : Model s' hw)
    (x : Basis ι K (A).H1) (x' : Basis ι K (A').H1)
    {ρ : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (h : Sharp c hw η) (h' : Sharp c' hw η)
    (g : c.coker w (pt d) →ₗ[K] c'.coker w (pt d))
    (eqn : ∀ i, g (edgeProj c hw (x i)) = edgeProj c' hw (x' i))
    (hg : ∀ y, ∃ y', g (c.qv w (pt d) y) = c'.qv w (pt d) y' ∧ ‖y'‖ ≤ ρ * ‖y‖) :
    b.bill x - b'.bill x' - Fintype.card c.ι * lg p ρ ≤ loss s s' * lg p η := by
  let e := x.equiv x' (Equiv.refl _)
  have hx (i) : e (x i) = x' i := by simp [e]
  refine bill_bound hη hρ h.trim h'.trim e ?_ b b' x x' hx
  have eq : g.comp (edgeProj c hw) = (edgeProj c' hw).comp e.toLinearMap :=
    x.ext fun i => by simp [hx, eqn]
  intro z hz
  obtain ⟨y,ey,hy⟩ := h.to_edge z
  obtain ⟨y',ey',hy'⟩ := hg y
  rw [show ρ * η^7 = η^3 * (ρ * (η^2 * η^2)) by ring]
  refine h'.of_edge _ (by positivity) _ y' ?_ (hy'.trans ?_)
  · rw [← ey', ey]
    exact DFunLike.congr_fun eq _
  · exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _))) hρ.le

end

def ratio (p : Nat.Primes) (k : ℕ) : ℝ := ‖B.t p (pt d)‖ ^ k

lemma d_lt : d.val < 1 := by norm_num [Band.d]

lemma ratio_props (p : Nat.Primes) (k : ℕ) :
    0 < ratio p k ∧ lg p (ratio p k) = -(k * (d.val * B.depth p)) := by
  have hp : 0 < p.val := p.2.pos
  rw [ratio, B.norm_t d (core_d p) d_lt, lg_pow, lg, Real.log_rpow (by positivity),
    mul_div_cancel_right₀ _ (log_prime_pos p).ne', mul_neg]
  exact ⟨by positivity, rfl⟩


open scoped BSD.ModuleTop

variable (c hw) in
lemma edge_et (x) : edgeProj c hw (c.etEquiv w hw x) =
    c.cokerRes w (core_d p) (c.proj 1 w x) := by
  simp [edgeProj, Coord.etProj]

lemma tone_bound (k : ℕ)
    {hc' : (c.twist k).Integral} {s' : Seed hc'}
    (b : Model s hw) (b' : Model s' hw)
    (y : Basis ι K (c.cube 1 w).H1)
    (y' : Basis ι K ((c.twist k).cube 1 w).H1)
    (hmatch : ∀ i, c.toneVert k w le_rfl ((c.twist k).proj 1 w (y' i)) = c.proj 1 w (y i))
    (hη : 0 < η) (h : Sharp c hw η) (h' : Sharp (c.twist k) hw η)
    {ε : ℝ} (hl : loss s s' * lg p η ≤ ε) (hl' : loss s' s * lg p η ≤ ε) :
    |b'.bill (y'.map ((c.twist k).etEquiv w hw)) - b.bill (y.map (c.etEquiv w hw)) +
      k * Fintype.card c.ι * (d.val * B.depth p)| ≤ ε := by
  let x := y.map (c.etEquiv w hw)
  let x' := y'.map ((c.twist k).etEquiv w hw)
  obtain ⟨hv,f,hf,fn,fq⟩ := c.toneVert_sameness k w (core_d p) d_lt
  obtain ⟨hp,r⟩ := ratio_props p k
  let g := LinearEquiv.ofBijective _ hv
  have eq (i) : g (edgeProj (c.twist k) hw (x' i)) = edgeProj c hw (x i) := by
    dsimp only [x', x]
    rw [Basis.map_apply, Basis.map_apply, edge_et, edge_et, ← hmatch, c.toneVert_res]
    rfl
  change |b'.bill x' - b.bill x + _| ≤ ε
  rw [abs_le]
  constructor
  · have up : b.bill x - b'.bill x' - Fintype.card c.ι * lg p ((ratio p k)⁻¹) ≤ ε := by
      refine (edge_bound b b' x x' (inv_pos.mpr hp) hη h h' g.symm.toLinearMap
        (fun i => g.symm_apply_eq.mpr (eq i).symm) ?_).trans hl
      intro y
      obtain ⟨y,rfl⟩ := hf.surjective y
      refine ⟨y, g.symm_apply_eq.mpr (fq y), ?_⟩
      rw [fn, ← ratio, inv_mul_cancel_left₀ hp.ne']
    rw [show lg p ((ratio p k)⁻¹) = - lg p (ratio p k) by simp [lg, neg_div], r] at up
    linarith only [up]
  · have low : b'.bill x' - b.bill x - Fintype.card c.ι * lg p (ratio p k) ≤ ε :=
      (edge_bound b' b x' x hp hη h' h g.toLinearMap eq
        (fun y => ⟨f y, (fq y).symm, (fn y).le⟩)).trans hl'
    rw [r] at low
    linarith only [low]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
