module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Secular drift estimates

A Drift estimate is a joint estimate, hence implies a leaf estimate
at fixed spectator value. The converse holds for constant spectator
dependence. We also include some conveniences for tracking drift under
increments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped Matrix

section

variable [Zoom] {V : Cloth K} {g g' : K → Cloth K} {ε : K} {w w' : ℝ}

/-- Slice version of the drift condition. -/
def Leaf (V G : Cloth K) (ε : K) : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∀ x (hs : Fin n → K4), (∀ j i, |hs j i| ≤ 1) → ∀ i k,
    |iterZ n (fun a => G a - V a) x hs i k| ≤ ε

theorem leaf (hd : Drift V g ε) (v : K) : Leaf V (g v) ε := by
  intro n hn x hs hh i k
  have h := hd n hn (v, x) (fun j => (0, hs j)) (by simp) hh i k
  have eq := iterZ_change (P := fun x => (v, x)) (v := hs) (w := fun j => (0, hs j))
    (by intros; simp) (fun z => g z.1 z.2 - V z.2) x
  rw [← eq] at h
  exact h

theorem Leaf.drift {G : Cloth K} (hl : Leaf V G ε) : Drift V (fun _ => G) ε := by
  intro n hn vx hs _ hh i k
  have eq := iterZ_change (P := Prod.snd) (v := hs) (w := fun j => (hs j).2)
    (by intros; rfl) (fun x => G x - V x) vx
  rw [eq]
  exact hl n hn _ _ hh i k

theorem value (hd : Drift V g ε) (v x i k) : |g v x i k - V x i k| ≤ ε := by
  have h := leaf hd v 0 (by simp) x 0 (by simp) i k
  rw [iterZ_zero] at h
  exact h

variable [ArcTheory] {n : ℕ}

theorem Leaf.price {G : Cloth K} (hl : Leaf V G ε) (pe : Price 0 ε)
    {x : K4} (hg : HolAt (fun x => G x - V x) x) (hn : n ≤ 6) {hs : Fin n → K4} (hh : Price 0 hs) :
    Price 0 (iterZ n (fun x => G x - V x) x hs) := by
  let a := 1 + ∑ p : Fin n × Fin 4, |hs p.1 p.2|
  have ha : 0 < a := by unfold a; positivity
  have pa : Price 0 a := Price.one.add (Price.sum fun p _ => ((hh.apply _).apply _).abs)
  let vs := fun j => a⁻¹ • hs j
  have hv (j i) : |vs j i| ≤ 1 := by
    change |a⁻¹ * _| ≤ _
    rw [abs_mul, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha, mul_one]
    exact le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun p : Fin n × Fin 4 => |hs p.1 p.2|) (by intros; positivity)
        (Finset.mem_univ (j, i)))
  have p : Price 0 (iterZ n (fun x => G x - V x) x vs) :=
    fun i k => pe.of_abs_le ((hl n hn x vs hv i k).trans (le_abs_self _))
  rw [show hs = (fun j => a • vs j) from funext fun j => (smul_inv_smul₀ ha.ne' (hs j)).symm,
    hg.iterZ_dir_const_smul]
  simpa using (pa.pow n).smul p

theorem increment (hd : Drift V g ε) (hg : UniformZ w (Function.uncurry g))
    (hg' : UniformZ w (Function.uncurry g')) (hv : UniformZ w' V) (hw : 0 ≤ w)
    {p q : ℝ} (hp : ∀ v x, Price p (g' v x - g v x))
    {η : K} (hη : 0 ≤ η) (hl : Low q η) (hq : q + 6 * w < p) :
    Drift V g' (ε + η) := by
  intro n hn vx hs hfst hsnd i k
  have hi := hg'.sub' hg
  let inc (z : K × K4) := g' z.1 z.2 - g z.1 z.2
  have ph : Price 0 hs := fun j => Price.pair
    (Price.one.of_abs_le (by simpa using hfst j))
    (fun l => Price.one.of_abs_le (by simpa using hsnd j l))
  have nc : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have d : High q (iterZ n inc vx hs) := ((hi.hol vx).price_iterZ_disc'
    (fun _ _ => hp _ _) mem_disc_self n ph).high (by nlinarith)
  have b := (d.entry i k).abs_lt hl
  rw [abs_of_nonneg hη] at b
  let base (z : K × K4) := g z.1 z.2 - V z.2
  have hb : HolAt base vx := (hg.holAt vx).sub (hv.pre_snd.holAt vx)
  have ha : HolAt inc vx := hi.holAt vx
  rw [show (fun z : K × K4 => g' z.1 z.2 - V z.2) = fun z => base z + inc z by
    funext z; simp only [inc, base]; abel]
  rw [hb.iterZ_add ha, Matrix.add_apply]
  exact (abs_add_le ..).trans (add_le_add (hd n hn vx hs hfst hsnd i k) b.le)

end

theorem driftTheory [Request] [Design] [Block] [ArcTheory] [LowTheory] : DriftTheory where
  wholesome := by
    intro _ _ _ _ _ t h v x b
    exact b.stable (t.symm v x) (fun i k => (value t.drift v x i k).trans h)
  slice := by
    intro _ _ _ _ _ _ t _ v
    exact
      { width := (t.width.fix_fst v).pre_snd
        symm := fun _ => t.symm v
        drift := (leaf t.drift v).drift
        fake := fun _ => t.fake v }
  jet := by
    intro _ w w' _ V g t err hw hv pv n hn v x hs hh
    have hg : HolAt (g v) x := (t.width.fix_fst v).holAt x
    have p : Price 0 hs := hh
    have b := (leaf t.drift v).price err (hg.sub (hv.holAt x)) hn p
    rw [hg.iterZ_sub (hv.holAt x)] at b
    have a := (hv.hol x).price_iterZ_disc' (fun y _ => pv y) mem_disc_self n p
    rw [zero_add, zero_sub, mul_neg, ← neg_mul] at a
    have hw' : -(n : ℝ) * w' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp) hw
    simpa using (b.mono hw').add a

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Warden.driftTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
