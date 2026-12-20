module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Budget
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Map
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# From prism comparison to directness

Local lower bound: on sufficiently narrow cells, the mixed test has at
least the length of a corresponding ordinary test minus a small error.
Here we assume ordinary directness in two horizontal directions in a
triple tensor; in the loom this setting is supplied for all rational auxiliary
widths, so that the ratio of vertical slot to auxiliary width may be
made arbitrarily close to 1 in physical units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

variable {ε a c : ℝ}

open Filter Topology

theorem narrow_cells (ha : 0 < a) (he : 0 < ε) (p : ℝ × ℝ) :
    ∃ s ∈ 𝓝 p, ∀ D : Cell, D.closed ⊆ s → Narrow D a ε := by
  let ok : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x |
    Real.exp x.2.1 < Real.exp x.1.1 * (1 + ε) ∧ x.2.2 - x.1.2 < a * ε^2}
  have op : IsOpen ok := by
    rw [show ok = _ from Set.ofPred_and]
    apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  have m : (p,p) ∈ ok := by
    simp only [ok, mem_ofPred_eq, mul_add, mul_one, sub_self, lt_add_iff_pos_right]
    constructor <;> positivity
  obtain ⟨_,hs,_,ht,sub⟩ := mem_nhds_prod_iff.mp (op.mem_nhds m)
  refine ⟨_,inter_mem hs ht, fun D d => ?_⟩
  have v := @sub ((D.lo,D.u),(D.hi,D.h))
    ⟨(d ⟨Band.lo_mem_cc,le_rfl,D.u_le⟩).1, (d ⟨Band.hi_mem_cc,D.u_le,le_rfl⟩).2⟩
  exact ⟨v.1.le,v.2.le⟩

variable {Λ L M : Type*} [Lattice L] [Lattice M]
  {B : Box} {D : Cell}

private theorem unit_fans {lo hi : L} {p z : Λ → ℝ → L}
    (h : CompatibleFans lo hi a c p z) :
    CompatibleFans lo hi 1 c (unitDepth a p) z :=
  ⟨h.left.rescale h.left.pos (mul_one _) (fun _ _ => rfl), h.right,
    fun _ _ => h.stable_left .., fun _ _ =>
      (fanStable_rescale_iff (P := p) h.left.pos (mul_one _) (fun _ _ => rfl)).mpr
        (h.stable_right ..)⟩

namespace Frame
variable [SupSet L] [InfSet L] [SupSet M] [InfSet M]

def Estimate (F : Frame Λ L) (r : L → ℝ) (m a c ε : ℝ) (D : Cell) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃s : Finset Λ⦄ ⦃y z : Λ → ℝ⦄, Pack D.band a c d s y z →
    ∀ ⦃g : Λ⦄, g ∉ s →
      m * D.area * ((d / a + ∑ i ∈ s, y i / a * (z i / c)) - 32 * ε * (2*s.card + 1)) ≤
        F.amount r (F.trial g d s y z) D

variable {F : Frame Λ L} {G : Frame Λ M}
  {r : L → ℝ} {r' : M → ℝ} {m : ℝ}

theorem Transfer.pull_estimate {f k} (t : F.Transfer G B r r' m a c f k)
    (pos : 0 < k) (hD : D.box ≤ B)
    (h : G.Estimate r' (k*m) a c ε D) :
    F.Estimate r m a c ε D := by
  intro d s y z pk g hg
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [← t.amount hD (x' := G.trial g d s y z)
    ((t.slab hD).inf (t.pack hD)), ← mul_assoc, ← mul_assoc]
  exact h pk hg

namespace Regular
variable [Infinite Λ] [IsModularLattice L] (f : F.Regular B r m a c)
include f

theorem direct_of_narrow
    (h : ∀ ⦃ε⦄, Prism.Small ε → ∀ D : Cell, D.box ≤ B → 0 < D.h → Narrow D a ε →
      F.Estimate r m a c ε D) :
    F.Direct B r m a c := by
  intro D hD d s y z pk g hg
  refine (f.trial_upper hD pk).antisymm ?_
  rw [mul_right_comm, mul_comm _ D.area, ← Cell.integral_const]
  apply Cell.integral_le_of_local _ continuousOn_const
  · intro p _ v hv
    let cost := d / a + ∑ i ∈ s, y i / a * (z i / c)
    obtain ⟨ε,e,le⟩ : ∃ ε, Prism.Small ε ∧ v ≤ m * (cost - 32 * ε * (2*s.card + 1)) := by
      have op : IsOpen {ε | v < m * (cost - 32 * ε * (2*s.card + 1))} :=
        isOpen_lt continuous_const (by fun_prop)
      obtain ⟨l,b,⟨hl,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (op.mem_nhds (x := 0) (by simpa only [mem_ofPred_eq,mul_zero,zero_mul,sub_zero] using hv))
      obtain ⟨ε,e,eb⟩ := exists_between (lt_min hb (show (0:ℝ) < 1/20 by norm_num))
      rw [lt_min_iff] at eb
      exact ⟨ε,⟨e,eb.2.le⟩,le_of_lt (@sub ε ⟨hl.trans e,eb.1⟩)⟩
    obtain ⟨u,mu,n⟩ := narrow_cells f.a_pos e.pos p
    refine ⟨u,mu,?_⟩
    intro C leC _ sub
    have cB := leC.1.trans hD
    rcases C.h_nonneg.eq_or_lt with zero|pos
    · have area : C.area = 0 := by
        rw [Cell.area, C.u_le.antisymm (zero.ge.trans C.u_nonneg),sub_self,mul_zero]
      rw [area, zero_mul]
      exact Grid.amount_nonneg f.grid f.val f.nested_trial cB
    refine le_trans (mul_le_mul_of_nonneg_left le C.area_nonneg) ?_
    rw [← mul_assoc,mul_comm C.area]
    exact h e C cB pos (n _ sub) (pk.mono leC.1.1 (by rfl)) hg
  · exact fun C _ _ leC sp =>
      Grid.amount_super f.grid f.val f.nested_trial
        ⟨leC.1.trans hD,C.u_nonneg⟩ sp

variable (hD : D.box ≤ B)
include hD

theorem estimate {j : ℝ} {J : Λ → ℝ → L}
    (band : j ∈ Icc (D.nuLo * a) (D.nuHi * a))
    (small : Prism.Small ε)
    (yj : CompatibleFans (F.box D.box) (F.box D.floor) a j (F.pulse D .vert) J)
    (jz : CompatibleFans (F.box D.box) (F.box D.floor) j c J (F.pulse D .horiz))
    (cost : Prism.Budget (F.box D.box) (F.box D.floor) r
      (unitDepth a (F.pulse D .vert)) (unitDepth j J) ε)
    (axes : AxisDirect (F.box D.box) (F.box D.floor) r j c J (F.pulse D .horiz)) :
    F.Estimate r m a c ε D := by
  have prism : Prism.Valid (F.box D.box) (F.box D.floor) r
      (unitDepth a (F.pulse D .vert)) (unitDepth j J) (F.pulse D .horiz) ε c :=
    ⟨f.cell_rank hD, (unit_fans (unit_fans yj).symm).symm,
      unit_fans (f.cell_fans hD), unit_fans jz, small, cost⟩
  obtain ⟨t,ht,ratio⟩ := intermediate_value_Icc D.lo_lt_hi.le
    (f := fun t => Real.exp t * a) (by fun_prop) band
  intro d s y z pk g hg
  change Real.exp t * a = j at ratio
  have ha := f.a_pos
  have hj := jz.left.pos
  have half {u} (hu : 0 ≤ u) (le : u ≤ a/2) : u/a ∈ Icc 0 (1/2) :=
    ⟨div_nonneg hu ha.le, (div_le_iff₀ ha).mpr (le.trans (by ring_nf; exact le_rfl))⟩
  have cmp := prism.compare g (s := s) (y := fun i => y i / a) (z := z)
    (half pk.d_nonneg pk.d_le)
    (fun i hi => half (pk.y_nonneg i hi) (pk.y_le i hi))
  have fact (x) : j * (x/a) = Real.exp t * x := by
    rw [← ratio,mul_assoc,mul_div_cancel₀ _ ha.ne']
  have gap : j - j * (d/a) = Real.exp t * (a-d) := by rw [mul_sub,fact,ratio]
  have pack : AxisPack j c (j*(d/a)) s (fun i => j * (y i / a)) z := by
    refine ⟨mul_nonneg hj.le (div_nonneg pk.d_nonneg ha.le), ?_,
      fun i hi => mul_nonneg hj.le (div_nonneg (pk.y_nonneg i hi) ha.le),
      pk.z_nonneg, ?_, ?_⟩
    · rw [← sub_pos,gap]
      exact mul_pos (Real.exp_pos _) (by linarith only [ha,pk.d_le])
    · intro i hi
      rw [fact, gap]
      exact pk.small t ht i hi
    · simp_rw [gap, fact, ← Finset.mul_sum]
      exact pk.total t ht
  have key := axes pack hg
  simp only [mul_div_cancel_left₀ _ hj.ne'] at key
  rw [Grid.amount, f.cell_trial hD, ← f.cell_mass hD]
  unfold axisTest unitDepth at cmp
  simp only [mul_div_cancel₀ _ ha.ne'] at cmp
  unfold axisTest at key ⊢
  linarith only [cmp,key]

end Regular
end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
