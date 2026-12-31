module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Compression

/-!
# Single density and age compatibility
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

variable {p : Palette} {F : Strip → Strip → ℝ}
    (k : m.Sharp) (f : m.Majorant p F)
    {i a : Strip} (hi : i ≤ b.freq) (ha : 0 ≤ a.lo)

include k f hi ha

/-- A single licensed coarse threshold. -/
private lemma single {t} (ok : p.allows i t) :
    m.increment i a t ≤ (i.hi/i.lo) * F i a := by
  obtain ⟨t',lt,ok'⟩ := p.slack ok
  have L := b.pos_hi hi
  have l := b.positive.trans_le hi.1
  have g : 0 ≤ i.hi/i.lo := div_nonneg L.le l.le
  refine a.bisect (div_pos (sub_pos.mpr lt) L)
    (fun c _ => m.increment i c t ≤ (i.hi/i.lo) * F i c) ?_ ?_
  · intro c hc w
    have n := ha.trans hc.1
    have claim (x) (hx : x ∈ Set.Icc 0 (m.limit i)) (cheap : x ≤ t-i.hi*c.lo) :
        m.fraction i x * b.mass i c ≤ F i c := by
      apply f.lower hi n hx ok'
      unfold Strip.width at w
      linarith only [cheap,(lt_div_iff₀ L).mp w]
    rcases le_total (t-i.hi*c.lo) 0 with early|pos
    · exact (m.increment_before hi early).trans (mul_nonneg g (f.nn hi n))
    rcases le_or_gt (t-i.hi*c.lo) (m.limit i) with le|gt
    · exact (m.upper k hi n ⟨pos,le⟩ le_rfl).trans
        (mul_le_mul_of_nonneg_left (claim _ ⟨pos,le⟩ le_rfl) g)
    · have full := claim _ ⟨(m.limit_pos hi).le,le_rfl⟩ gt.le
      rw [m.fraction_limit hi,one_mul] at full
      rw [increment,m.saturated hi n (by linarith only [gt])]
      exact (sub_le_sub (rk_mono m.freeze_box) le_rfl).trans
        (full.trans (le_mul_of_one_le_left (f.nn hi n) ((one_le_div l).mpr i.ok)))
  · intro c hc lft r
    rw [m.increment_add]
    refine (add_le_add lft r).trans ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (f.age hi (ha.trans hc.1) (SplitStrip.half _)) g

private lemma coarse {ε : ℝ} (g : 0 < ε) (small : i.width < ε*b.freq.lo) :
    m.growth p i a ≤ (1+ε) * F i a := by
  refine m.finite_test (fun s => ?_)
  obtain ⟨marks,good⟩ := m.compression s a.hi
  refine mark_induction (fun j =>
    gap (b.part j (m.finiteDiag s a.hi)) (m.diagonal p a.lo) ≤ (1+ε)*F j a) i ?_ marks ?_
  · intro j u v le sp lft r
    rw [b.part_gap_add sp (m.finite_band s _) (m.diagonal_band p _)]
    refine (add_le_add lft r).trans ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (f.band (le.trans hi) ha sp) (by positivity)
  · intro j le clean
    have hj := le.trans hi
    rcases good j clean with bot|⟨t,ok,sub⟩
    · exact (gap_nonpos.mpr (bot.trans bot_le)).trans
        (mul_nonneg (by positivity) (f.nn hj ha))
    refine (gap_mono_left sub _).trans
      ((gap_anti_right (m.le_diagonal p hj ok) _).trans ?_)
    rw [gap_diff (m.freeze_mono a.ok le_rfl)]
    refine (m.single k f hj ha ok).trans (mul_le_mul_of_nonneg_right ?_ (f.nn hj ha))
    apply (div_le_iff₀ (b.positive.trans_le hj.1)).mpr
    unfold Strip.width at small
    linarith only [le.1,le.2,small,mul_le_mul_of_nonneg_left hj.1 g.le]

open Filter _root_.Topology

lemma density_bound : m.growth p i a ≤ F i a := by
  have lim : Tendsto (fun ε => (1+ε)*F i a) (𝓝[>] 0) (𝓝 (F i a)) := by
    have c : Continuous (fun ε => (1+ε)*F i a) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  refine ge_of_tendsto lim ((eventually_mem_nhdsWithin (s:=Set.Ioi 0)).mono ?_)
  intro ε (g : 0 < ε)
  refine i.bisect (mul_pos g b.positive) (fun j _ => m.growth p j a ≤ (1+ε)*F j a)
    (fun _ le => m.coarse k f (le.trans hi) ha g) ?_
  intro j le l r
  rw [growth,b.part_gap_add (SplitStrip.half _) (m.diagonal_band p _) (m.diagonal_band p _)]
  refine (add_le_add l r).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (f.band (le.trans hi) ha (SplitStrip.half _)) (by positivity)

/-- Together with cell_majorant, the Single rank formula:
the rank seen on any cell is the Darboux integral, defined by
its universal property. -/
theorem cell_le : m.cell p i a ≤ F i a :=
  (m.cell_growth ..).trans (m.density_bound k f hi ha)

omit f

lemma growth_cell : m.growth p i a = m.cell p i a :=
  (m.density_bound k (m.cell_majorant p) hi ha).antisymm (m.cell_growth ..)

omit hi ha

theorem age_exact {h H} (n : 0 ≤ h) (le : h ≤ H) :
    m.diagonal p H ⊓ b.age (b.L*h) = m.diagonal p h := by
  refine (eq_of_le_of_rk_ge (le_inf (m.diagonal_mono p le) (m.diagonal_age p)) ?_).symm
  have e := m.growth_cell (p:=p) (a:=⟨h,H,le⟩) k le_rfl n
  rw [m.growth_eq,cell,b.part_full,b.part_full,gap] at e
  dsimp at e
  linarith only [e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
