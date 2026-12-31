module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Kiln
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Flame
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletPP

/-!
# Generating a Pier by sparks

Collect several geometry/day assumptions in Forge, enabling generation from those assumptions at regular cutoffs.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point}

open scoped _root_.Topology

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)}
  {D : Day K E} {M : Mallet T L D.scalar}
  {q : Floor K} {S : Finset (Place ℚ)} {k r C : ℝ}
  {x y : ℕ} {d : Paint K} {c : ℝ}

structure Forge (M : Mallet T L D.scalar) (q : Floor K) (S : Finset (Place ℚ)) (k r C : ℝ) :
    Prop extends Dawn D q k where
  ready : M.Ready q
  noon : Noon D q S k
  scorch : Scorch D S k
  loupe : Loupe D S k r
  wide : k ≤ C
  reserve : 0 < r
  kiln : Kiln q S k r C

namespace Forge

variable (H : Forge M q S k r C)
include H

lemma down {b} (p : Pier b q C x y d c) : Pier b q k x y d c :=
  p.lower p.nonneg (mul_le_mul_of_nonneg_right H.wide p.nonneg)

variable {f : Flint K}

lemma dry (h : Tempered q S k x y d c f) :
    Space .nil q x y 0 (d - f.fee S k x) ∧ Bake q 0 (f.inputD S k x y d) := by
  have p : Pier .nil q k x y (d - f.fee S k x) c :=
    ⟨h.inset.nil h.high.ne,h.high.nonneg,
      by simpa [Flint.fee,toll,tack_eq,h.high.ne.symm] using h.high.cold⟩

  exact ⟨p.zero H.pos,h.bake.mono (hem_nonneg _ (mul_nonneg H.pos.le p.nonneg))⟩

lemma source (h : Tempered q S k x y d c f) :
    Clear D.p (f.source S k x y D d) := by
  apply H.base.clear
  · simpa [Flint.cuts] using
      (seamTree h.high.ne f.sash.nonneg f.sash.compact).forest
  obtain ⟨p,b⟩ := H.dry h
  have heat := (H.base.woven 1).boom_heat p.legal p.rect {y} (by simpa using p.room)
  simpa [Flint.cuts,Flint.inputD] using
    pure_pp (H.base.woven 1) (seam_nonneg f.sash.nonneg)
      (by simpa using heat.upper) b

lemma fueled (h : Tempered q S k x y d c f) (w) :
    ∃ s : Spark L S k x y c d, s.burn M = showpiece T D.p (f.cast S k x y D c d) w := by
  obtain ⟨p,b⟩ := H.dry h
  have epi : M.Epi (f.cuts x y) (f.inputD S k x y d) 0 := by
    simpa [Flint.cuts] using
      H.ready.pp h.high.ne f.sash.nonneg f.sash.compact p.lit b
  obtain ⟨v,rfl⟩ := epi w
  exact ⟨⟨f,h.short,h.affordable,v⟩,rfl⟩

lemma reach (p : Pier .nil q C x y d c)
    {a b} (ap : 0 < a) (ab : a < b) (bc : b < c) (v) :
    ∃ s : Spark L S k x y c d, ∃ z, D.raise T x b c ∅ d 1 v =
      s.burn M + D.raise T x a c ∅ d 1 z := by
  obtain ⟨f,h,plateau,-⟩ := (H.kiln p).2 (ap.trans ab) bc
  obtain ⟨n,g⟩ := H.noon f p.ne ap ab bc h.affordable h.high.lit h.inset h.bake plateau
  have u := H.toDawn.clear (H.toDawn.smaller h.high (ap.trans ab).le bc.le)
  obtain ⟨w,z,e⟩ := loss_generate T u.flat u.finite
    (fun i => (D.climb x b c ∅ d 1).f (height D.p i))
    (fun i => (f.cast S k x y D c d).f (height D.p i))
    (fun i => (D.climb x a c ∅ d 1).f (height D.p i)) n (fun i => g _) v
  obtain ⟨s,eq⟩ := H.fueled h w
  exact ⟨s,z,by rw [eq]; exact e⟩

variable (p : Pier .nil q C x y d c)
include p

lemma sparklet {b} (bp : 0 < b) (bc : b < c)
    {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ a, 0 < a ∧ a < b ∧
      ∃ f, Tempered q S k x y d a f ∧ miss T.target (showpiece T D.p (f.cast S k x y D a d)) ≤ ε := by
  have high := H.down p
  have fin := (H.toDawn.clear high).finite
  obtain ⟨N,gt⟩ := ENNReal.exists_nat_mul_gt pos.ne'
    (ENNReal.mul_ne_top (by norm_num : (4:ℝ≥0∞) ≠ ⊤) fin)
  let room := fun a : ℝ => k*a + N*(2*(k*a) + S.card*(r*a))
  have width : 0 < q.w d x :=
    (mul_pos H.pos (bp.trans bc)).trans_le high.room_x
  have tiny : ∀ᶠ a in 𝓝[>] (0:ℝ), room a ≤ q.w d x :=
    (show Continuous room by unfold room; fun_prop).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa [room] using width))
  obtain ⟨a,fee,ap,ab⟩ :=
    (tiny.and (Ioo_mem_nhdsGT bp)).exists
  have ac := ab.trans bc
  have low := p.lower ap.le (mul_le_mul_of_nonneg_left ac.le (H.pos.le.trans H.wide))

  obtain ⟨base,get⟩ := H.kiln low
  obtain ⟨_,pp,m⟩ := exists_between ap
  obtain ⟨f,h,-,bake⟩ := get pp m
  refine ⟨a,ap,ab,f,h,?_⟩
  let : Fact D.p.Prime := ⟨H.prime⟩
  refine ((H.source h).coker T (H.toDawn.clear h.high) _).trans ?_
  have u := H.loupe.bound H.toDawn f H.reserve high h.affordable ac.le bake base N fee
  rw [nsmul_eq_mul] at u
  by_contra! bad
  refine gt.not_ge ((mul_le_mul' le_rfl bad.le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl u

/-- Burns fill a vertex room whenever its cutoff is regular and positive. -/
theorem fills (pos : 0 < c) (reg : D.Regular T x d c) :
    Fills T.target (fun v => ∃ s : Spark L S k x y c d, s.burn M = v) := by
  have high := H.down p
  apply Fills.length (H.toDawn.stone T high) (H.toDawn.length T high)
  intro U gen
  apply le_of_tendsto reg
  filter_upwards [Ioo_mem_nhdsLT pos] with b hb
  obtain ⟨bp,bc⟩ := hb
  refine ENNReal.le_of_forall_pos_le_add fun ε h _ => ?_
  obtain ⟨a,ap,ab,f,hf,t⟩ := H.sparklet p bp bc (ENNReal.coe_pos.mpr h)
  have gen' (z) :
      D.raise T x a c ∅ d 1 (showpiece T D.p (f.cast S k x y D a d) z) ∈ U := by
    obtain ⟨s,e⟩ := H.fueled hf z
    rw [← e]
    exact gen _ ⟨_,(H.scorch.raise_burn s p.ne (ab.trans bc).le).symm⟩
  refine le_trans
    (T.target.length_range_of_injective (D.raise T x b c ∅ d 1)
      (H.toDawn.raise_inj T high bp.le bc.le)).ge ?_
  apply length_gush _ _ t gen'
  rintro _ ⟨v,rfl⟩
  obtain ⟨s,z,e⟩ := H.reach p ap ab bc v
  exact ⟨z,gen _ ⟨s,(sub_eq_iff_eq_add.mpr e).symm⟩⟩

end Forge

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
