module

public import OAI.NumberTheory.BSD.Cat.Qlen
import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

/-- A (possibly partial-domain) match relation respecting both lattice
operations with length scaling. -/
structure RankRel (A : Type*) (B : Type*) [RankLat A] [RankLat B] where
  scale : ℝ
  scale_nonneg : 0 ≤ scale
  rel : A → B → Prop
  bot : rel ⊥ ⊥
  top : rel ⊤ ⊤
  inf {a a' b b'} : rel a b → rel a' b' → rel (a ⊓ a') (b ⊓ b')
  sup {a a' b b'} : rel a b → rel a' b' → rel (a ⊔ a') (b ⊔ b')
  len {a b} : rel a b → len b = scale * len a
  closed : IsClosed {p : A × B | rel p.1 p.2}

variable {A : Type*} {B : Type*} {C : Type*} [RankLat A] [RankLat B] [RankLat C]

instance : CoeFun (RankRel A B) (fun _ => A → B → Prop) := ⟨RankRel.rel⟩

variable (R : RankRel A B) {a a' : A} {b b' : B}

theorem RankRel.total : total B = R.scale * total A := R.len R.top

theorem RankRel.qlen (h : R a b) : qlen b = R.scale * qlen a := by
  unfold HeckeWeil.AR.qlen
  rw [R.len R.top, R.len h, mul_sub]

theorem RankRel.gap (h : R a b) (h' : R a' b') :
    gap b b' = R.scale * gap a a' := by
  unfold HeckeWeil.AR.gap
  rw [R.len h, R.len (R.inf h h'), mul_sub]

theorem RankRel.dist (h : R a b) (h' : R a' b') :
    dist b b' = R.scale * dist a a' := by
  rw [dist_eq_d1, dist_eq_d1, d1, d1, R.gap h h', R.gap h' h, mul_add]

theorem RankRel.le (h : R a b) (h' : R a' b') (e : a ≤ a') : b ≤ b' := by
  rw [← gap_eq_zero, R.gap h h', gap_eq_zero.mpr e, mul_zero]

theorem RankRel.eq (h : R a b) (h' : R a' b') (e : a = a') : b = b' :=
  le_antisymm (R.le h h' e.le) (R.le h' h e.ge)

theorem RankRel.unique (h : R a b) (h' : R a b') : b = b' := R.eq h h' rfl

theorem RankRel.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → A} {g : ι → B}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (he : ∀ᶠ i in l, R (f i) (g i)) : R a b :=
  R.closed.mem_of_tendsto (hf.prodMk_nhds hg) he

def RankRel.dual : RankRel Aᵒᵈ Bᵒᵈ where
  scale := R.scale
  scale_nonneg := R.scale_nonneg
  rel := R
  bot := R.top
  top := R.bot
  inf := R.sup
  sup := R.inf
  len := R.qlen
  closed := R.closed

theorem RankRel.finsetSup {ι : Type*} (s : Finset ι) {f : ι → A} {g : ι → B}
    (h : ∀ i ∈ s, R (f i) (g i)) : R (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact R.bot
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact R.sup (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem RankRel.finsetInf {ι : Type*} (s : Finset ι) {f : ι → A} {g : ι → B}
    (h : ∀ i ∈ s, R (f i) (g i)) : R (s.inf f) (s.inf g) :=
  R.dual.finsetSup s (f := f) (g := g) h

private theorem finLim {ι : Sort*} (f : ι → A) :
    Tendsto (fun s : Finset (PLift ι) => s.sup (f ∘ PLift.down))
      atTop (𝓝 (⨆ i, f i)) := by
  apply tendsto_atTop_isLUB (fun _ _ h => Finset.sup_mono h)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact Finset.sup_le (fun i _ => le_iSup f i.down)
  · intro x h
    refine iSup_le fun i => ?_
    have hs := h (Set.mem_range_self ({PLift.up i} : Finset _))
    simpa only [Finset.sup_singleton, Function.comp_apply] using hs

theorem RankRel.iSup {ι : Sort*} {f : ι → A} {g : ι → B}
    (h : ∀ i, R (f i) (g i)) : R (⨆ i, f i) (⨆ i, g i) :=
  R.of_tendsto (finLim f) (finLim g) (.of_forall fun s => R.finsetSup s fun _ _ => h _)

theorem RankRel.iInf {ι : Sort*} {f : ι → A} {g : ι → B}
    (h : ∀ i, R (f i) (g i)) : R (⨅ i, f i) (⨅ i, g i) :=
  R.dual.iSup (f := f) (g := g) h

theorem RankRel.map_cauchySeq {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    {f : ι → A} {g : ι → B} (h : ∀ i, R (f i) (g i)) (hf : CauchySeq f) :
    CauchySeq g := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at *
  simp_rw [fun i j => R.dist (h i) (h j)]
  simpa only [mul_zero] using hf.const_mul R.scale

def RankRel.trans (S : RankRel B C) : RankRel A C where
  scale := S.scale * R.scale
  scale_nonneg := mul_nonneg S.scale_nonneg R.scale_nonneg
  rel a c := ∃ b, R a b ∧ S b c
  bot := ⟨_, R.bot, S.bot⟩
  top := ⟨_, R.top, S.top⟩
  inf := fun ⟨_, x, y⟩ ⟨_, x', y'⟩ => ⟨_, R.inf x x', S.inf y y'⟩
  sup := fun ⟨_, x, y⟩ ⟨_, x', y'⟩ => ⟨_, R.sup x x', S.sup y y'⟩
  len := fun ⟨_, x, y⟩ => by rw [S.len y, R.len x, mul_assoc]
  closed := by
    refine IsSeqClosed.isClosed fun u p h hu => ?_
    change ∀ n, ∃ b, R (u n).1 b ∧ S b (u n).2 at h
    choose f h₁ h₂ using h
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (R.map_cauchySeq h₁ hu.fst_nhds.cauchySeq)
    exact ⟨b, R.of_tendsto hu.fst_nhds hb (.of_forall h₁),
      S.of_tendsto hb hu.snd_nhds (.of_forall h₂)⟩

def RankRel.symm (h : 0 < R.scale) : RankRel B A where
  scale := R.scale⁻¹
  scale_nonneg := inv_nonneg.mpr h.le
  rel b a := R a b
  bot := R.bot
  top := R.top
  inf := R.inf
  sup := R.sup
  len := fun x => by rw [R.len x, inv_mul_cancel_left₀ h.ne']
  closed := R.closed.preimage continuous_swap

section
variable {F : Type*} [FunLike F A B] [BoundedLatticeHomClass F A B]

private theorem dist_map (f : F) {s : ℝ} (hf : ∀ x, len (f x) = s * len x)
    (x y : A) : dist (f x) (f y) = s * dist x y := by
  rw [dist_eq_d1, dist_eq_d1, d1_eq_sub, d1_eq_sub,
    ← InfHomClass.map_inf, ← SupHomClass.map_sup, hf, hf, mul_sub]

/-- The relation `f a = b` for a fixed lattice map scaling length by `s`. -/
def RankRel.ofMap (f : F) (s : ℝ) (hs : 0 ≤ s) (hf : ∀ x, HeckeWeil.AR.len (f x) = s * HeckeWeil.AR.len x) :
    RankRel A B where
  scale := s
  scale_nonneg := hs
  rel a b := f a = b
  bot := BotHomClass.map_bot f
  top := TopHomClass.map_top f
  inf := by rintro _ _ _ _ rfl rfl; exact InfHomClass.map_inf ..
  sup := by rintro _ _ _ _ rfl rfl; exact SupHomClass.map_sup ..
  len := by rintro _ _ rfl; exact hf _
  closed := by
    have hl : LipschitzWith ⟨s, hs⟩ f := LipschitzWith.of_dist_le_mul
      (fun x y => (dist_map f hf x y).le)
    exact isClosed_eq (hl.continuous.comp continuous_fst) continuous_snd

/-- Match by convergence of a sequence (or net) of length-scaling lattice maps. -/
def RankRel.ofLim {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → F) (s : ℝ) (hs : 0 ≤ s)
    (hf : ∀ i x, HeckeWeil.AR.len (f i x) = s * HeckeWeil.AR.len x) : RankRel A B where
  scale := s
  scale_nonneg := hs
  rel a b := Tendsto (fun i => f i a) l (𝓝 b)
  bot := by simp_rw [BotHomClass.map_bot]; exact tendsto_const_nhds
  top := by simp_rw [TopHomClass.map_top]; exact tendsto_const_nhds
  inf hx hy := by simp_rw [InfHomClass.map_inf]; exact hx.inf_nhds hy
  sup hx hy := by simp_rw [SupHomClass.map_sup]; exact hx.sup_nhds hy
  len hx := by
    have ht := hx.len
    simp_rw [hf] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  closed := by
    refine isClosed_iff_frequently.mpr fun p hp => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hc : Continuous (fun q : A × B => s * Dist.dist p.1 q.1 + Dist.dist p.2 q.2) := by fun_prop
    obtain ⟨q, hq, hsmall⟩ := (hp.and_eventually ((hc.tendsto p).eventually
      (gt_mem_nhds (a := ε/2) (by simpa using half_pos hε)))).exists
    filter_upwards [Metric.tendsto_nhds.mp hq (ε/2) (half_pos hε)] with i hi
    apply lt_of_le_of_lt (dist_triangle4_right _ _ (f i q.1) q.2)
    rw [dist_map _ (hf _)]
    exact (add_lt_add hsmall hi).trans_eq (add_halves ε)

end
end OAI.NumberTheory.BSD
