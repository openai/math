module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packed
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# The specialized packing hypotheses suffice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe d v r u

open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

open Real
open scoped ENNReal

open Filter Topology

def binaryWallet : Wallet where
  B i := i+1
  pos _ := Nat.succ_pos _
  large := tendsto_add_atTop_nat 1
  p i := exp (i+1)
  lo i := exp_le_exp.mpr (by simp)
  small := by
    have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def] using
      h.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  count i := i+2
  size i := by push_cast; linarith [add_one_le_exp ((i : ℝ)+1)]
  window _ j := ⟨-(j.val : ℝ), neg_nonpos.mpr (by positivity)⟩

lemma binaryWallet_has (i : ℕ) {θ : ℝ} (h : (1/2)^(i+1) ≤ θ) (hi : θ ≤ 1) :
    binaryWallet.has i θ := by
  have hp := lt_of_lt_of_le (by positivity) h
  have lo := log_le_log (by positivity) h
  rw [log_pow, one_div, log_inv] at lo
  have top := log_nonpos hp.le hi
  have low : -(log θ) ≤ ((i+1:ℕ) : ℝ) := by
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [lo, mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (i+1))]
  have f := Nat.floor_le (neg_nonneg.mpr top)
  refine ⟨⟨⌊-log θ⌋₊, Nat.lt_succ_of_le (by exact_mod_cast f.trans low)⟩, ?_⟩
  change log θ ∈ Set.Icc (-(⌊-log θ⌋₊ : ℝ)-1) (-(⌊-log θ⌋₊ : ℝ))
  constructor <;> linarith [Nat.lt_floor_add_one (-log θ)]

variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]

namespace Tests

variable (T : Tests σ)

@[instance_reducible]
def rational : RTests σ where
  d := T.d
  L := T.L
  b := T.b
  disjoint := T.disjoint
  t l := {
    out := (T.t l).out
    src q := (T.t l).src q
    tgt q := (T.t l).tgt q
    j q := (T.t l).j q
    p q := (T.t l).p q
    idem q := (T.t l).idem q }
  β := T.β

open Subobject

private lemma bot_of_sep {X : C} (f : X ⟶ X) {U} (h : U ≤ kernelSubobject f)
    (e : U ≤ kernelSubobject (𝟙 X - f)) : U = ⊥ := by
  have q := push_add_le (𝟙 X - f) f U
  rwa [sub_add_cancel, push_id, push_eq_bot_iff.mpr h, push_eq_bot_iff.mpr e, sup_idem,
    le_bot_iff] at q

lemma independent : T.rational.Independent C := by
  intro l X ι _ q h i u hi
  obtain ⟨f,fi,fo⟩ := (T.t l).separates (fun k => (q k : Cell T.d)) h i
  apply bot_of_sep (X.eval.map f)
  · refine inf_le_right.trans (Finset.sup_le (fun k hk => ?_))
    change imageSubobject (X.eval.map ((T.t l).j (q k))) ≤ _
    rw [image_le_kernel_iff, ← Functor.map_comp, fo k (by rintro rfl; contradiction),
      Functor.map_zero]
  · refine inf_le_left.trans ?_
    change imageSubobject (X.eval.map ((T.t l).j (q i))) ≤ _
    rw [image_le_kernel_iff, Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp, fi,
      sub_self]

variable {T} {W : RObj R C} {r : Len C ℝ} {w ε : ℝ}

def Source.rational (s : T.Source W r w ε) : T.rational.Source W r w ε where
  δ := s.δ
  pos := s.pos
  minus l q := s.minus l q
  le l q := s.le l q
  bound l q := s.bound l q

lemma Good.rational {S : System σ} {e : Len C ℝ≥0∞} {recovers : Binary W.X} {j}
    (g : T.Good.{d,v} S W r e recovers j) :
    T.rational.Good.{d,v} S.series W r e recovers j where
  computes l :=
    ⟨fun q => (g.computes l).rank q, fun q => (g.computes l).entropy q⟩
  independent := T.independent
  rank i q := g.rank i q
  pair i k h q := g.pair i k h q
  recovery w hw hw' _ ε he := by
    obtain ⟨s,h⟩ := g.recovery w hw hw' ε he
    refine ⟨s.rational, binaryWallet, fun n hn L _ => ?_⟩
    classical
    let list : Finset T.L := Finset.univ.image L
    have mem (i) : L i ∈ list := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    refine ⟨{
      has := fun _ a z => ∃ t, z = t ∘ L ∧ s.Moves list a t
      maps := ?_
      transport := ?_
      recovery := ?_
    }⟩
    · rintro _ _ _ ⟨t,rfl,m⟩ i
      exact (m _ (mem i)).1
    · intro i q q' hw c _
      refine Eventually.of_forall ?_
      rintro _ a _ ⟨t,rfl,m⟩ _ near
      exact (m _ (mem i)).2 q q' hw (fun x => ⟨(near x).1.le,(near x).2.le⟩)
    · intro j k X Y send
      refine h list ⟨_, mem ⟨0,hn⟩⟩ _ (binaryWallet.pos _) X Y ?_
      intro a lo t m
      exact send a (t ∘ L) ⟨t, rfl, m⟩ (binaryWallet_has j lo a.slope_le)

end Tests

open Probe Probe.RAb Vol

variable {P : Probe.{u}} [P.Saturated]

lemma System.Packing.packed {S : System σ} {W : RObj R (QForm P)}
    {D : W.X.model.src.Part} (gen : D.span = ⊤)
    (h : S.Packing.{d,v} W QForm.rank QForm.entropy (digitTest W.X D)) {j} (hj : 0 ≤ j) :
    S.series.Packed.{d,v} W j := by
  obtain ⟨T,g⟩ := h j hj
  refine ⟨{D}, by simpa, ?_⟩
  rintro _ rfl
  exact ⟨2,T.rational,le_rfl,g.rational⟩

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
