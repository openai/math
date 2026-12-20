module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.Flux.Normalize
public import OAI.NumberTheory.EllipticRank.HX.Travel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open scoped OAI.NumberTheory.EllipticRank.FQ

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi Input.pair Input.pairShape Input.reg

variable {z : FQ.Input}

section
variable [z.G.Small z.Ω] {f g : z.Ω → z.G.R}

theorem meanRoll_const (x : z.G.R) : z.meanRoll (fun _ => x) = x := by
  rw [Input.meanRoll,Scale.sum_const,mul_div_cancel_left₀ _ Quote.roll_pos.ne']

theorem meanRoll_add (hf : Legal f) (hg : Legal g) :
    z.meanRoll (fun t => f t + g t) = z.meanRoll f + z.meanRoll g := by
  rw [Input.meanRoll,Scale.sum_add hf hg,add_div]; rfl

theorem meanRoll_sub (hf : Legal f) (hg : Legal g) :
    z.meanRoll (fun t => f t - g t) = z.meanRoll f - z.meanRoll g := by
  rw [Input.meanRoll,Scale.sum_sub hf hg,sub_div]; rfl

theorem meanRoll_mul (x : z.G.R) (hf : Legal f) :
    z.meanRoll (fun t => x*f t) = x*z.meanRoll f := by
  rw [Input.meanRoll,Scale.sum_mul _ hf, mul_div_assoc]; rfl

theorem meanRoll_mono (hf : Legal f) (hg : Legal g) (h : ∀ t, f t ≤ g t) :
    z.meanRoll f ≤ z.meanRoll g :=
  div_le_div_of_nonneg_right (Scale.sum_mono hf hg h) Quote.roll_pos.le

end

namespace Stamp

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {A B D : kx.Wire}
open Knobs

/-- Stamp a variable with PP noise, reporting noisy value and lock.
  `dim_throw`: image dimension captures travel to that PP probe. -/
@[internal] def throwMap (f : kx.Arr B A) (g : kx.Arr B D) :
    kx.Arr (prod A B) (prod A D) :=
  Arr.pair (fst .. + f.comp (snd ..)) (g.comp (snd ..))

private theorem dim_pair (N : C.Zone B) (f : kx.Arr B A) (g : kx.Arr B D) :
    (N.image (f.pair g)).dim = ((N.ker g).image f).dim + (N.image g).dim := by
  let M := N.image (f.pair g)
  change M.dim = _
  have im : M.image (snd ..) = N.image g := by
    ext; simp [M,hx_mem]
  have ki : ((M.ker (snd ..)).image (fst ..)) = (N.ker g).image f := by
    ext; simp [M,hx_mem,and_assoc]
  rw [←Zone.dim_ker_add_image M (snd ..), im, ←ki, Zone.dim_image_of_inj (f := fst A D)]
  simp +contextual [Pin.forall_pair]

theorem dim_throw (U : C.Zone A) (N : C.Zone B) (f : kx.Arr B A) (g : kx.Arr B D) :
    2 * ((U.prod N).image (throwMap f g)).dim =
    (U.travel ((N.ker g).image f) + U.dim) + ((N.image g).dim + (N.image (f.pair g)).dim) := by
  have im : (U.prod N).image (g.comp (snd ..)) = N.image g := by
    rw [Zone.image_comp,Zone.prod_image_snd]
  have ki : ((U.prod N).ker (g.comp (snd ..))).image (fst .. + f.comp (snd ..)) =
      U ⊔ (N.ker g).image f := by
    ext; simp [hx_mem,Pin.exists_pair,and_assoc]
  rw [throwMap,dim_pair,dim_pair,im,ki,Zone.travel_sup]
  ring

end

open Knobs Quote

variable {a b c : z.Reg}

/-- Blank test to recover constants by quotation (see `blank_shine`). -/
@[internal] def blank (a : z.Reg) (g : z.Ω ⟶ᵢ z.Map b c) :
    z.Ω ⟶ᵢ z.Map (z.pair a b) (z.pair a c) :=
  opack (fun i => ((Knobs.id (K := z.knobs) a).prod (g i)))

variable (y : z.Ore b) (f : z.Ω ⟶ᵢ z.Map b a) (g : z.Ω ⟶ᵢ z.Map b c)

@[internal] def joint : z.Ω ⟶ᵢ z.Map b (z.pair a c) :=
  opack (fun i => Arr.pair (K := z.knobs) (f i) (g i))

/-- Rolling test via `throwMap`. -/
@[internal] def test : z.Ω ⟶ᵢ z.Map (z.pair a b) (z.pair a c) :=
  opack (fun i => throwMap (kx := z.sig) (f i) (g i))

/-- Minimum-cost quote by three tenders (see `aware` for guarantee). -/
@[internal] def ink : ℝˢ :=
  (tender y (blank a g) + tender y (blank a (joint f g))) / 2 - tender y (test f g)

variable [z.G.Small z.Ω]

@[legal] theorem legal_ink : Legal (@ink z) := by legal

variable (m : Mill z)

/-- Mean dimension of a reading on the ore. -/
def echo := z.meanRoll (fun i => ((m.ingot y).image (g i)).dim)

theorem score_blank (U : m.C.Zone a) (r : z.G.R) :
    score m y (blank a g) U r =
    -(2*m.lip * echo y g m) - m.lip*U.dim - r*m.ht U := by
  have h : z.gaugeAsk m.toQGauge U (m.ingot y) (blank a g) =
      U.dim + echo y g m := by
    rw [←meanRoll_const U.dim,echo,←meanRoll_add (by legal) (by legal), Input.gaugeAsk]
    congr 1
    ext i
    rw [show blank a g i = ((Knobs.id (K := z.knobs) a).prod (g i)) by standardize; rfl,
      Zone.image_prod, Zone.image_id, Zone.dim_prod]
  rw [score,h]
  ring

theorem blank_shine (a : z.Reg) (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    Shine (tender y (blank a g)) (-(2*m.lip*echo y g m)) := by
  have s := sandwich_tender y (blank a g) m r hy he
  have lo := s.lower ⊥
  rw [score_blank, Zone.dim_bot, m.ht_isWeight.bot] at lo
  obtain ⟨W,hi⟩ := s.upper
  rw [score_blank] at hi
  have e : z.G.res (tender y (blank a g)) = -(2*m.lip*echo y g m) := by
    linarith [m.ht_isWeight.nonneg W, mul_nonneg m.lip_nonneg W.dim_nonneg]
  exact e ▸ Shine.of_mod s.mod

/-- Rolling noise zones (PP probes on eligible fine inputs). -/
def mist (i : z.Ω) : m.C.Zone a := ((m.ingot y).ker (g i)).image (f i)

omit [z.G.Small z.Ω] in
@[legal] theorem legal_mist : Legal (mist y f g m) := by unfold mist; legal

theorem ask_test (U : m.C.Zone a) :
    2 * z.gaugeAsk m.toQGauge U (m.ingot y) (test f g) =
    (z.meanRoll (fun i => U.travel (mist y f g m i)) + U.dim) +
      (echo y g m + echo y (joint f g) m) := by
  rw [Input.gaugeAsk, ←meanRoll_mul 2 (by legal)]
  unfold echo
  conv_rhs => lhs; rhs; rw [←meanRoll_const U.dim]
  rw [←meanRoll_add (by legal) (by legal),←meanRoll_add (by legal) (by legal),
    ←meanRoll_add (by legal) (by legal)]
  congr 1
  funext i
  rw [show test f g i = throwMap (kx := z.sig) (f i) (g i) by standardize; rfl,
      show joint f g i = Arr.pair (K := z.knobs) (f i) (g i) by standardize; rfl]
  exact dim_throw ..

theorem split_formula (U : m.C.Zone a) (r : z.G.R) :
    r * m.ht U + m.lip*z.meanRoll (fun i => U.travel (mist y f g m i)) =
    -(m.lip * (echo y g m + echo y (joint f g) m)) - score m y (test f g) U r := by
  rw [score]
  linear_combination -m.lip * ask_test y f g m U

/-- Quote for a Cash minimization with given noise zones:
  at least some cost but at most all boosted costs. -/
structure Aware (N : z.Ω → m.C.Zone a) (v : z.G.R) : Prop where
  upper (U : m.C.Zone a) :
    v ≤ (1+m.δ)*m.ht U + m.lip*z.meanRoll (fun i => U.travel (N i))
  lower : ∃ W : m.C.Zone a, m.ht W + m.lip*z.meanRoll (fun i => W.travel (N i)) ≤ v

/-- Via split formula and blank quotes, `ink` gets the desired quote. -/
theorem aware (r : Pool z) (hy : z.Fine y) (he : Eligible y r) :
    z.G.Mod (ink y f g) ∧ Aware m (mist y f g m) (z.G.res (ink y f g)) := by
  have b1 := blank_shine y g m a r hy he
  have b2 := blank_shine y (joint f g) m a r hy he
  have s := sandwich_tender y (test f g) m r hy he
  have sh : Shine (ink y f g)
      (-(m.lip*(echo y g m + echo y (joint f g) m)) - z.G.res (tender y (test f g))) := by
    have h := (b1.add b2).div Shine.two (by norm_num)
    apply Shine.sub (y := tender y (test f g)) _ (Shine.of_mod s.mod)
    convert h using 1
    ring
  rw [sh.res_eq]
  obtain ⟨W,hi⟩ := s.upper
  refine ⟨sh.mod, fun U => ?_, W, ?_⟩
  · rw [split_formula]; exact sub_le_sub le_rfl (s.lower U)
  · rw [←one_mul (m.ht W), split_formula]; exact sub_le_sub le_rfl hi
