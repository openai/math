module
public import OAI.NumberTheory.EllipticRank.Apex.Hoist.Forward
public import OAI.NumberTheory.RankCircuits.W.Depth

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology

variable {S : Scene} {p : Nat.Primes} {α : Type}

namespace Hoist

variable (F : Frame S) (b : Band) {d ε : ℝ}
variable (ratio : b.b = p.val * b.a) (pos : 0 < d) (room : d*b.b ≤ Real.log p.val)

def lit (p : Nat.Primes) : Word S (Cp p) Bool := .leaf (fun z => if z then 1 else 0)

/-- Valuation target with slope `d` on one band. -/
def Lit (d : ℝ) (N : Word S (Cp p) Bool → ℝ) :=
  Meets N (lit p) F (F.slab b) (d * ·)

def Beam (N : Word S (Cp p) Bool → ℝ) (d ε : ℝ) (j : Band) :=
  N ((lit p).cut F (F.slab j) (F.slab_cell j)) ≤ Real.exp (ε - d*j.a)

def cast (z : Bool) : ℤ := if z then 1 else 0

open scoped Pointwise
include ratio pos room

/-- Propagation to any positive band by RC digit rule. -/
lemma beam [WAPI] (w : World S p Bool) (fw : w.Forward)
    (h : Lit F b d w.N) (j : Band) : Beam F w.N d 0 j := by
  rw [Beam,zero_sub]
  refine World.Rules.digit fw cast b.pos 1 F pos.le ?_ id ?_ j
  · change w.M.Clears F (strip b.a (p.val * b.a)) 1 0 d _
    rw [← ratio]
    intro U u sub a low
    rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
    · rw [w.M.wact.empty]
      exact W.deep_zero
    have lo (x) (hx : x ∈ U) : a ≤ d*x.fst := by simpa [mul_comm] using low x hx
    have le := (lo q hq).trans ((mul_le_mul_of_nonneg_left (sub hq).2.le pos.le).trans room)
    refine (W.deep_ghost (j := 0) (by simpa)).mpr (fun i hi => ?_)
    obtain rfl : i = 0 := by omega
    rw [Function.iterate_zero_apply, w.M.ghost_e F u,zpow_zero,one_mul,one_smul ℝ U,w.x.ghost_wval]
    simpa [cast,apply_ite,World.N,Model.Symbol.eval,lit] using h U sub u a lo
  · intro x y he
    have pos' : (1:ℤ) < p.val := by exact_mod_cast p.prop.one_lt
    have small (x) : 0 ≤ cast x ∧ cast x < p.val := by cases x <;> unfold cast <;> simp <;> omega
    rw [pow_one,Int.ModEq,Int.emod_eq_of_lt (small x).1 (small x).2,
      Int.emod_eq_of_lt (small y).1 (small y).2] at he
    cases x <;> cases y <;> first | rfl | simp [cast] at he

/-- Approximation for finite band list given long-wall hypotheses:
argue by contradiction and pass to limit world. -/
lemma lamp [WAPI] (model : ModelCompact S (Cp p))
    (bs : Finset Band) (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ N, Realizable.{1} N → Long N t → Lit (p := p) F b d N →
      ∀ j ∈ bs, Beam F N d ε j := by
  by_contra! bad
  choose N real long hit j mem miss using fun n : ℕ => bad n (by positivity)
  let l := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨Q,⟨M,x,e⟩,lim⟩ := (model Bool).ultrafilter_le_nhds (l.map N)
    (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), Realizable.{1} (N n) from
      Eventually.of_forall real))
  let w : World S p Bool := ⟨M,x⟩
  obtain rfl : w.N = Q := funext e
  change Tendsto N l (𝓝 w.N) at lim
  have fw : w.Forward := easy (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
    lim (Eventually.of_forall long)
  have h : Lit F b d w.N := fun U sub u a low =>
    le_of_tendsto' (tendsto_pi_nhds.mp lim _) (fun n => hit n U sub u a low)

  have ev : ∀ᶠ n in (l : Filter ℕ), ∀ i ∈ bs, Beam F (N n) d ε i := by
    refine (eventually_all_finset _).mpr fun i _ =>
      (tendsto_pi_nhds.mp lim _).eventually (ge_mem_nhds ?_)
    exact lt_of_le_of_lt (beam F b ratio pos room w fw h i)
      (Real.exp_lt_exp.mpr (by linarith))
  obtain ⟨n,hn⟩ := ev.exists
  exact miss n (hn _ (mem n))

variable {K : Type} [Field K] [NumberField K] {H : Config.Costs S K} {v : FinEmb K p}

/-- Read literal bit after meeting single-band valuation target,
given suitable wall behind. Crucially a finite wall suffices at any positive error. -/
lemma copy [WAPI] (R : Arena H v) (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts}, Valid c ts →
      ∀ {z : α → Bool}, c.Holds (S.core 0) z → c.Holds (S.core (-t)) z →
      Meets (R.N c ts 0) (.leaf (fun i => if z i then 1 else 0)) F (F.slab b) (d * ·) →
      R.cost (c + Config.record (S.core d) z) ts ≤ R.cost c ts + ε := by
  obtain ⟨bs,q⟩ := R.copy_bit F d ε pos he
  obtain ⟨t,ht,h⟩ := lamp F b ratio pos room R.compact bs he
  refine ⟨t,ht,fun ok _ held wall meet => ?_⟩
  have s := h _ (R.model ok held) (long_wall R ok held ht wall)
    (fun _ sub u _ low => meet _ sub u _ low)
  simpa only [zero_add] using q ok held s

end Hoist
end OAI.NumberTheory.EllipticRank.Apex
