module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Purl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Visit

/-!
# Inputs to the disk calculation

Approximation by split rational functions. The vertical tame check
will consist in testing outgoing slopes at Gauss.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame

open Common Filter Topology
open scoped Bay LocalNorm

variable {E : EC ℚ} {p q : Nat.Primes}

namespace Bud

def shift (c : Ω q) : Bud q → Bud q
| .const a h => .const a h
| .lin a => .lin (a - c)
| .ratio f g => .ratio (shift c f) (shift c g)

lemma shift_zero (f : Bud q) : f.shift 0 = f := by
  induction f <;> simp [shift, *]

lemma run_shift (f : Bud q) (c x : Ω q) : (f.shift c).run x = f.run (x+c) := by
  induction f <;> simp [run,shift, *]
  ring

/-- Vertical tame symbol mod torsion by its orders at all finite residue classes.
Normalize as Gauss value wedge outgoing slope, computed at zero after translating.
-/
def silt (f g : Bud q) (c : {x : Ω q // ‖x‖ ≤ 1}) : ℝ :=
  (f.shift c.1).u * (g.shift c.1).v - (f.shift c.1).v * (g.shift c.1).u

end Bud

namespace Torch

variable (T : Torch E p q)

def Fits (ε : ℝ) (f : (FF E)ˣ) (b : Bud q) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ∀ x : Ω q, s < ‖x‖ → ‖x‖ ≤ 1 →
    ∀ i, visit E q i = T.t x → ‖b.run x - i f‖ < ε * ‖i f‖

lemma Fits.ev {T : Torch E p q} {ε f b} (h : T.Fits ε f b) :
    ∀ᶠ x in Ev q, ∀ i, visit E q i = T.t x → ‖b.run x - i f‖ < ε * ‖i f‖ := by
  obtain ⟨s,_,hs,e⟩ := h
  filter_upwards [ev_gt hs,ev_lt] with x lo hi using e x lo hi.le

/-- Approximation with a fixed splitting field for each function-field element. -/
def Able :=
  ∀ f : (FF E)ˣ, ∃ K : Bay q, K.Small ∧
    ∀ ε : ℝ, 0 < ε → ∃ b : Bud q, b.Over K ∧ T.Fits ε f b

private lemma slice_inj (r : ℚ) :
    Set.InjOn T.t {x | x ≠ 0 ∧ ν x = r} := by
  rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩ e
  have en : ‖x‖ = ‖y‖ := le_antisymm
    ((ν_le_iff hy hx).mp (ey.trans ex.symm).le)
    ((ν_le_iff hx hy).mp (ex.trans ey.symm).le)
  have hdiv : ‖x/y‖ = 1 := by rw [norm_div,en,div_self (norm_ne_zero_iff.mpr hy)]
  rw [← div_eq_one_iff_eq hy]
  apply T.inj hdiv norm_one
  simpa [T.div hx hy,e] using (T.pow one_ne_zero 0).symm

private lemma almost_visited : ∀ᶠ x in cocountable, x ≠ 0 → ∃ i, visit E q i = T.t x := by
  let f (r : ℚ) (x : {x : Ω q // x ≠ 0 ∧ ν x = r}) := T.t x
  rw [Filter.Eventually,mem_cocountable]
  refine (Set.countable_iUnion (fun r => (((mem_cocountable.mp
    (generic_visit E q)).preimage (f := f r)
      (fun x y e => Subtype.ext (T.slice_inj r x.prop y.prop e))).image
        Subtype.val))).mono ?_
  intro x h
  obtain ⟨hx,n⟩ := Classical.not_imp.mp h
  obtain ⟨r,ex⟩ := ν_rational x
  exact Set.mem_iUnion.mpr ⟨r,⟨x,hx,ex⟩,n,rfl⟩

private lemma unique {a b : ℝ}
    (h : ∀ᶠ x in (Ultrafilter.of (Ev q)).toFilter, a + ν x * b = 0) :
    a = 0 ∧ b = 0 := by
  have c := ((ev_ν (q:=q)).mono_left (Ultrafilter.of_le _)).mono_right
    nhdsWithin_le_nhds
  have c' := tendsto_const_nhds (x:=a) |>.add (c.mul_const b)
  have e := tendsto_nhds_unique c' (tendsto_const_nhds (x:=0) |>.congr' (h.mono fun _ e => e.symm))
  simp only [zero_mul,add_zero] at e
  obtain ⟨x,hx,h⟩ := (((ev_ν (q:=q)).eventually self_mem_nhdsWithin).filter_mono
    (Ultrafilter.of_le _) |>.and h).exists
  rw [e,zero_add] at h
  exact ⟨e,(mul_eq_zero.mp h).resolve_left (ne_of_gt hx)⟩

/-- Test orders of the vertical tame symbol by outgoing slopes. -/
private lemma vertical_aux {σ : Letters (FF E)} (h : Dry q σ)
    (r : (FF E)ˣ → Bud q) (i : Ω q → FF E →+* Ω q)
    (e : ∀ f : (FF E)ˣ, ∀ᶠ x in Ev q, ν (i x f) = (r f).u + ν x * (r f).v) :
    (σ.map fun z => (r z.1).u * (r z.2).v - (r z.1).v * (r z.2).u).sum = 0 := by
  let F := (Ultrafilter.of (Ev q)).toFilter
  have read (f : (FF E)ˣ) :
      ∀ᶠ x in F, ν (i x f) = (r f).u + ν x * (r f).v :=
    (e f).filter_mono (Ultrafilter.of_le _)
  let V : ValuationSubring (FF E) :=
    { carrier := {f | ∀ᶠ x in F, ‖i x f‖ ≤ 1}
      zero_mem' := .of_forall fun x => by simp
      one_mem' := .of_forall fun x => by simp
      neg_mem' := fun {f} hf => Filter.Eventually.mono hf (fun _ h => by simpa)
      mul_mem' := fun hf hg => (Eventually.and hf hg).mono fun x hx => by
        rw [map_mul,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hx.1).trans hx.2
      add_mem' := fun hf hg => (Eventually.and hf hg).mono fun x hx => by
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.1 hx.2)
      mem_or_inv_mem' := fun f => Ultrafilter.eventually_or.mp (.of_forall fun x => by
        rw [map_inv₀,norm_inv]
        exact (le_total ..).imp_right inv_le_one_of_one_le₀) }

  have nz x (f : (FF E)ˣ) : i x f ≠ 0 := (map_ne_zero _).mpr f.ne_zero
  have ker (f : (FF E)ˣ) (h : (f : FF E) ∈ V) (k : (f : FF E)⁻¹ ∈ V) :
      (r f).u = 0 ∧ (r f).v = 0 := by
    apply unique (q:=q)
    change ∀ᶠ x in F, ‖i x _‖ ≤ 1 at h k
    filter_upwards [read f,h,k] with x hx a b
    rw [map_inv₀,norm_inv,inv_le_one₀ (norm_pos_iff.mpr (nz x f))] at b
    exact hx.symm.trans (ν_unit (le_antisymm a b))

  have mul (f g) : (r (f*g)).u = (r f).u + (r g).u ∧ (r (f*g)).v = (r f).v + (r g).v := by
    rw [← sub_eq_zero,← sub_eq_zero (a:=(r (f*g)).v)]
    apply unique (q:=q)
    filter_upwards [read (f*g),read f,read g] with x hx a b
    rw [Units.val_mul,map_mul,ν_mul (nz x f) (nz x g),a,b] at hx
    linarith

  obtain ⟨a,b⟩ := ker 1 (by simp) (by simp)
  let u : Eye (FF E) := ⟨⟨fun f => (r f).u,a⟩,fun f g => (mul f g).1⟩
  let v : Eye (FF E) := ⟨⟨fun f => (r f).v,b⟩,fun f g => (mul f g).2⟩
  refine h V ?_ u v (fun f x y => (ker f x y).1) (fun f x y => (ker f x y).2)

  intro s hs
  have c : ¬ q.val ∣ s.val := fun d =>
    hs (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop s.prop).mp d).symm)
  change ∀ᶠ x in F, ‖_‖ ≤ 1
  refine .of_forall fun x => ?_
  rw [map_inv₀,norm_inv,map_natCast, ← map_natCast (algebraMap ℚ_[q] _),norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr s.prop.ne_zero),
    Padic.valuation_natCast,padicValNat.eq_zero_of_not_dvd c]
  simp

lemma visited : ∀ᶠ x in Ev q, ∃ i, visit E q i = T.t x := by
  filter_upwards [ev_ne_zero,T.almost_visited.filter_mono ev_le] with _ hx g using g hx

private lemma ev_add {c : Ω q} (hc : ‖c‖ ≤ 1) {s : ℝ} (hs : s < 1) :
    ∀ᶠ x in Ev q, s < ‖x+c‖ ∧ ‖x+c‖ ≤ 1 := by
  rcases hc.eq_or_lt with e|h
  · filter_upwards [ev_lt] with x hx
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, e, max_eq_right hx.le]
    · exact ⟨hs, le_rfl⟩
    · rw [e]
      exact hx.ne
  · filter_upwards [ev_gt h,ev_gt hs,ev_lt] with x hx lo hi
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne', max_eq_left hx.le]
    exact ⟨lo, hi.le⟩

/-- Vertical tame symbol (by normalized orders) vanishes. -/
lemma vertical {σ : Letters (FF E)} (h : Dry q σ)
    (r : (FF E)ˣ → Bud q) (fit : ∀ f, T.Fits 1 f (r f)) :
    (σ.map fun z => Bud.silt (r z.1) (r z.2)).sum = 0 := by
  classical
  funext C
  rcases C with ⟨c,hc⟩
  rw [Pi.list_sum_apply, List.map_map]
  obtain ⟨x,j,_⟩ := T.visited.exists
  let i (x : Ω q) := if h : ∃ j, visit E q j = T.t (x+c) then h.choose else j
  apply vertical_aux h (fun f => (r f).shift c) i
  intro f
  obtain ⟨s,pos,ls,k⟩ := fit f
  have vis := ((count_pull (f := (· + c)) (add_left_injective c)).eventually
    T.almost_visited).filter_mono ev_le
  filter_upwards [ev_add hc ls,vis,((r f).shift c).ev_ν] with x ann visit eq
  have hx := visit (norm_pos_iff.mp (pos.trans_lt ann.1))
  have := k (x+c) ann.1 ann.2 (i x) (by dsimp [i]; rw [_root_.dite_eq_left hx]; exact hx.choose_spec)
  rw [one_mul,norm_sub_rev] at this
  rw [← eq,Bud.run_shift]
  apply ν_eq
  simpa [norm_sub_rev] using (norm_sub_of_lt (x:=i x f - (r f).run (x+c)) this).symm

end Torch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
