module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Approx

/-!
# Uniform global approximation for local Taylor

We allow using different target centers on a clopen and its
complement. Strong jet continuity via tubes makes the total error
small; this avoids estimating the loss separately for each place.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

variable [Length.Complete C]
open TopologicalSpace P2
attribute [local instance] PhasePlace.compactSpace

namespace Window

variable (W : Window p C) (u : Ori) (d : ℝ) (a : CpInt p)

/-- Nearby jet kernels, collectively. -/
def fuzz (n : ℕ) :=
  ⨆ b : CpInt p, ⨆ (_ : ↑(n : ℝ) ≤ valp p (a.val - b.val)), (W.key u).van b d

lemma fuzz_anti : Antitone (W.fuzz u d a) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono' fun e =>
    ⟨(WithTop.coe_le_coe.mpr (Nat.cast_le.mpr h)).trans e,le_rfl⟩

lemma fuzzy {n : ℕ} {b : CpInt p} (h : ↑(n : ℝ) ≤ valp p (a.val - b.val)) :
    (W.key u).van b d ≤ W.fuzz u d a n :=
  le_iSup₂_of_le b h le_rfl

lemma precise : ⨅ n, W.fuzz u d a n = (W.key u).van a d := by
  apply le_antisymm _ (le_iInf fun n => W.fuzzy u d a (by simp))
  let k : Unit → Ori := fun _ => u
  have hk : Independent k := fun _ _ _ => Subsingleton.elim ..
  change _ ≤ W.jet (k ()) a.val d
  rw [← W.tube_lower hk () a a.prop, W.tube_finite hk]
  have near (q) (hq : q ∈ lowerTests () a.val d) :
      ∀ᶠ n : ℕ in atTop, ∀ b : CpInt p, ↑(n : ℝ) ≤ valp p (a.val - b.val) →
        ∃ r ∈ lowerTests () b.val d, q ≤ r := by
    obtain ⟨r,hr,rfl⟩ := hq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
      with n hn b hb
    refine ⟨_,⟨r,hr,rfl⟩,?_,le_rfl⟩
    rintro x ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rw [← sub_add_sub_cancel _ a.val b.val]
    exact le_trans (le_min h ((WithTop.coe_le_coe.mpr hn).trans hb)) ((valp p).map_add _ _)
  refine le_iInf fun F => le_iInf fun h => le_iInf fun hf => ?_
  obtain ⟨n,hn⟩ := ((eventually_all_finite hf).mpr fun q hq => near q (h hq)).exists
  refine iInf_le_of_le n (iSup_le fun b => iSup_le fun hb => ?_)
  simpa only [W.tube_lower hk () b b.prop] using!
    W.tube_mono hk (fun q hq => hn q hq b hb)

def noise (n) := (W.key u).deg d ⊓ W.fuzz u d a n

lemma noisy {n : ℕ} {b : CpInt p} (h : ↑(n : ℝ) ≤ valp p (a.val - b.val)) (f) :
    ((W.key u).tay b d - (W.key u).tay a d) ❯ f ∈ W.noise u d a n := by
  rw [sub_act]
  refine FM.mem_inf.mpr ⟨Subobject.sub_mem _
    ((W.key u).apply_tay ..) ((W.key u).apply_tay ..), ?_⟩
  rw [← sub_sub_sub_cancel_left _ _ f]
  exact Subobject.sub_mem _
    (mem_of_le (W.fuzzy u d a (by simp)) ((W.key u).sub_tay a d f))
    (mem_of_le (W.fuzzy u d a h) ((W.key u).sub_tay ..))

lemma tendsto_noise : Tendsto (W.noise u d a) atTop (𝓝 ⊥) := by
  have e : (W.key u).deg d ⊓ ⨅ n, W.fuzz u d a n = ⊥ := by
    rw [precise]
    refine bot_unique (FM.le_iff.mpr fun {f} hf => ?_)
    obtain ⟨h,h'⟩ := FM.mem_inf.mp hf
    simp [(W.key u).detect h h']
  rw [← e]
  exact tendsto_const_nhds.inf_nhds (tendsto_atTop_iInf (W.fuzz_anti ..))

end Window

namespace View

open scoped Classical

variable (s : Clopens (PhasePlace p)) (a b : CpInt p)

def Adjusted (n : ℕ) (x : Qbar) :=
  PInt p x ∧ ∀ w, ↑(n : ℝ) ≤ valp p ((if w ∈ s then a else b).val - w.read x)

lemma exists_adjusted (n) : ∃ x, Adjusted s a b n x := by
  let f (w) := (if w ∈ s then a else b).val
  have hf : Continuous f := by
    simp only [f, apply_ite Subtype.val]
    refine Continuous.if (fun w hw => ?_) continuous_const continuous_const
    exact absurd hw (by change w ∉ frontier (s : Set _); rw [s.isClopen.frontier_eq]; simp)
  have hp : 0 < ‖(p : Cp p)^n‖ := norm_pos_iff.mpr (pow_ne_zero n (Nat.cast_ne_zero.mpr p.prop.ne_zero))
  obtain ⟨x,hx⟩ := exists_approx_read hf hp
  have e : valp p ((p : Cp p)^n) = ↑(n : ℝ) := by
    rw [AddValuation.map_pow,valp_p]
    simp
  simp only [dist_eq_norm] at hx
  have h (w) : ↑(n : ℝ) ≤ valp p (f w - w.read x) := by
    rw [← e,valp_le_valp_iff]
    exact (hx w).le
  refine ⟨x,fun w => ?_,h⟩
  rw [← w.norm_read,← valp_nonneg p, ← sub_sub_self (f w) (w.read x)]
  exact le_trans (le_min ((valp_nonneg p).mpr (if w ∈ s then a else b).prop)
    ((WithTop.coe_le_coe.mpr (Nat.cast_nonneg n)).trans (h w))) ((valp p).map_sub ..)

variable (Y : View p C) (u : Ori) (d : ℝ)

lemma on_clopen {x : Qbar} (hx : PInt p x) {n : ℕ}
    (h : ∀ w ∈ s, ↑(n : ℝ) ≤ valp p (a.val - w.read x)) (f) :
    (Y.marker.tay u x d - (Y.W.key u).tay a d) ❯ Y.place s ❯ f ∈ Y.W.noise u d a n := by
  let z := Y.marker.tay u x d - (Y.W.key u).tay a d
  suffices z ❯ Y.place s ❯ (1 : End Y.W.V) ❯ f ∈ Y.W.noise u d a n by rwa [one_act] at this
  refine Y.detect (fun e => z ❯ Y.place s ❯ e ❯ f ∈ Y.W.noise u d a n) (by simp)
    (fun _ _ h₁ h₂ => by rw [add_act,map_add,map_add]; exact Subobject.add_mem _ h₁ h₂) ?_
  intro w
  by_cases hw : w ∈ s
  · obtain ⟨t,ht,c⟩ := region x w
    let b : CpInt p := ⟨w.read x, (w.norm_read _).trans_le (hx w)⟩
    refine ⟨t,ht,fun v hv => ?_⟩
    rw [← mul_act (Y.place s), ← Y.place_inf]
    have er := Y.right (.tay u d hx) (s ⊓ v) b.val (fun y hy => c y (hv hy.2))
    unfold z Ops.tay
    rw [← mul_act, sub_mul, er, ← sub_mul, mul_act]
    exact Y.W.noisy u d a (b := b) (h w hw) _
  refine ⟨sᶜ,hw,fun t ht => ?_⟩
  have e : s ⊓ t = ⊥ := bot_unique ((inf_le_inf_left s ht).trans (by simp))
  rw [← mul_act (Y.place s), ← Y.place_inf, e]
  simp [Y.place_bot]

def mixed :=
  (Y.W.key u).tay a d * Y.place s + (Y.W.key u).tay b d * Y.place sᶜ

lemma mixed_const : Y.mixed s a a u d = (Y.W.key u).tay a d := by
  simp [mixed, ← mul_add, Y.place_compl]

lemma mixed_bound {x : Qbar} {n} (h : Adjusted s a b n x) :
    dist (Y.marker.tay u x d) (Y.mixed s a b u d) ≤
      size (Y.W.noise u d a n ⊔ Y.W.noise u d b n) := by
  have hs : Y.place s + Y.place sᶜ = 1 := by rw [Y.place_compl, add_sub_cancel]
  rw [dist_eq_norm, mixed, ← mul_one (Y.marker.tay u x d), ← hs, mul_add,
    add_sub_add_comm, ← sub_mul, ← sub_mul]
  change size (reach (_ : End Y.W.V)) ≤ _
  refine size_mono (FM.le_iff.mpr fun {g} hg => ?_)
  obtain ⟨f,rfl⟩ := mem_reach.mp hg
  rw [add_act,mul_act,mul_act]
  exact FM.mem_sup.mpr ⟨_,Y.on_clopen s a u d h.1 (fun w hw => by simpa [hw] using h.2 w) f,
    _,Y.on_clopen sᶜ b u d h.1 (fun w hw => by change w ∉ s at hw; simpa [hw] using h.2 w) f,rfl⟩

lemma tendsto_mixed {x : ℕ → Qbar} (hx : ∀ n, Adjusted s a b n (x n)) :
    Tendsto (fun n => Y.marker.tay u (x n) d) atTop (𝓝 (Y.mixed s a b u d)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Y.mixed_bound s a b u d (hx n)) ?_)
  have h := ((continuous_size (X := Subobject Y.W.V)).tendsto _).comp
    ((Y.W.tendsto_noise u d a).sup_nhds (Y.W.tendsto_noise u d b))
  simpa only [Function.comp_def,sup_idem,size_bot] using h

def offset : NonemptyInterval ℝ := ⟨(1,2),by norm_num⟩

lemma mixed_place (hi : offset ≤ u.span) :
    (Y.W.key u).rack 1 (Y.mixed s 1 0 u 1 * (Y.W.key u).shift offset) = Y.place s := by
  let k := Y.W.key u
  have h (t) := Y.key_place t u
  refine act_ext fun f => Console.rack_value .top zero_lt_one (h s) ?_ (FM.mem_top f)
  have e : offset.length = 1 := by norm_num [offset,NonemptyInterval.length]
  have hz : k.tay 0 1 * k.shift offset = 0 := by
    rw [show k.tay 0 1 = _ from k.low_eq 1]
    have sep : ((u:Pitch).head 1).snd ≤ offset.fst :=
      max_le zero_le_one (min_le_right _ _)
    have h : k.P offset * k.shift offset = k.shift offset :=
      k.laws.proj_repl hi (.inr k.one)
    rw [← h, ← mul_assoc, k.P_mul_zero sep, zero_mul]
  have h1 : k.tay 1 1 * k.shift offset = k.tay 1 1 := by simpa [e] using k.tay_shift hi
  intro x _ hx
  change (k.tay 1 1 * Y.place s + k.tay 0 1 * Y.place sᶜ) * k.shift offset ❯ x = _
  rw [← ((h s).tay ..).eq, ← ((h sᶜ).tay ..).eq, add_mul, mul_assoc, mul_assoc, hz,
    mul_zero, add_zero, h1,mul_act,k.tay_fix _ hx]

end View
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
