module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Energy

/-!
# Costs, gaps, and distances on internal profiles

The energy is also the ultralimit of finite-stage energies,
using uniformly bounded decay of gaps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink P2 Count Filter Topology MeasureTheory Set

variable {σ : Scale} {p : Nat.Primes} {D E : CountCat σ}

def normalizer (σ : Scale) (n : ℕ) : ℝ := σ.k n * σ.s n

lemma normalizer_pos (σ : Scale) (n : ℕ) : 0 < normalizer σ n :=
  mul_pos (by exact_mod_cast σ.k_pos n) (σ.s_pos n)

lemma normalizer_limit (D : CountCat σ) :
    Tendsto (fun n => Real.log (Nat.card (D n)) * σ.k n / normalizer σ n)
      σ.f (𝓝 D.weight.toReal) := by
  refine (tendsto_rate_real (a := fun n => Nat.card (D n)) D.bounded).congr fun n => ?_
  have h : (σ.k n : ℝ) ≠ 0 := by exact_mod_cast (σ.k_pos n).ne'
  unfold normalizer
  field_simp

namespace Trace
variable (f g : Trace p D)

def cost := limUnder σ.f (fun n => (f.val n).cost (σ.k n) / normalizer σ n)

lemma cost_limit :
    Tendsto (fun n => (f.val n).cost (σ.k n) / normalizer σ n) σ.f (𝓝 f.cost) := by
  obtain ⟨t,ht,h⟩ := f.exists_cap
  have hb := ((normalizer_limit D).mul_const t).eventually
    (ge_mem_nhds (lt_add_one (D.weight.toReal * t)))
  have he : ∀ᶠ n in σ.u, (f.val n).cost (σ.k n) / normalizer σ n ∈ Icc 0 (D.weight.toReal*t+1) := by
    filter_upwards [h,hb] with n hn hb
    refine ⟨div_nonneg (Profile.cost_nonneg ..) (normalizer_pos ..).le, le_trans ?_ hb⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hn.cost_le (f.dies n) (Nat.cast_nonneg _) ht) (normalizer_pos ..).le
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := D.weight.toReal*t+1)).ultrafilter_le_nhds
    (σ.u.map (fun n => (f.val n).cost (σ.k n) / normalizer σ n))
    (le_principal_iff.mpr he)
  exact ⟨x,hx⟩

lemma cost_nonneg : 0 ≤ f.cost :=
  ge_of_tendsto' f.cost_limit fun _ => div_nonneg (Profile.cost_nonneg ..) (normalizer_pos ..).le

lemma cost_comp_of_surj (h : ∀ n, Dies p (E n)) {e : ∀ n, E n →+ D n}
    (he : ∀ n, Function.Surjective (e n)) : (f.comp h e).cost = f.cost :=
  tendsto_nhds_unique (f.comp h e).cost_limit (f.cost_limit.congr fun n =>
    congrArg (· / _) ((f.val n).cost_comp_of_surj _ (he n)).symm)

lemma cost_shift {t} (ht : 0 ≤ t) :
    (f.shift t).cost = D.weight.toReal * t + f.cost := by
  refine tendsto_nhds_unique (f.shift t).cost_limit
    ((((normalizer_limit D).mul_const _).add f.cost_limit).congr fun n => ?_)
  rw [div_mul_eq_mul_div, ← add_div]
  exact congrArg (· / _) ((f.val n).cost_shift (f.dies n) (Nat.cast_nonneg _) ht).symm

lemma cost_full (h : ∀ n, Dies p (D n)) {t} (ht : 0 ≤ t) :
    (full h t).cost = D.weight.toReal * t := by
  refine tendsto_nhds_unique (full h t).cost_limit
    (((normalizer_limit D).mul_const _).congr fun n => ?_)
  rw [div_mul_eq_mul_div]
  exact congrArg (· / _) (Profile.cost_full (h n) (Nat.cast_nonneg _) ht).symm

/-- Simulation: the kernel for f is eventually smaller. -/
def Forces : Prop := ∀ᶠ n in σ.f, ∀ r ∈ belt p, f.ker n r ≤ g.ker n r

def Matches : Prop := ∀ᶠ n in σ.f, ∀ r ∈ belt p, f.ker n r = g.ker n r

section
variable {f g} {a b : Trace p D}

lemma Forces.cost_le (h : f.Forces g) : g.cost ≤ f.cost :=
  le_of_tendsto_of_tendsto g.cost_limit f.cost_limit <|
    Eventually.mono h fun _ hn => div_le_div_of_nonneg_right
      (Profile.cost_le _ _ _ hn) (normalizer_pos ..).le

lemma Matches.refl (f : Trace p D) : f.Matches f := Eventually.of_forall fun _ _ _ => rfl

lemma Matches.symm (h : Matches f g) : Matches g f :=
  Eventually.mono h fun _ hn r hr => (hn r hr).symm

lemma Matches.forces (h : Matches f g) : f.Forces g :=
  Eventually.mono h fun _ hn r hr => (hn r hr).le

lemma Matches.cost_eq (h : Matches f g) : f.cost = g.cost :=
  h.symm.forces.cost_le.antisymm h.forces.cost_le

lemma Cap.forces {t} (h : f.Cap t) : (full f.dies t).Forces f := by
  filter_upwards [h] with n hn r hr
  rw [ker_full _ _ _ hr]
  exact hn.slide (Nat.cast_nonneg _) hr

lemma Matches.concat (h : f.Matches a) (k : g.Matches b) :
    Matches (f.concat g) (a.concat b) := by
  filter_upwards [h,k] with n hn kn r hr
  rw [ker_concat,ker_concat,hn r hr,kn r hr]

end

lemma concat_comm : (f.concat g).Matches (g.concat f) :=
  Eventually.of_forall fun _ _ _ => by rw [ker_concat,ker_concat,inf_comm]

lemma shift_zero : (f.shift 0).Matches f :=
  Eventually.of_forall fun _ _ hr => by rw [ker_shift _ _ _ hr,mul_zero,slide_zero]

lemma shift_add {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (f.shift (s+t)).Matches ((f.shift t).shift s) :=
  Eventually.of_forall fun n _ hr => by
    have hm := mul_nonneg (Nat.cast_nonneg (σ.k n)) (belt_pos p hr).le
    rw [ker_shift _ _ _ hr,ker_shift _ _ _ hr,ker_shift _ _ _ hr,mul_add,
      slide_add (mul_nonneg hm hs) (mul_nonneg hm ht)]

lemma shift_concat (t) : ((f.shift t).concat (g.shift t)).Matches ((f.concat g).shift t) :=
  Eventually.of_forall fun _ _ hr => by
    rw [ker_concat,ker_shift _ _ _ hr,ker_shift _ _ _ hr,ker_shift _ _ _ hr,
      ker_concat,slide_inf (Bits.regular (f.dies _) _)]

/-- Colength added to g on imposing f. -/
def damage := (g.concat f).cost - g.cost

lemma damage_swap : f.damage g = g.damage f + (f.cost - g.cost) := by
  rw [damage,damage,(g.concat_comm f).cost_eq]
  ring

lemma damage_shift {t} (ht : 0 ≤ t) : (f.shift t).damage (g.shift t) = f.damage g := by
  rw [damage,(g.shift_concat f t).cost_eq,cost_shift _ ht,cost_shift _ ht,damage]
  ring

variable {f g} in
lemma Matches.damage_eq {a b} (h : f.Matches a) (k : g.Matches b) :
    f.damage g = a.damage b := by
  rw [damage,(k.concat h).cost_eq,k.cost_eq,damage]

def gap (t : ℝ) := f.damage (g.shift t)

lemma gap_zero : f.gap g 0 = f.damage g := (Matches.refl f).damage_eq g.shift_zero

variable {f g} in
lemma Forces.gap_zero (h : g.Forces f) (t : ℝ) : f.gap g t = 0 := by
  suffices Matches ((g.shift t).concat f) (g.shift t) by rw [gap,damage,this.cost_eq,sub_self]
  filter_upwards [h] with n hn r hr
  rw [ker_concat,ker_shift _ _ _ hr]
  exact inf_eq_left.mpr ((slide_le ..).trans (hn r hr))

lemma gap_limit (t : ℝ) :
    Tendsto (fun n => (f.val n).gap (g.val n) (σ.k n) t / normalizer σ n)
      σ.f (𝓝 (f.gap g t)) :=
  (((g.shift t).concat f).cost_limit.sub (g.shift t).cost_limit).congr fun n => by
    rw [← sub_div,Profile.gap_cost _ _ (f.dies n) (Nat.cast_nonneg _)]
    rfl

private lemma declines_stage (n : ℕ) :
    Declines (Real.log (Nat.card (D n)) * σ.k n / normalizer σ n)
      (fun t => (f.val n).gap (g.val n) (σ.k n) t / normalizer σ n) := by
  intro s t hs hst
  obtain ⟨a,b⟩ := Profile.declines (f.val n) (g.val n) (f.dies n) (Nat.cast_nonneg (σ.k n)) hs hst
  rw [div_mul_eq_mul_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right a (normalizer_pos ..).le,
    div_le_div_of_nonneg_right b (normalizer_pos ..).le⟩

lemma declines : Declines D.weight.toReal (f.gap g) :=
  Declines.lim (normalizer_limit D) (Eventually.of_forall (declines_stage f g))
    (fun t _ => f.gap_limit g t)

variable {f} in
lemma Cap.gap_zero {s t : ℝ} (h : f.Cap s) (hs : 0 ≤ s) (ht : s ≤ t) : f.gap g t = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (f.gap_limit g t) tendsto_const_nhds
    (Eventually.mono h fun _ hn => by
      dsimp only; rw [Profile.gap_vanish _ _ (Nat.cast_nonneg _) hn hs ht,zero_div])

lemma integrable : IntegrableOn (f.gap g) (Ici 0) :=
  let ⟨_,hs,h⟩ := f.exists_cap
  (f.declines g).integrable hs fun _ ht => h.gap_zero g hs ht

private lemma integral_limit :
    Tendsto (fun n => ∫ t in Ici 0, (f.val n).gap (g.val n) (σ.k n) t / normalizer σ n)
      σ.f (𝓝 (∫ t in Ici 0, f.gap g t)) :=
  let ⟨_,hs,h⟩ := f.exists_cap
  Declines.integral_lim (normalizer_limit D) (Eventually.of_forall (declines_stage f g))
    (fun t _ => f.gap_limit g t) hs (Eventually.mono h fun _ hn _ ht => by
      rw [Profile.gap_vanish _ _ (Nat.cast_nonneg _) hn hs ht,zero_div])

def energy := area (f.gap g) (g.gap f)

lemma energy_limit :
    Tendsto (fun n => (f.val n).energy (g.val n) (σ.k n) / normalizer σ n)
      σ.f (𝓝 (f.energy g)) := by
  refine (((integral_limit f g).add (integral_limit g f)).const_mul 2).congr fun n => ?_
  rw [integral_div,integral_div,← add_div,← mul_div_assoc]
  rfl

variable {f g} in
lemma Matches.energy_zero (h : f.Matches g) : f.energy g = 0 := by
  simp [energy,area,h.forces.gap_zero,h.symm.forces.gap_zero]

@[simp] lemma energy_self : f.energy f = 0 := (Matches.refl f).energy_zero

lemma energy_comm : f.energy g = g.energy f := by simp [energy,area,add_comm]

lemma energy_shift {s : ℝ} (hs : 0 ≤ s) :
    (f.shift s).energy g =
      f.energy g + 2*s*(f.cost - g.cost) + D.weight.toReal * s^2 := by
  apply area_shift (g.integrable f) ((f.shift s).integrable g) hs
  · intro t ht
    rw [gap,(Matches.refl _).damage_eq (g.shift_add hs ht),damage_shift _ _ hs,gap]
  · intro t ht
    rw [gap,gap,add_comm s t,(Matches.refl _).damage_eq (f.shift_add ht hs)]
  · intro t ht hts
    have h : (f.shift s).Matches ((f.shift t).shift (s-t)) := by
      simpa using f.shift_add (sub_nonneg.mpr hts) ht
    rw [gap,gap,h.damage_eq (.refl _),damage_shift _ _ (sub_nonneg.mpr hts),
      damage_swap,cost_shift _ ht]
    ring

lemma energy_shift_both {s : ℝ} (hs : 0 ≤ s) :
    (f.shift s).energy (g.shift s) = f.energy g := by
  rw [energy_shift _ _ hs,energy_comm f,energy_shift _ _ hs,energy_comm g,
    cost_shift _ hs]
  ring

/-- The graph calculation for comaps. Pull f across `e`, then across `d`,
restricting along `u` by any test stronger than f. The same kernel can
be obtained in one step, across the adjusted row `e ∘ d + u`.
To reduce arbitrary pullback to split epi pullback, take `d, u`
the two projections. -/
lemma graph {S : CountCat σ}
    (h : g.Forces f) (hE : ∀ n, Dies p (E n)) (hS : ∀ n, Dies p (S n))
    (e : ∀ n, E n →+ D n) (d : ∀ n, S n →+ E n) (u : ∀ n, S n →+ D n) :
    (((f.comp hE e).comp hS d).concat (g.comp hS u)).Matches
      ((f.comp hS (fun n => (e n).comp (d n) + u n)).concat (g.comp hS u)) := by
  filter_upwards [h] with n h r hr
  ext
  simp only [ker_comp,ker_concat,Bits.map_add_hom,Bits.map_comp,Submodule.mem_inf,
    Submodule.mem_comap,LinearMap.add_apply,LinearMap.comp_apply]
  exact and_congr_left fun hx => (Submodule.add_mem_iff_left _ (h r hr hx)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Trace
