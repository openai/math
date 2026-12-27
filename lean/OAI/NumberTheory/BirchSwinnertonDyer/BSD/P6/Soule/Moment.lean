module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Levels
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
Integrating cyclotomic characters against Kummer. Auxiliary
conductors and distribution.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule

open Common Patch Finset Filter Topology
open Nat (Primes)

variable {R S : Type} [CommRing R] [CommRing S] {p : Primes}

/-- Allowed coefficient character with auxiliary primes m. -/
structure Admits [TopologicalSpace R] (p : Primes) (d : Bool) (m : Finset Primes)
    (η : ΓQ →* R) : Prop where
  continuous : Continuous η
  factors : ∀ g h, cyc ℚ p g = cyc ℚ p h →
    cycMod ℚ (modulus d) g = cycMod ℚ (modulus d) h →
    (∀ q ∈ m, cycMod ℚ q.val g = cycMod ℚ q.val h) → η g = η h

@[expose] def Factors (N : ℕ) (η : ΓQ →* R) : Prop :=
  ∀ g h, g (bettiRoot N) = h (bettiRoot N) → η g = η h

section Finite

variable {η : ΓQ →* R} (i : ℤ_[p] →+* R) {N : ℕ} (hN : 1 < N) (h : Factors N η)

private lemma packet_map (f : R →+* S) (g : ΓQ) :
    f (packet i η N g) = packet (f.comp i) (f.toMonoidHom.comp η) N g := by
  simp [packet]

include hN h

private lemma packet_mul (g g' : ΓQ) :
    packet i η N (g * g') =
      packet i η N g + (η g * i (cyc ℚ p g).val) * packet i η N g' := by
  have pos : 0 < N := zero_lt_one.trans hN
  unfold packet
  rw [← sum_level_map pos (fun ζ => _ * i (kum p g' ζ)) g⁻¹, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun ζ hζ => ?_
  have e := h (g * label N (g⁻¹ ζ)) (label N ζ) (by
    change g (label N _ _) = _
    rw [labelled pos hζ, labelled pos (level_map pos hζ _)]
    exact g.apply_symm_apply _)
  rw [kum_mul _ (good hN hζ), ← e, map_mul, map_add, map_mul]
  ring

private lemma packet_raise (q : Primes) (g : ΓQ) :
    packet i η (N * q.val) g =
      (if q.val ∣ N then 1 else 1 - η (ratPlace q).arithFrob) * packet i η N g := by
  have pos : 0 < N := zero_lt_one.trans hN
  let f (ξ : Ω) := η (label N (ξ ^ q.val)) * i (kum p g ξ)
  have dist : ∑ ζ ∈ level N, ∑ ξ ∈ kids q ζ, f ξ = packet i η N g := by
    refine sum_congr rfl fun ζ hζ => ?_
    rw [← kum_dist p q (good hN hζ), map_sum, mul_sum]
    refine sum_congr rfl fun ξ hξ => ?_
    simp only [f, (kids_iff q).mp hξ]
  have new : ∑ ξ ∈ level (N * q.val), f ξ = packet i η (N * q.val) g := by
    refine sum_congr rfl fun ξ hξ => ?_
    dsimp only [f]
    refine congrArg (· * _) (h _ _ ?_)
    rw [labelled pos ((down_level q pos).mpr (.inl hξ)),
      ← bettiRoot_mul_pow N _ q.prop.ne_zero, map_pow,
      labelled (Nat.mul_pos pos q.prop.pos) hξ]
  rw [sum_down q pos, new] at dist
  split
  next hq =>
    rw [one_mul, ← add_zero (packet _ _ _ _), ← dist, _root_.ite_eq_left hq]
  next hq =>
    have old : ∑ ξ ∈ level N, f ξ = η (ratPlace q).arithFrob * packet i η N g := by
      have : NeZero N := ⟨pos.ne'⟩
      rw [packet, mul_sum]
      refine sum_congr rfl fun ξ hξ => ?_
      rw [← mul_assoc, ← map_mul]
      refine congrArg (· * _) (h _ _ ?_)
      change _ = (ratPlace q).arithFrob (label N ξ _)
      rw [labelled pos ((down_level q pos).mpr (.inr ⟨hξ, hq⟩)), labelled pos hξ]
      symm
      exact (cycMod_unique_nat _ ((level_iff pos).mp hξ) _).mp
        (cycMod_arithFrob (ratPlace q) hq)
    rw [sub_mul, one_mul, ← old, eq_sub_iff_add_eq]
    rwa [_root_.ite_eq_right hq] at dist

end Finite

/-! ## Levels of auxiliary tower -/

lemma height_empty (p : Primes) (d : Bool) (n : ℕ) : height p d ∅ n = tower p d n := by simp [height]

variable {d : Bool} {m : Finset Primes} {η : ΓQ →* R}

private lemma height_pos {n} : 0 < height p d m n :=
  Nat.mul_pos pos (prod_pos fun q _ => q.prop.pos)

private lemma p_height {n} (hn : 0 < n) : p.val ∣ height p d m n :=
  dvd_mul_of_dvd_left (p_tower hn) _

private lemma height_large {n} (hn : 0 < n) : 1 < height p d m n :=
  p.prop.one_lt.trans_le (Nat.le_of_dvd height_pos (p_height hn))

private lemma not_height {q : Primes} (hne : q ∉ Split.S p d) (hn : q ∉ m) (n : ℕ) :
    ¬ q.val ∣ height p d m n := by
  have eq {r : Primes} (h : q.val ∣ r.val) : q = r :=
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop r.prop).mp h)
  intro h
  rcases q.prop.dvd_mul.mp h with H|H
  · apply hne
    rcases q.prop.dvd_mul.mp H with H'|H'
    · rw [eq (q.prop.dvd_of_dvd_pow H')]
      exact Split.mem_S ..
    cases d
    · exact (q.prop.not_dvd_one H').elim
    · change _ ∣ Split.two.val ^ 2 at H'
      rw [eq (q.prop.dvd_of_dvd_pow H')]
      simp [Split.S]
  · obtain ⟨r,h₁,h₂⟩ := (q.prop.prime.dvd_finsetProd_iff _).mp H
    exact hn ((eq h₂).symm ▸ h₁)

private lemma agree_closed (N : ℕ) [NeZero N] :
    IsClosed {x : ΓQ × ΓQ | x.1 (bettiRoot N) = x.2 (bettiRoot N)} := by
  simp only [agree_iff]
  have c : Continuous (cycMod ℚ N) := by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one]
    exact tendsto_nhds_of_eventually_eq
      ((cycMod_open_ker ℚ N).mem_nhds (Subgroup.one_mem _))
  exact isClosed_eq (c.comp continuous_fst) (c.comp continuous_snd)

private lemma height_mono {n u} (h : n ≤ u) : height p d m n ∣ height p d m u :=
  mul_dvd_mul_right (mul_dvd_mul_right (pow_dvd_pow _ h) _) _

private lemma eventual (i : ℤ_[p] →+* R) {n} (hn : 0 < n)
    (hf : Factors (height p d m n) η) (g : ΓQ) :
    ∀ᶠ u in atTop, packet i η (height p d m u) g = packet i η (height p d m n) g := by
  filter_upwards [eventually_ge_atTop n] with u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hu₀ := hn.trans_le hu
    have a : Factors (height p d m u) η :=
      fun x y he => hf x y (agree_dvd (height_mono hu) height_pos he)
    have e : height p d m (u+1) = height p d m u * p.val := by
      rw [height, height, tower_next, mul_right_comm]
    rw [e, packet_raise i (height_large hu₀) a, _root_.ite_eq_left (p_height hu₀), one_mul, ih]

private lemma factors [TopologicalSpace R] [DiscreteTopology R] (had : Admits p d m η) :
    ∀ᶠ n in atTop, Factors (height p d m n) η := by
  let s n := {x : ΓQ × ΓQ |
    x.1 (bettiRoot (height p d m n)) = x.2 (bettiRoot (height p d m n))}
  have c n : IsClosed (s n) :=
    letI : NeZero (height p d m n) := ⟨height_pos.ne'⟩
    agree_closed _
  have a : Antitone s := fun _ _ h _ =>
    agree_dvd (height_mono h) height_pos
  have o : IsOpen {x : ΓQ × ΓQ | η x.1 = η x.2} :=
    (isOpen_discrete {x : R × R | x.1 = x.2}).preimage
      (had.continuous.prodMap had.continuous)
  obtain ⟨n,hn⟩ := Tight.compact_directed s c a.directed_ge o (by
    rintro ⟨g,h⟩ eq
    apply had.factors
    · refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
      rw [cyc_toZModPow, cyc_toZModPow, (agree_iff _ g h).mp
        (agree_dvd (dvd_mul_of_dvd_left (dvd_mul_right ..) _) height_pos (eq n))]
    · exact (agree_iff _ g h).mp
        (agree_dvd (dvd_mul_of_dvd_left (dvd_mul_left ..) _) height_pos (eq 0))
    · exact fun q hq => (agree_iff _ g h).mp
        (agree_dvd (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) _) height_pos (eq 0)))
  exact (eventually_ge_atTop n).mono fun N h g t eq =>
    @hn (g,t) (a h eq)

/-! ## Limits -/

variable [TopologicalSpace R]

lemma Admits.mono {t} (h : Admits p d m η) (e : m ⊆ t) : Admits p d t η where
  continuous := h.continuous
  factors g g' h₁ h₀ h₂ := h.factors g g' h₁ h₀ (fun q hq => h₂ q (e hq))

variable [Tight R] (i : ℤ_[p] →+* R)

open IsLocalRing

private abbrev proj (R : Type) [CommRing R] [TopologicalSpace R] [Tight R] (k : ℕ) :=
  Ideal.Quotient.mk (maximalIdeal R ^ k)

private lemma bdry : IsClosedEmbedding (fun x k => proj R k x) := by
  have h := Tight.layer_embedding R R
  have e : Tight.layer R R = fun k => maximalIdeal R ^ k := funext (Tight.layer_self R)
  rw [e] at h
  exact h

private lemma ultra (g : ΓQ) :
    Tendsto (fun n => packet i η (height p d m n) g) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (moment i η d m g)) :=
  (Ultrafilter.map _ _).le_nhds_lim

lemma moment_eq {n} (hn : 0 < n) (hf : Factors (height p d m n) η) (g : ΓQ) :
    moment i η d m g = packet i η (height p d m n) g :=
  tendsto_nhds_unique (ultra i g)
    ((tendsto_nhds_of_eventually_eq (eventual i hn hf g)).mono_left (Ultrafilter.of_le _))

lemma moment_map [TopologicalSpace S] [Tight S] (f : R →+* S)
    {j : ℤ_[p] →+* S} {η' : ΓQ →* S} (hi : ∀ x, f (i x) = j x)
    (hη : ∀ g, f (η g) = η' g) (m : Finset Primes) (g : ΓQ) :
    f (moment i η d m g) = moment j η' d m g := by
  have e₁ : f.comp i = j := RingHom.ext hi
  have e₂ : f.toMonoidHom.comp η = η' := MonoidHom.ext hη
  apply tendsto_nhds_unique _ (ultra j g)
  simpa only [Function.comp_def, packet_map, e₁, e₂] using
    ((Tight.continuous f).tendsto (moment i η d m g)).comp (ultra i g)

variable (had : Admits p d m η)
include had

private lemma factors_proj (k : ℕ) :
    ∀ᶠ n in atTop, Factors (height p d m n) ((proj R k).toMonoidHom.comp η) :=
  have := Tight.discrete_level R k
  factors ⟨(Submodule.continuous_mkQ _).comp had.continuous,
    fun g h h₁ h₀ h₂ => congrArg (proj R k) (had.factors g h h₁ h₀ h₂)⟩

private lemma stabilizes (k : ℕ) :
    ∀ᶠ n in atTop, ∀ g, proj R k (moment i η d m g) = proj R k (packet i η (height p d m n) g) := by
  filter_upwards [eventually_gt_atTop 0, factors_proj had k] with n hn hf
  intro g
  have := Tight.discrete_level R k
  have c : Continuous (proj R k) := Submodule.continuous_mkQ _
  refine tendsto_nhds_unique ((c.tendsto _).comp (ultra i g))
    ((tendsto_nhds_of_eventually_eq (l := atTop) ?_).mono_left (Ultrafilter.of_le _))
  simp only [Function.comp_apply, packet_map]
  exact eventual _ hn hf g

lemma tendsto_moment (g : ΓQ) :
    Tendsto (fun n => packet i η (height p d m n) g) atTop (𝓝 (moment i η d m g)) := by
  rw [bdry.tendsto_nhds_iff, tendsto_pi_nhds]
  exact fun k => tendsto_nhds_of_eventually_eq ((stabilizes i had k).mono fun _ h => (h g).symm)

lemma continuous_moment : Continuous (moment i η d m) := by
  rw [bdry.continuous_iff, continuous_pi_iff]
  intro k
  obtain ⟨n,h,hn⟩ := ((stabilizes i had k).and (eventually_gt_atTop 0)).exists
  simp only [Function.comp_apply, h]
  have c : Continuous (proj R k) := Submodule.continuous_mkQ _
  refine c.comp (continuous_finsetSum _ fun ζ hζ => continuous_const.mul ?_)
  exact (Tight.continuous i).comp (kum_continuous p (good (height_large hn) hζ))

lemma moment_mul (g g' : ΓQ) :
    moment i η d m (g * g') =
      moment i η d m g + (η g * i (cyc ℚ p g).val) * moment i η d m g' := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,h,hf,hn⟩ :=
    ((stabilizes i had k).and ((factors_proj had k).and (eventually_gt_atTop 0))).exists
  simp only [map_add, map_mul, h, packet_map]
  exact packet_mul _ (height_large hn) hf _ _

lemma moment_conj : moment i η d m qbarConj = 0 := by
  apply tendsto_nhds_unique (tendsto_moment i had _) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact sum_eq_zero fun ζ hζ => by rw [kum_conj p (good (height_large hn) hζ), map_zero, mul_zero]

lemma moment_unram (q : Primes) (hne : q ∉ Split.S p d) (hn : q ∉ m) (g : ΓQ)
    (hg : g ∈ (ratPlace q).inertia) : moment i η d m g = 0 := by
  apply tendsto_nhds_unique (tendsto_moment i had _) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn₀
  exact sum_eq_zero fun ζ hζ => by
    rw [kum_unram p (height_large hn₀) hζ (ratPlace q)
      (show q ≠ p from fun eq => hne (eq ▸ Split.mem_S p d)) (not_height hne hn n) g hg, map_zero,
      mul_zero]

private lemma moment_insert (q : Primes) (hne : q ∉ Split.S p d) (hn : q ∉ m) (g : ΓQ) :
    moment i η d (insert q m) g = (1 - η (ratPlace q).arithFrob) * moment i η d m g := by
  refine bdry.injective (funext fun k => ?_)
  obtain ⟨n,h',h,hf,pos⟩ := ((stabilizes i (had.mono (subset_insert q _)) k).and
    ((stabilizes i had k).and ((factors_proj had k).and (eventually_gt_atTop 0)))).exists
  simp only [map_mul, map_sub, map_one, h', h, packet_map]
  have e : height p d (insert q m) n = height p d m n * q.val := by
    rw [height, height, prod_insert hn]
    ring
  rw [e, packet_raise _ (height_large pos) hf, _root_.ite_eq_right (not_height hne hn n)]
  rfl

lemma moment_norm {t} (e : m ⊆ t) (hp : ∀ q ∈ t, q ∉ Split.S p d) (g : ΓQ) :
    moment i η d t g =
      (∏ q ∈ t \ m, (1 - η (ratPlace q).arithFrob)) * moment i η d m g := by
  calc
    _ = moment i η d ((t \ m) ∪ m) g := by rw [sdiff_union_of_subset e]
    _ = _ := by
      refine Finset.induction_on' (motive := fun u => moment i η d (u ∪ m) g =
        (∏ q ∈ u, (1 - η (ratPlace q).arithFrob)) * moment i η d m g) (t \ m) ?_ ?_
      · rw [empty_union, prod_empty, one_mul]
      · intro q u hq _ hqu ih
        rw [insert_union, moment_insert i (had.mono subset_union_right)
          q (hp q (Finset.mem_sdiff.mp hq).1)
          (fun h => (mem_union.mp h).elim hqu (Finset.mem_sdiff.mp hq).2),
          ih, prod_insert hqu, mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule
