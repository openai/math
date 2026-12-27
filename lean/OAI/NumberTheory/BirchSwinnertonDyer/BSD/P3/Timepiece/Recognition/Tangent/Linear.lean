module
public import Mathlib.Analysis.SpecificLimits.Normed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent.Marker
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The tangent to a principal-unit correspondence


The ultralimit argument for recovering addition.
Then the Artin–Schreier test for recovering multiplication.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent


open Filter Topology

variable {F G : Type*} [NormedField F] [NormedField G]

structure Club (R : F → G → Prop) (M : Subfield F) (N : Subfield G) : Prop where
  compact : ∀ c : ℝ, IsCompact {b : G | b ∈ N ∧ ‖b‖ ≤ c}
  match_left : ∀ x ∈ M, ‖x-1‖ < 1 → ∃ y ∈ N, R x y

section
variable {R : F → G → Prop} {u : Ultrafilter ℕ} {z : ℕ → F} {d : ℕ → G}

def Shadow (R : F → G → Prop) (u : Ultrafilter ℕ) (z : ℕ → F) (d : ℕ → G)
    (x : F) (y : G) : Prop :=
  ∃ (a : ℕ → F) (b : ℕ → G),
    Tendsto a (u : Filter ℕ) (𝓝 x) ∧ Tendsto b (u : Filter ℕ) (𝓝 y) ∧
    ∀ᶠ i in (u : Filter ℕ), R (1 + z i * a i) (1 + d i * b i)

variable {x x' : F} {y y' : G}

variable (isom : ∀ {x y x' y'}, R x y → R x' y' → ‖x-x'‖ = ‖y-y'‖)
  (size : ∀ i, ‖z i‖ = ‖d i‖) (zn : ∀ i, z i ≠ 0)
include isom size zn

lemma snapped {i : ℕ} (h : R (1+z i*x) (1+d i*y)) (h' : R (1+z i*x') (1+d i*y')) :
    ‖x-x'‖ = ‖y-y'‖ := by
  have e := isom h h'
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
    norm_mul, norm_mul, ← size i] at e
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (zn i)) e

lemma shadow_norm (h : Shadow R u z d x y) (k : Shadow R u z d x' y') :
    ‖x-x'‖ = ‖y-y'‖ := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨a',b',ha',hb',he'⟩ := k
  apply tendsto_nhds_unique_of_eventuallyEq (ha.sub ha').norm (hb.sub hb').norm
  filter_upwards [he, he'] with i h k using snapped isom size zn h k

lemma shadow_total (one : R 1 1) (tz : Tendsto z (u : Filter ℕ) (𝓝 0))
    {M : Subfield F} {N : Subfield G} (club : Club R M N)
    (zm : ∀ i, z i ∈ M) (dn : ∀ i, d i ∈ N) (hx : x ∈ M) :
    ∃ y, Shadow R u z d x y := by
  let Q i y := R (1 + z i * x) (1 + d i * y) ∧ y ∈ N ∧ ‖y‖ ≤ ‖x‖
  let b i := Classical.epsilon (Q i)
  have hb : ∀ᶠ i in (u : Filter ℕ), Q i (b i) := by
    have h0 := tz.mul_const x
    rw [zero_mul] at h0
    filter_upwards [h0.norm.eventually (gt_mem_nhds (a := 1) (by simp))] with i hi
    apply Classical.epsilon_spec
    obtain ⟨w,hw,e⟩ := club.match_left _ (M.add_mem M.one_mem (M.mul_mem (zm i) hx)) (by simpa using hi)
    let y := (w - 1) / d i
    have dnz : d i ≠ 0 := by rw [← norm_ne_zero_iff, ← size, norm_ne_zero_iff]; exact zn i
    have e' : R (1 + z i * x) (1 + d i * y) := by
      simpa [y, mul_div_cancel₀ _ dnz] using e
    refine ⟨y, e', N.div_mem (N.sub_mem hw N.one_mem) (dn i), ?_⟩
    have h' := snapped isom size zn e' (x' := 0) (y' := 0) (by simpa using one)
    simpa using h'.ge
  obtain ⟨y,-,hy⟩ := ulimit u (club.compact ‖x‖) (f := b) (hb.mono fun _ h => h.2)
  exact ⟨y, fun _ => x, b, tendsto_const_nhds, hy, hb.mono fun _ h => h.1⟩

omit isom size zn

lemma shadow_add (tz : Tendsto z (u : Filter ℕ) (𝓝 0)) (td : Tendsto d (u : Filter ℕ) (𝓝 0))
    (mul : ∀ {x y x' y'}, R x y → R x' y' → R (x*x') (y*y'))
    (h : Shadow R u z d x y) (k : Shadow R u z d x' y') :
    Shadow R u z d (x+x') (y+y') := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨a',b',ha',hb',he'⟩ := k
  have h := (ha.add ha').add (tz.mul (ha.mul ha'))
  have k := (hb.add hb').add (td.mul (hb.mul hb'))
  rw [zero_mul, add_zero] at h k
  refine ⟨_, _, h, k, ?_⟩
  filter_upwards [he, he'] with i hi ki
  convert mul hi ki using 1 <;> ring

end

/-- The tangent construction. We need only one sequence of scales and
one ultrafilter. -/
lemma linearize (R : F → G → Prop) (w : F) (wn : w ≠ 0) (ws : ‖w‖ < 1)
    (one : R 1 1) (mul : ∀ {x y x' y'}, R x y → R x' y' → R (x*x') (y*y'))
    (isom : ∀ {x y x' y'}, R x y → R x' y' → ‖x-x'‖ = ‖y-y'‖)
    (clubs : ∀ x y, ∃ (M : Subfield F) (N : Subfield G),
      x ∈ M ∧ w ∈ M ∧ y ∈ N ∧ Club R M N ∧ Club (Function.swap R) N M) :
    ∃ P : F ≃+ G, P 1 = 1 ∧ (∀ x, ‖P x‖ = ‖x‖) ∧
      ∀ (σ : F →+* F) (τ : G →+* G), Continuous σ → Continuous τ → σ w = w →
      (∀ {x y}, R x y → R (σ x) (τ y)) → ∀ x, P (σ x) = τ (P x) := by
  let z (i : ℕ) := w^(i+1)
  have zn (i : ℕ) : z i ≠ 0 := pow_ne_zero _ wn
  have zs (i : ℕ) : ‖1 + z i - 1‖ < 1 := by
    simpa [z] using pow_lt_one₀ (norm_nonneg w) ws (show i+1 ≠ 0 by omega)
  have zm {M : Subfield F} (wm : w ∈ M) (i : ℕ) : z i ∈ M := M.pow_mem wm _
  have hex (i : ℕ) : ∃ d, R (1+z i) (1+d) := by
    obtain ⟨M,N,-,wm,-,c,-⟩ := clubs 0 0
    obtain ⟨y,-,e⟩ := c.match_left _ (M.add_mem M.one_mem (zm wm i)) (zs i)
    exact ⟨y-1, by simpa using e⟩
  choose d ed using hex
  have size (i : ℕ) : ‖z i‖ = ‖d i‖ := by simpa using isom (ed i) one
  have d0 (i : ℕ) : d i ≠ 0 := by rw [← norm_ne_zero_iff, ← size, norm_ne_zero_iff]; exact zn i
  have uniq {i y} (h : R (1+z i) y) : 1 + d i = y := by simpa [sub_eq_zero] using (isom (ed i) h).symm
  have dn {M : Subfield F} {N : Subfield G} (c : Club R M N) (wm : w ∈ M) (i : ℕ) :
      d i ∈ N := by
    obtain ⟨y,hy,e⟩ := c.match_left _ (M.add_mem M.one_mem (zm wm i)) (zs i)
    rw [← uniq e] at hy
    simpa using N.sub_mem hy N.one_mem
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tz : Tendsto z (u : Filter ℕ) (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ws).comp (tendsto_add_atTop_nat 1)).mono_left
      (Ultrafilter.of_le _)
  have td : Tendsto d (u : Filter ℕ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, ← funext size]
    exact tendsto_zero_iff_norm_tendsto_zero.mp tz
  have hL (x) : ∃ y, Shadow R u z d x y := by
    obtain ⟨M,N,hx,wm,-,c,-⟩ := clubs x 0
    exact shadow_total isom size zn one tz c (zm wm) (dn c wm) hx
  have hR (y) : ∃ x, Shadow R u z d x y := by
    obtain ⟨M,N,-,wm,hy,c,b⟩ := clubs 0 y
    obtain ⟨x,v,a,hv,ha,e⟩ := shadow_total (fun h k => (isom h k).symm) (fun i => (size i).symm)
      d0 one td b (dn c wm) (zm wm) hy
    exact ⟨x,a,v,ha,hv,e⟩
  choose f hf using hL
  choose g hg using hR
  have left (x : F) : g (f x) = x := by
    simpa [sub_eq_zero] using shadow_norm isom size zn (hg (f x)) (hf x)
  have val {x y} (h : Shadow R u z d x y) : f x = y := by
    simpa [sub_eq_zero] using (shadow_norm isom size zn (hf x) h).symm
  let P : F ≃+ G := ⟨⟨f,g,left,fun y => val (hg y)⟩,
    fun x x' => val (shadow_add tz td mul (hf x) (hf x'))⟩
  refine ⟨P, ?_, fun x => ?_, fun σ τ hσ hτ ew map x => ?_⟩
  · exact val ⟨_,_,tendsto_const_nhds,tendsto_const_nhds,
      Eventually.of_forall fun i => by simpa using ed i⟩
  · have h : ‖P x - P 0‖ = ‖x - 0‖ := (shadow_norm isom size zn (hf x) (hf 0)).symm
    simpa using h
  · have fixed (i : ℕ) : σ (z i) = z i := by simp [z,ew]
    have fixed' (i : ℕ) : τ (d i) = d i := by
      exact add_left_cancel (uniq (i := i) (y := 1+τ (d i)) (by simpa [fixed] using map (ed i))).symm
    obtain ⟨a,b,ha,hb,e⟩ := hf x
    refine val ⟨_, _, (hσ.tendsto x).comp ha, (hτ.tendsto _).comp hb, ?_⟩
    filter_upwards [e] with i hi using (by simpa [fixed, fixed'] using map hi)


section ArtinSchreier

open IsUltrametricDist

variable [IsUltrametricDist F] (p : Nat.Primes)

/-- A root with large absolute value not attained in the discrete subfield. -/
lemma large_AS (M : Subfield F) (t : F) (tm : t ∈ M) (ht : ‖t‖ < 1) (t0 : 0 < ‖t‖)
    (disc : ∀ y ∈ M, ‖y‖ < 1 → ‖y‖ ≤ ‖t‖)
    (roots : ∀ a : F, ∃ u, u^(p:ℕ) - u = a) (B : ℝ) :
    ∃ u : F, (u^(p:ℕ) - u ∈ M) ∧ max 1 B < ‖u‖ ∧ ∀ y ∈ M, ‖y‖ ≠ ‖u‖ := by
  have ht' := (one_lt_inv₀ t0).mpr ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 1 B) ht'
  let b := t⁻¹^n
  have bn : max 1 B < ‖b‖ := by simpa [b] using hn
  have b1 : 1 < ‖b‖ := (le_max_left _ _).trans_lt bn
  obtain ⟨u,e⟩ := roots (b^(p:ℕ) * t⁻¹)

  have h : ‖b‖^(p:ℕ) < ‖u^(p:ℕ) - u‖ := by
    rw [e, norm_mul, norm_pow b, norm_inv]
    exact lt_mul_of_one_lt_right (pow_pos (zero_lt_one.trans b1) _) ht'
  obtain ⟨u1,eu⟩ := norm_AS_big p.2.one_lt ((one_le_pow₀ b1.le).trans_lt h)
  rw [eu] at h
  have ub : ‖b‖ < ‖u‖ := by
    by_contra! h'
    exact h.not_ge (pow_le_pow_left₀ (norm_nonneg _) h' _)
  have bm : b ∈ M := M.pow_mem (M.inv_mem tm) _
  refine ⟨u, e.symm ▸ M.mul_mem (M.pow_mem bm _) (M.inv_mem tm), bn.trans ub, fun y ym ey => ?_⟩
  have h' : ‖b/y‖ < 1 := by rw [norm_div, ey]; exact (div_lt_one (zero_lt_one.trans u1)).mpr ub
  have k := pow_le_pow_left₀ (norm_nonneg _) (disc _ (M.div_mem bm ym) h') (p:ℕ)
  rw [norm_div, ey, div_pow, ← eu, e, norm_mul, norm_pow b, norm_inv,
    div_mul_eq_div_div, div_self (pow_ne_zero _ (zero_lt_one.trans b1).ne'), one_div, inv_inv] at k
  exact (show ‖t‖^(p:ℕ) < ‖t‖ by simpa using pow_lt_pow_right_of_lt_one₀ t0 ht p.2.one_lt).not_ge k

variable [CharP F p]

private lemma error_AS (x : F) (C D : ℝ) (hd : 0 < D) :
    ∃ B, ∀ u v : F, max 1 B < ‖u‖ →
      v^(p:ℕ)-v = x^(p:ℕ) * (u^(p:ℕ)-u) → C * ‖x*u-v‖ < D * ‖u‖ := by
  have : Fact (p:ℕ).Prime := ⟨p.2⟩
  let A := max 1 ‖x^(p:ℕ)-x‖
  refine ⟨C^2 * A / D^2, fun u v h e => ?_⟩
  let w := x*u-v
  have hw : w^(p:ℕ)-w = (x^(p:ℕ)-x)*u := by
    unfold w
    rw [sub_pow_char, mul_pow, sub_eq_iff_eq_add.mp e]
    ring
  have hu := (le_max_left _ _).trans_lt h
  have hu' := zero_lt_one.trans hu
  have k : ‖w‖^2 ≤ A * ‖u‖ := by
    rcases le_or_gt ‖w‖ 1 with hw'|hw'
    · exact (pow_le_one₀ (norm_nonneg _) hw').trans (one_le_mul_of_one_le_of_one_le
        (le_max_left ..) hu.le)
    · have hn : ‖w‖ < ‖w^(p:ℕ)‖ := by simpa using pow_lt_pow_right₀ hw' p.2.one_lt
      refine (pow_le_pow_right₀ hw'.le p.2.two_le).trans ?_
      rw [← norm_pow, ← ultra_sub_eq hn, hw, norm_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) hu'.le
  by_contra! hge
  have hh := (div_lt_iff₀ (pow_pos hd 2)).mp ((le_max_right _ _).trans_lt h)
  have : (D*‖u‖)^2 < (D*‖u‖)^2 := calc
    _ ≤ (C*‖w‖)^2 := pow_le_pow_left₀ (mul_pos hd hu').le hge _
    _ ≤ C^2*A*‖u‖ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ < ‖u‖ * D^2 * ‖u‖ := mul_lt_mul_of_pos_right hh hu'
    _ = _ := by ring
  exact this.false

variable (M : Subfield F) {Γ : Type*} (act : Γ → F →+* F) (T : F →+ F)
    (fixed : ∀ y, y ∈ M ↔ ∀ g, act g y = y)
    (comm : ∀ g y, act g (T y) = T (act g y))

include fixed comm

omit [IsUltrametricDist F] in
lemma error_fixed {x u : F} (hx : x ∈ M) (hu : u^(p:ℕ)-u ∈ M) :
    T x * u - T (x*u) ∈ M := by
  have : Fact (p:ℕ).Prime := ⟨p.2⟩
  refine (fixed _).mpr fun g => ?_
  have h := (fixed _).mp hu g
  rw [map_sub, map_pow] at h
  have h' : (act g u - u)^(p:ℕ) = act g u - u := by
    rw [sub_pow_char, sub_eq_iff_eq_add.mp h]
    ring
  obtain ⟨n,e⟩ := (mem_bot_iff_intCast p F).mp ((Subfield.mem_bot_iff_pow_eq_self F p).mpr h')
  rw [map_sub, map_mul, comm, comm, map_mul, (fixed _).mp hx g, sub_eq_iff_eq_add.mp e.symm,
    mul_add, mul_add, map_add]
  rw [mul_comm x (n : F), ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  ring

lemma rigid_additive
    (t : F) (tm : t ∈ M) (ht : ‖t‖ < 1) (t0 : 0 < ‖t‖)
    (disc : ∀ y ∈ M, ‖y‖ < 1 → ‖y‖ ≤ ‖t‖)
    (roots : ∀ a : F, ∃ u, u^(p:ℕ) - u = a)
    (C : ℝ) (lip : ∀ y, ‖T y‖ ≤ C * ‖y‖) {x : F} (hx : x ∈ M) :
    T x = T 1 * x := by
  by_contra hn
  let d := T x - T 1 * x
  have tmaps (y : F) (hy : y ∈ M) : T y ∈ M := (fixed _).mpr fun g => by rw [comm, (fixed _).mp hy g]
  have dm : d ∈ M := M.sub_mem (tmaps x hx) (M.mul_mem (tmaps 1 M.one_mem) hx)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨B,hB⟩ := error_AS p x C ‖d‖ hd
  obtain ⟨u,um,hu,hy⟩ := large_AS p M t tm ht t0 disc roots B
  obtain ⟨v,hv⟩ := roots (x^(p:ℕ)*(u^(p:ℕ)-u))
  have vm : v^(p:ℕ)-v ∈ M := hv.symm ▸ M.mul_mem (M.pow_mem hx _) um
  let r := T x * u - T (x*u) - (T 1 * v - T v)
  have rm : r ∈ M := M.sub_mem (error_fixed p M act T fixed comm hx um)
    (by simpa using error_fixed p M act T fixed comm M.one_mem vm)
  have e : r - d*u = T 1 * (x*u-v) - T (x*u-v) := by unfold r d; rw [map_sub]; ring
  have hr : ‖r - d*u‖ < ‖d*u‖ := by
    rw [e, norm_mul]
    refine lt_of_le_of_lt (ultra_sub ?_ (lip _)) (hB _ _ hu hv)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using lip 1) (norm_nonneg _)
  apply hy _ (M.div_mem rm dm)
  rw [norm_div, norm_absorb hr, norm_mul, mul_div_cancel_left₀ _ hd.ne']

end ArtinSchreier

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition.Tangent
