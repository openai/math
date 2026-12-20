module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.Diagonal

/-! ## Short intervals -/

public lemma of_short (P : ℝ → Prop) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (ha : P a)
    (step : ∀ {s t}, a ≤ s → s < t → t ≤ b → t - s ≤ δ → P s → P t) :
    P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  suffices h : ∀ (k : ℕ) {t}, a ≤ t → t ≤ b → t - a ≤ k*δ → P t from
    h n hab le_rfl ((div_lt_iff₀ hδ).mp hn).le
  intro k
  induction k with
  | zero =>
    intro t h1 h2 h3
    have : t = a := by cash only [h1, h3]
    exact this.symm ▸ ha
  | succ k ih =>
    intro t h1 h2 h3
    by_cases h : t - a ≤ k*δ
    · exact ih h1 h2 h
    refine step (s := a + k*δ) ?_ ?_ h2 ?_ (ih ?_ ?_ ?_) <;>
      cash only [hδ, h2, h3, h]

public lemma drop_error {x y : ℝ} (K : ℝ)
    (h : ∀ δ > 0, x ≤ y + K*δ) : x ≤ y := by
  have h' : x ≤ y + K * 0 :=
    ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))) <|
      eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) h
  simpa using h'

public lemma of_step_le (F : ℝ → ℝ) (K : ℝ) {a b : ℝ} (hab : a ≤ b)
    (step : ∀ {s t}, a ≤ s → s < t → t ≤ b →
      F t - F s ≤ K*(t-s)^2) : F b ≤ F a := by
  refine drop_error (max K 0 * (b-a)) fun δ hδ => ?_
  refine of_short (fun t => F t ≤ F a + max K 0 * (t - a) * δ) hab hδ (by simp) ?_
  intro s t ha hst hb hδ' ih
  have : K * ((t-s)*(t-s)) ≤ max K 0 * ((t-s)*δ) :=
    mul_le_mul (le_max_left ..)
      (mul_le_mul_of_nonneg_left hδ' (sub_nonneg.mpr hst.le))
      (mul_self_nonneg _) (le_max_right ..)
  cash only [step ha hst hb, this, ih]

/-! ## Grading an interval without changing lattice -/

variable {L : Type*} [RankLat L]

@[expose] public section

def gr (a b x : L) : L := a ⊔ x ⊓ b

variable {a b x y : L}

lemma le_gr (a b x : L) : a ≤ gr a b x := le_sup_left

lemma gr_le (hab : a ≤ b) (x : L) : gr a b x ≤ b := sup_le hab inf_le_right

lemma gr_eq (hab : a ≤ b) (x : L) : gr a b x = (a ⊔ x) ⊓ b :=
  (sup_inf_assoc_of_le x hab).symm

lemma gr_le_gr (hab : a ≤ b) (h : x ⊓ b ≤ a ⊔ y) :
    gr a b x ≤ gr a b y := by
  rw [gr_eq hab y]
  exact le_inf (sup_le le_sup_left h) (gr_le hab x)

lemma gr_mono (a b : L) : Monotone (gr a b) :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf h le_rfl)

lemma len_gr_sub (hab : a ≤ b) (x : L) :
    len (gr a b x) - len a = len (x ⊓ b) - len (x ⊓ a) := by
  have h := len_val a (x ⊓ b)
  rw [inf_comm a, inf_assoc, inf_eq_right.mpr hab] at h
  cash only [h] unfold [gr]

lemma inc_le (hab : a ≤ b) (h : x ⊓ b ≤ a ⊔ y) :
    len (x ⊓ b) - len (x ⊓ a) ≤ len (y ⊓ b) - len (y ⊓ a) := by
  rw [← len_gr_sub hab, ← len_gr_sub hab]
  exact sub_le_sub (len_mono (gr_le_gr hab h)) le_rfl

end

/-! ## Duration triangle -/

open Set

section

/-- Packet shape against duration prefixes. Density is `o` at depth 0,
then increases at rate `k` to depth `a` (`o` comes from working in
an age interval with nonzero lower endpoint). -/
public structure Density (a o k : ℝ) (r p : ℝ → L) : Prop where
  mono : Monotone p
  len {u d : ℝ} (hu : u ∈ Icc 0 a) (hd : 0 ≤ d) :
    len (p d ⊓ r u) = u * (o + k * min d a)

variable {a o k η : ℝ} {r p : ℝ → L}
variable (hr : MonotoneOn r (Icc 0 a)) (hp : Density a o k r p)
include hr hp

private lemma upper (ha : 0 ≤ a) (hk : 0 ≤ k) (he : 0 ≤ η)
    {W : L} (hW : ∀ u ∈ Icc 0 a, W ≤ r u ⊔ p (a-u+η)) :
    len (W ⊓ r a) - len (W ⊓ r 0) ≤ a * o + k * (a^2/2 + a*η) := by
  let F (u : ℝ) := len (W ⊓ r u) - u * (o + k * (a-u/2+η))
  suffices h : F a ≤ F 0 by cash only [h] unfold [F]
  apply of_step_le F (k/2) ha
  intro u v hu huv hv
  have hu' : u ∈ Icc 0 a := ⟨hu, huv.le.trans hv⟩
  have hv' : v ∈ Icc 0 a := ⟨hu.trans huv.le, hv⟩
  have hd := add_nonneg (sub_nonneg.mpr hu'.2) he
  have h := inc_le (hr hu' hv' huv.le) (inf_le_left.trans (hW u hu'))
  rw [hp.len hu' hd, hp.len hv' hd] at h
  have e := mul_le_mul_of_nonneg_left (min_le_left (a-u+η) a)
    (mul_nonneg hk (sub_nonneg.mpr huv.le))
  cash only [h, e] unfold [F]

private lemma lower {W D : L} {y t : ℝ}
    (hW : ∀ u ∈ Icc 0 a, p (a-u) ⊓ r u ≤ W)
    (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ a) (hlo : p y ≤ D) (hhi : D ≤ p t) :
    len (D ⊓ r (a-t)) + t * o + k * (t^2/2 - (t-y)^2/2) ≤
      len (W ⊓ D ⊓ r a) := by
  have inc {u v d : ℝ} (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 a) (huv : u ≤ v)
      (hd : 0 ≤ d) (h1 : d ≤ a-v) (h2 : d ≤ y) :
      (v-u) * (o + k*d) ≤ len (W ⊓ D ⊓ r v) - len (W ⊓ D ⊓ r u) := by
    have h : p d ⊓ r v ≤ W ⊓ D :=
      le_inf ((inf_le_inf (hp.mono h1) le_rfl).trans (hW v hv))
        (inf_le_left.trans ((hp.mono h2).trans hlo))
    have g := inc_le (hr hu hv huv) (h.trans le_sup_right)
    rwa [hp.len hu hd, hp.len hv hd, min_eq_left (h2.trans (hyt.trans ht)), ← sub_mul] at g
  have ht' : a-t ∈ Icc 0 a := ⟨sub_nonneg.mpr ht, sub_le_self _ (hy.trans hyt)⟩
  have hy' : a-y ∈ Icc 0 a := ⟨sub_nonneg.mpr (hyt.trans ht), sub_le_self _ hy⟩
  have h0 : W ⊓ D ⊓ r (a-t) = D ⊓ r (a-t) := by
    rw [inf_assoc, inf_eq_right]
    apply le_trans _ (hW _ ht')
    rw [sub_sub_cancel]
    exact inf_le_inf hhi le_rfl
  have h1 := inc ht' hy' (by cash only [hyt]) hy (sub_sub_cancel _ _).ge le_rfl
  rw [h0] at h1
  let F (u : ℝ) := u * (o + k * (a-u/2)) - len (W ⊓ D ⊓ r u)
  have h2 : F a ≤ F (a-y) := by
    apply of_step_le F (k/2) hy'.2
    intro u v hu huv hv
    have hu' := hy'.1.trans hu
    have h := inc ⟨hu', huv.le.trans hv⟩ ⟨hu'.trans huv.le, hv⟩ huv.le
      (sub_nonneg.mpr hv) le_rfl (by cash only [hu, huv])
    cash only [h] unfold [F]
  cash only [h1, h2] unfold [F]

public lemma overlap {q : ℝ → L} (hq : Density a o k r q)
    (r0 : r 0 = ⊥) (hk : 0 ≤ k) (he : 0 ≤ η)
    {D : L} {y t : ℝ} (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ a)
    (hlo : p y ≤ D) (hhi : D ≤ p t)
    (close : ∀ {u v}, 0 ≤ u → u < v → v ≤ a →
      q (a-v) ⊓ r v ≤ r u ⊔ p (a-u+η)) :
    len (D ⊓ r (a-t)) + t*o - k * ((t-y)^2/2 + a*η) ≤ len (D ⊓ q (a-t)) := by
  have ht0 := hy.trans hyt
  let W := ⨅ u ∈ Icc 0 a, r u ⊔ p (a-u+η)
  have hi := upper hr hp (ht0.trans ht) hk he (W := W) fun u hu =>
    iInf₂_le u hu
  rw [r0, inf_bot_eq, len_bot_eq] at hi
  have incl (v) (hv : v ∈ Icc 0 a) :
      (p (a-v) ⊓ r v) ⊔ (q (a-v) ⊓ r v) ≤ W := by
    refine le_iInf₂ fun u hu => ?_
    rcases lt_or_ge u v with h | h
    · exact sup_le (inf_le_left.trans ((hp.mono (by cash only [h, he])).trans le_sup_right))
        (close hu.1 h hv.2)
    · exact (sup_le inf_le_right inf_le_right).trans ((hr hv hu h).trans le_sup_left)
  have hp' := lower hr hp (fun v hv => le_sup_left.trans (incl v hv)) hy hyt ht hlo hhi
  have hz := sub_nonneg.mpr ht
  have hz' := sub_le_self a ht0
  have hq' := lower hr hq (fun v hv => le_sup_right.trans (incl v hv)) hz le_rfl hz' le_rfl le_rfl
  rw [sub_sub_cancel, hq.len ⟨ht0, ht⟩ hz, min_eq_left hz'] at hq'
  have hsum : len (W ⊓ D ⊓ r a) + len (W ⊓ q (a-t) ⊓ r a) ≤
      len (D ⊓ q (a-t)) + len (W ⊓ r a) := by
    rw [← len_val]
    exact add_le_add
      (len_mono (inf_le_inf (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right)))
      (len_mono (sup_le (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_left le_rfl)))
  cash only [hi, hp', hq', hsum]

end

/-! ## Triangles and age -/

/-- If `τ` satisfies triangle upper bounds against a pair of flags,
show a property `P` of it using enlarged rectangles and ideal closure.
Applied to sequences (in a Pi lattice), with `P` vanishing of the
limiting gap. -/
public lemma of_rect {M : Type*} [Lattice M] [IsModularLattice M] [BoundedOrder M]
    (P : M → Prop) (down : ∀ {x y}, x ≤ y → P y → P x)
    (add : ∀ {x y}, P x → P y → P (x ⊔ y)) (zero : P ⊥)
    {h δ : ℝ} (hh : 0 ≤ h) (hd : 0 < δ)
    {f g : ℝ → M} (hf : MonotoneOn f (Icc 0 h)) (hg : Antitone g)
    (hf0 : f 0 = ⊥) (hfh : f h = ⊤)
    {τ : M} (upper : ∀ u ∈ Icc 0 h, τ ≤ f u ⊔ g u)
    (rect : ∀ v ∈ Icc 0 h, P (f v ⊓ g (v-δ))) : P τ := by
  suffices step : ∃ x ≤ f h, P x ∧ τ ≤ x ⊔ g h by
    obtain ⟨x, -, hx, hτ⟩ := step
    have gh : P (g h) := down
      (le_inf (hfh ▸ le_top) (hg (sub_le_self _ hd.le))) (rect h ⟨hh, le_rfl⟩)
    exact down hτ (add hx gh)
  apply of_short (fun u => ∃ x ≤ f u, P x ∧ τ ≤ x ⊔ g u) hh hd
  · exact ⟨⊥, bot_le, zero, hf0 ▸ upper 0 ⟨le_rfl, hh⟩⟩
  rintro u v hu huv hv hs ⟨x, hx, px, hτ⟩
  have hv' : v ∈ Icc 0 h := ⟨hu.trans huv.le, hv⟩
  have hx' := hx.trans (hf ⟨hu, huv.le.trans hv⟩ hv' huv.le)
  have pg : P (g u ⊓ f v) := by
    rw [inf_comm]
    exact down (inf_le_inf le_rfl (hg (by cash only [hs]))) (rect v hv')
  refine ⟨_, sup_le hx' inf_le_right, add px pg, ?_⟩
  rw [sup_assoc, inf_sup_assoc_of_le _ (hg huv.le),
    ← sup_inf_assoc_of_le _ (hx'.trans le_sup_left)]
  exact le_inf hτ (upper v hv')

public lemma modularPi {ι : Type*} {M : Type*} [Lattice M] [IsModularLattice M] :
    IsModularLattice (ι → M) where
  sup_inf_le_assoc_of_le y _ h i := (sup_inf_assoc_of_le (y i) (h i)).le

/-- Rank estimate modulo any age prefix. -/
public lemma triangle_gap {h u t k : ℝ} (hu : u ∈ Icc 0 h) (hk : 0 ≤ k)
    {f p : ℝ → L} (hf : MonotoneOn f (Icc 0 h)) (hfh : f h = ⊤)
    (hp : ∀ d, ∃ z ≤ k*d⁺, ∀ v ∈ Icc 0 h, len (p d ⊓ f v) = z*v)
    {τ : L} (upper : ∀ s ∈ Icc 0 h, τ ≤ f s ⊔ p (t-s)) :
    gap τ (f u) ≤ k * ((t-u)⁺^2 - (t-h)⁺^2) / 2 := by
  let F (v : ℝ) := len (τ ⊓ f v) + k * (t-v)⁺^2 / 2
  suffices h : F h ≤ F u by
    unfold F at h
    rw [hfh, inf_top_eq] at h
    cash only [h] unfold [gap]
  apply of_step_le F (k/2) hu.2
  intro v w hv hvw hw
  have hv' : v ∈ Icc 0 h := ⟨hu.1.trans hv, hvw.le.trans hw⟩
  have hw' : w ∈ Icc 0 h := ⟨hv'.1.trans hvw.le, hw⟩
  obtain ⟨z, hz, he⟩ := hp (t-v)
  have h1 := inc_le (hf hv' hw' hvw.le) (inf_le_left.trans (upper v hv'))
  rw [he _ hw', he _ hv', ← mul_sub] at h1
  have h2 : (t-w)⁺^2 ≤ ((t-v)⁺ - (w-v))^2 := by
    change max (t-w) 0 ^ 2 ≤ (max (t-v) 0 - (w-v))^2
    cash only [hvw]
  cash only [h1.trans (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hvw.le)),
    mul_le_mul_of_nonneg_left h2 hk] unfold [F]

end OAI.NumberTheory.BSD.Diagonal
