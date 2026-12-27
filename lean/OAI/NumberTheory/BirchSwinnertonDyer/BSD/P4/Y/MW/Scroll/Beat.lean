module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Scroll.Matrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Two-valued profiles and local estimates
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter
open scoped Classical

variable {M : Dyad} {g : Pipe M} {I : Type} {R : Grid M Ω I}
variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

namespace Scroll

open Masks

variable [Fintype I] {u : ℚ} {G : Set (Set I)} {U : Table g.P (M.width u) I}
variable {k : ℕ}

section

variable (U k)

def rhythm (i : I) := ⌊k * U.dep i / 2⌋₊

end

/-- One beat of a two-valued profile. `works` uses potential oscillation
bounds: any selector-family guarantee applies in particular to these weights. -/
structure Beat (R : Grid M Ω I) (G : Set (Set I))
    (U : Table g.P (M.width u) I) (k : ℕ) : Prop extends
    Matches R U k (rhythm U k) where
  works {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    {e : Ω →+* K} {D : Bud K} {b C} :
    (R.map e).Plays D b C G →
    (R.map e).Stable D b C (g.S u k) (rhythm U k)

/-- A table which can be activated on the factorial subsequence. -/
structure Song (R : Grid M Ω I) (G : Set (Set I))
    (U : Table g.P (M.width u) I) : Prop where
  hu : 0 < u
  beats : ∀ᶠ n in atTop, Beat R G U (Nat.factorial n)

omit [Fintype I] in
private lemma actual (i : I) (r : ℕ) (hr : 2 * (r:ℝ) = k * U.dep i) :
    rhythm U k i = r := by
  rw [rhythm, ← hr, mul_div_cancel_left₀ _ (by norm_num), Nat.floor_natCast]

private structure Exact (g : Pipe M) (v : ℚ) (k : ℕ) : Prop where
  size : 2 * (g.S v k : ℝ) = k * (v : ℝ)
  positive : 0 < g.S v k
  dvd : M.m^2 ∣ g.S v k

private lemma exact_frequently {v : ℚ} (g : Pipe M) (hv : 0 < v) :
    ∀ᶠ n in atTop, Exact g v (Nat.factorial n) := by
  filter_upwards [g.eventual_S hv, g.eventual_dvd hv _ (pow_pos M.m_pos 2),
    (g.tendsto_S hv).eventually (eventually_gt_atTop 0)] with n h d p
  exact ⟨h, p, d⟩

lemma song (g : Pipe M) (R : Grid M Ω I)
    {A : Set I} (ha : A ∈ G) (hu : 0 < u) (t : ℚ) (ht : |t| < 1) :
    Song R G ((g.table u R).perturb A t) := by
  let U := (g.table u R).perturb A t
  refine ⟨hu, ?_⟩
  obtain ⟨lo, hi⟩ := abs_lt.mp ht
  filter_upwards [exact_frequently g hu,
      exact_frequently g (mul_pos hu (show 0 < 1+t by linarith)),
      exact_frequently g (mul_pos hu (sub_pos.mpr hi))] with n h h₁ h₂
  let k := Nat.factorial n
  let r := g.S (u*(1+t)) k
  let s := g.S (u*(1-t)) k
  have on i (hi : i ∈ A) : 2 * (r:ℝ) = k * U.dep i := by
    rw [h₁.size]
    push_cast
    unfold U
    rw [Table.perturb_on _ hi, Pipe.table_dep]
  have off i (hi : i ∉ A) : 2 * (s:ℝ) = k * U.dep i := by
    rw [h₂.size]
    push_cast
    unfold U
    rw [Table.perturb_off _ hi, Pipe.table_dep]
  have a i hi := actual i r (on i hi)
  have b i hi := actual i s (off i hi)
  change Beat R G U k
  refine ⟨⟨hu, Nat.factorial_pos n, h.positive, h.size, fun _ => rfl, ?_, ?_⟩,
    fun hp => hp A ha _ r s h.dvd ?_ h₁.dvd h₂.dvd _ a b⟩
  · intro i; by_cases hi : i ∈ A
    · rw [a i hi]; exact h₁.positive
    · rw [b i hi]; exact h₂.positive
  · intro i; by_cases hi : i ∈ A
    · rw [a i hi]; exact on i hi
    · rw [b i hi]; exact off i hi
  · have : 2 * (r:ℝ) + 2 * (s:ℝ) = 2 * (2 * (g.S u k:ℝ)) := by
      rw [h₁.size, h₂.size, h.size]
      push_cast
      ring
    rw [← mul_add, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] at this
    exact_mod_cast this

variable {s : Scroll g R} {F : Level} {e : Ω →+* K} {c ε : ℝ}

/-- A family G that a venue can pay for.
`near` asks for the extra coarse radius budget (at nonarchimedean
places we use it to ensure all-power quotes). -/
def Offers (R : Grid M Ω I) (G : Set (Set I))
    (e : Ω →+* K) (near : Prop) (c : ℝ) : Prop :=
  ∀ ζ, 0 < ζ → ∃ (D : Bud K) (b C : ℝ),
    Ticket M D b C ∧ (R.map e).Plays D b C G ∧
    (near → ‖D.δ‖⁻¹ ≤ C) ∧ 37 * Real.log C ≤ c + ζ

/-- The global code matrices at this scale. -/
def plates (s : Scroll g R) (F : Level) (U : Table g.P (M.width u) I) (k : ℕ) :=
  s.code F (g.S u k) (rhythm U k)

/-- The matrices witness the algebraic (non-price) conditions. -/
structure Valid (s : Scroll g R) (F : Level) (U : Table g.P (M.width u) I)
    (ε : ℝ) (k : ℕ) : Prop where
  full : U.Full
  inv : U.Inverse (RingHom.id Ω) ε k (s.plates F U k)
  mem (i j l) : s.plates F U k i j l ∈ F.toIntermediateField

def Cost (s : Scroll g R) (F : Level) (U : Table g.P (M.width u) I)
    (k : ℕ) (abs : Ω → ℝ) (fee : ℝ) : Prop :=
  ∀ i j l, abs (s.plates F U k i j l) ≤ Real.exp (k * fee)

private lemma tune (ink : s.Ink F) (beat : Beat R G U k) (hε : 0 < ε)
    (large : (Fintype.card I:ℝ) ≤ ε * k)
    {D : Bud K} {b C} (ticket : Ticket M D b C)
    (plays : (R.map e).Plays D b C G) {ζ : ℝ}
    (rate : 37 * Real.log C ≤ c + ζ / u)
    (tall : ‖D.δ‖⁻¹ ≤ C^(g.S u k))
    (room : IsUltrametricDist K ∨ 8 * (g.S u k : ℝ) ≤ C^(g.S u k))
    (vis : s.Visible e C (g.S u k)) :
    s.Valid F U ε k ∧ s.Cost F U k (fun z => ‖e z‖) (u*c + ζ) := by
  obtain ⟨H⟩ := Live.obtain ticket tall room vis beat.positive (beat.works plays)
  refine ⟨⟨H.full beat.toMatches, H.inverse ink beat.toMatches hε large,
    H.code_mem ink⟩, H.rate ink beat.toMatches ?_⟩
  have hu : 0 < (u:ℝ) := by exact_mod_cast beat.hu
  refine (mul_le_mul_of_nonneg_left rate hu.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hu.ne']

lemma enough (I : Type) [Fintype I] (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Fintype.card I:ℝ) ≤ ε * Nat.factorial n := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (Fintype.card I / ε))] with n hn
  rw [← div_le_iff₀' hε]
  exact le_trans hn (by exact_mod_cast Nat.self_le_factorial n)

private lemma wide {C : ℝ} (one : 1 < C) :
    ∀ᶠ S : ℕ in atTop, 8 * (S:ℝ) ≤ C^S := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 1 one).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with S h
  have t := (div_le_iff₀ (pow_pos (zero_lt_one.trans one) _)).mp h
  rw [pow_one] at t
  linarith

lemma quote (ink : s.Ink F) (tr : s.TrueReadings) (song : Song R G U)
    {near} (offers : Offers R G e near c) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      s.Valid F U ε (Nat.factorial n) ∧
      s.Cost F U (Nat.factorial n) (fun z => ‖e z‖) (u*c + ε) := by
  have hu := song.hu
  obtain ⟨D, b, C, ticket, plays, -, rate⟩ := offers (ε/u) (by positivity)
  have one := ticket.disc.one_lt.trans_le ticket.bc
  have pow := (tendsto_pow_atTop_atTop_of_one_lt one).eventually
    (eventually_ge_atTop ‖D.δ‖⁻¹)
  have visible := tr.1 K e C one (ticket.disc.cap.mono ticket.bc)
  have rise := g.tendsto_S hu
  filter_upwards [song.beats, enough I hε, rise.eventually pow,
    rise.eventually (wide one), rise.eventually visible] with _ beat large tall room vis
  exact tune ink beat hε large ticket plays rate tall (.inr room) vis

/-- If visible at all powers, exact bound without price slack or a scale threshold
(once the beat itself has arrived). -/
lemma no_slack [IsUltrametricDist K]
    (ink : s.Ink F) (beat : Beat R G U k) (hε : 0 < ε)
    (large : (Fintype.card I:ℝ) ≤ ε * k)
    (offers : Offers R G e True c)
    (visible : ∀ C, 1 ≤ C → ∀ S, s.Visible e C S) :
    s.Valid F U ε k ∧ s.Cost F U k (fun z => ‖e z‖) (u*c) := by
  have q (ζ : ℝ) (hζ : 0 < ζ) :
      s.Valid F U ε k ∧ s.Cost F U k (fun z => ‖e z‖) (u*c + ζ) := by
    have := beat.hu
    obtain ⟨D, b, C, ticket, plays, cheap, rate⟩ := offers (ζ/u) (by positivity)
    have one := (ticket.disc.one_lt.trans_le ticket.bc).le
    exact tune ink beat hε large ticket plays rate
      ((cheap trivial).trans (le_self_pow₀ one beat.high.ne'))
      (.inl inferInstance) (visible _ one _)
  refine ⟨(q 1 one_pos).1, fun i j l => ?_⟩
  have t : Continuous (fun z : ℝ => Real.exp (k*(u*c+z))) := by fun_prop
  rw [← add_zero ((u:ℝ)*c)]
  exact ge_of_tendsto (t.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (mem_of_superset self_mem_nhdsWithin fun z hz => (q z hz).2 i j l)

/-! ## Simultaneous budget at all places -/

/-- All-venue guarantee with the **same** separating family.
Budget here is per unit of depth. -/
structure Global (R : Grid M Ω I) (G : Set (Set I)) (q : Place ℚ →₀ ℝ) : Prop where
  sep : Separates G
  arch (e : Ω →+* ℂ) : Offers R G e True (q (.infinite ratInf))
  finite (p) (e : Ω →+* Cp p) : Offers R G e True (q (.finite (ratPlace p)))

variable {q : Place ℚ →₀ ℝ}
variable (ink : s.Ink F) (tr : s.TrueReadings) (glob : Global R G q) (song : Song R G U)
include ink tr glob song

private lemma one_place (hε : 0 < ε) (x : AbsPlace) :
    ∀ᶠ n in atTop, s.Valid F U ε (Nat.factorial n) ∧
      s.Cost F U (Nat.factorial n) x.abs (u * q x.base + ε) := by
  cases hx : x.base with
  | finite p =>
    obtain ⟨j, hj⟩ := AbsPlace.exists_padic (p := p) hx (Cp p)
    rw [← funext hj]
    exact quote ink tr song (glob.finite p j.toRingHom) hε
  | infinite v =>
    obtain ⟨j, hj⟩ := AbsPlace.IsArch.exists_complex hx
    rw [← funext hj]
    exact quote ink tr song (glob.arch j.toRingHom) hε

private lemma over_place (hε : 0 < ε) (v : Place ℚ) :
    ∀ᶠ n in atTop, ∀ x : AbsPlace, x.base = v →
      s.Cost F U (Nat.factorial n) x.abs (u * q v + ε) := by
  have hall : ∀ᶠ n in atTop, ∀ w : {w : Place F // w.below ℚ = v},
      ∀ x : AbsPlace, x.res F = w.val → s.Cost F U (Nat.factorial n) x.abs (u * q v + ε) := by
    refine eventually_all.mpr fun w => ?_
    obtain ⟨y, hy⟩ := AbsPlace.surjective_res F w
    change y.res F = _ at hy
    filter_upwards [one_place ink tr glob song hε y] with n ⟨val, cost⟩ x hx i j l
    have eq : y.base = v := by rw [← y.below F, hy]; exact w.property
    have same (z : F) : x.abs z = y.abs z := by rw [x.abs_coe, y.abs_coe, hx, hy]
    rw [eq] at cost
    exact le_trans (same ⟨_, val.mem i j l⟩).le (cost i j l)
  filter_upwards [hall] with n h x hx
  exact h ⟨_, (x.below F).trans hx⟩ x rfl

private def Exceptional (s : Scroll g R) (E : Finset (Place ℚ)) : Prop :=
  .infinite ratInf ∈ E ∧ ∀ p : Nat.Primes, .finite (ratPlace p) ∉ E →
    ∀ (e : Ω →+* Cp p) b, 1 ≤ b → ∀ S, s.Visible e b S

omit ink glob song [Fintype I] in
private lemma exceptional : ∃ E, Exceptional s E := by
  have hf := eventually_cofinite.mp tr.2
  have he := (hf.image (fun p => Place.finite (ratPlace p))).insert (.infinite ratInf)
  refine ⟨he.toFinset, he.mem_toFinset.mpr (.inl rfl), fun p hp => ?_⟩
  by_contra h
  exact hp (he.mem_toFinset.mpr (.inr ⟨p, h, rfl⟩))

omit tr song in
private lemma outside {E} (he : Exceptional s E)
    (beat : Beat R G U k) (hε : 0 < ε) (large : (Fintype.card I:ℝ) ≤ ε * k)
    (x : AbsPlace) (hx : x.base ∉ E) : s.Cost F U k x.abs (u * q x.base) := by
  cases h : x.base with
  | infinite v => exact (hx (by rw [h]; exact he.1)).elim
  | finite p =>
    obtain ⟨j, hj⟩ := AbsPlace.exists_padic (p := p) h (Cp p)
    rw [← funext hj]
    exact (no_slack ink beat hε large (glob.finite p j.toRingHom) (he.2 p (h ▸ hx) _)).2

private lemma global_rec {E} (he : Exceptional s E) :
    U.Full ∧ U.Rec F E (Pole.uniform ((u:ℝ) • q)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty AbsPlace)
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨_, val, -⟩ := (one_place ink tr glob song one_pos x₀).exists
    exact val.full
  have ev := eventually_all.mpr (fun v : E => over_place ink tr glob song hε v)
  filter_upwards [one_place ink tr glob song hε x₀, ev, song.beats, enough I hε]
    with n ⟨val, _⟩ inside beat large
  refine ⟨_, val.inv, fun i j l => ⟨val.mem i j l, fun x => ?_⟩⟩
  rw [Pole.uniform_inl, Finsupp.smul_apply, smul_eq_mul]
  split
  · exact inside ⟨_, ‹_›⟩ x rfl i j l
  · rw [add_zero]
    exact outside ink glob he beat hε large x ‹_› i j l

omit ink song in
lemma direct (hu : 0 < u) :
    ∃ F E, (g.table u R).Direct 8 F E (Pole.uniform ((u:ℝ) • q)) := by
  obtain ⟨F, ink⟩ := s.hasInk
  obtain ⟨E, he⟩ := exceptional tr
  refine ⟨F, E, G, glob.sep, ?_⟩
  exact fun _ ha t ht => global_rec ink tr glob (Scroll.song g R ha hu t ht) he

end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
