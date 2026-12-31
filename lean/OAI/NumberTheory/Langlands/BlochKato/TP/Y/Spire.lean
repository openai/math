module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Slit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Damping
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Target
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate

/-!
# Deep unary score credit; peaks and optical accessories

TP Y7. High slice of the cap authorized by the passive estimate takes negative
credit at the pin. Arbitrary costs disjoint from that pin are harmless since
the column test meets this budget with a baseline budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Bins Shape ED Cap

variable {R U ι : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] {B : Budget R U}

theorem credit {δ h : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {a p e : U} (hp : 0 ≤ p) {loss : ℝ} (hl : loss ≤ δ/2)
    {x : B.Trunc}
    (hx : x.val ∈ (unary B (h • a)).strip .unit p e 1 (-loss)) :
    x - B.onTrunc.cut δ x ∈ B.inside.box (p + e - ((δ/2)*h) • a) := by
  let I : Band := ⟨δ,1,hδ,hδ',one_pos⟩
  have s := hx.2 I ⟨hδ,le_rfl⟩ (p+e) (δ/2)
    (fun r hr => add_le_add_left (smul_le_of_le_one_left hp hr.2) e)
    (fun r hr => by
      apply le_trans _ (le_posPart _)
      have : δ ≤ r := hr.1
      simp only [smul_eq_mul]; linarith)
  change _ ∈ B.wire I (p + e - (δ/2)⁺ • h • a) at s
  rw [posPart_of_nonneg (by positivity), smul_smul, B.slice_apply, x.below.eq] at s
  exact s.2

open Damping

structure Optic (ι : Type) [Fintype ι] (g e k : ℕ) (C h G : ℝ) where
  s : Shift ι g 1
  notch : Notch g s.ceiling
  deep : 1 + 2*s.ceiling < (notch.δ/2)*h
  damp {M a T U L : ℝ} : 0 < a → 0 < T → 0 < M → 0 ≤ U → 1 ≤ L →
    G * L ^ k ≤ a → G * U ≤ a * T →
    ∃ H, 2 ≤ H ∧ C*h * L / H ≤ 1 ∧
      C*h * (extra M a T : ℝ) ^ 2 * (H ^ e * (T / M) ^ 2 + (U / M) ^ 2) ≤ notch.δ / 2

structure Spire (n e : ℕ) (C : ℝ) (p : Peaks) : Prop where
  cost : 1 + n*5 ≤ p.cost
  optic {g : ℕ} : 2 ≤ g → ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
    Nonempty (Optic ι g e p.cost C (p.depth g) (p.gain g))

private theorem Optic.exists [Fintype ι] {g e k : ℕ} (hg : 2 ≤ g) (he : e ≤ k)
    {C : ℝ} (hc : 2 ≤ C) :
    ∃ h G, 1 ≤ h ∧ 1 ≤ G ∧ Nonempty (Optic ι g e k C h G) := by
  obtain ⟨s⟩ : Nonempty (Shift ι g 1) := Shift.exists (by omega) _
  obtain ⟨n⟩ := Notch.exists g s.ceiling
  obtain ⟨h,ge,lt⟩ : ∃ h, 1 ≤ h ∧ 1 + 2*s.ceiling < n.δ/2*h := by
    obtain ⟨h,hh⟩ := exists_gt (max 1 ((1 + 2*s.ceiling) / (n.δ/2)))
    exact ⟨h,(max_lt_iff.mp hh).1.le,
      (div_lt_iff₀' (half_pos n.pos)).mp (max_lt_iff.mp hh).2⟩
  obtain ⟨G,b,d⟩ := Damping.damp (show 2 ≤ C*h by nlinarith) e (half_pos n.pos)
  refine ⟨h,G,ge,b,⟨s,n,lt,fun ha ht hm hu hl hak => d ha ht hm hu hl ?_⟩⟩
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl he)
    (zero_le_one.trans b)) hak

private theorem optic_move {κ : Type} [Fintype ι] [Fintype κ]
    {g e k : ℕ} {C h G : ℝ} (x : Optic ι g e k C h G)
    (eq : Fintype.card κ = Fintype.card ι) :
    Nonempty (Optic κ g e k C h G) := by
  let s : Shift κ g 1 :=
    ⟨x.s.L, x.s.positive, x.s.big, by rw [eq]; exact x.s.gap⟩
  have same : s.ceiling = x.s.ceiling := by unfold Shift.ceiling Shift.fee; rw [eq]
  refine ⟨s,⟨x.notch.δ,x.notch.pos,x.notch.le,?_⟩,?_,@x.damp⟩
  · rw [same]; exact x.notch.bound
  · change _ < (x.notch.δ/2)*h
    rw [same]
    exact x.deep

theorem Spire.exists (n e : ℕ) {C : ℝ} (hc : 2 ≤ C) :
    ∃ p, Spire n e C p := by
  let k := max (1 + n*5) e
  choose h G a b t using (fun g : ℕ =>
    Optic.exists (ι := Fin n) (g := max g 2) (le_max_right ..)
      (show e ≤ k from le_max_right ..) hc)
  refine ⟨⟨k,h,G,by unfold k; omega,a,b⟩, le_max_left .., ?_⟩
  intro g hg κ _ eq
  specialize t g
  rw [max_eq_left hg] at t
  exact optic_move t.some (by simpa)


variable [Fintype ι] [Algebra K0 R] [Quartic] [Package] [IsReduced R]
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
  [Label.Stage E B.Trunc] [Color.Safe E B.quiet] {g e k M a : ℕ} [NeZero M]
variable {C h G L A F : ℝ} {l : Lamp B ι}

/-- Amplified descent. `fire` is the hypothesis for a single round; it needn't
know the whole gain or iteration schedule. -/
theorem Optic.descend (o : Optic ι g e k C h G)
    (hg : 2 ≤ g) (hk : 1 + Fintype.card ι * 5 ≤ k)
    (hG : 1 ≤ G) (hL : 1 ≤ L) (ha : 0 < a) (hak : G * L ^ k ≤ a)
    (hf : 1 ≤ F) (hfA : F ≤ A) (hA : a*A ≤ M)
    (hB : Vision B) (cheap : Lamp.Cheap E B (o.s.ceiling • l.fee) g o.notch.δ)
    {t : ι → Pulse B (ZMod M)} (ht : ∀ i, Color.Bounded (dark B) A (t i))
    (fire : ∀ {T H : ℝ} {b : ℕ}, 1 ≤ T → 2 ≤ H → 0 < b →
      C*h * (b : ℝ)^2 * (H ^ e * (T/M)^2 + ((a*F/G)/M)^2) ≤ o.notch.δ/2 →
      ∀ (m : E.M) (x : ι → Label B.Trunc ℤ),
        (∀ i, Label.Meas (dark B) (x i)) → (∀ i p, |(x i p : ℝ)| ≤ T) →
        (∀ i, Color.intOf B.quiet M (x i) = m • t i) →
        E.Force (C*h * L/H) (fun n =>
          ∃ y : Label B.Trunc (J M), Label.Meas (dark B) y ∧
            l.Bright o.s o.notch.δ ((b:ℚ) * a/M) (fun i => Label.act E n (x i)) y)) :
    E.Force (k * (1 + Real.log (A/F) / Real.log g))
      (fun m => ∀ i, Color.Bounded (dark B) F (m • t i)) := by
  have fp := zero_lt_one.trans_le hf
  have ap : 0 < (a : ℝ) := by exact_mod_cast ha
  have gp := zero_lt_one.trans_le hG
  refine iterate E (by exact_mod_cast (show 1 < g from hg)) (by positivity) fp hfA
    (fun T m => ∀ i, Color.Bounded (dark B) T (m • t i))
    (fun h b i => (b i).mono h) ?_ ?_
  · intro m i
    obtain ⟨x,hx,b,r⟩ := ht i
    refine ⟨_, hx.act E (inside_stable B E 0) m, fun _ => b _, ?_⟩
    rw [Color.intOf_apply, ← Label.act_map, Color.of_act, ← Color.intOf_apply, r]
  intro T hft htA m hm
  have tp := fp.trans_le hft
  have atM := (mul_le_mul_of_nonneg_left htA ap.le).trans hA
  have tiny : G * (a*F/G) ≤ a*T := by
    rw [mul_div_cancel₀ _ gp.ne']
    gcongr
  obtain ⟨H,hH,ch,b⟩ := o.damp (M := M) ap tp ((mul_pos ap tp).trans_le atM) (by positivity) hL hak tiny
  choose x hx xb xt using hm
  have half := (fire (hf.trans hft) hH (extra_pos ap tp atM) b m x hx xb xt).mono ch
  refine Point.Force.mono (half.bind (d := Fintype.card ι * 5) ?_) (by exact_mod_cast hk)
  rintro n ⟨y,hy,lux⟩
  let r : ℚ := (extra M a T : ℚ) * a/M
  have scale : 0 < (r : ℝ) ∧ 1/2 ≤ (r : ℝ)*T ∧ (r : ℝ)*T ≤ 1 := by
    dsimp only [r]; push_cast
    exact extra_scale ap tp atM
  exact (lux.shrink E hB cheap
    (fun i => (hx i).act E (inside_stable B E 0) n) hy tp.le (fun i _ => xb i _)
    scale.1 scale.2.2 scale.2.1).imp fun z hh i => by
      specialize hh i
      rw [Color.intOf_apply, ← Label.act_map, Color.of_act, ← Color.intOf_apply, xt] at hh
      rw [mul_smul, mul_smul]
      exact hh

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
