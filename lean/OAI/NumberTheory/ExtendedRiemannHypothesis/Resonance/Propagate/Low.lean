module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowSpec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowBand
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Engine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Tagged
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Polytope
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra

/-!
# Low digit propagation

We instantiate the propagation induction twice, verifying

* tag propagation for full signals;
* knowledge propagation for residuals modulo a fixed precision.

At product gates, the complementary walls interplay with momentum
decomposition in the two variants much as for probe depth.
Here decomposition comes from

* the virtual spectral algebra product rule (in particular
  both factors must be in the last spectrum at their momenta);
* infimal convolution for knowledge.

See `Tagged` for how we can use finite geometry also on
the compactification.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter

variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}

private lemma threshold (p : Params q) : 1 ≤ p.B ^ 4 :=
  one_le_pow₀ ((show (1 : ℝ) ≤ 10 ^ 4 by norm_num).trans p.B_ge)

section Tag

private lemma band_ne (w : Window p) {i h : ℕ} (hi : 0 < i) :
    (0 : Plane) ∉ w.band i h :=
  fun hb => p.eta_pos.not_ge (w.eta_le hi hb)

private lemma tracks_thin (p : Params q) (U : Cell) :
    Tracks (thin p U) (fun P => ∀ u ∈ U.vertices, P.coord u ≤ ((p.B ^ 4 : ℝ) : EReal)) := by
  apply Tracks.of_stable
  · exact .ball _ (fun _ _ => (Momentum.stableObs_coord _).le _)
  · intro z
    change U.support z ≤ p.B ^ 4 ↔ _
    simp only [U.support_eq, Finset.sup'_le_iff, Momentum.of_coord, EReal.coe_le_coe_iff]

variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}

/-- Tag test on full signals. -/
private def test (t : CoreTest K A E) : (E → 𝓞 K × 𝓞 K) →+* A :=
  t.eval.comp ((RingHom.snd _ _).compLeft E)

private lemma tagged_wall (p : Params q) (hav : t.Available V) {U : Cell} {x} {i : ℕ}
    (hx : V.center.HoldsOn U x) :
    Tagged A i (test t x) (thin p U)ᶜ := by
  intro P
  by_cases hp : P ∈ A.spec i (test t x)
  · filter_upwards [hav.eventually_support_le (hx.map Prod.snd) hp] with _ h hz
    exact (hz (h.trans (le_trans (by norm_num) (threshold p)))).elim
  · exact .of_forall (fun _ _ => hp)

/-- On the band, pass the tag given by the degree. -/
private def tagging (w : Window p) (hav : t.Available V) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x := Tagged A i (test t x)
  subset := Tagged.subset
  union := Tagged.union
  zero := by
    rw [map_zero]
    exact fun _ => .of_forall fun _ _ => A.pass_zero _ _
  sub hx hy := by
    rw [map_sub]
    intro P
    filter_upwards [hx P, hy P] with _ hp hq h using (hp h).sub (hq h)
  wall hx _ := (tagged_wall p hav hx).subset inter_subset_right
  mul {_ _ U _ _ i _} ha hb hx hy _ _ hgeom := by
    rw [map_mul]
    simpa only [Nat.add_comm 1 i] using
      hx.mul hy (tagged_wall p hav ha) (tagged_wall p hav hb)
        ((w.tracks_band (Nat.succ_pos i) _).inter (tracks_thin p U))
        (fun hz => band_ne w (Nat.succ_pos _) hz.1) hgeom
  bit {_ z _ i h} hz hw _ hx hi _ := by
    rw [map_mul]
    have hbot : Tagged A 0 (test t z) univ := fun _ => .of_forall fun _ _ => A.pass_bot _ _
    simpa only [Nat.zero_add] using
      hbot.mul (Y := univ) hx (tagged_wall p hav hz)
        (fun _ => .of_forall fun _ hh => (hh trivial).elim)
        (w.tracks_band hi (h + 1)) (band_ne w hi)
        (fun _ _ hp hpz _ => ⟨trivial, hw.step hi hp hpz⟩)

end Tag

section Peel

/-- If one factor is known at depth one on the needed band, then so is
the product (using walls where necessary). -/
private lemma knows_product (p : Params q) [NeZero q] {N : ℕ}
    {A B : Cell} {U S : Set Plane} {x y : E → ZMod (q ^ N)}
    (ha : V.Knows q x A.support)
    (hb : V.Knows q y B.support) (hy : V.Knows q y (S.indicator 1))
    (hgeom : ∀ X Y, X + Y ∈ U → X ∈ thin p A → Y ∈ thin p B → Y ∈ S) :
    V.Knows q (x * y) (U.indicator 1) := by
  refine ha.mul (hy.sup hb) fun X Y => ?_
  refine via_small p (fun _ => threshold p) (A.support_nonneg X)
    (le_max_of_le_right (B.support_nonneg Y)) ?_
  intro hp hX hY
  refine le_add_of_nonneg_of_le (A.support_nonneg X) (le_max_of_le_left ?_)
  rw [indicator_of_mem (hgeom X Y hp hX (max_le_iff.mp hY).2)]
  exact le_rfl

variable (Q : DigitPrime K) (N : ℕ)

/-- Residual at degree `i`, reduced modulo `α^N`. -/
private def resid (i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)

/-- On the band, attain residual knowledge depth one. We allow knowledge in
a larger view `W`, since we want to take advantage of low residue copies. -/
private def peeling {p : Params Q.q} (w : Window p) {W : View Plane E} (hw : V ≤ W) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x U := W.Knows Q.q (fun e => resid Q N i (x e)) (U.indicator 1)
  subset hx hsub := hx.weaken (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one))
  union hx hy := (hx.sup hy).weaken indicator_union_le
  zero := View.Knows.zero.congr (fun _ => by simp [resid])
  sub hx hy := (hx.sub hy).congr fun e => by simp [resid]; ring
  wall {_ _ i _} hx _ :=
    ((hx.map (resid Q N i)).knows.mono hw).weaken (indicator_wall (fun _ _ => threshold p))
  mul {_ _ _ x y i _} ha hb hx hy _ _ hgeom := by
    -- full(x) * residual(y) + (α^i * lead(y)) * residual(x)
    refine (View.Knows.add
      (knows_product p ((ha.map (fun z => Q.red N z.2)).knows.mono hw)
        ((hb.map (resid Q N i)).knows.mono hw) hy
        (fun X Y hp hX hY => (hgeom X Y hp hX hY).2))
      (knows_product p ((hb.map (fun z => Q.red N (Q.α ^ i * z.1))).knows.mono hw)
        ((ha.map (resid Q N 1)).knows.mono hw) hx
        (fun Y X hp hY hX => (hgeom X Y (add_comm Y X ▸ hp) hX hY).1))).congr ?_
    intro e
    simp [resid, pow_succ]
    ring
  bit hz hwide hbit hx hi _ := by
    refine (knows_product p ((hz.map (fun z => Q.red N z.2)).knows.mono hw)
      (B := 0) ?_ hx (fun _ _ hp hX _ => hwide.step hi hp hX)).congr ?_
    · rw [Cell.support_zero]
      exact .at_zero
    · intro e
      rcases hbit e with h | h <;> simp [resid, h]

end Peel

private lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  have : axis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  exact congrArg P.coord this

/-- Both low-digit propagation conclusions. -/
public theorem lowPropagation : LowPropagation where
  tag {K _ _ Q _ s p E V n setup o} ho hk hB lows hx hv hS k _ A t ht γ i P hP := by
    let T := tagging (lowWindow p) ht.available
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      change Tagged A 1 (t.eval (full setup.Y l)) _
      rw [← hx, ((lowWindow p).tracks_band Nat.zero_lt_one 0).tagged_iff]
      rintro P' ⟨f, hs, hf⟩
      rw [Nat.cast_one, div_one] at hf
      apply ht.low l hs
      · exact hS l _ (lowWindow_low p s hB t.mem hf)
      · rw [Low.dest, P'.coord_smul, coord_axis, hs, hv, ← EReal.coe_mul]
        exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by norm_num) (lowWindow_dest p hf))
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change Tagged A p.k (t.eval (full o i)) _ at h
    rw [((lowWindow p).tracks_band p.k_pos _).tagged_iff] at h
    -- Scale the output.
    change A.Pass _ (t.eval (γ • full o i)) P
    rw [t.eval_smul]
    have hp := h P ⟨1, by simpa, lowWindow_out p (by omega)⟩
    rw [hk] at hp
    exact hp.smul _

  peel {K _ _ Q p E V n setup o} ho lows hv hf γ j hγ N i := by
    let T := peeling Q N (lowWindow p) (V.le_withLows lows)
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      -- Input residual is recoverable at the low-copy destination.
      obtain ⟨f, hf⟩ := hf l
      have hd : (V.withLows lows).center.Holds (lows l).dest
          (fun e => resid Q N 1 (setup.Y l e)) := by
        refine (((V.has_withLows lows l).holds.map (Q.red N ∘ f)).mono le_sup_left).congr ?_
        intro e
        rw [Function.comp_apply, hf, resid, pow_one]
        rfl
      refine (View.Knows.of_holds_single hd).weaken fun P =>
        indicator_apply_le' (fun hb => le_max_of_le_left ?_) (fun _ => le_max_right ..)
      rw [Low.dest, real_inner_smul_left, axis_inner, hv]
      exact lowWindow_dest p (by simpa [Window.band] using hb)
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change (V.withLows lows).Knows Q.q _ _ at h
    -- Homogeneity turns depth one at horizontal one into depth
    -- at least the positive part of the horizontal momentum.
    refine ((h.const_mul (Q.red N γ)).congr ?_).weaken_homogeneous ?_
    · intro e
      rw [← hγ, resid, ← map_mul, mul_sub, ← mul_assoc]
      rfl
    · intro P
      rcases le_or_gt (P 0) 0 with hp | hp
      · exact .inl (max_le hp le_rfl)
      refine .inr ⟨(P 0)⁻¹, inv_pos.mpr hp, ?_⟩
      have hb : (P 0)⁻¹ • P ∈ (lowWindow p).band p.k (3 * p.k) := by
        change (P 0)⁻¹ * P 0 / p.k ∈ (lowWindow p).trims _
        rw [inv_mul_cancel₀ hp.ne']
        exact lowWindow_out p (by omega)
      rw [indicator_of_mem hb, max_eq_left hp.le, inv_mul_cancel₀ hp.ne']
      exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
