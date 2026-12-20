module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Stage
public import OAI.NumberTheory.RankCircuits.Aero.Playbill
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Arsenal

/-!
# Uniform traces for stamps and sensor packets

Coefficient bound for the latter as in RC Aero.Playbill.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner OAI.NumberTheory.Transcendence.Tensor NumberField
open scoped Classical

variable {U K α β : Type} [Field U] [Field K] {D : Deck} {θ : ℝ}

section

variable [Finite α] [Nonempty α]

lemma exact_stamp {p : Corner → D.S.Site} (hp : path θ p) (f : α → β) (H : Prop) :
    Exact θ H 0 (D:=D) (U:=U)
      (fun _ b d => stamp b.P (d.s • p d.k) f) := by
  let W : Stage D θ := ⟨Unit, fun _ => p, fun _ => hp⟩
  let A : Tape U α W :=
    { X := Set.range f
      N := Layout.atom () _
      a := fun x i => if Set.rangeFactorization f i = x then 1 else 0
      w := fun _ _ => 0
      score := fun _ => .const _ _
      linear := by simp [affine] }
  refine ⟨W,mass A.X,fun t => ⟨A, ⟨le_mul_of_one_le_right (mass_nn _) (slow_one _),
    fun j => .inl (Tape.leg_le ..), ?_, ?_, ?_⟩, ?_⟩⟩
  · intro k; simpa [A] using mass_nn A.X
  · intro _ x i
    simp only [A]
    split; exact isIntegral_one; exact isIntegral_zero
  · intro _ σ x i
    simp only [A, mul_zero, zero_add]
    split
    · simpa using Real.one_le_exp (mass_nn _)
    · simp; positivity
  intro b d
  simp [A, Tape.render, stamp, labels, Burner.unscored, apply_ite, Stage.lane, Stage.place, W]
  congr 1
  funext x i
  split <;> rfl

end

/-- Two base paths. -/
abbrev wings {p q : Corner → D.S.Site} (hp : path θ p) (hq : path θ q) : Stage D θ where
  J := Bool
  sites := fun j => if j then q else p
  mix := by intro j; cases j; exact hp; exact hq

private lemma batch {D : ℝ} (hd : 0 ≤ D) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℕ+) (r : ℝ), 0 ≤ r → r ≤ D →
      mass (Batch n (r * t)) ≤ C * slow t := by
  have hn := Real.log_nonneg (show 1 ≤ D+1 by linarith)
  refine ⟨n * (1 + Real.log (D+1)), by positivity, fun t r h g => ?_⟩
  apply (mass_batch h (by exact_mod_cast t.pos)).trans
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (add_le_add le_rfl (Real.log_le_log (by positivity) (add_le_add g le_rfl))).trans
  unfold slow
  nlinarith [Real.log_natCast_nonneg (t:ℕ)]

lemma affine.core {p} (h : affine θ p) :
    path θ (fun k => D.S.core (p k)) := by
  simp only [path]
  rw [h]
  exact Scene.Mix.core ..

lemma core_base (x : ℝ) : D.S.core x ∈ Set.range D.a.site :=
  ⟨_, put_zero D x 0⟩

variable [NumberField K] [Finite α] [Nonempty α] (κ : K →+* U)
variable (M : Mesh) (n : ℕ) (b : Band) (f : α → 𝓞 K)

omit [NumberField K] [Finite α] [Nonempty α] in
private lemma integral (i : Fin n → α) (j k) :
    IsIntegral ℤ (brick (fun s => κ (f (i s))) j k) := by
  let g := κ.comp (algebraMap (𝓞 K) K)
  have h := (brick (f ∘ i) j k).property
  change IsIntegral ℤ (brick (g ∘ f ∘ i) j k)
  rw [← map_brick]
  exact IsIntegral.map κ.toIntAlgHom h

private lemma bound (t : ℕ+) (o : Pick n)
    (j : Batch n (cutP (M.span b f) o * t))
    (k) (σ : Arch U) (i : Fin n → α) :
    ‖σ (brick (fun s => κ (f (i s))) j k)‖ ≤ Real.exp (t * (n * M.fees.fee b f)) := by
  have hg := (M.span_pos b f).le
  rw [map_brick]
  apply ((wind_gust f (σ.comp κ)).brick_le i
    (batch_le j (mul_nonneg (cutP_nn hg o) (by positivity))) _).trans
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutP_le hg o)
    (by positivity)) (wind_nn f)).trans
  change _ ≤ t * (n * (wind f * M.span b f))
  exact le_of_eq (by ring)

lemma trace_sensor {c s} (hc : affine θ c) (hs : affine θ s) (H : Prop) :
    Trace θ H (n * M.fees.fee b f) (D:=D) (U:=U) (α:=Fin n → α)
      (fun t g d => Set.range (packet g.P (g.ρ.comp κ) M t
        ⟨b,f,d.s*c d.k,d.s*s d.k⟩)) := by
  have hp : affine θ (fun k => c k + s k) := by simp only [affine]; rw [hc,hs]; ring
  have hm : affine θ (fun k => c k - s k) := by simp only [affine]; rw [hc,hs]; ring
  let W : Stage D θ := wings hp.core hm.core
  let δ := M.span b f
  have hg := (M.span_pos b f).le
  obtain ⟨C,hC,hb⟩ := batch (mul_nonneg hg (Nat.cast_nonneg n)) n
  refine ⟨W,C+C,by positivity,?_⟩
  rintro t g d _ ⟨o,rfl⟩
  let neg k := -((c k + s k) - (c k - s k)) * drift t b δ o
  let A : Tape U (Fin n → α) W :=
    { X := Batch n (cutP δ o * t) × Batch n (cutM δ o * t)
      N := pair false true
      a := fun x i => brick (fun j => κ (f (i j))) x.1 x.2
      w := fun k _ => neg k
      score := fun _ => .const _ _
      linear := by intro; simp only [neg, affine]; rw [hc,hs]; ring }
  have e (g : Burner U D.S.Site) (d : Dial) : A.render g d =
      packet g.P (g.ρ.comp κ) M t ⟨b,f,d.s*c d.k,d.s*s d.k⟩ o := by
    simp only [Tape.render, A, pair, Layout.map_prod, Layout.map_atom,
      Stage.lane, Stage.place, W, wings, Bool.false_eq_true, ↓reduceIte,
      Scene.smul_core d.nn, Burner.constant, map_brick, packet, wave, debit,
      Sensor.plus, Sensor.minus, mul_add, mul_sub]
    congr 2
    dsimp only [neg, Mesh.step, δ]
    ring
  refine ⟨A,?_,e g d,fun g d => ⟨o,(e g d).symm⟩⟩
  constructor
  · simp only [A, mass_prod, add_mul]
    exact add_le_add (hb t _ (cutP_nn hg o) (cutP_le hg o))
      (hb t _ (cutM_nn hg o) (cutM_le hg o))
  · intro j; right; intro; cases j <;> exact core_base _
  · intros; simp only [A, sub_self]; positivity
  · exact fun _ _ _ => integral κ ..
  · intro _ σ x i
    exact (bound κ M n b f t o x.1 x.2 σ i).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (add_nonneg hC hC)))

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
