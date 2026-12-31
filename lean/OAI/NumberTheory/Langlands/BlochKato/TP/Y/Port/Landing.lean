module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Port
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.LaunchBoat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Passive caps: the payoff

Y5, finite modulus. Use wall branches and the spare axis to produce
an effectively low-slot-valued proxy for an actor. The assumptions on a
Port (family of knobs) amount to:

* Pulse slot widths/detection at requested and deeper depths.
* Interpolation and length charge on the high bands à la Quay.
* Cheap static actor caps with branch credit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Cap ED Shape Filter

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {ι : Type}
variable [Algebra K0 R] [Quartic] [Package]
variable {E : Point} [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]

namespace Port

variable (E)

structure Safe (P : Port B ι) (M : ℕ) (d a L : U) (V : ℝ) : Prop extends P.Sound E where
  out : 0 ≤ a
  spare : 0 ≤ L
  nonneg : 0 ≤ V
  ripe (s : ℝ) : 1 ≤ s → Ripe (P.row E (J M) d a s)
  widens (p : Fare) (t : ℝ) : 0 ≤ t → ∀ᶠ u : ℝ in atTop,
    ∀ n ≤ p.regatta.stop, Bay E P.score (fun i => P.combined p.S (P.wall i))
      (d+u • a) (L+t • a) (p.regatta.S n) V

variable {E} {P : Port B ι} {M : ℕ} {d a L : U} {V : ℝ}

/-- Charged estimate on the slot value y against actor c. -/
def Bargain (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
    [SMulCommClass K0 E.R R] (X : Shape B ℝ) (d a L : U)
    (loss : ℝ) (y : Pulse B (J M)) (c : Line B.Trunc) (g : E.M) : Prop :=
  X.Discount d L a loss (g • y) (map (B.onTrunc.actAlg E g) c)

variable [SMulCommClass K0 E.R R]

private theorem collect {X : Shape B ℝ} (reg : X.Regular)
    (ha : 0 ≤ a) {c : Line B.Trunc} (p : Fare)
    {u t : ℝ} (z : Label B.Trunc (J M)) {r : ℝ}
    (pay : E.Force r (fun g => Under (pipe X (d + u • a + (L+t • a))
        (p.swell • (L+t • a)) p.swell) (map (B.onTrunc.actAlg E g) (c - J.tor M _ z)))) :
    E.Force r (Bargain E X d a L p.swell (Color.of B.quiet z) c) := by

  obtain ⟨v,hv,le,cost⟩ := p.return_wider d L ha u t
  refine pay.imp fun g hg => ⟨v,hv,Label.push (B.onTrunc.actAlg E g).toRingHom z,
    Color.of_act E g z, ?_⟩
  rw [← J.map_tor,← map_sub]
  exact hg.mono (fun _ hx => reg.route_mono le cost le_rfl hx)

omit [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
private theorem lend {X Y : Shape B ℝ} {L : U} {c : Line R}
    (h : X.Dominated Y) (g : Ground X L c) : Ground Y L c := by
  obtain ⟨O,A,h1,h2,h3,h4,h5⟩ := g
  exact ⟨O,A,h1,h2,h3,h4,fun i j => ⟨(h5 i j).1,
    fun _ hi q y hy => h _ _ _ ((h5 i j).2 _ hi q y hy)⟩⟩

/-- Branch targets of a label. -/
def aim (B : Budget R U) (η : ι → J M) (n : Label B.Trunc ℤ) (i : ι) : Pulse B (J M) :=
  Color.of B.quiet (n.map (· • η i))

variable [NeZero M] [B.Scalar] [Nonempty ι]

private theorem deep_cap (h : P.Safe E M d a L V) (p : Fare)
    (η : ι → J M) (w : Line R)
    (float : ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
      Ground (P.wall i) (p.fee • (L+t • a)) (w - tor R (J.into M (η i))))
    (n : Label B.Trunc ℤ)
    (tiny : ∀ s, |(n s : ℝ)| ≤ p.T)
    (input : ∀ᶠ u : ℝ in atTop, ∀ k, (Label.cell n k).val ∈ B.ray .unit (d+u • a))
    (z : Pulse B (J M)) (hz : Answers (P.row E (J M) d a p.S) (aim B η n) z) :
    E.Force (V*p.price)
      (Bargain E P.score d a L p.swell z (zap n (map B.truncateAlg w))) := by

  obtain ⟨t,ht,g⟩ := float
  obtain ⟨u,⟨hn,hz⟩,pier⟩ := ((input.and hz).and (h.widens p t ht)).exists
  obtain ⟨ℓ,rfl⟩ := Color.of_surjective _ z
  have hf := add_nonneg h.spare (smul_nonneg ht h.out)
  refine collect h.score h.out p ℓ (p.regatta.win E h.score
    (h.combined _ p.S_pos.le) hf h.nonneg ?_ pier)
  intro i
  refine branch (h.combined _ p.S_pos.le _) hn tiny p.level
    (lend (h.regular.wall_dominated p.S_pos.le (h.wall i).toRegular) (g i))
    (smul_nonneg p.fee_pos.le hf) (h.wall_score p.S_pos.le i (hz i)) ?_
  rw [← mul_smul]
  exact le_rfl

theorem Safe.passive (h : P.Safe E M d a L V) (hc : B.Closed) (p : Fare)
    (η : ι → J M) (w : Line R)
    (float : ∃ t : ℝ, 0 ≤ t ∧ ∀ i,
      Ground (P.wall i) (p.fee • (L+t • a)) (w - tor R (J.into M (η i))))
    (n : Label B.Trunc ℤ)
    (tiny : ∀ s, |(n s : ℝ)| ≤ p.T)
    (input : Label.Meas (B.ear d) n)
    (y : Pulse B (J M)) (hy : Answers (P.row E (J M) d a 1) (aim B η n) y) :
    E.Force (V*p.price)
      (Bargain E P.score d a L p.loss y (zap n (map B.truncateAlg w))) := by
  have cells : ∀ᶠ t : ℝ in atTop, Label.Meas (B.ear (d+t • a)) n :=
    (eventually_ge_atTop 0).mono fun _ ht =>
      input.mono (Budget.ear_mono hc (le_add_of_nonneg_right (smul_nonneg ht h.out)))
  have hs : 1 ≤ p.S := by linarith [p.S_large]
  obtain ⟨z,hz⟩ := (h.ripe _ hs).answers (v := aim B η n) (cells.mono fun _ ht i =>
    Submodule.subset_span ((Budget.of_mem_pulse hc).mpr
      fun k => (Budget.mem_ear hc).mp (ht.map _ k)))

  refine (deep_cap h p η w float n tiny
    (cells.mono fun _ ht k => (Budget.mem_ear hc).mp (ht k)) z hz).imp fun g bet => ?_
  unfold Bargain at *
  obtain ⟨u,agree,hu⟩ := ((hy.agree (h.answer_shallow hz hs)
    (h.ripe _ le_rfl).detect).and (eventually_ge_atTop 0)).exists
  have corr : P.score.Discount (d+u • a) L a 0 (g • (y-z)) 0 :=
    Discount.of_pulse h.score h.spare le_rfl (by
      rw [sub_zero]
      exact h.base_score (h := 1) ((P.row E (J M) d a 1 u).L.smul_mem (E.of g) agree))
  have hswe : 0 ≤ p.swell := (p.regatta.swell_pos _).le
  have corr' := (corr.baseline h.score h.out u hu (d' := d) le_rfl).mono h.score h.spare le_rfl hswe
  have fin := (corr'.add h.score h.out h.spare hswe bet).mono h.score h.spare le_rfl
    ((mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ) ≤ 1000) hswe).trans p.loss_le)
  simpa only [← smul_add,sub_add_cancel,zero_add] using fin

end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
