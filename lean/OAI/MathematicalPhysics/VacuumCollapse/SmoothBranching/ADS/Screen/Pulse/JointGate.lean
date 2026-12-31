module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# The clock gate

Time turns; closed-interval reductions and the corresponding lift rule
(for expressions independent of tie breaking). We apply these to the
import interface `Cargo`, also recording an elementary neutrality consequence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section

open scoped KArith

open ZoomCalc Wave Wave.Lab Echo Ultra

namespace Gate

variable {A B : Type}

section
variable [Zoom]

lemma round_reads {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ j, Reads j (↑(round x)) ∧ IntK j ∧ |a - j| ≤ 1/2 := by
  have hm : Moderate (↑(round x)) := by
    have : Moderate (x - ↑(round x)) :=
      (Moderate.const (1/2)).of_bound (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
    simpa only [sub_sub_cancel] using hx.moderate.sub this
  obtain ⟨j,hj⟩ := hm.exists_value
  exact ⟨j,hj,⟨_,hj⟩,(hx.sub hj).abs.le (.div .one (.ofNat _) two_ne_zero)
    (.of_forall (abs_sub_round _))⟩

lemma div_turn {t j p : K} (hp : 0 < p) :
    |t/p - j| ≤ 1/2 ↔ |t - p*j| ≤ p/2 := by
  rw [show t - p*j = (t/p - j)*p by rw [sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm j],
    abs_mul, abs_of_pos hp, show p/2 = 1/2*p by ring, mul_le_mul_iff_left₀ hp]

lemma exists_turn (p t : K) (hp : 0 < p) : ∃ j, IntK j ∧ |t-p*j| ≤ p/2 := by
  simpa only [div_turn hp] using IntK.exists_nearest (t/p)

lemma lifts {V W : Type} [Reps A V] [Reps B W] {X : Set A} {p : K}
    {t : A → K} {H : A → K → B} {f : A → B} (hp : 0 < p)
    (ht : LiftsOn t X)
    (hl : LiftsOn (Function.uncurry H)
      {z | z.1 ∈ X ∧ IntK z.2 ∧ |t z.1 - p * z.2| ≤ p / 2})
    (hf : ∀ x ∈ X, ∀ j, IntK j → |t x - p * j| ≤ p / 2 → f x = H x j) :
    LiftsOn f X := by
  obtain ⟨q,hq⟩ := ht.div (.const p) (fun _ _ => hp.ne')
  obtain ⟨h,hh⟩ := hl
  refine ⟨fun raw => h (raw, ↑(round (q raw))), fun x hx r hr => ?_⟩
  obtain ⟨j,rj,hj,bj⟩ := round_reads (hq hx hr)
  replace bj := (div_turn hp).mp bj
  rw [hf x hx j hj bj]
  exact hh (a:=(x,j)) ⟨hx,hj,bj⟩ (hr.pair rj)

lemma turn_unique {p t i j : K} (hp : 0 < p) (hi : IntK i) (hj : IntK j)
    (bi : |t - p*i| ≤ p/2) (bj : |t - p*j| < p/2) : i = j := by
  rw [abs_le] at bi
  rw [abs_lt] at bj
  rcases lt_trichotomy i j with h|h|h
  · have g := mul_le_mul_of_nonneg_left (hi.add_one_le hj h) hp.le
    rw [mul_add,mul_one] at g
    karith [bi,bj,g]
  · exact h
  · have g := mul_le_mul_of_nonneg_left (hj.add_one_le hi h) hp.le
    rw [mul_add,mul_one] at g
    karith [bi,bj,g]

lemma parity {j : K} (hj : IntK j) :
    ∃ i, IntK i ∧ (j = 2*i ∨ j = 2*i+1) := by
  obtain ⟨i,hi,l,u⟩ := IntK.exists_floor (j/2)
  refine ⟨i,hi,?_⟩
  have h2 : IntK (2*i) := by rw [two_mul]; exact hi.add hi
  have : 2*i ≤ j := by karith [l]
  rcases this.eq_or_lt with e|e
  · exact .inl e.symm
  rcases (h2.add_one_le hj e).eq_or_lt with g|g
  · exact .inr g.symm
  · exfalso
    karith [u,(h2.add .one).add_one_le hj g]

end

variable [Request] [Design] [Block]

lemma spec (t : K) : IntK (clockTurn t) ∧ |t - K.pi * clockTurn t| ≤ wallAngle :=
  Classical.epsilon_spec (exists_turn _ t K.pi_pos)

variable [Loom]

lemma phase_shift {g : Phase → A} (hp : Phase.Per g)
    (θ) {j} (hj : IntK j) : g (θ + (2*j) • Phase.deck) = g θ := by
  have hk : Phase.Label (j • Phase.const (fun _ => 1)) := by
    intro i z
    change IntK (j * 1)
    rwa [mul_one]
  rw [Phase.deck, mul_smul, smul_comm j, ← mul_smul]
  exact hp θ _ hk

lemma deck_shift {f : TField A} {U} (hp : PerT f U) (hd : DeckT f U)
    (θ t x) (hx : ∀ t, ktx t x ∈ U) {j} (hj : IntK j) :
    f (θ + j • Phase.deck) (ktx (t - K.pi*j) x) = f θ (ktx t x) := by
  have h (i k) (hi : IntK i) (hk : IntK k) :
      f (θ + (2*i) • Phase.deck) (ktx (t+2*K.pi*k) x) = f θ (ktx t x) :=
    (hp.time _ t x (hx _) k hk).trans (phase_shift (hp.phase _ (hx _)) _ hi)
  obtain ⟨i,hi,e|e⟩ := parity hj
  · rw [e, show t - K.pi*(2*i) = t+2*K.pi*(-i) by ring]
    exact h i (-i) hi hi.neg
  · rw [e, show t - K.pi*(2*i+1) = t+2*K.pi*(-i-1)+K.pi by ring,
      add_smul, one_smul, ← add_assoc, hd _ _ _ (hx _)]
    exact h i _ hi (hi.neg.sub .one)

lemma deck {f : TField A} {U} (hp : PerT f U) (hd : DeckT f U)
    (ν θ : Phase) (t x) (hx : ∀ t, ktx t x ∈ U) {j} (hj : IntK j) :
    stamp ν f θ (ktx t x) =
      stamp ν f (θ + j • (K.pi • ν + Phase.deck)) (ktx (t - K.pi*j) x) := by
  have e : θ + j • (K.pi • ν + Phase.deck) + (t - K.pi*j) • ν =
      θ + t • ν + j • Phase.deck := by
    rw [smul_add, sub_smul, mul_comm K.pi j, mul_smul]
    abel
  change f (θ + t • ν) (ktx t x) =
    f (_ + (t - K.pi*j) • ν) (ktx (t - K.pi*j) x)
  rw [e, deck_shift hp hd _ _ _ hx hj]

end Gate

variable [Request] [Design] [Block]

lemma angleAt_near {w} {p : KV 4}
    (hp : p ∈ shell (buffer w 5) (2*massUnit)) :
    angleAt p ∈ near w ∧ angleAt p ∈ Set.Icc (bottomAngle w) wallAngle := by
  have h : angleAt p ∈ Set.Icc (bottomAngle w) wallAngle :=
    (angleAt_mem_Icc ..).mpr ⟨hp.1,hp.2.trans (by zprice +sign [])⟩
  refine ⟨near_closed ⟨h.1, angle_strictMono.monotone ?_⟩,h⟩
  have hb : 4 ≤ 2*burner := by unfold burner; zprice +sign []
  rw [rhoAt]
  karith [hp.2,mul_le_mul_of_nonneg_left hb massUnit_pos.le]

lemma pt_shell5 {w x} (hx : x ∈ Set.Icc (bottomAngle w) wallAngle)
    (t : K) (n : KS2) : pt t x n ∈ shell5 w :=
  pt_mem_shell (by karith [mon_pos w]) hx _ _

variable [Loom] {S : Stage} {v : ℝ} {f : LabTen} {wag : Wagon}

@[expose] def Stage.turnPhase (S : Stage) (θ : Phase) (j : K) :=
  θ + j • (K.pi • S.ν + Phase.deck)

lemma Stage.turnPhase_add (θ j k) :
    S.turnPhase θ (j+k) = S.turnPhase (S.turnPhase θ j) k := by
  rw [turnPhase, turnPhase, turnPhase, add_smul, add_assoc]

lemma Stage.on_shift {A : Type} {F : Lab.TField A} {U}
    (hp : PerT F U) (hd : DeckT F U) (θ t x n)
    (hx : ∀ t, pt t x n ∈ U) {j} (hj : IntK j) :
    S.on F θ t x n = S.on F (S.turnPhase θ j) (t-K.pi*j) x n :=
  Gate.deck hp hd S.ν θ t _ hx hj

lemma Cargo.arrives_neutral (hc : Cargo S.P S.Q S.w v wag) (hs : S.OK)
    (σ θ θ' t) {x} (hx : x ∈ near S.w) (n) :
    arrives S.G σ (wag σ) θ t x n = arrives S.G σ (wag σ) θ' t x n := by
  have e := (hs.glyph σ).neutral 0 .zero θ θ' x hx n
  rw [arrives, arrives, e]
  split
  · exact (hc.glyph σ).neutral _ (by assumption) θ θ' x hx n
  · rfl

lemma Cargo.neutral_pt (hc : Cargo S.P S.Q S.w v wag) (hs : S.OK)
    (h : Delivers S.ν S.G S.w f wag) (hd : DeckT f (shell5 S.w)) (hp : PerT f (shell5 S.w))
    (θ θ' t) {x} (hx : x ∈ near S.w) (hl : x ∈ Set.Icc (bottomAngle S.w) wallAngle) (n) :
    f θ (pt t x n) = f θ' (pt t x n) := by
  have hm : x ∈ Set.Icc (bottomAngle S.w) 1.1 :=
    ⟨hl.1,by zprice +sign [near_price hs.good.w0 hx]⟩
  obtain ⟨j,hj,bj⟩ := Gate.exists_turn _ t K.pi_pos
  have e (φ) : rho x ^ 2 • f φ (pt t x n) =
      arrives S.G .plus (wag .plus) 0 (t-K.pi*j) x n +
      arrives S.G .minus (wag .minus) 0 (t-K.pi*j) x n := by
    rw [show f φ (pt t x n) = S.on f (φ - t • S.ν) t x n by
          rw [Stage.on,stamp_apply,pt_time,sub_add_cancel],
        Stage.on_shift hp hd _ _ _ _ (pt_shell5 hl · n) hj]
    refine (h.center _ _ x n hm bj).trans ?_
    exact congrArg₂ (· + ·) (hc.arrives_neutral hs _ _ _ _ hx n)
      (hc.arrives_neutral hs _ _ _ _ hx n)
  have hn := pow_ne_zero 2 (near_afloat hs.good.w0 hx).rho_pos.ne'
  have he := congrArg ((rho x ^ 2)⁻¹ • ·) ((e θ).trans (e θ').symm)
  rw [inv_smul_smul₀ hn, inv_smul_smul₀ hn] at he
  exact he

lemma Cargo.neutral (hc : Cargo S.P S.Q S.w v wag) (hs : S.OK)
    (h : Delivers S.ν S.G S.w f wag) (hd : DeckT f (shell5 S.w)) (hp : PerT f (shell5 S.w))
    (θ x) (hx : x ∈ shell (buffer S.w 5) (2*massUnit)) :
    f θ x = f 0 x := by
  obtain ⟨hn,hl⟩ := angleAt_near hx
  exact pt_at x ▸ hc.neutral_pt hs h hd hp θ 0 (x 0) hn hl (dirAt x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
