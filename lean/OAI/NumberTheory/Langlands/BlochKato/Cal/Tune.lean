module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Wash
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Meter
public import OAI.NumberTheory.Langlands.Noise.API
public import OAI.NumberTheory.Langlands.Hub

/-!
# Scalar noise in calibration

We settle the static choices (including denominator), and use profiles as
ideal states of a cloth. `Tune` is the combination of internal hypotheses;
we will later discharge it from actual primed ground, rate normalization,
and `Noise.Thermal`.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov Lab _root_.Filter Grant

/-- Mesh exponents, bounded multiplicities at fixed primes,
and constants: this denominator will cover. -/
def hem (k : ℕ) := ⌊(k : ℝ) ^ (0.86 : ℝ)⌋₊.factorial

def staff (D : Hub) : Noise.Setup D.E D.K :=
  ⟨D.σ,D.ι,D.dense,_,D.sigma_i⟩

def sax (D : Hub) (k : ℕ) := Noise.palette (staff D) k (hem k)

abbrev hot (D : Hub) := Noise.mass D.K

structure Tune (g : Ground) (D : Hub) (r : ℝ) : Prop where
  exact' k : (sax D k).Exact
  good n : ∀ᶠ k in home.f, (sax D k).Good n
  mass : (linear home).Pays (hot D)
  physical k : Noise.Physical (g.G k)
  pos : 0 < r
  rate : ∀ᶠ k in home.f, (g.G k).rate (ofFinite (D.W k)) = r

variable {g : Ground} {D : Hub} {r : ℝ}
variable {m n : Type} [Fintype m] [Fintype n]

/-- Ideal noises. -/
abbrev jazz (g : Ground) (D : Hub) (l : m → ℕ) (k : ℕ) (Q : Point m) :
    Node (g.G k) (Ribbon (D.W k) m) := (sax D k).profile (g.G k) l Q

lemma hot_nonneg (D : Hub) (k : ℕ) : 0 ≤ hot D k := Noise.mass_nonneg ..

lemma Bracket.of_caps {G : Geo finiteKit} {A : Type} [Finite A] [AddCommGroup A]
    {x : Node G A} {u : ℝ} (h : Caps (.ofFinite A) x 0 u) : Bracket x u 0 := by
  rw [← mul_zero (2 : ℝ)]
  have e : regate (lowerWire (@id A)) = shear (.ofFinite A) (.id _) :=
    Gate.ext fun _ => rfl
  have d : regate (lowerWire (@id A)) = (Shift.reg (.ofFinite A)).gate :=
    Gate.ext fun _ => rfl
  refine .of_self (dist_le_zero.mpr ?_) (dist_le_zero.mpr ?_)
  · rw [sendBy, e]; exact h.low
  · rw [sendBy, d]; exact h.high

namespace Tune
variable (T : Tune g D r)
include T

lemma speed : ∀ᶠ k in home.f, Noise.speed (g.G k) D.K k = √r :=
  T.rate.mono fun _ h => congrArg Real.sqrt h

lemma rate_ribbon (m : Type) [Finite m] :
    ∀ᶠ k in home.f, (g.G k).rate (ofFinite (Ribbon (D.W k) m)) = Nat.card m * r := by
  filter_upwards [T.rate] with k hk
  obtain ⟨w,hw⟩ := (T.physical k).hasRate
  rw [← hk, hw, hw]
  change w * Real.log (Nat.card (m → D.W k)) = _
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]
  change _ = _ * (w * Real.log (Nat.card (D.W k)))
  ring

lemma costs : RateCosts g D.W :=
  fun m _ => ⟨√(Nat.card m * r), (T.rate_ribbon m).mono fun _ h =>
    (congrArg Real.sqrt h).le⟩

lemma anchor_linear (m : Type) [Finite m] {u : ℕ → ℝ}
    (hu : (linear home).Pays (fun k => |u k|)) :
    (linear home).Pays fun k => dist (temp (g.G k) (Ribbon (D.W k) m) (u k)) 0 :=
  (hu.times √(Nat.card m * r)).congr ((T.rate_ribbon m).mono fun _ h =>
    by dsimp [temp]; rw [dist_anchor_zero, h, mul_comm])

lemma toast (m n : Type) [Finite m] [Finite n] :
    g.Lit (fun k => toast (g.G k) (Ribbon (D.W k) m) (Ribbon (D.W k) n)
      (Ribbon (D.W k) n) (hot D k)) := by
  refine .tandem (.anchor ?_) (.tandem (.anchor ?_) (.anchor ?_))
  all_goals refine (T.anchor_linear _ ?_).linear_m (.of_forall fun _ => dist_nonneg) (by norm_num)
  · simp only [abs_zero]; exact .zero
  · simp only [abs_of_nonneg (hot_nonneg ..)]; exact T.mass
  · simp only [abs_neg, abs_of_nonneg (hot_nonneg ..)]; exact T.mass

variable (l : m → ℕ) (k : ℕ) (Q : Point m)

lemma caps : Bracket (jazz g D l k Q) (hot D k) 0 :=
  .of_caps ((T.exact' k).caps (T.physical k) ..)

lemma light : Light (g.D k) (dist (jazz g D l k Q) 0) 0 (jazz g D l k Q) :=
  let h := (T.exact' k).mem (T.physical k) (g.stock k).stable l Q
  ⟨le_rfl,h.1,neg_nonpos.mpr h.2⟩

lemma envelope (Q : ℕ → Point m) :
    Envelope g (hot D) (fun k => jazz g D l k (Q k)) := by
  have line : (linear home).Pays fun k => dist (jazz g D l k (Q k)) 0 := by
    apply ((T.mass.times √(Fintype.card m)).times √r).pay
    filter_upwards [T.speed] with k hk
    rw [← hk, mul_comm (Real.sqrt _)]
    exact (T.exact' k).dist_zero (T.physical k) l _
  exact ⟨⟨⟨_,_,line.linear_m (.of_forall fun _ => dist_nonneg) (by norm_num),
    .zero, .of_forall fun k => T.light ..⟩,line⟩,_,.zero,.of_forall fun k => T.caps ..⟩

lemma reindex (e : m ≃ n) :
    sendBy (unrub e) (jazz g D l k Q) = jazz g D (l ∘ e.symm) k (Q.reindex e) :=
  (T.exact' k).reindex (T.physical k) l e Q

lemma even : sendBy (Equiv.neg _) (jazz g D l k Q) = jazz g D l k Q :=
  (T.exact' k).even (T.physical k) l Q

lemma pair (d : n → ℕ) (P : Point n) :
    jazz g D (Sum.elim l d) k (Q.prod P) =
      sendBy catRub (tandem (jazz g D l k Q) (jazz g D d k P)) := by
  have h : sendBy catRub.symm (jazz g D (Sum.elim l d) k (Q.prod P)) =
      tandem (jazz g D l k Q) (jazz g D d k P) := (T.exact' k).prod (T.physical k) ..
  rw [← h, ← send_trans, Equiv.symm_trans_self, send_refl]

end Tune

variable {κ : Type} {E : κ → Type} [∀ a, Finite (E a)]

structure Score (g : Ground) (D : Hub) (E : κ → Type) [∀ a, Finite (E a)] where
  inner : κ → ℕ
  outer : Bool → ℕ
  note a k : Node (g.G k) (Pairline (D.W k) (E a))

namespace Score
variable (s : Score g D E)

abbrev pitch {I : Type} (L : Layout E I m) := L.levels s.inner s.outer

def cloth : Cloth g E D.W where
  atel k :=
    { inner := s.inner, outer := s.outer, ideal := fun l => jazz g D l k
      notes := fun a => s.note a k, u := hot D k
      wash := Cal.wash (g.D k) }

structure Tuned (r : ℝ) : Prop where
  tune : Tune g D r
  envelope a : Envelope g (hot D) (s.note a)
  even a k : sendBy (Equiv.neg _) (s.note a k) = s.note a k

lemma Tuned.law {s} (H : (s : Score g D E).Tuned r) : s.cloth.Law where
  sound k :=
    { prod := fun _ _ _ _ => H.tune.pair ..
      reindex := fun _ _ _ => (H.tune.reindex ..).symm
      neg := fun _ _ => H.tune.even ..
      even := fun a => H.even a k
      gates := fun _ _ => (g.stock k).wash_push ..
      tensor := fun _ _ => (g.stock k).wash_tens .. }
  heat := .of_forall (hot_nonneg D)
  toast _ _ := H.tune.toast ..
  note a := H.envelope a
  ideal L Q := H.tune.envelope (s.pitch L) Q
  wash _ h := ⟨h.wash', h.wash_tiny⟩

end Score

end OAI.NumberTheory.Langlands.BlochKato.Cal
