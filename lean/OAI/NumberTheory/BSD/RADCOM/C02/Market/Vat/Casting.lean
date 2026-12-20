module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Hide
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.XCfg
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Price

/-!
# Rendering show tokens

`Casting`: choice of hit renderings (e.g. actual or ideal matrices).
Token ledger: combine notes and hits, hide fresh label.

Comparator (`dummy`): every hit replaced by just a stamp of the hit
symbol at the row site. Comparator ledger ordered between zero and
stamp of the input at the center, the latter up to a migration toll.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K L α β : Type} [Field K] [Field L]
variable (D : Deck)

/-- Placement in the apartment. -/
def spot (c s : ℝ) (p : Fan.Base) := s • p + c • Fan.core
def put (c s : ℝ) (p : Fan.Base) := D.a.site (spot c s p)

lemma spot_dist (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (p q) :
    dist (spot c s p) (spot c s q) = s * dist p q := by
  simp [spot, dist_smul₀, abs_of_nonneg hs]

lemma spot_mix (t c c' s s' : ℝ) (p) :
    spot ((1-t)*c+t*c') ((1-t)*s+t*s') p =
    (1-t) • spot c s p + t • spot c' s' p := by
  simp only [spot, smul_add, add_smul, mul_smul]; abel

lemma put_scale {t : ℝ} (ht : 0 ≤ t) (c s) (p) :
    put D (t*c) (t*s) p = t • put D c s p := by
  simp [put, spot, mul_smul, ← smul_add, D.a.site_smul ht]

lemma put_zero (c s) : put D c s 0 = D.S.core c := by
  simp [put, spot, Fan.core]

variable (K) in
structure Casting (P : Market D.S.Site L) where
  fire (q : Script K) (c s : ℝ) (i : q.q.I) : Ledger P (q.A × q.ξ)

variable {D} {P : Market D.S.Site L}

namespace Casting

variable (C : Casting K D P) (q : Script K)

def openShow (c s : ℝ) : Ledger P (q.A × q.ξ) :=
  (∑ i, C.fire q c s i) +
  ∑ j, stamp P (put D c s (q.q.note j).p) (q.q.note j).read

def token (f : α → q.A) (c s : ℝ) : Ledger P α :=
  pre f (hide (C.openShow q c s))

lemma pre_token (f : α → q.A) (c s) (g : β → α) :
    pre g (C.token q f c s) = C.token q (f ∘ g) c s :=
  pre_pre ..

variable {C q}

/-- Additive transfer of hit comparisons. -/
lemma token_le {C' : Casting K D P} {c s} {d : q.q.I → ℝ}
    (h : ∀ i, C.fire q c s i ≤ C'.fire q c s i + coin (d i)) (f : α → q.A) :
    C.token q f c s ≤ C'.token q f c s + coin (∑ i, d i) := by
  unfold token
  have h' : C.openShow q c s ≤ C'.openShow q c s + coin (∑ i, d i) := by
    unfold openShow
    rw [add_right_comm _ _ (coin _), map_sum, ← Finset.sum_add_distrib]
    exact add_le_add (Finset.sum_le_sum fun i _ => h i) le_rfl
  simpa only [hide_coin, map_add, pre_coin] using pre_le_pre f (hide_mono h')

end Casting

def dummy : Casting K D P where
  fire q c s i := stamp P (put D c s (q.q.hit i).row) ((q.q.hit i).sym ∘ Prod.snd)

variable (P) (q : Script K)

lemma dummy_nonneg (f : α → q.A) (c s) :
    0 ≤ (dummy (P:=P)).token q f c s := by
  unfold Casting.token Casting.openShow
  refine (map_zero (pre f)).symm.le.trans (pre_le_pre _ ?_)
  exact (hide_nonneg _ _ q.q.separate).trans (hide_mono <| le_add_of_nonneg_left <|
    Finset.sum_nonneg fun i _ => (stock_stamp ..).pos)

/-- Migration toll, linear in distances to center and singleton width. -/
def toll (d : Fan.Base → ℝ) (w : ℝ) : ℝ :=
  ((∑ i, d (q.q.hit i).row) + ∑ j, d (q.q.note j).p) *
    Real.log (Nat.card (q.A × q.ξ)) + w * Real.log (Nat.card q.ξ)

lemma toll_smul (d) (s) :
    toll q (fun p => s * d p) 0 = s * toll q d 0 := by
  simp [toll, ← Finset.mul_sum, ← mul_add, mul_assoc]

lemma toll_zero : toll q (fun _ => 0) 0 = 0 := by simp [toll]

def migrate (c s) :=
  toll q (fun p => P.q.dist (D.S.core c) (put D c s p)) (P.q.width {D.S.core c})

variable {P}

lemma move_full [Finite α] [Nonempty α] (p p' : D.S.Site) (g : α → β) :
    stamp P p' g ≤ stamp P p id + coin (P.q.dist p p' * Real.log (Nat.card α)) := by
  refine (stamp_mono _ (g:=id) (fun _ _ => congrArg _)).trans ?_
  simpa using stamp_move (P:=P) p p' (@id α)

variable (P) [Finite α] [Nonempty α]

lemma dummy_le (f : α → q.A) (c s) :
    (dummy (P:=P)).token q f c s ≤ stamp P (D.S.core c) f + coin (migrate P q c s) := by
  let p := D.S.core c
  let d x := P.q.dist p (put D c s x)
  let v := stamp P p (@id (q.A × q.ξ))
  let l := Real.log (Nat.card (q.A × q.ξ))
  let r := ((∑ i, d (q.q.hit i).row) + ∑ j, d (q.q.note j).p) * l
  have h : (dummy (P:=P)).openShow q c s ≤ v + coin r :=
    calc
      _ ≤ (∑ i, (v + coin (d (q.q.hit i).row * l))) +
            ∑ j, (v + coin (d (q.q.note j).p * l)) :=
        add_le_add (Finset.sum_le_sum fun i _ => move_full ..)
          (Finset.sum_le_sum fun j _ => move_full ..)
      _ ≤ _ := by
        have st : Stock v := stock_stamp ..
        simp only [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul]
        rw [add_add_add_comm, ← map_add, ← add_mul]
        exact add_le_add (st.combine (st.gather fun _ _ => le_rfl)
          (st.gather fun _ _ => le_rfl)) le_rfl
  have h' : hide ((dummy (P:=P)).openShow q c s) ≤
      stamp P p id + coin (migrate P q c s) := by
    apply (hide_mono h).trans
    rw [hide_coin, migrate, toll, map_add, ← add_assoc, add_right_comm (stamp _ _ _)]
    exact add_le_add (hide_stamp _) le_rfl
  unfold Casting.token
  simpa using pre_le_pre f h'

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
