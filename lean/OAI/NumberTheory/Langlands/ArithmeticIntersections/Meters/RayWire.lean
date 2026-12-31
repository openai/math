module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rail

/-!
# Sweep shears on rail payloads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit Measurements

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] {X : Type}

def adds (f : X → D) : X × D ≃ X × D where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 + (- f x.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

namespace Battery

variable [Finite X] [Finite D]
local notation "send" => Measurements.Reading.gather p

lemma send_twice {Y Z : Type} [Finite Y] [Finite Z] (f : X → Y) (g : Y → Z) (z) :
    send g (send f z) = send (g ∘ f) z := by
  rw [← LinearMap.comp_apply, Measurements.Reading.gather_gather]

def Routes (b : Battery p X) (f : X → D) (rs : List (Row p D)) (cap : ℝ) : Prop :=
  ∀ z d, 0 ≤ d → d ≤ cap → b.Holds z d → spanned p f z ∈ imageAt rs d

lemma route_same {b : Battery p X} {f : X → D} {rs cap}
    (h : Routes b f rs cap) :
    ((b.pair (rail rs)).pull (adds f)).Same (b.pair (rail rs)) cap := by
  intro z d hd hd'
  rw [holds_pull,holds_pair,holds_pair,send_twice,send_twice]
  change (_ ∧ (rail rs).Holds (send (Prod.snd + f ∘ Prod.fst) z) d) ↔ _
  refine and_congr_right fun hb => ?_
  have he := h (send Prod.fst z) d hd hd' hb
  rw [← via,send_twice, via] at he
  rw [via,via,spanned_add]
  exact (imageAt rs d).add_mem_iff_left he

def Coupled (b : Battery p X) (f : X → D) (rs : List (Row p D)) (cap : ℝ) : Prop :=
  ∀ z d, 0 ≤ d → d ≤ cap → (b.Holds z d ↔ spanned p f z ∈ imageAt rs d)

/-- Cold simultaneous test on the joint label. -/
def joint (f : X → D) (rs : List (Row p D)) : Battery p (X × D) :=
  ((empty (X := X)).pair (rail rs)).pull (adds f)

lemma joint_iff (f : X → D) (rs : List (Row p D)) (z d) :
    (joint f rs).Holds z d ↔ spanned p (Prod.snd + f ∘ Prod.fst) z ∈ imageAt rs d := by
  rw [joint,holds_pull,holds_pair,and_iff_right holds_empty,send_twice]
  exact via ..

lemma head_same {b : Battery p X} {f : X → D} {rs cap}
    (h : Coupled b f rs cap) :
    ((joint f rs).also (empty.pair (rail rs))).Same (b.pair (rail rs)) cap := by
  intro z d hd hd'
  rw [holds_also,joint_iff,spanned_add,holds_pair,and_iff_right holds_empty,
    holds_pair,h _ _ hd hd',← via _ f,send_twice,via,via]
  exact and_congr_left fun he => (imageAt rs d).add_mem_iff_right he

variable [Nonempty X]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI]
variable (c : LocalScene p N) (ap : Apt N) {m : ℝ} (s : Rise) (w : Sweep p)

lemma head {b : Battery p X} {f : X → D} {rs}
    (h : Coupled b f rs (w.b*w.h))
    (hm : 0 ≤ m) {n} (hn : m + w.h ≤ n) :
    (run c ap m s w b).pull Prod.fst ⊔ (putHeat c ap D 0 n).pull Prod.snd =
      run c ap m s w (joint f rs) ⊔ (putHeat c ap D 0 n).pull Prod.snd := by
  rw [← hot_pair c ap s w (rail rs) b hm hn,
    ← Same.run_eq c ap m s w hm (head_same h), run_also, sup_assoc,
    hot_pair c ap s w _ _ hm hn, run_empty, ← sup_assoc]
  have hh : (putHeat c ap X 0 m).pull Prod.fst ≤ run c ap m s w (joint f rs) := by
    apply le_trans (b := putHeat c ap (X × D) 0 m) _ le_sup_left
    rw [putHeat_prod]; exact le_sup_left
  rw [sup_eq_left.mpr hh]

/-- Raw first box shear: adding into a spectator at common baseline. -/
lemma low (hm : 0 ≤ m) (b : Battery p X) (f : X → D) :
    (run c ap m s w (b.pair empty)).pull (adds f) = run c ap m s w (b.pair empty) := by
  rw [← run_pull _ _ _ _ _ _ _ (adds f).injective]
  refine Same.run_eq c ap m s w hm (fun z d hd hd' => ?_)
  rw [holds_pull,holds_pair,and_iff_left holds_empty,holds_pair,and_iff_left holds_empty,send_twice]
  exact Iff.rfl

lemma fixes {b : Battery p X} {f : X → D} {rs} (h : Routes b f rs (w.b*w.h))
    (hm : 0 ≤ m) :
    (run c ap m s w (b.pair (rail rs))).pull (adds f) = run c ap m s w (b.pair (rail rs)) := by
  rw [← run_pull _ _ _ _ _ _ _ (adds f).injective]
  exact Same.run_eq c ap m s w hm (route_same h)

end Battery
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
