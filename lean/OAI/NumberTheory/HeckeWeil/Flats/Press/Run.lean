module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage

/-! Extension chain. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale} {s t u : Stage c} {n l : ℕ}

namespace Draft

variable {v : Draft s t} {w : Draft t u}
  (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c))

/-- Compose protocols on consecutive slot ranges: both choices, both sets of jobs. -/
abbrev append (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c)) : Draft s u where
  Seed := v.Seed × w.Seed
  Secret := v.Secret × w.Secret
  Index := v.Index ⊕ w.Index
  tape := v.tape.join w.tape (by simpa using hv.before) hw.after
  need d := v.need d ∧ w.need d
  valid a b i j := v.valid a b i.1 j.1 ∧ w.valid (v.info a i.1) (v.hide b j.1) i.2 j.2
  info a i := w.info (v.info a i.1) i.2
  hide b j := w.hide (v.hide b j.1) j.2
  jobs a i := serialTest (v.jobs a i.1) (w.jobs (v.info a i.1) i.2)

lemma pay_next (a b x) (ok : s.ok a b) (i j) :
    Near (aim c) (v.pay a b x i j)
      (∑ k, ∑ r, (append hv hw).pay a b x (i, k) (j, r)) := by
  by_cases h : v.valid a b i j
  · simpa [pay, append, h] using hw.near (v.info a i) (v.hide b j) x (hv.ok _ _ _ _ ok h)
  simp [pay, h, Near.refl]

variable (np : 0 < n) (lp : 0 < l) (fits : n + l ≤ c.p)

include np lp fits

/-- Summing new error over old public and private choices has limited precision cost (log
counts fit). Combining with existing error costs one more bit. -/
lemma next_near (a b x) (ok : s.ok a b) :
    Near (quality c (n + l)) (s.value a b x)
      (∑ i, ∑ j, (append hv hw).pay a b x i j) := by
  change Near _ _ (∑ i : v.Seed × w.Seed, ∑ j : v.Secret × w.Secret,
    (append hv hw).pay a b x i j)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := v.Secret)]
  refine (hv.near _ _ x ok).trans (n := quality c n) ?_ ?_
  · refine Near.sum (m := quality c n + Nat.clog 2 (Nat.card v.Seed)) (fun i => ?_) le_rfl
    rw [sum_comm]
    refine Near.sum (pay_next hv hw a b x ok i) ?_
    have ha : Nat.clog 2 (Nat.card v.Seed) ≤ c.E := by
      oom [Bus.card v.Seed, hv.width_le]
    have hb : Nat.clog 2 (Nat.card v.Secret) ≤ c.E := by
      oom [v.tape.card, v.tape.fee_le hv.before]
    have hc : 2 * c.E ≤ 32 * c.r * c.E := by oom
    unfold quality aim
    rw [show 64 * c.r * c.E = 2 * (32 * c.r * c.E) by ring]
    omega
  · have : n < 32 * c.r * c.E := by oom
    unfold quality; omega

lemma append_sound : (append hv hw).Sound 0 (n + l) (quality c (n + l)) where
  width_le := by
    change width (v.Seed × w.Seed) ≤ _
    rw [width_prod, add_mul]
    exact Nat.add_le_add hv.width_le hw.width_le
  count := by
    change Nat.card (v.Index ⊕ w.Index) ≤ _
    rw [Nat.card_sum, add_mul]
    exact Nat.add_le_add hv.count hw.count
  before := by
    rw [zero_add]
    exact v.tape.before_join w.tape (by simpa using hv.before) hw.after
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) hw.before
  after _ := by unfold floorAt; simp
  dict := by
    have d : Reserved 0 n v.need := by simpa using hv.dict
    rw [zero_add]; exact d.and hw.dict
  gates := by
    change Gates (fun p : s.Public × v.Seed × w.Seed =>
      let a := v.plan (p.1, p.2.1)
      let b := w.plan (a.1, p.2.2)
      (b.1, serialTest a.2 b.2)) _
    wire [serialTest, hv.gates, hw.gates]
    have : 0 < charge c := by oom
    have : 0 < n * charge c := by positivity
    have : 0 < l * charge c := by positivity
    rw [add_mul]; omega
  view z := by rw [hw.view, hv.view]; rfl
  ok a b i j h e := hw.ok _ _ _ _ (hv.ok _ _ _ _ h e.1) e.2
  load a b i j p h e := by
    rw [show (append hv hw).jobs a i = serialTest (v.jobs a i.1) (w.jobs _ i.2) from rfl,
      rent_serial, add_mul]
    exact Nat.add_le_add (hv.load _ _ _ _ p h e.1)
      (hw.load _ _ _ _ p (hv.ok _ _ _ _ h e.1) e.2)
  test a z i d x h keys := by
    dsimp only [append]
    rw [audit_serial, hv.test a z i.1 d x h keys.1, Tape.get_join]
    -- If earlier protocol rejects we get zero; if accepts, the appended protocol starts
    -- from valid data.
    by_cases e : v.valid a (s.view z) i.1 (v.tape.get z)
    · rw [← hv.view]
      have ok : t.ok (v.info a i.1) (t.view z) := by
        rw [hv.view]
        exact hv.ok _ _ _ _ h e
      rw [hw.test _ z i.2 d x ok keys.2]
      simp [yes, e]
    · simp [yes, e]
  near := next_near hv hw np lp fits

end Draft

lemma Advance.run (e : Advance s t 0 n) (np : 0 < n) : Run s t n := by
  obtain ⟨v, h⟩ := e
  exact ⟨np, v, { h with near := fun a b x ok => (h.near _ _ x ok).mono (by oom) }⟩

/-- Extend run by one expansion step. -/
lemma Run.trans (e : Run s t n) (h : Advance t u n l) (lp : 0 < l) (fits : n + l ≤ c.p) :
    Run s u (n + l) := by
  obtain ⟨np, v, hv⟩ := e
  obtain ⟨w, hw⟩ := h
  exact ⟨by omega, Draft.append hv hw, Draft.append_sound hv hw np lp fits⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press
