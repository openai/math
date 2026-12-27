module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Chase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.API


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P3.Invisible

open P2 Vol Probe Probe.RAb SharedCat Adic

variable {d : ℕ} {T : Probe} [T.Saturated] {W : Lat T}

theorem Desk.mahlerBills (D : Desk W.A d) (hd : D.Healthy) :
    D.MahlerBills mahler :=
  Desk.mahlerBills_of D _ (D.det_formula hd)


structure Hidden (x : W.A) (c : ℝ) : Prop where
  mono : Mono (arrow x)
  finite : LCFinite (cokernel (arrow x)).src
  length : (cokernel (arrow x)).src.entropy.toReal = c
  uniquelyDivisible : Frac.IsLocal none (cokernel (arrow x)).src
  noInversion : 0 < c → ¬ IsIso (Form.homQ (arrow x))
  invertible (v : Place ℚ) : IsIso (QForm.realizeMap v (Form.homQ (arrow x)))
  chart (p : Nat.Primes) : IsIso ((Form.completionFunctor T p).map (arrow x))
  reduction (n : ℕ) (hn : 0 < n) : IsIso (Red.map n (Form.srcMap (arrow x)))
  arch : logDet (Form.tgtMap (arrow x)) = c
  adic (p : Nat.Primes) : logDet (QForm.realizeMap (.finite p) (Form.homQ (arrow x))) = 0

theorem Bill.hidden {x : W.A} {a b} (h : Bill x a b) (hb : ∀ p, b p = 0) :
    Hidden x a where
  mono := h.mono
  finite := h.profile.finite
  length := h.profile.val_total
  uniquelyDivisible := h.profile.divisible hb
  noInversion ha := h.not_rationalIso hb ha.ne'
  invertible := h.realization
  chart := h.chart hb
  reduction := h.finiteReduction hb
  arch := h.arch
  adic p := by rw [h.adic p, hb, neg_zero]

structure Measured (x : W.A) (p : LP d) : Prop where
  mono : Mono (arrow x)
  finite : LCFinite (cokernel (arrow x)).src
  length : (cokernel (arrow x)).src.entropy.toReal = W.dim * mahler p
  primary (r : Nat.Primes) : ((cokernel (arrow x)).completion r).entropy.toReal =
    W.dim * tax (LP.content p) r
  primitive : LP.content p = 1 → Hidden x (W.dim * mahler p)

theorem Desk.measured (D : Desk W.A d) (hd : D.Healthy) (p) (hp : p ≠ 0) :
    Measured (D.eval p) p :=
  let h := D.mahlerBills hd p hp
  ⟨h.mono, h.profile.finite, h.profile.val_total, h.profile.val_part,
    fun hc => h.hidden (by intro r; rw [hc, tax_one, mul_zero])⟩

theorem mahler_length (R : Realization) (f : Fin d ↪ ℝ) (p : LP d) (hp : p ≠ 0) :
    Measured ((fleet R f).eval p) p :=
  (fleet R f).measured (fleet_healthy R f) p hp

namespace MonoBox

variable {R : Realization} {D : R.Rect}

theorem mahler_length (b : MonoBox R D) (p : LP 1) (hp : p ≠ 0) :
    Measured (b.axis.desk.eval p) p :=
  b.axis.desk.measured (fun _ => b.healthy) p hp

/-- Support on the same axis, as a corner in W via splitting paths.
E.g. `s := b.inset` with `b.onTrack`. -/
theorem mahler_supported (b : MonoBox R D) {s : Inset (R.V D) R.W}
    (hs : s.OnTrack {b.i}) (p : LP 1) :
    s.put (b.axis.desk.eval p) ∈ edge (hatch R .base {b.i}) :=
  hs.put_edge _ (b.axis.desk.eval_mem (fun _ => le_rfl) p)

theorem bill_shift (b : MonoBox R D) (a : ℕ) (ha : 2 ≤ a) :
    Bill ((a : (R.V D).A) - b.wheel.turn.val) ((R.V D).dim * Real.log a)
      (fun _ => 0) := by
  have h := b.axis.desk.mahlerBills (fun _ => b.healthy)
    ((a : LP 1) - (LP.X (0 : Fin 1) : LP 1)) (by rw [Ne, ← LP.content_eq_zero, LP.near]; exact one_ne_zero)
  rw [map_sub, map_natCast, Desk.eval_X, mahler_near a ha, LP.near] at h
  simp only [tax_one, mul_zero] at h
  exact h

end MonoBox


variable (R : Realization) (i : ℝ)

theorem spill (a : ℕ) (ha : 2 ≤ a) (ρ : ℝ) (hp : 0 < ρ) (hl : ρ ≤ 1) :
    Nonempty (Spill (hatch R .base {i}) a ρ) := by
  obtain ⟨D,b,rfl,rfl⟩ := MonoBox.at_width R i hp hl
  exact b.spill a ha rfl (b.bill_shift a ha)

theorem chase {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ t : Chase (hatch R .base {i}) c, (run t.limit - 𝟙 _).rank < ε :=
  Chase.of_spill (spill R i) hc he

theorem invisible (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ x : R.A, (run x - 𝟙 _).rank < ε ∧ Hidden x c ∧
      ∃ f : ℕ → R.A, (∀ j, f j ∈ hatch R .base {i}) ∧
        (∀ j, Change (hatch R .base {i}) (f j)) ∧
        Tendsto (fun j => (run (f j) - run x).rank) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := chase R i hc he
  exact ⟨_,ht,t.bill.hidden (fun _ => rfl),_,t.mem,t.change,t.conv.rank⟩

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
