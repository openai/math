module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Pour
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
import OAI.NumberTheory.Langlands.BlochKato.TP.Creek
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scion

/-!
# Building the braid

* Transfer Scions to the new pigment.
* Use comparison on powers to obtain comparison coverage,
  hence pro lattices.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K} {p : D.Pigment}
variable {sm : ∀ d, (D.piano d).Banks}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem vol_nn (D : Cadre K) (d : ℕ →₀ Pole K) : 0 ≤ boxVol D.b d :=
  finprod_nonneg fun i => div_nonneg (le_max_right ..) (D.pos i).le

namespace Ibex

variable (h : D.Ibex p sm) (a : D.Equipped R)
include h a

public theorem creek : D.Creek p := by
  obtain ⟨i, -, hi⟩ := h.ink
  exact fun d => (hi d).1.creek (Vertical.tuned_tower d a.vertical) (fun _ _ => (a.rect _).stone d)

private theorem transfer (s : D.Scions p sm) : D.Scions (D.weave p) sm := by
  obtain ⟨i, -, hi⟩ := h.ink
  obtain ⟨c, c2, t⟩ := s
  refine ⟨c + 1, by omega, ?_⟩
  intro z hz n _ hn
  obtain ⟨b⟩ := t z hz n hn
  refine ⟨⟨b.beta, b.basis, b.red, b.wider, ?_⟩⟩
  intro d hd m _ H r hH hr x y hx hy
  let L := (H * n) ^ c * r
  have H0 : 0 ≤ H := by linarith
  have base : 2 ≤ H * n :=
    hH.trans (le_mul_of_one_le_right H0 (by exact_mod_cast NeZero.pos n))
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hr
  have old : D.E.Force (c * boxVol D.b d / H) (fun g =>
      g • b.beta d m (x, y) ∈ (D.tower d).shore (p.banks d) m (2 * L)) := by
    apply ((h.creek a) d).enters hL
    intro k _ u
    rw [← h.exact_sm d u hr] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact (b.force hd k hH hr x y hx hy).imp fun g hg => ⟨_, hg, by
      rw [D.E.equivar_linearMap _ g _, b.red hd]⟩
  refine (old.mono ?_).imp ?_
  · have := vol_nn D d
    gcongr
    exact Nat.le_succ c
  · intro g hg
    change _ ∈ (D.weave p).banks d m _
    rw [D.weave_banks]
    refine (hi d).1.shore_mono m (by linarith) ?_ hg
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right base (zero_le_one.trans hL)

omit a [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem exact_s (d) (m) [NeZero m] {r} (hr : 1 ≤ r) :
    sm d m r = (D.piano d).shore (sm d) m r := by
  refine Set.Subset.antisymm (fun x hx => ?_) ((D.piano d).shore_le _ _ _)
  obtain ⟨y, e, hy⟩ := (D.piano d).ascend (fun n _ => sm d n r)
    (fun v => h.exact_sm d v hr) hx
  exact ⟨y, hy, e⟩

private theorem pours (s : D.Scions (D.weave p) sm) :
    ∃ i c, ∀ d,
      (D.tower d).Pour (p.banks d) i c (boxVol D.b d) ∧
      (D.piano d).Pour (sm d) i c (boxVol D.b d) := by
  obtain ⟨i, i2, hi⟩ := h.ink
  obtain ⟨c, -, t⟩ := s
  refine ⟨i, c, fun d => ?_⟩
  have nn := vol_nn D d
  have fin (U) : D.E.length (D.X U d) ≠ ⊤ :=
    ((a.rect U).length d).trans_ne ENNReal.ofReal_ne_top
  constructor
  · refine ⟨Vertical.tuned_tower d a.vertical, (hi d).1, i2,
      fun _ _ => (a.rect _).stone d, fun _ _ => fin _, nn, ?_⟩
    intro m _ n k hn hm H hH x
    obtain ⟨z, hz, hz'⟩ := a.rendered.one.exists_notMem_finset d.support
    have off : d z = 0 := Finsupp.notMem_support_iff.mp hz'
    have : NeZero n := ⟨by omega⟩
    obtain ⟨b⟩ := t z hz n hn
    have surj : Function.Surjective (b.beta d m) := by
      subst m
      exact (b.basis_powers a.vertical off k).2
    obtain ⟨⟨x, y⟩, rfl⟩ := surj x
    have all_mem (z) : z ∈ sm d m m := by rw [h.all_sm]; trivial
    rw [← D.weave_banks]
    exact b.force off m hH (by exact_mod_cast NeZero.pos m) x y (all_mem _) (all_mem _)
  · refine ⟨Vertical.tuned_piano d a.vertical, (hi d).2, i2,
      fun _ _ => (a.rect _).stone d, fun _ _ => fin _, nn, ?_⟩
    intro m _ n k hn _ H hH x
    have H0 : 0 ≤ H := by linarith
    refine (Point.Force.zero ?_).mono (by positivity)
    intro g
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    apply (hi d).2.shore_mono m m1
    · apply le_mul_of_one_le_left (zero_le_one.trans m1)
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
        (by exact_mod_cast show 1 ≤ n by omega))
    · rw [← h.exact_s d m m1, h.all_sm]; trivial

public theorem braid (oil : D.Oiled (sm 0)) (s : D.Scions p sm) :
    ∃ B : Braid D (D.weave p), B.sm = sm ∧ D.Scions (D.weave p) sm ∧
      ∃ i c, ∀ d, (D.tower d).Pour (p.banks d) i c (boxVol D.b d) := by
  have t := h.transfer a s
  obtain ⟨i, c, u⟩ := h.pours a t
  let C := max i (2 * c)
  have hi : i ≤ C := le_max_left ..
  have hc : 2 * c ≤ C := le_max_right ..
  choose bass bo bc bv using fun d => (u d).1.brim hi hc ((D.weave p).banks d)
    (fun m _ r _ => by rw [D.weave_banks])
  choose alto ao ac av using fun d => (u d).2.brim hi hc (sm d) (h.exact_s d)
  exact ⟨⟨C, sm, oil, bass, alto, bo, ao, bc, bv, ac, av⟩, rfl, t,
    i, c, fun d => (u d).1⟩

end Ibex

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
