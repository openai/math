module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rebate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Firing

/-!
# Comparison tests

Diagonal-disc tests (J on z, I on x) far from prescribed obstacles,
with |J| exact tiny m and both probing the same y penalty.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

structure Gleam (p : Seam K) (e m : ℝ) (F : Profile K) (A S J I : Pole K) : Prop where
  tests : ∃ j i, 0 ≤ j ∧ 0 ≤ i ∧ SumRect F j i ∧ J = Pole.anchor j ∧ I = Pole.anchor i
  apartJ : Apart J A
  apartI : Apart I A
  width : mass J = m
  common : ∃ y, p.Grip I y ∧ p.Grip J y ∧ mass y = p.flip.mass - e ∧ Apart y S

abbrev Dazzle (p : Seam K) (e m : ℝ) (F : Profile K) (A S : Pole K) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ (n : ℕ) (i : Fin n → Pole K), mass (∑ k, i k) = r ∧ Loose i ∧
    ∀ k, ∃ j, Gleam p e m F A S j (i k)

variable [T2Space K] [HaveEdgeGeometry]
variable {p : Seam K} {e m : ℝ} {F : Profile K} {A S : Pole K}

omit [T2Space K] [HaveEdgeGeometry] in
private theorem narrower {U V : Set (TimeGroup K)} {h d : ℝ} {z X}
    (hx : Nip (U ∩ V) (min h d) z X) :
    Nip U h z X ∧ Nip V d z X :=
  ⟨⟨hx.nn, fun x => (hx.le x).trans (min_le_left _ _), fun x p => (hx.near x p).1⟩,
    ⟨hx.nn, fun x => (hx.le x).trans (min_le_right _ _), fun x p => (hx.near x p).2⟩⟩

theorem dazzle (b : Bite p (p.flip.mass - e))
    (g : Gentle F) (hm : 0 ≤ m) (lt : m < F.mass)
    (cap : ∀ x, F x ≤ b.h) (near : ∀ x, 0 < F x → x ∈ b.U)
    (ha : 0 ≤ A) (hs : 0 ≤ S) : Dazzle p e m F A S := by
  intro r hr
  obtain ⟨X,mx,w,eq⟩ := Mint.of_gentle g
  obtain ⟨V,nv,d,pd,J,mj,width,le,jaw⟩ := mx.jaw hm (.inr (w.symm ▸ lt))
  obtain ⟨c,hc⟩ := After.bound_right J
  obtain ⟨t,ht⟩ := after_apart ha
  obtain ⟨u,hu⟩ := after_apart hs
  let v := max t (max (t+c) (u+b.d))
  obtain ⟨n,I,total,disj,ok⟩ := needles (Filter.inter_mem b.nb nv) (lt_min b.pos pd) hr v
  refine ⟨n, fun k => Pole.anchor (I k), by simpa only [map_sum, mass_anchor],
    ⟨fun k => anchor_nn (ok k).2.2.choose_spec.1.nn, fun _ _ h => Apart.anchor (disj h)⟩,
    fun k => ?_⟩
  obtain ⟨_,late,z,nip,gt⟩ := ok k
  obtain ⟨nip1,nip2⟩ := narrower nip
  have nipJ : Nip b.U b.h z (J.right z) := by
    have l (x) : (J.right z) x ≤ F (x*z⁻¹) := (le _).trans_eq (eq _)
    exact ⟨(mj.right z).nn, fun x => (l x).trans (cap _),
      fun x h => near _ (h.trans_le (l x))⟩
  simp only [v, max_lt_iff] at gt
  exact ⟨_, ⟨_, _, nipJ.nn, nip.nn,
      fun x y p q => (jaw z _ nip2 x y p q).trans_eq (eq _), rfl, rfl⟩,
    ht _ nipJ.nn ((hc z).mono (by linarith [gt.2.1])),
    ht _ nip.nn (late.mono (le_max_left _ _)),
    by simpa [mass_anchor],
    _, b.grip nip1, b.grip nipJ, (mass_anchor _).trans (b.width z),
    hu _ (b.mint z).nn ((b.after z).mono (by linarith [gt.2.2]))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
