module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Pencil
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Čech boundary comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

private theorem switch {D : Ac} {X : ℝ → D}
    (p q : ∀ v w, Mor (X v) (X w))
    (hp : ∀ {u v w}, u ≤ v → v ≤ w → p u v ≫ₐ p v w = p u w)
    (hq : ∀ {u v w}, u ≤ v → v ≤ w → q u v ≫ₐ q v w = q u w)
    (h : ∀ {u v w z}, u ≤ v → u ≤ w → u+z=v+w →
      p u v ≫ₐ q v z = q u w ≫ₐ p w z)
    (w) {u v} (hu : 0 ≤ u) (hv : u ≤ v) :
    bip.desc (q (w+u) (w+2*u)) (-p (w+u) (w+2*u)) ≫ₐ p _ (w+u+v) ≫ₐ q _ (w+2*v) =
      bip.map (p _ (w+v)) (q _ (w+v)) ≫ₐ
      bip.desc (q _ (w+2*v)) (-p _ (w+2*v)) := by
  have h₁ : w+u ≤ w+v := by linarith
  have h₂ : w+u ≤ w+2*u := by linarith
  apply bip.ext_out <;> simp
  · rw [← Mor.seq_assoc, ← h h₁ h₂ (by ring), Mor.seq_assoc, hq] <;> linarith
  · rw [← Mor.seq_assoc,hp,h (by linarith) h₁ (by ring)] <;> linarith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}


variable {p q : Nat.Primes}

theorem Good.rad0_switch (hc : c.Good Set.univ)
    (p q : Nat.Primes) (X w) {u v} (hu : 0 ≤ u) (hv : u ≤ v) :
    let P a b := (c.rad0 p a b).app X
    let Q a b := (c.rad0 q a b).app X
    bip.desc (Q (w+u) (w+2*u)) (-P (w+u) (w+2*u)) ≫ₐ P _ (w+u+v) ≫ₐ Q _ (w+2*v) =
      bip.map (P _ (w+v)) (Q _ (w+v)) ≫ₐ
      bip.desc (Q _ (w+2*v)) (-P _ (w+2*v)) :=
  switch _ _ (fun a b => hc.rad0_trans trivial a b X)
    (fun a b => hc.rad0_trans trivial a b X)
    (fun a b d => hc.rad0_comm trivial trivial a b d X) w hu hv

namespace Koszul

variable (h : c.Koszul p q)

omit [Abel V] in
theorem boundary_natural (w) {X Y} (f : Mor X Y) {u} (hu : 0 ≤ u) :
    (c.H0 (w+2*u)).map f ≫ₐ boundary h w Y hu =
      boundary h w X hu ≫ₐ (c.H1 w).map f := by
  symm
  refine δ_natural _ _ ((c.Γ w).map f)
    (bip.map ((c.Γ (w+u)).map f) ((c.Γ (w+u)).map f))
    ((c.Γ (w+2*u)).map f) ?_ ?_
  · apply bip.ext_in <;> simp [AT.natural]
  · apply bip.ext_out <;> simp [AT.natural]


theorem boundary_trans (hc : c.Good Set.univ)
    (w X) {u v} (hu : 0 ≤ u) (hv : u ≤ v) :
    (c.rad0 p (w+2*u) (w+u+v)).app X ≫ₐ
      (c.rad0 q (w+u+v) (w+2*v)).app X ≫ₐ boundary h w X (hu.trans hv) =
        boundary h w X hu := by
  have he : coker.map (aid (c.Γ w X)) = aid (c.H1 w X) := coker.map_aid _
  rw [← Mor.seq_aid (boundary h w X hu), ← he]
  rw [← Mor.seq_assoc]
  simp only [Cohom.rad0,AT.post_app,← ker.map_seq]
  symm
  refine δ_natural _ _ _ (bip.map ((c.rad p (w+u) (w+v)).app X)
    ((c.rad q (w+u) (w+v)).app X)) _ ?_ ?_
  · have h₁ : w ≤ w+u := by linarith
    have h₂ : w+u ≤ w+v := by linarith
    apply bip.ext_in <;> simp
    all_goals exact hc.rad_trans trivial h₁ h₂ X
  · exact switch (fun a b => (c.rad p a b).app X) (fun a b => (c.rad q a b).app X)
      (fun a b => hc.rad_trans trivial a b X) (fun a b => hc.rad_trans trivial a b X)
      (fun a b d => hc.rad_comm trivial trivial a b d X) w hu hv


omit [Abel V] in
theorem boundary_exact (w X) {u} (hu : 0 ≤ u) :
    ExactA (bip.desc ((c.rad0 q (w+u) _).app X) (-((c.rad0 p (w+u) _).app X)))
      (boundary h w X hu) := by
  have hu' : w ≤ w+u := le_add_of_nonneg_right hu
  have he := ker_map_δ (h (z := w+2*u) hu' hu' (by ring) X)
  refine he.of_iso (ker.bipIso _ _) (.refl _) (.refl _) ?_ ?_
  · simp only [Cohom.rad0,AT.post_app, ← ker.map_neg, ← ker.bipIso_desc]
    simp
  · exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm

omit [Abel V] in
theorem boundary_bound (w X) {u} (hu : 0 ≤ u) :
    length H (boundary h w X hu).range.quot ≤
      length H (c.H1 (w+u) X) + length H (c.H1 (w+u) X) := by
  have hu' : w ≤ w+u := le_add_of_nonneg_right hu
  have he := δ_coker_map (h (z := w+2*u) hu' hu' (by ring) X)
  unfold boundary
  rw [he.range, ← Length.rk_eq_quot_ker]
  apply ((length H).rk_le_tgt _).trans
  rw [(length H).iso (coker.bipIso _ _),Length.bip]
  exact le_rfl

end Koszul
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
