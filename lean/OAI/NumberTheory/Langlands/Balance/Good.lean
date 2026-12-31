module

public import OAI.NumberTheory.Langlands.Balance.Transform

/-!
## Eventual balance property for representations, and its functoriality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {G : Type*} [Group G] {m n k : Type}
  [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]

def conj (f : G →* GLm n) (p : GLm n) : G →* GLm n :=
  (MulAut.conj p).toMonoidHom.comp f

theorem conj_apply (f : G →* GLm n) (p) (g) :
    conj f p g = p * f g * p⁻¹ := rfl

/-- Conjugate to balanced, for any sufficiently large sample. -/
def Good (f : G →* GLm n) : Prop :=
  ∃ l : List G, ∀ L : List G, l ⊆ L → ∃ p, T (conj f p) L 1 = 1

theorem Good.conjugate {f h : G →* GLm n} (hf : Good f) (p)
    (e : conj h p = f) : Good h := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l, fun L le => ?_⟩
  obtain ⟨q, hq⟩ := hl L le
  have : conj h (q * p) = conj f q := by
    rw [← e]
    exact MonoidHom.ext fun g => by
      simp only [conj_apply, _root_.mul_inv_rev, _root_.mul_assoc]
  exact ⟨q * p, by rw [this]; exact hq⟩

variable (r : GLm m × GLm n →* GLm k)

private def along (A : PD m) (B : PD n) : PD k :=
  PD.pull 1 (r (A.sqrt.u, B.sqrt.u))

variable (hr : ∀ x, r (star x) = star (r x))

include hr

private theorem along_u (A B) : (along r A B).u = r (A.u, B.u) := by
  rw [along, PD.u_pull, PD.u_one, mul_one, ← hr, ← map_mul]
  apply congrArg r
  exact Prod.ext
    (show star A.sqrt.u * A.sqrt.u = A.u by rw [PD.star_u, PD.sqrt_sq])
    (show star B.sqrt.u * B.sqrt.u = B.u by rw [PD.star_u, PD.sqrt_sq])

private theorem along_one : along r 1 1 = 1 := by
  apply PD.injective_u
  rw [along_u r hr, PD.u_one, PD.u_one, PD.u_one]
  exact map_one r

private theorem pull (A B) (p q) :
    (along r A B).pull (r (p, q)) = along r (A.pull p) (B.pull q) := by
  apply PD.injective_u
  simp only [along_u r hr, PD.u_pull, ← hr, ← map_mul]
  rfl

private theorem gm (A B C D) :
    (along r A B).gm (along r C D) = along r (A.gm C) (B.gm D) := by
  apply PD.gm_unique
  simp only [along_u r hr, ← map_inv, ← map_mul]
  exact congrArg r (Prod.ext (PD.gm_eq ..) (PD.gm_eq ..))

theorem map_bal {f : G →* GLm m} {h : G →* GLm n} {l}
    (hf : T f l 1 = 1) (hh : T h l 1 = 1) :
    T (r.comp (f.prod h)) l 1 = 1 := by
  have t (L) : T (r.comp (f.prod h)) L 1 = along r (T f L 1) (T h L 1) := by
    induction L with
    | nil => exact (along_one r hr).symm
    | cons g L ih =>
      have e : pair (r.comp (f.prod h)) g 1 = along r (pair f g 1) (pair h g 1) := by
        rw [← along_one r hr, pair, pair, pair]
        rw [show (r.comp (f.prod h)) g = r (f g, h g) from rfl, ← map_inv,
          show (f g, h g)⁻¹ = ((f g)⁻¹, (h g)⁻¹) from rfl, pull r hr, pull r hr, gm r hr]
      rw [T, T, T, ih, e, gm r hr]
  rw [t, hf, hh, along_one r hr]

theorem Good.map₂ {f : G →* GLm m} {h : G →* GLm n} (hf : Good f) (hh : Good h) :
    Good (r.comp (f.prod h)) := by
  obtain ⟨lf, pf⟩ := hf
  obtain ⟨lh, ph⟩ := hh
  refine ⟨lf ++ lh, fun L hL => ?_⟩
  obtain ⟨p, hp⟩ := pf L (fun _ e => hL (List.mem_append_left _ e))
  obtain ⟨q, hq⟩ := ph L (fun _ e => hL (List.mem_append_right _ e))
  have e : conj (r.comp (f.prod h)) (r (p, q)) = r.comp ((conj f p).prod (conj h q)) := by
    refine MonoidHom.ext fun x => ?_
    rw [conj_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]; rfl
  exact ⟨r (p, q), by rw [e]; exact map_bal r hr hp hq⟩

omit hr

theorem map_bal₁ (r : GLm n →* GLm k) (hr : ∀ x, r (star x) = star (r x))
    {f : G →* GLm n} {l} (hf : T f l 1 = 1) : T (r.comp f) l 1 = 1 :=
  map_bal (r.comp (MonoidHom.fst _ (GLm n))) (fun x => hr x.1) hf hf

theorem Good.map (r : GLm n →* GLm k) (hr : ∀ x, r (star x) = star (r x))
    {f : G →* GLm n} (hf : Good f) : Good (r.comp f) :=
  Good.map₂ (r.comp (MonoidHom.fst _ (GLm n))) (fun x => hr x.1) hf hf

end OAI.NumberTheory.Langlands.Balance
