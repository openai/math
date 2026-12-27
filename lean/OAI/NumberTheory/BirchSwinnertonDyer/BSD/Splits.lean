module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.API

/-!
# Coordinate splittings

Extension and kernel choice for injective/surjective rows; basis changes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Ad BSD.H.Row Mat
open scoped Classical

variable {A B C D : Slot}

namespace BSD.Ad

/-- A short exact sequence. -/
@[expose] def Splits (f : Op B A) (g : Op C B) : Prop :=
  ∃ u : BasisChange B (A + C), f = u.mat ◆ inl A C ℂ ∧ g = snd A C ℂ ◆ u.inv

namespace Splits

variable {f : Op B A} {g : Op C B}

theorem inj (h : Splits f g) : f.Inj := by
  obtain ⟨u, rfl, -⟩ := h
  exact u.inj.mm inj_inl

theorem surj (h : Splits f g) : g.Surj := by
  obtain ⟨u, -, rfl⟩ := h
  exact surj_snd.mm u.symm.surj

theorem zero (h : Splits f g) : g ◆ f = 0 := by
  obtain ⟨u, rfl, rfl⟩ := h
  simp

theorem card (h : Splits f g) : B.card = (A + C).card := h.choose.card

theorem resolve (h : Splits f g) : ∃ p i,
    p ◆ f = 1 ∧ g ◆ i = 1 ∧ p ◆ i = 0 ∧ f ◆ p + i ◆ g = 1 := by
  obtain ⟨u, rfl, rfl⟩ := h
  refine ⟨fst A C ℂ ◆ u.inv, u.mat ◆ inr A C ℂ, by simp, by simp, by simp, ?_⟩
  simp only [mm_assoc]
  rw [← mm_add, ← mm_assoc (inl A C ℂ), ← mm_assoc (inr A C ℂ), ← add_mm, sum_proj]
  simp

theorem of_resolve (p : Op A B) (i : Op B C)
    (pf : p ◆ f = 1) (gi : g ◆ i = 1) (gf : g ◆ f = 0) (pi : p ◆ i = 0)
    (eq : f ◆ p + i ◆ g = 1) : Splits f g := by
  have h : p.rows g ◆ f.cols i = 1 := by
    apply ext_rows <;> apply ext_cols <;> simp [pf, gi, gf, pi]
  exact ⟨⟨_, _, by simpa, h⟩, (cols_inl ..).symm, (snd_rows ..).symm⟩

theorem inl_snd : Splits (inl A B ℂ) (snd A B ℂ) := ⟨.refl _, by simp, by simp⟩

theorem adj (h : Splits f g) : Splits g.adj f.adj := by
  obtain ⟨p, i, pf, gi, pi, e⟩ := h.resolve
  apply of_resolve i.adj p.adj
  · rw [← adj_mm, gi, adj_one]
  · rw [← adj_mm, pf, adj_one]
  · rw [← adj_mm, h.zero, adj_zero]
  · rw [← adj_mm, pi, adj_zero]
  · rw [add_comm, ← adj_mm, ← adj_mm, ← adj_add, e, adj_one]

theorem inr_fst : Splits (inr A B ℂ) (fst A B ℂ) := by
  simpa using (inl_snd (A:=A) (B:=B)).adj

theorem kron_right (h : Splits f g) (D : Slot) :
    Splits (f ⍟ (1 : Op D D)) (g ⍟ (1 : Op D D)) := by
  obtain ⟨p, i, pf, gi, pi, e⟩ := h.resolve
  apply of_resolve (p ⍟ 1) (i ⍟ 1) <;> simp [kron_mm, pf, gi, pi, h.zero, ← add_kron, e]

theorem kron_left (h : Splits f g) (D : Slot) :
    Splits ((1 : Op D D) ⍟ f) ((1 : Op D D) ⍟ g) := by
  obtain ⟨p, i, pf, gi, pi, e⟩ := h.resolve
  apply of_resolve (1 ⍟ p) (1 ⍟ i) <;> simp [kron_mm, pf, gi, pi, h.zero, ← kron_add, e]

theorem lift (h : Splits f g) {x : Op B D} (hx : g ◆ x = 0) :
    ∃ y, f ◆ y = x := by
  obtain ⟨p, i, -, -, -, e⟩ := h.resolve
  exact ⟨p ◆ x, by simpa [hx] using congrArg (· ◆ x) e⟩

theorem descend (h : Splits f g) {x : Op D B} (hx : x ◆ f = 0) :
    ∃ y, y ◆ g = x := by
  obtain ⟨p, i, -, -, -, e⟩ := h.resolve
  exact ⟨x ◆ i, by simpa [-mm_assoc, ← mm_assoc, hx] using congrArg (x ◆ ·) e⟩

end Splits

namespace BasisChange

theorem of_square_right_inv {f g : Op A A} (h : f ◆ g = 1) : g ◆ f = 1 :=
  funext fun i => mul_eq_one_comm.mp (show f i * g i = 1 from congrFun h i)

theorem unitary_of_gram {f g : Op B A} (h : f.adj ◆ f = g.adj ◆ g) :
    ∃ u : BasisChange B B, u.Unitary ∧ u.mat ◆ f = g := by
  choose v hv he using fun i => Matrix.unitary_mul_of_gram (A:=f i) (B:=g i) (congrFun h i)
  have e : Mat.adj (v : Op B B) ◆ v = 1 := funext hv
  exact ⟨⟨v, _, of_square_right_inv e, e⟩, rfl, funext he⟩

theorem complete_iso {f : Op B A} (h : f.adj ◆ f = 1)
    (hc : B.card = (A + C).card) :
    ∃ u : BasisChange B (A + C), u.Unitary ∧ u.mat ◆ inl A C ℂ = f := by
  obtain ⟨r⟩ := Reindex.of_card_eq (congrFun hc.symm)
  have he : (r.mat ℂ ◆ inl A C ℂ).adj ◆ (r.mat ℂ ◆ inl A C ℂ) = f.adj ◆ f := by
    rw [h]; simp
  obtain ⟨v, hv, e⟩ := unitary_of_gram he
  exact ⟨v.mul (.perm r), hv.mul (.perm _), by simpa⟩

end BasisChange
end BSD.Ad

namespace BSD.H.Row.Mat

theorem surj_iff {f : Op A B} :
    f.Surj ↔ ∀ i, ∃ g : Matrix (B i) (A i) ℂ, f i * g = 1 := by
  constructor
  · rintro ⟨g, h⟩ i; exact ⟨g i, congrFun h i⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩

theorem Surj.rdet_pos {f : Op A B} (h : f.Surj) (i) : 0 < (f i).rdet :=
  (Matrix.rdet_pos_iff _).mpr ((surj_iff.mp h) i)

theorem Surj.coiso {f : Op A B} (h : f.Surj) :
    ∃ (u : BasisChange A A) (k : Op A B), k ◆ k.adj = 1 ∧ u.mat ◆ k = f := by
  let s i := (Matrix.exists_rowSVD_of_rdet_pos (h.rdet_pos i)).some
  let k : Op A B := fun i => (s i).V
  let m : Op A A := fun i => (s i).U * Matrix.diagonal (fun a => ((s i).s a : ℂ))
  have he : m ◆ k = f := funext fun i => (s i).eqn
  obtain ⟨r, hr⟩ := h
  have q : m ◆ k ◆ r = 1 := by rw [← mm_assoc, he, hr]
  exact ⟨⟨_, _, q, BasisChange.of_square_right_inv q⟩, k, funext fun i => (s i).coiso, he⟩

theorem Inj.iso {f : Op B A} (h : f.Inj) :
    ∃ (u : BasisChange A A) (k : Op B A), k.adj ◆ k = 1 ∧ k ◆ u.mat = f := by
  obtain ⟨u, k, hk, e⟩ := h.adj.coiso
  exact ⟨u.adj, k.adj, by simpa, by rw [BasisChange.adj_mat, ← adj_mm, e, adj_adj]⟩

theorem Inj.exists_card {f : Op B A} (h : f.Inj) :
    ∃ C, B.card = (A + C).card := by
  exact ⟨⟨fun i => Fin (B.card i - A.card i)⟩, by
    funext i
    rw [Shape.card_add]
    change B.card i = A.card i + Fintype.card (Fin _)
    rw [Fintype.card_fin]
    exact (Nat.add_sub_of_le (h.card i)).symm⟩

theorem Inj.complete {f : Op B A} (h : f.Inj) (hc : B.card = (A + C).card) :
    ∃ u : BasisChange B (A + C), u.mat ◆ inl A C ℂ = f := by
  obtain ⟨u, k, hk, e⟩ := h.iso
  obtain ⟨v, -, hv⟩ := BasisChange.complete_iso hk hc
  exact ⟨v.mul (u.bidi (.refl C)), by rw [BasisChange.mul_mat, BasisChange.bidi_mat,
    mm_assoc, bidi_inl, ← mm_assoc, hv, e]⟩

theorem Inj.splits {f : Op B A} (h : f.Inj) : ∃ (C : Slot) (g : Op C B), Splits f g := by
  obtain ⟨C, hc⟩ := h.exists_card
  obtain ⟨u, e⟩ := h.complete hc
  exact ⟨C, _, u, e.symm, rfl⟩

theorem Surj.splits {g : Op C B} (h : g.Surj) : ∃ (A : Slot) (f : Op B A), Splits f g := by
  obtain ⟨A, f, hf⟩ := h.adj.splits
  exact ⟨A, f.adj, by simpa using hf.adj⟩

end BSD.H.Row.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
