module
import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost

/-!
# Elementary dimension and cost estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Ad BSD.H.Row Mat Filter
open scoped Classical

variable {A B C D : Slot}

namespace BSD.H.Row.Mat

variable {f : Op A B}

theorem Surj.card (h : f.Surj) (i) : A.card i ≤ B.card i := by
  obtain ⟨r, hr⟩ := h
  have hi : f i * r i = 1 := congrFun hr i
  simpa [hi, Shape.card] using (Matrix.rank_mul_le_left (f i) (r i)).trans
    (Matrix.rank_le_card_width _)

theorem Inj.card (h : f.Inj) (i) : B.card i ≤ A.card i := h.adj.card i

theorem Surj.dim (h : f.Surj) : A.dim ≤ B.dim := fun i => Nat.cast_le.mpr (h.card i)

theorem Inj.dim (h : f.Inj) : B.dim ≤ A.dim := h.adj.dim

theorem norm_le_of_iso (h : f.adj ◆ f = 1) (i) : (f i).opNorm ≤ 1 := by
  have hi := Matrix.l2_opNorm_conjTranspose_mul_self (f i)
  have hh : (f i).conjTranspose * f i = 1 := congrFun h i
  rw [hh, ← Matrix.opNorm_eq_norm, ← Matrix.opNorm_eq_norm] at hi
  have hone := Matrix.opNorm_one_le (n:=B i)
  nlinarith

end BSD.H.Row.Mat

namespace BSD.Ad

namespace BasisChange

variable (u : BasisChange A B)
include u

theorem card : A.card = B.card := funext fun i => (u.surj.card i).antisymm (u.inj.card i)
theorem dim : A.dim = B.dim := u.surj.dim.antisymm u.inj.dim

theorem live [Live A] : Live B := by
  rw [live_iff, ← u.card]; exact Live.pos

theorem own [Live A] [Live B] : A.own = B.own := Gauge.ext u.dim

end BasisChange

namespace Place

variable {p : Place} {s : ℝ} {a : Gauge}

theorem Fits.inj (h : p.Fits a A) {f : Op A B} (hf : f.Inj) : p.Fits a B := h.smaller hf.dim

theorem Fits.surj (h : p.Fits a A) {f : Op B A} (hf : f.Surj) : p.Fits a B := h.smaller hf.dim

theorem Fits.change (h : p.Fits a A) (u : BasisChange B A) : p.Fits a B := h.surj u.surj

theorem Peers.change [Live A] [Live B] (u : BasisChange A B) : p.Peers A B :=
  ⟨(p.fits_own _).change u, (p.fits_own _).change u.symm⟩

namespace Cost

variable {f : Op A B}

theorem of_bound (c : ℝ) (h : ∀ᶠ i in p.u, (f i).opNorm ≤ c) : p.Cost f 0 :=
  (Pays.const c).smaller h

theorem iso (h : f.adj ◆ f = 1) : p.Cost f 0 :=
  of_bound 1 (Eventually.of_forall (Mat.norm_le_of_iso h))

theorem unitary {u : BasisChange A B} (h : u.Unitary) : p.Cost u.mat 0 :=
  iso (by rw [h.adj_mat, u.im])

theorem perm (s : Reindex B A) : p.Cost (s.mat ℂ) 0 := unitary (.perm s)

theorem inl : p.Cost (inl A B ℂ) 0 := iso (by simp)
theorem inr : p.Cost (inr A B ℂ) 0 := iso (by simp)
theorem fst : p.Cost (fst A B ℂ) 0 := inl.tr
theorem snd : p.Cost (snd A B ℂ) 0 := inr.tr

theorem rows (hf : p.Cost f s) {g : Op C B} (hg : p.Cost g s) : p.Cost (f.rows g) s := by
  rw [rows_eq]
  simpa using ((inl (B:=C)).mm hf).add (inr.mm hg)

theorem cols (hf : p.Cost f s) {g : Op A C} (hg : p.Cost g s) : p.Cost (f.cols g) s :=
  (hf.tr.rows hg.tr).tr

theorem bidi (hf : p.Cost f s) {g : Op C D} (hg : p.Cost g s) : p.Cost (f.bidi g) s :=
  (hf.cols .zero).rows (.cols .zero hg)

theorem coin_iff {t} : p.Cost (p.coin t • f) s ↔ p.Cost f (s-t) := by
  constructor
  · intro h
    simpa [smul_smul, ← coin_add, sub_eq_neg_add] using h.smul (Pays.coin (s:= -t))
  · intro h
    simpa using h.smul (Pays.coin (s:=t))

end Cost

namespace Tame

variable {f : Op A B}

theorem inl : p.Tame (inl A B ℂ) := Cost.inl.tame
theorem inr : p.Tame (inr A B ℂ) := Cost.inr.tame
theorem fst : p.Tame (fst A B ℂ) := Cost.fst.tame
theorem snd : p.Tame (snd A B ℂ) := Cost.snd.tame

theorem rows (hf : p.Tame f) {g : Op C B} (hg : p.Tame g) : p.Tame (f.rows g) := by
  rw [rows_eq]
  exact (inl.mm hf).add (inr.mm hg)

theorem cols (hf : p.Tame f) {g : Op A C} (hg : p.Tame g) : p.Tame (f.cols g) :=
  (hf.tr.rows hg.tr).tr

theorem bidi (hf : p.Tame f) {g : Op C D} (hg : p.Tame g) : p.Tame (f.bidi g) :=
  (hf.cols .zero).rows (.cols .zero hg)

end Tame

section
variable [Live A] [Live B] [Live C] [Live D]

theorem ratio_change (u : BasisChange A B) : p.ratio A B = 1 := by rw [ratio, ← u.own, mass_own]

theorem ratio_add (h : p.Peers A C) (k : p.Peers B C) :
    p.ratio (A + B) C = p.ratio A C + p.ratio B C := h.fits.mass_add k.fits

namespace Peers

theorem ratio_mul (h : p.Peers A B) (k : p.Peers C D) :
    p.ratio (A * C) (B * D) = p.ratio A B * p.ratio C D := by
  refine tendsto_nhds_unique ((h.mul k).tendsto) ?_
  exact (h.tendsto.mul k.tendsto).congr (fun i => by simp [div_mul_div_comm])

theorem ratio_mul_right (h : p.Peers A B) (C : Slot) [Live C] :
    p.ratio (A * C) (B * C) = p.ratio A B := by rw [h.ratio_mul .refl, ratio_self, mul_one]

theorem ratio_mul_left (h : p.Peers A B) (C : Slot) [Live C] :
    p.ratio (C * A) (C * B) = p.ratio A B := by rw [refl.ratio_mul h, ratio_self, one_mul]

theorem ratio_inv (h : p.Peers A B) : p.ratio A B * p.ratio B A = 1 := by
  rw [h.mul_ratio h.symm, ratio_self]

end Peers
end

end Place
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
