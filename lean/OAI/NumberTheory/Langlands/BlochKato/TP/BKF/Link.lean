module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.High

/-!
## Links

Describe a comparison matrix at a lower cutoff by requiring
its compatibility with *some* comparison at a higher cutoff.
Useful for uniqueness : even if no individual leg below the
lower cutoff is aligned, we can arrange a common leg strictly
below the higher cutoff, with separation on that leg.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

universe u
variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A]

lemma nil_of_assoc {x y : A} (hx : IsNilpotent x) (e : Associated x y) : IsNilpotent y :=
  let ⟨k, t⟩ := hx
  ⟨k, e.pow_pow.eq_zero_iff.mp t⟩

lemma sep_assoc {x y : A} (hx : Separated x) (e : Associated x y) : Separated y :=
  fun _ h => hx _ fun n => e.pow_pow.dvd.trans (h n)

lemma Surface.Germ.read_map {x : AinfC p →+* A} {P : S.O →+* A} {f} (hx : S.Germ f x P)
    {κ τ : Type*} (M : Matrix κ τ (AinfC p)) : (M.map (S.leg f)).map P = M.map x :=
  mmap_flat hx.on M

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}
variable {x y : AinfC p →+* A} {c d : A} {M N : Sq ι A}

def Pass (i j : Cut) (x y : AinfC p →+* A) (M N : Sq ι A) : Prop :=
  y (jump p i j) ^ s.n • ((F.up i j).map x * M) = x (jump p i j) ^ s.n • (N * (F.up i j).map y)

def Link (i j : Cut) (x y : AinfC p →+* A) (c : A) (M : Sq ι A) :=
  ∃ N, F.Seam j x y c N ∧ F.Pass i j x y M N

variable {F} {B : Type u} [CommRing B]

lemma Seam.map (h : F.Seam i x y c M) (l : A →+* B) : F.Seam i (l.comp x) (l.comp y) (l c) (M.map l) :=
  fun {_} _ q _ hf _ _ hx hy => h (q.comp l) hf hx hy

lemma Pass.map (h : F.Pass i j x y M N) (l : A →+* B) : F.Pass i j (l.comp x) (l.comp y) (M.map l) (N.map l) := by
  have := congrArg (fun X => Matrix.map X l) h
  simpa only [mmap_smul, Matrix.map_mul, map_pow] using! this

lemma Link.map (h : F.Link i j x y c M) (l : A →+* B) : F.Link i j (l.comp x) (l.comp y) (l c) (M.map l) :=
  h.elim fun _ g => ⟨_, g.1.map l, g.2.map l⟩

lemma Seam.smul (h : F.Seam i x y c M) (a : A) : F.Seam i x y (a * c) (a • M) := by
  intro J _ l f hf P Q hx hy
  rw [mmap_smul, Matrix.mul_smul, h l hf hx hy, map_mul, mul_smul]

lemma Pass.smul (h : F.Pass i j x y M N) (a : A) : F.Pass i j x y (a • M) (a • N) := by
  rw [Pass, Matrix.mul_smul, Matrix.smul_mul, smul_comm, h, smul_comm]

lemma Link.smul (h : F.Link i j x y c M) (a : A) : F.Link i j x y (a * c) (a • M) :=
  h.elim fun _ g => ⟨_, g.1.smul _, g.2.smul _⟩

lemma Pass.trans {k L} (D : S.Sees) (le : i ≤ j) (le' : j ≤ k)
    (h : F.Pass i j x y M N) (g : F.Pass j k x y N L) : F.Pass i k x y M L := by
  rw [Pass, ← jump_mul_jump _ le le', ← F.up_comp D le le', map_mul, map_mul, Matrix.map_mul, Matrix.map_mul,
    mul_pow, mul_pow, mul_smul, mul_smul, mul_assoc, smul_comm, ← Matrix.mul_smul, h, Matrix.mul_smul,
    ← mul_assoc, smul_comm, ← Matrix.smul_mul, g, Matrix.smul_mul, mul_assoc]

lemma read_at (F : Frame s) (D : S.Sees) (le : i ≤ j) (hf : ↑f < i) {P} (hx : S.Germ f x P) :
    (F.read f j).map P * (F.up i j).map x = x (jump p i j) ^ s.n • (F.read f i).map P := by
  rw [← hx.read_map, ← Matrix.map_mul, F.read_up D hf le, mmap_smul, map_pow, hx.on]

lemma Link.seam (D : S.Sees) (le : i ≤ j) (h : F.Link i j x y c M) :
    F.Seam i x y c M := by
  obtain ⟨N, g, pass⟩ := h
  intro J _ l f hf P Q hx hy
  have ux := (S.unit_jump le (.inr hf)).map P
  have uy := (S.unit_jump le (.inr hf)).map Q
  rw [hx.on] at ux
  rw [hy.on] at uy
  apply smul_cancel (uy.pow s.n).isRegular
  apply smul_cancel (ux.pow s.n).isRegular
  rw [smul_comm, ← Matrix.smul_mul, ← F.read_at D le hf hx, mul_assoc, ← Matrix.mul_smul, pass.map l, Matrix.mul_smul,
    ← mul_assoc, g l (hf.trans_le le) hx hy, Matrix.smul_mul, F.read_at D le hf hy, smul_comm (l c)]

lemma cancel_up (F : Frame s) (D : S.Sees) (le : i ≤ j) (reg : IsRegular (x (jump p i j))) {κ : Type*} {A' B' : Matrix ι κ A}
    (e : (F.up i j).map x * A' = (F.up i j).map x * B') : A' = B' :=
  mat_mul_cancel (X := (F.dn i j).map x) (reg.pow s.w)
    (by rw [← Matrix.map_mul, F.dn_up D le, mmap_smul, map_pow, mmap_one]) e

section
variable (hp : IsUnit (p : A)) (assoc : Associated (x (ξ p f)) (y (ξ p f)))
    (sep : Separated (x (ξ p f))) (hf : ↑f < j)
include hp assoc sep

omit [Fintype ι] [DecidableEq ι] in
lemma germ_test {κ : Type*} {L L' : Matrix ι κ A}
    (h : ∀ {J : Type u} [CommRing J] (l : A →+* J) {P Q},
      S.Germ f (l.comp x) P → S.Germ f (l.comp y) Q → L.map l = L'.map l) : L = L' := by
  apply sep.test
  intro J _ l nil
  have pu : IsUnit (p : J) := by simpa using hp.map l
  obtain ⟨P, g⟩ := S.germ (x := l.comp x) pu nil
  obtain ⟨Q, r⟩ := S.germ (x := l.comp y) pu (nil_of_assoc nil (assoc.map l))
  exact h l g r

include hf

lemma Seam.unique (h : F.Seam j x y c M) (g : F.Seam j x y c N) : M = N :=
  germ_test (S := S) hp assoc sep fun l _ _ hx hy => unit_cancel (mmap_unit _ (F.read_unit hf))
    ((h l hf hx hy).trans (g l hf hx hy).symm)

lemma Seam.product (h : F.Seam j x y c M) (g : F.Seam j y x d N) :
    M * N = (c * d) • 1 := by
  refine germ_test (S := S) hp assoc sep fun l P _ hx hy => unit_cancel (mmap_unit P (F.read_unit hf)) ?_
  rw [Matrix.map_mul, ← Matrix.mul_assoc, h l hf hx hy, Matrix.smul_mul, g l hf hy hx, mmap_smul, mmap_one, Matrix.mul_smul, mul_one,
    map_mul, mul_smul]

variable (D : S.Sees) (le : i ≤ j) (rx : IsRegular (x (jump p i j))) (ry : IsRegular (y (jump p i j)))
include D le rx ry

lemma Link.unique (h : F.Link i j x y c M) (g : F.Link i j x y c N) : M = N := by
  obtain ⟨P, a, u⟩ := h
  obtain ⟨Q, b, v⟩ := g
  exact F.cancel_up D le rx (smul_cancel (ry.pow s.n) (by rw [u, v, a.unique hp assoc sep hf b]))

lemma Link.product (h : F.Link i j x y c M) (g : F.Link i j y x d N) : M * N = (c * d) • 1 := by
  obtain ⟨P, a, u⟩ := h
  obtain ⟨Q, b, v⟩ := g
  refine F.cancel_up D le rx (smul_cancel (ry.pow s.n) ?_)
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul, u, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_smul, v, Matrix.mul_smul,
    ← Matrix.mul_assoc, a.product hp assoc sep hf b, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
end
end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
