module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Surgery
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Birational
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import Mathlib.NumberTheory.SumFourSquares

/-!
# Adjust the degree by point blowups

The degree positioning from A-B, "A deformation to a Hermitian surface".
Without generic pencil requirements, we need no high jet separation, so
no lower bound on the positive exceptional multiplicities.

We quantify the buffer reserved for future blowups as a number of copies
of the original very ample line. Its sections cut out the next fresh point
(chosen in the iso locus), so each unit of multiplicity costs just one.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Surface

variable {k : Type} [Field k] {S T : Surface k} {H : S.X.Line}

theorem IsoOpen.inter {p : T.X ⟶ S.X} (h : IsoOpen p) (L M : S.X.Line) :
    (p.lineMap L).inter T.s (p.lineMap M) = L.inter S.s M := by
  have : IsProper (p ≫ S.s) := by rw [h.over]; infer_instance
  have := IsProper.of_comp p S.s
  obtain ⟨_,ne,hi⟩ := h.iso
  rw [← h.over]
  exact LineBundle.inter_of_birational _ _ T.dim.le S.dim.le
    (fun x => (S.s.smoothAt x).isRegularLocalRing) ne hi L M

private def square (B : T.X.Line) : ℤ := B.inter T.s B

private def Saved {S : Surface k} (H : S.X.Line) (r : ℕ) (d : ℤ) : Prop :=
  ∃ (T : Surface k) (f : T.X ⟶ S.X), IsoOpen f ∧
    ∃ A : T.X.Line, A.IsVeryAmple T.s ∧ square (f.lineMap H ^ r * A) = d

open LineBundle

private theorem seed (hH : H.IsVeryAmple S.s) {r m : ℕ} (hr : r < m) :
    Saved H r (square H * m ^ 2) := by
  refine ⟨S, 𝟙 _, IsoOpen.refl, H ^ (m-r), hH.pow (by omega), ?_⟩
  simp only [square, Scheme.Hom.id_lineMap, MonoidHom.id_apply, ← pow_add,
    Nat.add_sub_of_le hr.le, inter_pow _ S.dim.le, pow_inter _ S.dim.le]
  ring

variable [IsAlgClosed k]

private theorem Saved.next {r n : ℕ} {d : ℤ} (hH : H.IsVeryAmple S.s)
    (h : Saved H (n+r) d) : Saved H r (d - n^2) := by
  rcases n.eq_zero_or_pos with rfl|pos
  · simpa using h
  obtain ⟨T,f,hf,A,va,rfl⟩ := h
  obtain ⟨R,p,E,hp,hpf,v,neg,cross⟩ := step hf hH
  have va' := (v.pow pos).comp va
  rw [hp.over] at va'
  refine ⟨R,p ≫ f,hpf,_,va',?_⟩
  let K := f.lineMap H ^ (n+r) * A
  have eq : (p ≫ f).lineMap H ^ r * ((p.lineMap (f.lineMap H) / E)^n * p.lineMap A) =
      p.lineMap K / E^n := by
    simp only [K, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, map_mul, map_pow,
      pow_add, div_pow]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, mul_comm (_ ^ r)]
  rw [eq, square, square]
  simp only [div_inter _ R.dim.le, inter_div _ R.dim.le, inter_pow _ R.dim.le,
    pow_inter _ R.dim.le, hp.inter, cross, neg]
  rw [inter_comm R.s, cross]
  ring

private theorem squares (h : ℤ) (pos : 0 < h) :
    ∀ᶠ d : ℕ in atTop, ∃ m a b c e : ℕ, a+(b+(c+(e+0))) < m ∧
      h*m^2 - a^2 - b^2 - c^2 - e^2 = d := by
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (h * (8*h)^2)
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hd' := hd₀.trans_le (show (d₀ : ℤ) ≤ d by exact_mod_cast hd)
  have ex : ∃ m : ℕ, d ≤ h * m^2 :=
    ⟨d, le_trans (by nlinarith only [Int.natCast_nonneg d] : (d : ℤ) ≤ (d : ℤ)^2)
      (le_mul_of_one_le_left (sq_nonneg _) (by omega))⟩
  let m := Nat.find ex
  have hm : d ≤ h * m^2 := Nat.find_spec ex
  have large : 8*h < m :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp
      ((mul_lt_mul_iff_right₀ pos).mp (hd'.trans_le hm))
  have lo : h * ((m : ℤ) - 1)^2 < d := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
  obtain ⟨a,b,c,e,eq⟩ := Nat.sum_four_squares (h*m^2-d).toNat
  apply_fun (fun n => (n : ℤ)) at eq
  push_cast [hm] at eq
  rw [Int.toNat_of_nonneg (by omega)] at eq
  refine ⟨m,a,b,c,e,?_,by linarith only [eq]⟩
  suffices (a : ℤ)+(b+(c+e)) < m by omega
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  linarith only [eq, lo, pos, mul_le_mul_of_nonneg_right large.le (Int.natCast_nonneg m),
    sq_nonneg ((a : ℤ) - b), sq_nonneg ((c : ℤ) - e),
    sq_nonneg ((a : ℤ) + b - (c + e))]

/-- Given a very ample line of positive degree, realize all sufficiently
large degrees on surfaces birational over the same base. -/
theorem adjust (hH : H.IsVeryAmple S.s) (pos : 0 < H.inter S.s H) :
    ∀ᶠ d : ℕ in atTop, ∃ (T : Surface k) (f : T.X ⟶ S.X), IsoOpen f ∧
      ∃ A : T.X.Line, A.IsVeryAmple T.s ∧ A.inter T.s A = d := by
  filter_upwards [squares (square H) pos] with d hd
  obtain ⟨m,a,b,c,e,lt,eq⟩ := hd
  have h := ((((seed hH lt).next hH).next hH).next hH).next hH
  rw [eq] at h
  obtain ⟨T,f,hf,A,va,ha⟩ := h
  rw [pow_zero, one_mul] at ha
  exact ⟨T,f,hf,A,va,ha⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation.Surface
