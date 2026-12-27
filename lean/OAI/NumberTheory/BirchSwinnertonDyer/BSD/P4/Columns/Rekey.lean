module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BitSum

/-!
# Transfer through Gaussian isomorphisms

The isomorphism matrices are integral. Compatibility is required
only on arch sectors (those Galois elements fixing i), allowing
us to work with a geometric proxy for low-primary coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {A C : Coeff}

private lemma cast_twice {α β : Type*} {R S : Type*} [Ring R] [Ring S]
    (M : Matrix α β ℤ) (f : R →+* S) :
    (M.castInt R).map f = M.castInt S :=
  Matrix.ext (fun i j => map_intCast f (M i j))

private lemma conjugate (e : A.KIso C) (p : Nat.Primes) (n : ℕ)
    (g : ArchSector) {M : Matrix C.ι C.ι ℤ}
    (h : M.castInt _ = (C.act p g.gal).map (PadicInt.toZModPow n)) :
    (e.matrix.inv * M * e.matrix.val).castInt _ =
      (A.act p g.gal).map (PadicInt.toZModPow n) := by
  have u := congrArg (fun t => t.map (PadicInt.toZModPow n))
    (e.isKEquivariant p g.gal g.property)
  rw [Matrix.map_mul,Matrix.map_mul,cast_twice] at u
  rw [Matrix.castInt_mul,Matrix.castInt_mul,h,Matrix.mul_assoc,u,
    ← Matrix.mul_assoc,← Matrix.castInt_mul, e.matrix.inv_val,
    Matrix.castInt_one,Matrix.one_mul]


private lemma zmm {α β γ H : Type*} [Fintype β] [Fintype γ] [AddCommGroup H]
    (L : Matrix α β ℤ) (M : Matrix β γ ℤ) (v : γ → H) (a : α) :
    (∑ b, L a b • ∑ c, M b c • v c) = ∑ c, (L*M) a c • v c := by
  simp_rw [Finset.smul_sum,Matrix.mul_apply,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

variable {D : Type*} [Category* D] [Preadditive D]
  {W : Pole ⥤ D} {X : D} {s t : ℝ} {Z : Pole} {p : Nat.Primes} {n : ℕ}

namespace Stream
variable (f : Stream A W X s) (e : A.KIso C)

def times (m : ℤ) : Stream A W X s where
  entry a z := m • f.entry a z
  shorten a _ _ h := by rw [Preadditive.zsmul_comp,f.shorten a h]

def rekey : Stream C W X s where
  entry b z := ∑ a, e.matrix.val b a • f.entry a z
  shorten _ _ _ h := by
    rw [Preadditive.sum_comp]
    simp_rw [Preadditive.zsmul_comp,f.shorten _ h]

variable {f} {wire : A.ι → (X ⟶ W.obj Z)}

lemma Lift.times (h : f.Lift Z p n wire) (m : ℤ) :
    (f.times m).Lift Z p n (fun a => m • wire a) := by
  intro z U M hM a
  dsimp only [Stream.times]
  simp only [Preadditive.zsmul_comp]
  have hc := (h z U M hM a).zsmul m
  rw [Finset.smul_sum] at hc
  simp_rw [smul_comm m (M a _)] at hc
  exact hc

lemma Lift.rekey (h : f.Lift Z p n wire) :
    (f.rekey e).Lift Z p n (fun b => ∑ a, e.matrix.val b a • wire a) := by
  intro z U M hM b
  dsimp only [Stream.rekey]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  have hc := Congruent.sum (fun a => (h z U _
    (fun x hx g hg => conjugate e p n g (hM x hx g hg)) a).zsmul (e.matrix.val b a))
  let v a := wire a ≫ (archBand s z).read W Z ≫ (archBand s z).mask W U
  rw [zmm _ _ v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e.matrix.val_inv,
    Matrix.one_mul] at hc
  rw [zmm _ _ v]
  exact hc

end Stream

namespace RawPulse

variable (P : RawPulse A W s t)

def respond (v : A.ι → ℤ) := Stream.combine (fun a => (P.col a).times (v a))

lemma respond_entry (v : A.ι → ℤ) (b z) :
    (P.respond v).entry b z = ∑ a, v a • P.entry b a z := rfl

lemma respond_t (v : A.ι → ℤ) (b) : (P.respond v).entry b t = v b • 𝟙 _ := by
  simp [respond_entry,P.exact,smul_ite]

lemma Lands.respond {P : RawPulse A W s t} (h : P.Lands Z p n) (v : A.ι → ℤ) :
    ∃ wire, (P.respond v).Lift Z p n wire := by
  choose w hw using h
  exact ⟨_,Stream.combine_lift _ (fun a => (hw a).times _)⟩

variable (e : A.KIso C)

def rekey : RawPulse C W s t where
  col b := (P.respond (fun a => e.matrix.inv a b)).rekey e
  prefix_id a b := by
    simp only [Stream.rekey, P.respond_t, ← mul_smul, ← Finset.sum_smul]
    rw [← Matrix.mul_apply, e.matrix.val_inv, Matrix.one_apply]
    split <;> simp

lemma Lands.rekey {P : RawPulse A W s t} (h : P.Lands Z p n) :
    (P.rekey e).Lands Z p n := fun b =>
  let ⟨_,hw⟩ := h.respond (fun a => e.matrix.inv a b)
  ⟨_,hw.rekey e⟩

end RawPulse

section estimates

variable {R : Type*} [Ring R] {L : Plot R} {I : Type} {B : Budget I}

lemma good_sum {S : I → Subring R} {X Y : ∀ i, RawOver (S i)}
    (hX : B.Fits (fun i => (X i).raw.shape)) (hY : B.Fits (fun i => (Y i).raw.shape))
    {J : Type*} (s : Finset J) (f : J → ∀ i, X i ⟶ Y i)
    (h : ∀ j, L.GoodOver B (f j)) :
    L.GoodOver B (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero hX hY
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

lemma cheap_finite {J : Type*} [Finite J] (f : J → ℝ) (g : I → J) :
    ScaledModerate B.v B.T (fun i => f (g i)) := by
  obtain ⟨c,h⟩ := (Set.finite_range (fun j => |f j|)).bddAbove
  exact (ScaledModerate.const _ _ c).of_le' (fun i => h ⟨g i,rfl⟩)

end estimates

namespace SoftMill

variable {R : Type*} [Ring R] {L : Plot R} {S : ℝ → Subring R}
  {W : ∀ x, Pole ⥤ RawOver (S x)}

def rekey (m : SoftMill A L W) (e : A.KIso C)
    (hW : ∀ {I : Type} (B : Budget I) (x : I → ℝ), Tidy L B (fun i => W (x i))) :
    SoftMill C L W where
  d := m.d
  one_le := m.one_le
  F := m.F
  F_nonneg := m.F_nonneg
  F_mono := m.F_mono
  pulse r h := (m.pulse r h).rekey e
  lands r h p n hn := (m.lands r h p n hn).rekey e
  good B r h a b z ht hw hi hz hF := by
    have hW' := hW B (fun i => (r i).x)
    have hs := hW'.fits (p := fun i => (archBand (r i).s (r i).t).τ)
      (WidthOK.band_iff.mpr (ht.max (.const ..)))
    have hd := hW'.fits (p := fun i => (archBand (r i).s (z i)).τ)
      (WidthOK.band_iff.mpr (hz.max (.const ..)))
    have aux j k := m.good B r h (fun _ => j) (fun _ => k) z ht hw hi hz hF
    let v i k := e.matrix.inv k (b i)
    let P i := m.pulse (r i) (h i)
    have hu j : L.GoodOver B (fun i => ((P i).respond (v i)).entry j (z i)) :=
      good_sum hs hd _ (fun k i => v i k • (P i).entry j k (z i))
        (fun k => (aux j k).zsmul (cheap_finite (fun l => e.matrix.inv k l) b))
    exact good_sum hs hd _ (fun j i =>
      e.matrix.val (a i) j • ((P i).respond (v i)).entry j (z i))
      (fun j => (hu j).zsmul (cheap_finite (fun l => e.matrix.val l j) a))

end SoftMill
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
