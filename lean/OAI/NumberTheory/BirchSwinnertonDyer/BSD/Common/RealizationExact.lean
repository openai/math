module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.Common

open P4

variable {Y Z W : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV]

namespace GS.NatHom

/-! ## Unmarked case -/

variable (u : Y.HomOver Z ℂ) (v : Z.HomOver W ℂ)

lemma toBetti_bettiMat (x : Y.cofShape → ℤ) :
    Z.toBetti (u.bettiMat *ᵥ x) = u.onLattice (Y.toBetti x) :=
  Subtype.ext (u.bettiMat_perZ x)

lemma ofBetti_onLattice (x : Y.betti) :
    Z.ofBetti (u.onLattice x) = u.bettiMat *ᵥ Y.ofBetti x := by
  apply Z.toBetti_bijective.1
  rw [toBetti_ofBetti, toBetti_bettiMat, toBetti_ofBetti]

lemma toMatrix_onLattice : LinearMap.toMatrix Y.cofBasis Z.cofBasis u.onLattice = u.bettiMat := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have e := u.ofBetti_onLattice (Y.cofBasis j)
  rw [ofBetti_cofBasis, mulVec_single_one] at e
  exact congrFun e i

lemma bettiMat_injective
    (hu : ∀ {S : Type} [CommRing S] (f : ℂ →+* S), Function.Injective (u.app f)) :
    Function.Injective u.bettiMat.mulVec := by
  intro x y h
  apply Y.toBetti_bijective.1
  apply GS.injective_onLattice u hu
  rw [← toBetti_bettiMat, ← toBetti_bettiMat, h]

lemma bettiMat_exact
    (hu : ∀ {S : Type} [CommRing S] (f : ℂ →+* S), Function.Injective (u.app f))
    (h : ∀ {S : Type} [CommRing S] (f : ℂ →+* S), Function.Exact (u.app f) (v.app f)) :
    Function.Exact u.bettiMat.mulVec v.bettiMat.mulVec := by
  intro x
  rw [← W.toBetti_bijective.1.eq_iff, map_zero, toBetti_bettiMat,
    GS.exact_onLattice u v hu h]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Y.ofBetti y, by rw [← ofBetti_onLattice, hy, ofBetti_toBetti]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Y.toBetti y, (u.toBetti_bettiMat y).symm⟩

lemma toBetti_cof (f : Y ⟶ Z) (x : Y.cofShape → ℤ) :
    Z.toBetti (f.cof.matrix *ᵥ x) = f.onBetti (Y.toBetti x) := by
  rw [cof_matrix]
  exact (f.baseChange ℂ).toBetti_bettiMat x

lemma ofBetti_onBetti (f : Y ⟶ Z) (x : Y.betti) :
    Z.ofBetti (f.onBetti x) = f.cof.matrix *ᵥ Y.ofBetti x := by
  rw [cof_matrix]
  exact (f.baseChange ℂ).ofBetti_onLattice x

lemma toMatrix_onBetti (f : Y ⟶ Z) :
    LinearMap.toMatrix Y.cofBasis Z.cofBasis f.onBetti = f.cof.matrix := by
  rw [cof_matrix]
  exact (f.baseChange ℂ).toMatrix_onLattice

end GS.NatHom

namespace GS.SmoothExact

open OneMotive

/-- A smooth short exact sequence over ℂ gives a split short exact
sequence on integral Betti lattices. -/
lemma bettiMat_splitting {u : Y.HomOver Z ℂ} {v : Z.HomOver W ℂ}
    (h : SmoothExact u v) :
    Nonempty (Splitting u.bettiMat v.bettiMat) := by
  apply Splitting.exists_of_exact (u.bettiMat_injective h.injective)
    (u.bettiMat_exact v h.injective h.exact)
  intro x
  obtain ⟨y, e⟩ := h.surjective_onLattice (HasEndpoints.exp_surjective (Y := Y)) (W.toBetti x)
  exact ⟨Z.ofBetti y, by rw [← v.ofBetti_onLattice, e, ofBetti_toBetti]⟩

variable {u : Y ⟶ Z} {v : Z ⟶ W} (h : SmoothExact u v)

include h

lemma cof_splitting :
    Nonempty (Splitting u.cof.matrix v.cof.matrix) := by
  rw [u.cof_matrix, v.cof_matrix]
  exact (h.bc (algebraMap ℚ ℂ)).bettiMat_splitting

def cofSplitting : Splitting u.cof.matrix v.cof.matrix :=
  h.cof_splitting.some

lemma cof_comp : u.cof ≫ v.cof = 0 := by
  rw [← NatHom.comp_cof, h.comp, NatHom.zero_cof]

lemma cof_injective : Function.Injective u.cof.matrix.mulVec :=
  h.cofSplitting.injective

lemma cof_exact : Function.Exact u.cof.matrix.mulVec v.cof.matrix.mulVec :=
  h.cofSplitting.exact_iff

lemma cof_surjective : Function.Surjective v.cof.matrix.mulVec :=
  h.cofSplitting.surjective

end GS.SmoothExact

/-! ## Marked case -/

variable {a b c : Shape}
variable {M : OneMotive Y a} {N : OneMotive Z b} {P : OneMotive W c}
variable {d : Matrix b a ℤ} {e : Matrix c b ℤ}

namespace OneMotive

namespace IsMapOver

variable {u : Y.HomOver Z ℂ} {v : Z.HomOver W ℂ}
variable (f : M.IsMapOver N u d) (g : N.IsMapOver P v e)

include f

lemma bettiMat_injective (hu : Function.Injective u.bettiMat.mulVec)
    (hd : Function.Injective d.mulVec) :
    Function.Injective (M.bettiMat N u d).mulVec := by
  intro x y h
  obtain ⟨z, hz⟩ := (M.exact_incl_proj (x-y)).mp (by
    rw [map_sub, sub_eq_zero]
    apply hd
    rw [← f.proj, ← f.proj, h])
  have hz' : z = 0 := by
    apply hu
    apply N.incl_injective
    rw [← f.incl, hz, mulVec_zero, map_zero, mulVec_sub, h, sub_self]
  rw [hz', map_zero] at hz
  exact sub_eq_zero.mp hz.symm

lemma bettiMat_surjective (hu : Function.Surjective u.bettiMat.mulVec)
    (hd : Function.Surjective d.mulVec) :
    Function.Surjective (M.bettiMat N u d).mulVec := by
  intro x
  obtain ⟨y, hy⟩ := hd (N.proj x)
  obtain ⟨z, hz⟩ := (N.exact_incl_proj (x - M.bettiMat N u d *ᵥ M.lift y)).mp (by
    rw [map_sub, f.proj, proj_lift, hy, sub_self])
  obtain ⟨w, rfl⟩ := hu z
  exact ⟨M.incl w + M.lift y, by rw [mulVec_add, f.incl, hz, sub_add_cancel]⟩

include g

lemma bettiMat_comp_zero (h : u ≫ v = 0) (hd : e * d = 0) :
    N.bettiMat P v e * M.bettiMat N u d = 0 := by
  rw [← f.bettiMat_comp g, h, hd, bettiMat_zero]

lemma bettiMat_exact (h : u ≫ v = 0)
    (hu : Function.Exact u.bettiMat.mulVec v.bettiMat.mulVec)
    (hd : Function.Exact d.mulVec e.mulVec) :
    Function.Exact (M.bettiMat N u d).mulVec (N.bettiMat P v e).mulVec := by
  have t := f.bettiMat_comp_zero g h (by
    apply ext_of_mulVec_single
    intro
    rw [← mulVec_mulVec, zero_mulVec, hd]
    exact ⟨_, rfl⟩)
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hd (N.proj x)).mp (by rw [← g.proj, hx, map_zero])
    obtain ⟨z, hz⟩ := (N.exact_incl_proj (x - M.bettiMat N u d *ᵥ M.lift y)).mp (by
      rw [map_sub, f.proj, proj_lift, hy, sub_self])
    obtain ⟨w, rfl⟩ := (hu z).mp (by
      apply P.incl_injective
      rw [← g.incl, hz, mulVec_sub, hx, mulVec_mulVec, t, zero_mulVec, sub_self, map_zero])
    exact ⟨M.incl w + M.lift y, by rw [mulVec_add, f.incl, hz, sub_add_cancel]⟩
  · rintro ⟨z, rfl⟩
    rw [mulVec_mulVec, t, zero_mulVec]

lemma bettiMat_split (h : GS.SmoothExact u v) (hd : Splitting d e) :
    Nonempty (Splitting (M.bettiMat N u d) (N.bettiMat P v e)) := by
  obtain ⟨s⟩ := h.bettiMat_splitting
  exact Splitting.exists_of_exact
    (f.bettiMat_injective s.injective hd.injective)
    (f.bettiMat_exact g h.comp s.exact_iff hd.exact_iff)
    (g.bettiMat_surjective s.surjective hd.surjective)

end IsMapOver

end OneMotive

namespace GS.SmoothExact

open OneMotive

variable {u : Y ⟶ Z} {v : Z ⟶ W} (h : SmoothExact u v)
include h

/-- A levelwise short exact sequence of 1-motives gives a short exact
sequence on coefficients, split on the underlying lattices. -/
lemma map_splitting (f : M.IsMap N u d) (g : N.IsMap P v e) (hd : Splitting d e) :
    Nonempty (Splitting (M.map N u d f).matrix (N.map P v e g).matrix) := by
  rw [map_matrix, map_matrix]
  exact f.baseChange.bettiMat_split g.baseChange (h.bc _) hd

omit h in
private theorem leftUnit {x : Shape} :
    Nonempty (Splitting (1 : Matrix x x ℤ) (0 : Matrix (Shape.fin 0) x ℤ)) := by
  exact ⟨1, 0, Matrix.mul_one _, Matrix.one_mul _,
    Matrix.ext fun i => isEmptyElim i, by simp⟩

omit h in
private theorem rightUnit {x : Shape} :
    Nonempty (Splitting (0 : Matrix x (Shape.fin 0) ℤ) (1 : Matrix x x ℤ)) := by
  exact ⟨0, 1, Matrix.one_mul _, Matrix.ext fun i => isEmptyElim i,
    Matrix.one_mul _, by simp⟩

/-- Markings on the middle and right terms only. -/
lemma map_right_splitting {P : OneMotive W b} (g : N.IsMap P v 1) :
    Nonempty (Splitting (u.cof ≫ N.ι).matrix (N.map P v 1 g).matrix) := by
  let f := Y.emptyMotive.isMap_empty N u 0
  rw [← Y.emptyMotive.ι_map N f, ι_empty, Category.id_comp]
  exact h.map_splitting f g rightUnit.some

lemma pushMap_right_splitting (N : OneMotive Z b) :
    Nonempty (Splitting (u.cof ≫ N.ι).matrix (N.pushMap v).matrix) := by
  rw [pushMap]
  exact h.map_right_splitting (N.isMap_push v)

end GS.SmoothExact

namespace OneMotive

section Kill

variable (N) (v : Z ⟶ W) (hv : ∀ i, v.onPts ℚ (N.point i) = 0)

include hv

omit [Z.IsSemiAV] [W.IsSemiAV] in
lemma isMap_kill : N.IsMap W.emptyMotive v 0 := by
  intro x
  rw [zero_mulVec, map_zero, points_apply, map_sum]
  simp [hv]

/-- The coefficient map when the morphism kills all markings. -/
def killMap : N.cof ⟶ W.cof :=
  N.map _ _ _ (N.isMap_kill v hv)

lemma ι_killMap : N.ι ≫ N.killMap v hv = v.cof := by
  rw [killMap, ι_map, ι_empty, Category.comp_id]

lemma perZ_killMap (x : N.shape → ℤ) :
    W.perZ ((N.killMap v hv).matrix *ᵥ x) = v.lieOver ℂ (N.perZ x) :=
  perZ_map (N.isMap_kill v hv) x

lemma per_killMap (x : N.shape → ℂ) :
    W.per ((N.killMap v hv).matrix.castInt ℂ *ᵥ x) = v.lieOver ℂ (N.per x) :=
  per_map (N.isMap_kill v hv) x

lemma killMap_push :
    N.killMap v hv = N.pushMap v ≫ (N.push v).toBase hv := by
  rw [pushMap, toBase, killMap]
  exact (comp_map_congr _ _ _ (Category.comp_id _) (Matrix.mul_one _)).symm

lemma killMap_lift (hl : ∀ i, v.lieOver ℂ (N.log i) = 0) (x : b → ℤ) :
    (N.killMap v hv).matrix *ᵥ N.lift x = 0 := by
  rw [killMap, map_mulVec_lift, zero_mulVec, map_zero]
  intro i
  rw [hl, ← mulVec_single_one, zero_mulVec, map_zero]

lemma killMap_matrix (hl : ∀ i, v.lieOver ℂ (N.log i) = 0) :
    (N.killMap v hv).matrix = v.cof.matrix * (N.inclMat ℤ)ᵀ := by
  have t := congrArg Coeff.Hom.matrix (N.ι_killMap v hv)
  rw [Coeff.comp_matrix, ι_matrix] at t
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, mulVec_inclMat_transpose, ← t, ← mulVec_mulVec, mulVec_inclMat]
  nth_rw 1 [← N.incl_add_lift (Pi.single i (1 : ℤ))]
  rw [mulVec_add, N.killMap_lift v hv hl, add_zero]

end Kill

end OneMotive

namespace GS.SmoothExact

open OneMotive

variable {u : Y ⟶ Z} {v : Z ⟶ W} (h : SmoothExact u v)
variable {N : OneMotive Z a}
include h

omit [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV] in
lemma kill_point (f : M.IsMap N u 1) (i : a) :
    v.onPts ℚ (N.point i) = 0 := by
  rw [← (M.isMap_one_iff ..).mp f]
  exact (h.exact _ _).mpr ⟨_, rfl⟩

/-- Markings on left and middle terms only. -/
lemma map_left_splitting (f : M.IsMap N u 1) :
    Nonempty (Splitting (M.map N u 1 f).matrix (N.killMap v (h.kill_point f)).matrix) := by
  rw [killMap]
  exact h.map_splitting f _ leftUnit.some

variable (M)

omit [W.IsSemiAV] in
lemma kill_point_push (i : a) :
    v.onPts ℚ ((M.push u).point i) = 0 :=
  h.kill_point (M.isMap_push u) i

omit [W.IsSemiAV] in
lemma kill_log_push (i : a) :
    v.lieOver ℂ ((M.push u).log i) = 0 := by
  change (u ≫ v).lieOver ℂ (M.log i) = _
  rw [h.comp]
  rfl

lemma pushMap_left_splitting :
    Nonempty (Splitting (M.pushMap u).matrix
      ((M.push u).killMap v (h.kill_point_push M)).matrix) := by
  rw [pushMap]
  exact h.map_left_splitting (M.isMap_push u)

end GS.SmoothExact

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
