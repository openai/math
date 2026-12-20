module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomTan
/-!
# Square-zero Taylor point

For a principal square-zero ideal (a), evaluate tangent vectors at a.
The map `tiny` below takes vectors in coordinates.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp.TanBasis

open DualNumber

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι)
  {s : K →+* R} {t : K →+* S}

/-- Dual-number point in tangent coordinates. -/
def jet (s : K →+* R) : (ι → R) →+ G.atPt (thickOver s) :=
  (Tan.overHom G s).comp (b.coord s).symm.toLinearMap.toAddMonoidHom

lemma jet_vec (s : K →+* R) (v : ι → R) :
    b.jet s v = ((b.coord s).symm v).over := rfl

lemma jet_injective (s : K →+* R) : Injective (b.jet s) :=
  fun _ _ e => (b.coord s).symm.injective (Tan.ext_over e)

lemma red_jet (s : K →+* R) (v : ι → R) :
    G.mapPt _ (red_thickOver s) (b.jet s v) = 0 := Tan.red_over _

lemma exists_jet (x : G.atPt (thickOver s))
    (h : G.mapPt _ (red_thickOver s) x = 0) :
    ∃ v, b.jet s v = x := by
  refine ⟨b.coord _ (Tan.ofOver x h), ?_⟩
  rw [jet_vec, LinearEquiv.symm_apply_apply, Tan.over_ofOver]

lemma mapCoeff_jet (φ : R →+* S) (h : φ.comp s = t) (v : ι → R) :
    G.mapPt _ (mapCoeff_thickOver φ h) (b.jet s v) = b.jet t (φ ∘ v) := by
  rw [jet_vec, jet_vec, ← over_tanMapPt φ h]
  exact congrArg Tan.over (b.tanMap_coord_symm ..)

lemma jet_smul (s : K →+* R) (r : R) (v : ι → R) :
    b.jet s (r • v) = G.mapPt _ (dualScale_thickOver r s) (b.jet s v) := by
  rw [jet_vec, jet_vec, map_smul, Tan.over_smul]

variable (a : R) (ha : a ^ 2 = 0)

/-- Dual-number evaluation at a square-zero element. -/
def evalTiny (a : R) (ha : a ^ 2 = 0) : R[ε] →+* R :=
  (DualNumber.lift ⟨(Algebra.ofId R R, a), by simpa [sq] using ha,
    fun _ => Commute.all ..⟩).toRingHom

lemma evalTiny_apply (x : R[ε]) : evalTiny a ha x = x.fst + x.snd * a := rfl

lemma evalTiny_thickOver (s : K →+* R) : (evalTiny a ha).comp (thickOver s) = s :=
  RingHom.ext fun _ => by simp [thickOver,evalTiny_apply]

/-- Tiny point, representing `a` times the input vector. -/
def tiny (s : K →+* R) (a : R) (ha : a ^ 2 = 0) : (ι → R) →+ G.atPt s :=
  (G.mapPt _ (evalTiny_thickOver a ha s)).comp (b.jet s)

lemma tiny_eq (s : K →+* R) (v : ι → R) :
    b.tiny s a ha v = G.mapPt _ (evalTiny_thickOver a ha s) (b.jet s v) := rfl

lemma mapPt_tiny (φ : R →+* S) (h : φ.comp s = t)
    (a' : S) (ha' : a' ^ 2 = 0) (e : φ a = a') (v : ι → R) :
    G.mapPt φ h (b.tiny s a ha v) = b.tiny t a' ha' (φ ∘ v) := by
  rw [tiny_eq, tiny_eq, ← mapCoeff_jet b φ h, mapPt_mapPt, mapPt_mapPt]
  refine DFunLike.congr_fun (G.mapPt_congr ?_) _
  exact RingHom.ext fun _ => by simp [evalTiny_apply,e]

lemma tiny_smul (s : K →+* R) (r a' : R) (ha' : a' ^ 2 = 0)
    (e : a * r = a') (v : ι → R) :
    b.tiny s a ha (r • v) = b.tiny s a' ha' v := by
  rw [tiny_eq, tiny_eq, jet_smul, mapPt_mapPt]
  refine DFunLike.congr_fun (G.mapPt_congr ?_) _
  exact RingHom.ext fun _ => by simp [evalTiny_apply,← e]; ring

lemma tiny_zero_dir (s : K →+* R) (v : ι → R) :
    b.tiny s 0 (by simp) v = 0 := by
  rw [← tiny_smul b 0 (by simp) s 0 _ _ (by simp), zero_smul, map_zero]

lemma mapPt_tiny_kill (φ : R →+* S) (h : φ.comp s = t)
    (e : φ a = 0) (v : ι → R) :
    G.mapPt φ h (b.tiny s a ha v) = 0 := by
  rw [b.mapPt_tiny a ha φ h 0 (by simp) e, tiny_zero_dir]

lemma tiny_eps (s : K →+* R) (v : ι → R) :
    b.tiny (thickOver s) ε (by simp) (algebraMap R R[ε] ∘ v) = b.jet s v := by
  rw [tiny_eq, ← b.mapCoeff_jet (algebraMap R R[ε])
    (rfl : (algebraMap R R[ε]).comp s = thickOver s), mapPt_mapPt]
  refine (DFunLike.congr_fun (G.mapPt_congr ?_) _).trans (G.mapPt_id _)
  exact RingHom.ext fun _ => by ext <;> simp [evalTiny_apply]

end OAI.NumberTheory.Transcendence.AGp.TanBasis
