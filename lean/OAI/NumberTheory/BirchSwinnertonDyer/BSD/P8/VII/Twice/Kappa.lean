module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SurfaceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII.Perfect

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice

open BSDSpec.P8.VII Common Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

/-- The point corresponding to a Mumford pair. -/
def rep (p : PairPt K) : J.pts K := J.α.rep _ p.u p.v

/-- The point from a single affine point of the curve. -/
def onePt (p : Cpt K) : J.pts K := J.α.app _ p

theorem rep_injective : Function.Injective (rep (K := K)) :=
  fun _ _ h => PairPt.toMum_injective ((J.isJac.rep_canonical _).injective h)

private def canonical : Mum K ≃ J.pts K :=
  Equiv.ofBijective _ (J.isJac.rep_canonical _)

private def single (p : Cpt K) : Mum K where
  u := X - C p.x
  v := C p.y
  monic := monic_X_sub_C _
  udeg := by simp
  vdeg := by rw [degree_X_sub_C]; exact degree_C_lt
  dvd := dvd_iff_isRoot.mpr (by simp [IsRoot.def, p.eqn])

private theorem single_eq (p : Cpt K) : canonical (single p) = onePt p :=
  J.α.rep_linear _ p (eval_C)

theorem onePt_injective : Function.Injective (onePt (K := K)) := by
  intro p q h
  rw [← single_eq, ← single_eq] at h
  replace h := canonical.injective h
  ext
  · simpa [single] using congrArg Mum.u h
  · simpa [single] using congrArg Mum.v h

theorem cases_J (x : J.pts K) :
    x = 0 ∨ (∃ p, x = onePt p) ∨ (∃ p, x = rep p) := by
  obtain ⟨d, rfl⟩ := canonical.surjective x
  have ht := d.udeg
  interval_cases e : d.u.natDegree
  · left
    change J.α.rep _ d.u _ = _
    rw [eq_C_of_natDegree_eq_zero e, J.α.rep_C]
  · right; left
    have hd : d.u.degree = 1 := by rw [degree_eq_natDegree d.monic.ne_zero, e, Nat.cast_one]
    let x := -d.u.coeff 0
    have h : d.u = X - C x := by
      simpa [d.monic.leadingCoeff, x] using eq_X_add_C_of_degree_eq_one hd
    let p : Cpt K := ⟨x, d.v.eval x, dvd_quintic_eval d.dvd (by rw [h]; simp)⟩
    refine ⟨p, ?_⟩
    change J.α.rep _ d.u _ = _
    rw [h]
    exact J.α.rep_linear _ p rfl
  · obtain ⟨p, rfl⟩ := PairPt.exists_toMum e
    exact .inr (.inr ⟨p, rfl⟩)

private def coords (d : Mum K) : Fin 4 → K :=
  let s := -d.u.coeff 1
  let t := d.u.coeff 0
  if d.u.natDegree = 2 then
    ![1, s, t, (d.v.coeff 1)^2 - s^3 + s*t - s - 1]
  else if d.u.natDegree = 1 then rim (-t)
  else ori K

/-- The Kummer coordinates with first nonzero entry normalized to one. -/
@[no_expose] def κ (x : J.pts K) : Fin 4 → K :=
  coords (canonical.symm x)

theorem κ_zero : κ (0 : J.pts K) = ori K := by
  let d : Mum K := ⟨1, 0, monic_one, by simp, by simp, by simp⟩
  have hd : canonical d = 0 := by
    change J.α.rep _ 1 _ = _
    rw [← map_one C, J.α.rep_C]
  simp [κ, ← hd, d, coords]

theorem κ_onePt (p : Cpt K) : κ (onePt p) = rim p.x := by
  simp [κ, ← single_eq, coords, single]

theorem κ_rep (p : PairPt K) : κ (rep p) = mainVec p := by
  change κ (canonical p.toMum) = _
  simp [κ, coords]
  simp [PairPt.u, PairPt.v, mainVec, fourth, sub_eq_add_neg]

theorem κ_exists_one (x : J.pts K) : ∃ i, κ x i = 1 := by
  rcases cases_J x with rfl|⟨p, rfl⟩|⟨p, rfl⟩
  · rw [κ_zero]; exact ⟨3, rfl⟩
  · rw [κ_onePt]; exact ⟨1, rfl⟩
  · rw [κ_rep]; exact ⟨0, rfl⟩

theorem κ_ne_zero (x : J.pts K) : κ x ≠ 0 := by
  obtain ⟨i, hi⟩ := κ_exists_one x
  intro h
  simp [h] at hi

theorem κ_exists_one_of_ne {x : J.pts K} (h : x ≠ 0) : ∃ i, i ≠ 3 ∧ κ x i = 1 := by
  rcases cases_J x with rfl|⟨p, rfl⟩|⟨p, rfl⟩
  · exact (h rfl).elim
  · rw [κ_onePt]; exact ⟨1, by decide, rfl⟩
  · rw [κ_rep]; exact ⟨0, by decide, rfl⟩

omit [CharZero K] in
private theorem neg_lin (a b : K) :
    PairPt.lin (-a) (-b) = -PairPt.lin a b := by simp [PairPt.lin, add_comm]

@[simps] def flipPair (p : PairPt K) : PairPt K :=
  { p with
    a := -p.a
    b := -p.b
    dvd := by rw [neg_lin, neg_sq]; exact p.dvd }

theorem rep_flip (p : PairPt K) : rep (flipPair p) = -rep p := by
  unfold rep
  rw [← J.isJac.rep_neg]
  congr 1
  exact neg_lin _ _

theorem onePt_flip (p : Cpt K) : onePt p.flip = -onePt p :=
  J.isJac.app_flip _ p

theorem κ_neg (x : J.pts K) : κ (-x) = κ x := by
  rcases cases_J x with rfl|⟨p, rfl⟩|⟨p, rfl⟩
  · rw [neg_zero]
  · rw [← onePt_flip, κ_onePt, κ_onePt, Cpt.flip_x]
  · rw [← rep_flip, κ_rep, κ_rep]
    simp [mainVec, fourth]

variable (f : K →+* L) (hf : f.comp (algebraMap ℚ K) = algebraMap ℚ L)

theorem map_rep (p : PairPt K) : J.toGS.map f hf (rep p) = rep (p.map f) := by
  rw [rep, ← J.α.rep_map, rep, PairPt.map_u, PairPt.map_v]

theorem map_onePt (p : Cpt K) : J.toGS.map f hf (onePt p) = onePt (p.map f) :=
  J.α.map_app f hf p

theorem κ_map (x : J.pts K) : κ (J.toGS.map f hf x) = f ∘ κ x := by
  rcases cases_J x with rfl|⟨p, rfl⟩|⟨p, rfl⟩
  · rw [map_zero, κ_zero, κ_zero, ori_map f]
  · rw [map_onePt, κ_onePt, κ_onePt, Cpt.map_x, rim_map]
  · rw [map_rep, κ_rep, κ_rep, mainVec_map]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice
