module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Rank

/-!
# Link-ray calculation for quaternionic test extensions
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LinkRay

open Sheet Pen Eul

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor] {ℓ : C.LocLen} {Y : Tests T C}
  {L : LinkRay} {F F' : Pen T C} {e : Edge}

theorem test_mem (hy : Y.Valid) (ha : L.a = e.a) (hb : L.b = e.b) {t} (ht : 0 < t) :
    L.test t ∈ (Y {e}).dom := by
  rw [test,ha,hb]
  exact hy.diag e (by simpa)

theorem test_moment {J : PSys} (hj : Moments J)
    (ha : L.a = e.a) (hb : L.b = e.b) (t) : J {e} (L.test t) = t := by
  rw [test,ha,hb]
  simp only [axis, ← Rat.cast_smul_eq_qsmul (R := ℝ)]
  rw [hj.diag]
  norm_cast
  exact sub_add_cancel ..

/-- Constructor for `Pair` given old and new modules both sound, new joint with a test. -/
theorem pair_of_joint {J : PSys}
    (hy : Y.Tuned J (fun X => ℓ.Local X.full) ℓ.obj)
    (hf : F.Sound (fun X => ℓ.Local X.full)) (hf' : F'.Sound (fun X => ℓ.Local X.full))
    (hj : F'.Joint F (Y {e})) (hx : L.x ∈ F.supp)
    (ha : L.a = e.a) (hb : L.b = e.b) (hc : color L.x = color L.a) :
    L.Pair F F' ℓ where
  old := hf.domain
  new := hf'.domain
  sub := hj.supp ▸ Finset.subset_union_left
  hx := hx
  ha := by simp [hj.supp, hy.supp (.singleton e), ha]
  hb := by simp [hj.supp, hy.supp (.singleton e), hb]
  color := hc
  joint hu ht := hj.mem hu (test_mem hy.toValid ha hb ht)
  ex := hf.ex
  ex' := hf'.ex
  loc := hf.all
  loc' := hf'.all
  scale u t hu ht := by
    have hm := test_mem hy.toValid ha hb ht
    rw [hj.obj hu hm, hy.scale (hf.all hu) (.singleton e) hm,
      test_moment hy.test.toMoments ha hb, mul_comm]

end OAI.NumberTheory.BSD.RADCOM.LinkRay
