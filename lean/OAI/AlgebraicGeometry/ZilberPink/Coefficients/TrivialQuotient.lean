module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanInduction

/-!
# A trivial quotient at a rational point
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

def point : D.J.Pt :=
  ⟨(algebraMap D.E ℂ).comp D.here, fun z => congrArg (algebraMap D.E ℂ) (D.here_base z)⟩

def m : D.J.Mark := (D.J.surjective D.point).choose

lemma loc_m : D.J.loc D.m = D.point := (D.J.surjective D.point).choose_spec

lemma eval_m (a) : D.J.eval D.m a = algebraMap D.E ℂ (D.here a) :=
  DFunLike.congr_fun D.loc_m a

lemma goes (s : D.H.Mark) (hs : coord s = D.b) :
    D.g.f.pt (D.J.loc D.m) = D.H.loc s := by
  apply D.base.injective_coord
  funext i
  change D.J.eval D.m (D.g.f.ψ D.x) = coord s
  rw [eval_m, here_x, map_ratCast, hs]

section

variable (S : Hall) (l : D.E ≤ S.E)

def up : Hom S D.J where
  ψ := (Plain.fieldHom S l).comp D.here
  le := l
  comm z := congrArg (Plain.fieldHom S l) (D.here_base z)

lemma up_pt (z) : (D.up S l).pt z = D.J.loc D.m := by
  rw [loc_m]
  exact Sol.ext (fun a => z.commutes (IntermediateField.inclusion l (D.here a)))

lemma up_tr (z y : S.Pt) (r : S.Route z y) :
    (D.W.tr D.m D.m ((D.up S l).send (D.up_pt S l z) (D.up_pt S l y) r)).val = 1 := by
  obtain ⟨a,rfl⟩ := S.surjective z
  obtain ⟨b,rfl⟩ := S.surjective y
  have e : (D.up S l).ψ D.rad.val = (1 : S.Aˣ).val := by
    change Plain.fieldHom S l (D.here _) = 1
    rw [rad_here, map_one]
  rw [W, Coeff.twist_tr, Sign.eps_send D.rad (D.up S l) 1 e
    (s := fun _ => D.m) (t := fun x => x) continuous_const continuous_id (fun a => D.up_pt S l _) a b,
    Sign.eps_square 1 1 (by simp), one_smul, Coeff.plain_tr]
  rfl

lemma lifts (f : Hom S D.H) (hf : f.ψ D.x = algebraMap ℚ S.A D.b) :
    ∃ l, f = D.g.f.comp (D.up S l) := by
  have e := DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ S.A)
    ((Plain.fieldHom S f.le).comp (algebraMap ℚ D.E))) D.b
  refine ⟨f.le, D.base.ext_hom S (fun _ => ?_)⟩
  change f.ψ D.x = Plain.fieldHom S f.le (D.here (D.g.f.ψ D.x))
  rw [hf, e, here_x]; rfl

end

def row (s : D.H.Mark) (hs : coord s = D.b) : Matrix Unit D.n ℚ :=
  D.g.beta D.W s D.m (D.goes s hs)

lemma row_ne (s hs) : D.row s hs ≠ 0 := by
  unfold row
  obtain ⟨z,h⟩ := D.g.beta_surj D.W s D.m (D.goes s hs)
  intro e
  rw [e, Matrix.zero_mul] at h
  exact zero_ne_one h

lemma row_ar (s t ht hs)
    (S : Hall) (f : Hom S D.H)
    (hf : f.ψ D.x = algebraMap ℚ S.A D.b) (z y : S.Pt)
    (e : f.pt z = D.H.loc s) (h : f.pt y = D.H.loc t) (r : S.Route z y) :
    (D.row t ht).map (algebraMap ℚ ℚ_[2]) * (D.U.tr s t (f.send e h r)).val =
      (D.row s hs).map (algebraMap ℚ ℚ_[2]) := by
  obtain ⟨l,rfl⟩ := D.lifts S f hf
  rw [(D.up S l).comp_send (D.up_pt S l z) (D.up_pt S l y) D.g.f (D.goes s hs) (D.goes t ht)]
  have b := D.g.beta_tr D.W s D.m (D.goes s hs) t D.m (D.goes t ht)
    ((D.up S l).send (D.up_pt S l z) (D.up_pt S l y) r)
  rw [D.up_tr, Matrix.one_mul] at b
  exact b

lemma row_cmp : ∃ M : Matrix Unit D.n D.E, ∀ s hs,
    (D.row s hs).map (algebraMap ℚ ℂ) * (D.U.P s).val = M.map (algebraMap D.E ℂ) := by
  have z : D.w D.m ^ 2 = (1 : ℂ)^2 := by
    rw [w, Sign.root_sq, eval_m, rad_here, map_one, one_pow]
  have : ∃ v, D.w D.m = algebraMap D.E ℂ v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with h|h
    · exact ⟨1,by rw [h,map_one]⟩
    · exact ⟨-1,by rw [h,map_neg,map_one]⟩
  obtain ⟨v,hv⟩ := this
  refine ⟨of (fun _ j => v * D.here (D.g.b j.1)), fun s hs =>
    (D.g.beta_P D.W s D.m (D.goes s hs) D.W_good).trans ?_⟩
  rw [W_P, Matrix.smul_mul, Matrix.one_mul, hv]
  ext i j
  simp only [fiberProjection, Matrix.smul_apply, of_apply, map_apply, map_mul, ↓reduceIte, smul_eq_mul]
  rw [eval_m]

lemma quotient : Nonempty (QuotientAt D.V D.b) := by
  obtain ⟨M,g⟩ := D.row_cmp
  exact ⟨{
    dR := reindex (Equiv.refl _) D.index M
    β := fun s hs => reindex (Equiv.refl _) D.index (D.row s hs)
    nonzero := fun s hs => (reindex (Equiv.refl Unit) D.index).injective.ne (D.row_ne s hs)
    ar := fun s t hs ht S f hf z y e h r =>
      (reindexLinearEquiv_mul ℚ_[2] ℚ_[2] (Equiv.refl _) D.index D.index
        ((D.row t ht).map (algebraMap ℚ ℚ_[2])) (D.U.tr s t (f.send e h r)).val).trans
        (congrArg _ (D.row_ar s t ht hs S f hf z y e h r))
    cmp := fun s hs => (reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) D.index D.index
      ((D.row s hs).map (algebraMap ℚ ℂ)) (D.U.P s).val).trans
      (congrArg _ (g s hs)) }⟩

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
