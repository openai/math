module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange

/-!
# Coefficient reduction with support

Integral and finite coefficient systems on ordinary axes. The induced maps
on RawOver categories are strict base changes; composition compatibilities
reduce to the entrywise ones for the ring homomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.RawOver

open _root_.CategoryTheory CategoryTheory

variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
  {S : Subring R} {S' : Subring R'} {S'' : Subring R''}

theorem baseChange_comp_of {f : R →+* R'} {g : R' →+* R''} {k : R →+* R''}
    {hf : ∀ x ∈ S, f x ∈ S'} {hg : ∀ x ∈ S', g x ∈ S''} {hk : ∀ x ∈ S, k x ∈ S''}
    (h : ∀ x, g (f x) = k x) :
    baseChange f hf ⋙ baseChange g hg = baseChange k hk := by
  have z : k = g.comp f := (RingHom.ext h).symm
  subst k
  rfl

theorem baseChange_id_of {f : R →+* R} {hf : ∀ x ∈ S, f x ∈ S}
    (h : ∀ x, f x = x) :
    baseChange f hf = 𝟭 _ := by
  have z : f = RingHom.id R := RingHom.ext h
  subst f
  rfl

theorem jointly_bc {ι : Type*} {B : ι → Type*} [∀ i, Ring (B i)] {T : ∀ i, Subring (B i)}
    (f : ∀ i, R →+* B i) (h : ∀ i x, x ∈ S → f i x ∈ T i)
    (hf : ∀ x y, (∀ i, f i x = f i y) → x = y)
    {X Y : RawOver S} {p q : X ⟶ Y}
    (e : ∀ i, (baseChange (f i) (h i)).map p = (baseChange (f i) (h i)).map q) :
    p = q := by
  apply (forget S).map_injective
  apply Proj.Hom.ext_matrix
  ext i j
  exact hf _ _ (fun ℓ => congrArg (fun g => g.raw.matrix i j) (e ℓ))

end BSD.Log.RawOver

namespace BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Log


variable (R : Realization) {m n k : ℕ}

abbrev plotMod (m : ℕ) : Plot (End (R.Wmod m)) := Plot.any _

@[instance_reducible] def reduceHom (m : ℕ) : PlotHom R.plot (R.plotMod m) :=
  .toAny (R.reduce m) _

@[instance_reducible] def redHom (h : m ∣ n) : PlotHom (R.plotMod n) (R.plotMod m) :=
  .toAny (R.red h) _

@[simp] theorem reduceHom_f (m : ℕ) : (R.reduceHom m).f = R.reduce m := rfl
@[simp] theorem redHom_f (h : m ∣ n) : (R.redHom h).f = R.red h := rfl

theorem reduceHom_trans (h : m ∣ n) :
    (R.reduceHom n).trans (R.redHom h) = R.reduceHom m :=
  PlotHom.ext (RingHom.ext (R.red_reduce h))

theorem redHom_refl (m : ℕ) :
    R.redHom (dvd_refl m) = PlotHom.id _ :=
  PlotHom.ext (RingHom.ext R.red_rfl)

theorem redHom_trans (h : m ∣ n) (g : k ∣ m) :
    (R.redHom h).trans (R.redHom g) = R.redHom (g.trans h) :=
  PlotHom.ext (RingHom.ext (R.red_red g h))

variable [NeZero m] [NeZero n] [NeZero k]

theorem reduceHom_supported (m : ℕ) [NeZero m] :
    ∀ s x, x ∈ R.palette s → (R.reduceHom m).f x ∈ R.paletteMod m s :=
  fun _ _ h => R.reduce_Asupport m h

theorem redHom_supported (h : m ∣ n) :
    ∀ s x, x ∈ R.paletteMod n s → (R.redHom h).f x ∈ R.paletteMod m s :=
  fun _ _ t => R.red_finiteSupport h t

abbrev reduceOver (m : ℕ) [NeZero m] (s : Set ℝ) :
    RawOver (R.palette s) ⥤ RawOver (R.paletteMod m s) :=
  RawOver.baseChange (R.reduce m) (R.reduceHom_supported m s)

abbrev redOver (h : m ∣ n) (s : Set ℝ) :
    RawOver (R.paletteMod n s) ⥤ RawOver (R.paletteMod m s) :=
  RawOver.baseChange (R.red h) (R.redHom_supported h s)

theorem redOver_refl (m : ℕ) [NeZero m] (s : Set ℝ) :
    R.redOver (dvd_refl m) s = 𝟭 _ :=
  RawOver.baseChange_id_of R.red_rfl

theorem redOver_trans (h : m ∣ n) (g : k ∣ m) (s : Set ℝ) :
    R.redOver h s ⋙ R.redOver g s = R.redOver (g.trans h) s :=
  RawOver.baseChange_comp_of (R.red_red g h)

theorem reduceOver_trans (h : m ∣ n) (s : Set ℝ) :
    R.reduceOver n s ⋙ R.redOver h s = R.reduceOver m s :=
  RawOver.baseChange_comp_of (R.red_reduce h)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
