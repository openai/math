module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.RapidAdic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Recognizing a q-adic arrow by a rapid sequence

If at step k we have enough q-adic digits, this determines the
q-adic component of the rank limit on the unit chart. Indeed
there is sectionwise q-adic convergence, locally.

`fine_unit`: the needed precision can be checked after clearing
scalars that are units at q.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P3 P3.Vol Viewport Filter Probe Probe.RAb SharedCat SharedCat.Adic

variable {P : Probe} [P.Saturated] {q : Nat.Primes}
variable {X Y : Lat P}

public def FineAt (f : X ⟶ Y) (β : towerOf q X ⟶ towerOf q Y) (n : ℕ) :=
  ∃ a, X.unitι q ≫ f.adic q = a ≫ Y.unitι q ∧
    a ≫ Hat.π q _ n = atLimit q β ≫ Hat.π q _ n

public lemma fine_unit {f g : X ⟶ Y} {s : ℕ} (unit : q.val.Coprime s)
    (e : s • f = g) (h : g.Integral)
    {β : towerOf q X ⟶ towerOf q Y} {n}
    (eqn : Red.map _ (g.disc h) = s • level q n β) :
    FineAt f β n := by
  have := (Hat.complete q X.disc).isIso_coprime unit
  refine ⟨inv (s • 𝟙 (X.unit q)) ≫ Hat.map q (g.disc h), ?_, ?_⟩
  · rw [Category.assoc,IsIso.eq_inv_comp,
      Preadditive.nsmul_comp, Category.id_comp,← Preadditive.comp_nsmul,
      ← Lat.nsmul_adic,e, Lat.unitι_adic _ _ h]

  · rw [Category.assoc,IsIso.inv_comp_eq,Hat.map_π,atLimit_π,
      eqn,Preadditive.nsmul_comp, Category.id_comp,Preadditive.comp_nsmul]

private lemma depth_repr {U : P.C} {n : ℕ} {z : Y.adic q U}
    (h : Y.depth q n z) :
    ∃ y : Y.unit q U, Y.unitι q y = z ∧ Hat.π q Y.disc n y = 0 := by
  let m := q.val ^ n
  let c := m • 𝟙 (Y.unit q)
  have : Mono c := (Y.tf_unit q m (pow_pos q.prop.pos n)).mono
  have e : c ≫ Y.unitι q = q.val ^ n • Y.unitι q := by
    rw [Preadditive.nsmul_comp,Category.id_comp]
  rw [Lat.depth,← e,Part.image_apply_of_mono] at h
  obtain ⟨w,_,d⟩ := h
  have d0 : c ≫ Hat.π q Y.disc n = 0 := by
    unfold c m; rw [Preadditive.nsmul_comp,Category.id_comp]
    rw [← Category.comp_id (Hat.π q Y.disc n),← Preadditive.comp_nsmul, Red.nsmul_id,Limits.comp_zero]
  exact ⟨c w,d,congr_apply d0 w⟩

private lemma recognize {U : P.C} (z : Y.adic q U) (y : Y.unit q U)
    (h : ∀ n, ∃ a, Y.unitι q a = z ∧ Hat.π q Y.disc n a = Hat.π q Y.disc n y) :
    z = Y.unitι q y := by
  obtain ⟨a,rfl,_⟩ := h 0
  apply congrArg _
  refine limit_ext (F := tower q Y.disc) ?_
  rintro ⟨n⟩
  obtain ⟨b,e,k⟩ := h n
  rwa [← injective _ e]

private lemma at_section {f : ℕ → (X ⟶ Y)}
    {β : towerOf q X ⟶ towerOf q Y}
    (h : ∀ n, ∀ᶠ k in atTop, FineAt (f k) β n)
    {U : P.C} (x : X.unit q U) (z : Y.adic q U)
    (lim : ∀ᶠ k in atTop, Y.depth q k ((f k).adic q (X.unitι q x) - z)) :
    z = Y.unitι q (atLimit q β x) := by
  apply recognize
  intro n
  obtain ⟨k,err,nk,a,e,d⟩ := (lim.and ((eventually_ge_atTop n).and (h n))).exists
  obtain ⟨r,i,p⟩ := depth_repr (Y.depth_anti q nk err)
  refine ⟨a x - r, ?_, ?_⟩
  · have d : Y.unitι q (a x) = (f k).adic q (X.unitι q x) := congr_apply e.symm x
    rw [PreAb.Hom.app_sub,d,i,sub_sub_cancel]
  · rw [PreAb.Hom.app_sub,p,sub_zero]
    exact congr_apply d x

public lemma fine {f : ℕ → (X ⟶ Y)}
    (h : Lat.Rapid 0 (fun _ : Unit => f)) {g} (lim : Lat.Converges f g)
    {β : towerOf q X ⟶ towerOf q Y}
    (ok : ∀ n, ∀ᶠ k in atTop, FineAt (f k) β n) :
    Chart q g β := by
  refine hom_ext _ _ fun x => (Y.adic q).sheaf.sep ?_
  refine (h.loc_adic q (f := fun _ => g) (fun _ => lim) () (X.unitι q x)).mono ?_
  intro V v step
  simpa using at_section ok ((X.unit q).res v x)
    ((g.adic q) _) (by simpa using step)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
