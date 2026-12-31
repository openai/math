module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TNull
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.VSub.Quot

/-! # T: tensor symbol sheaf (Paper 3 §10) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open Analysis.Langlands

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- Array presheaf. -/
abbrev arrays (k : Type) [Field k] [Points k] : VP (display k) where
  obj X := ModuleCat.of ℝ (ℕ → (obj X.unop).QSym)
  map f := ModuleCat.ofHom {
    toFun := fun x i => (arrow_hom f.unop).qmap (x i)
    map_add' := fun _ _ => funext fun _ => map_add ..
    map_smul' := fun _ _ => funext fun _ => map_smul .. }
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i =>
    DFunLike.congr_fun (qmap_id _) (x i)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun i =>
    (arrow_hom f.unop).qmap_comp (arrow_hom g.unop) (x i)

/-- Null arrays. We require null after all pullbacks so this definition makes sense
even for the formal fallback when the harmonic sheaf isn't available. -/
def tNull (k : Type) [Field k] [Points k] : VSub (arrays k) :=
  .interior fun X =>
    { carrier := {x | (obj X).TNull x}
      zero_mem' := TNull.zero
      add_mem' := TNull.add
      smul_mem' := fun c _ h => TNull.smul h c }

lemma mem_tNull [HaveOmega k] {X x} : x ∈ (tNull k).on X ↔ (obj X).TNull x :=
  ⟨fun h => VSub.interior_le _ _ h, fun h _ f => h.map (arrow_hom f)⟩

/-- Tensor symbol sheaf. -/
def tSheaf (k : Type) [Field k] [Points k] : VP (display k) := (tNull k).q

theorem isSheaf_t (k : Type) [Field k] [Points k] : Presheaf.IsSheaf (display k).J (tSheaf k) :=
  (tNull k).q_sheaf

/-- The symbols over a test. -/
abbrev TSym (d : Deco R) := VAt (tSheaf k) d.test

/-- Restrict tensor symbols. -/
def Hom.tmap (h : d.Hom d' f) : d.TSym →ₗ[ℝ] d'.TSym := resm _ h.arrow

/-- Array to sheaf. -/
def tsym (d : Deco R) : (ℕ → d.QSym) →ₗ[ℝ] d.TSym := (tNull k).π d.test

/-- Array of squares to sheaf. -/
def tsq (d : Deco R) : (ℕ → Square ℝ d.O) →ₗ[ℝ] d.TSym :=
  d.tsym.comp (LinearMap.pi fun i => d.qsym.comp (LinearMap.proj i))

lemma tsq_eq (d : Deco R) (x) : d.tsq x = d.tsym (fun i => d.qsym (x i)) := rfl

@[simp] lemma tmap_id (d : Deco R) : d.hom_id.tmap = LinearMap.id :=
  resm_id _ _

lemma Hom.tmap_comp (h : d.Hom d' f) (h' : d'.Hom d'' g) (x) :
    (h.comp h').tmap x = h'.tmap (h.tmap x) :=
  resm_comp_apply _ h'.arrow h.arrow x

lemma Hom.tmap_tsym (h : d.Hom d' f) (x) :
    h.tmap (d.tsym x) = d'.tsym (fun i => h.qmap (x i)) :=
  (tNull k).res_π h.arrow x

lemma Hom.tmap_tsq (h : d.Hom d' f) (x) :
    h.tmap (d.tsq x) = d'.tsq (fun i => Square.map (h.omap.restrictScalars ℝ) (x i)) := by
  rw [tsq_eq, tmap_tsym, tsq_eq]
  exact congrArg _ (funext fun _ => h.qmap_qsym _)

lemma locally_tsym (z : d.TSym) :
    Locally d.test fun Y f => ∃ x, (obj Y).tsym x = (arrow_hom f).tmap z :=
  (tNull k).locally_π z

variable [HaveOmega k]

lemma TNull.tsym {x} (hx : d.TNull x) : d.tsym x = 0 :=
  (tNull k).π_zero.mpr ((tNull k).le_close _ (mem_tNull.mpr hx))

lemma tsym_eq {x y} (h : d.TNull (x-y)) : d.tsym x = d.tsym y :=
  (tNull k).π_eq.mpr ((tNull k).le_close _ (mem_tNull.mpr h))

lemma tsym_zero_locally {x} (hx : d.tsym x = 0) :
    Locally d.test fun Y f => (obj Y).TNull (fun i => (arrow_hom f).qmap (x i)) :=
  ((tNull k).mem_close.mp ((tNull k).π_zero.mp hx)).mono fun _ _ h => mem_tNull.mp h

lemma tsq_zero {x} {b : Budget R} (hb : b.Valid d) {e : ℕ → ℝ}
    (hx : ∀ i, d.PaidSq b (x i) (e i))
    (he : Filter.Tendsto e Filter.atTop (nhds 0)) : d.tsq x = 0 :=
  (show d.TNull (fun i => d.qsym (x i)) from
    ⟨_,hb,_,he,fun i => ⟨_, hx i, rfl⟩⟩).tsym

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
