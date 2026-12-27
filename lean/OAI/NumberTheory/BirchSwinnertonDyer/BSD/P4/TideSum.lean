module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SumTame

/-!
# Sums of cutoff systems
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]


variable (P : Pack C)
section
variable {I : Type} [Finite I]
variable {q r : ℝ}

namespace Tide

variable (T : I → Tide V C)

@[instance_reducible]
def sum : Tide V C where
  X q := Wide.sum P (fun i => (T i).X q)
  split q := (Frame.sum P (fun i => ((T i).split q).basis)).isSplit
  inc h := Wide.sum.diag P (fun i => (T i).inc h)
  fits h := (Wide.sum.diag_fits ..).mpr (fun i => (T i).fits h)
  inc_refl _ := Wide.sum.ι_ext P (by simp)
  inc_inc _ _ := Wide.sum.ι_ext P (by simp)

@[simp]
theorem sum_X (q) : (sum P T).X q = Wide.sum P (fun i => (T i).X q) := rfl

@[simp]
theorem sum_inc (h : q ≤ r) :
    (sum P T).inc h = Wide.sum.diag P (fun i => (T i).inc h) := rfl

@[simp]
theorem sum_alpha {a} (h : q ≤ r) (ha : ((sum P T).X q).High a)
    (hb : ((sum P T).X r).High a) :
    (sum P T).alpha h ha hb = P.diag (fun i => (T i).alpha h (ha.part i) (hb.part i)) :=
  Wide.sum.diag_onE ..

@[simp]
theorem sum_alphaBand (h : q ≤ r) (w k l) :
    (sum P T).alphaBand h w k l = P.diag (fun i => (T i).alphaBand h w k l) := by
  simp [alphaBand, Band.sum.diag_app]

theorem Regular.sum (H : ∀ i, (T i).Regular) : (sum P T).Regular := by
  intro q r h w k l
  have _ (i) := H i h w k l
  rw [sum_alphaBand]
  infer_instance


namespace sum

variable (i : I)

def ι : T i ⟶ sum P T where
  app q := Wide.sum.ι P (fun j => (T j).X q) i
  comm := by simp

def π : sum P T ⟶ T i where
  app q := Wide.sum.π P (fun j => (T j).X q) i
  comm := by simp

@[simp] theorem ι_app (q) : (ι P T i).app q = Wide.sum.ι P (fun j => (T j).X q) i := rfl
@[simp] theorem π_app (q) : (π P T i).app q = Wide.sum.π P (fun j => (T j).X q) i := rfl

@[reassoc (attr := simp)] theorem ι_π_self : ι P T i ≫ π P T i = 𝟙 _ :=
  hom_ext (by simp)

@[reassoc (attr := simp)]
theorem ι_π_ne {i j} (h : i ≠ j) : ι P T i ≫ π P T j = 0 :=
  hom_ext (by simp [h])

variable {T} {U : Tide V C}

theorem ι_ext {f g : sum P T ⟶ U}
    (h : ∀ i, ι P T i ≫ f = ι P T i ≫ g) : f = g :=
  hom_ext (fun q => Wide.sum.ι_ext P (fun i => congrArg (fun m => m.app q) (h i)))

theorem π_ext {f g : U ⟶ sum P T}
    (h : ∀ i, f ≫ π P T i = g ≫ π P T i) : f = g :=
  hom_ext (fun q => Wide.sum.π_ext P (fun i => congrArg (fun m => m.app q) (h i)))

def lift (f : ∀ i, U ⟶ T i) : U ⟶ sum P T where
  app q := Wide.sum.lift P (fun i => (f i).app q)

  comm _ := Wide.sum.π_ext P (by simp [Hom.comm])

def desc (f : ∀ i, T i ⟶ U) : sum P T ⟶ U where
  app q := Wide.sum.desc P (fun i => (f i).app q)
  comm _ := Wide.sum.ι_ext P (by simp [Hom.comm])

@[simp] theorem lift_app (f : ∀ i, U ⟶ T i) (q) :
    (lift P f).app q = Wide.sum.lift P (fun i => (f i).app q) := rfl
@[simp] theorem desc_app (f : ∀ i, T i ⟶ U) (q) :
    (desc P f).app q = Wide.sum.desc P (fun i => (f i).app q) := rfl

@[reassoc (attr := simp)]
theorem lift_π (f : ∀ i, U ⟶ T i) : lift P f ≫ π P T i = f i :=
  hom_ext (by simp)

@[reassoc (attr := simp)]
theorem ι_desc (f : ∀ i, T i ⟶ U) : ι P T i ≫ desc P f = f i :=
  hom_ext (by simp)

theorem total (T : I → Tide V C) [Fintype I] : ∑ i, π P T i ≫ ι P T i = 𝟙 _ := by
  refine ι_ext P (fun i => ?_)
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h.symm]
  · simp

end sum


namespace Port
variable {T}
variable (B : ∀ i, (T i).Port v)

@[instance_reducible]
def sum : (sum P T).Port v where
  B := Band.sum P (fun i => (B i).B)
  beta q := Band.sum.diag P (fun i => (B i).beta q)
  fits q := (Band.sum.diag_fits ..).mpr (fun i => (B i).fits q)
  regular q k l := by
    rw [Band.sum.diag_app]
    change IsIso (P.diag fun i => (B i).betaBand q k l)
    infer_instance
  comm _ := Band.sum.ι_ext P (by simp)

@[simp] theorem sum_B : (sum P B).B = Band.sum P (fun i => (B i).B) := rfl
@[simp] theorem sum_beta (q) : (sum P B).beta q = Band.sum.diag P (fun i => (B i).beta q) := rfl

@[simp]
theorem sum_betaBand (q k l) :
    (sum P B).betaBand q k l = P.diag (fun i => (B i).betaBand q k l) :=
  Band.sum.diag_app ..

theorem inv_sum_betaBand (q k l) :
    inv ((sum P B).betaBand q k l) = P.diag (fun i => inv <| (B i).betaBand q k l) :=
  IsIso.inv_eq_of_hom_inv_id (by simp [P.diag_comp])

end Port
end Tide

namespace XTide
variable (X : I → XTide v C)

@[instance_reducible]
def sum : XTide v C where
  toTide := Tide.sum P (fun i => (X i).toTide)
  frame q := Frame.sum P (fun i => (X i).frame q)
  port := Tide.Port.sum P (fun i => (X i).port)
  basis := Band.Frame.sum P (fun i => (X i).basis)


@[simp] theorem sum_toTide :
    (sum P X).toTide = Tide.sum P (fun i => (X i).toTide) := rfl
@[simp] theorem sum_frame (q) :
    (sum P X).frame q = Frame.sum P (fun i => (X i).frame q) := rfl
@[simp] theorem sum_port :
    (sum P X).port = Tide.Port.sum P (fun i => (X i).port) := rfl
@[simp] theorem sum_basis :
    (sum P X).basis = Band.Frame.sum P (fun i => (X i).basis) := rfl

end XTide
end

namespace XTide

variable {I : Type} {J : I → Type} [∀ i, Finite (J i)]
variable {X : ∀ i, J i → XTide v C} {u : I → ℝ}

section
variable {T : TameSys C} [T.Law] [T.Packs P]
variable {h : V → ℝ} (hc : Moderate u fun i => Nat.card (J i))

include hc in
theorem Test.sum (H : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Test T h u (fun i => sum P (X i)) where
  frame mq := Frame.Test.sum hc (H.frame (mq.comp _))
  inc mq mr hqr := Wide.MapTest.diag hc
    (H.frame (mq.comp _)).obj (H.frame (mr.comp _)).obj
    (H.inc (mq.comp _) (mr.comp _) (fun p => hqr p.1))
  basis := Band.Frame.Test.sum hc H.basis
  beta mq := Band.MapTest.diag hc
    ((H.frame (mq.comp _)).obj.band (v:=fun _ => v) (.const ..))
    H.basis.obj (H.beta (mq.comp _))
  inv mq mk ml len := by
    simp only [sum_port, Tide.Port.inv_sum_betaBand]
    exact TameSys.Packs.diag hc (H.basis.obj.B (mk.comp _) (ml.comp _))
      (((H.frame (mq.comp _)).obj.band (v:=fun _ => v) (.const ..)).B (mk.comp _) (ml.comp _))
      (H.inv (mq.comp _) (mk.comp _) (ml.comp _) (len.comp _))

include hc in
theorem Tame.sum (H : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Tame T h u (fun i => sum P (X i)) :=
  fun _ _ r e => Test.sum P ((hc.comp _).mono e)
    (H (fun p : Sigma (J ∘ r) => ⟨r p.1, p.2⟩) (e.comp Sigma.fst))

end

theorem poly_ciSup {f : ∀ i, J i → ℝ}
    (h : Poly (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    Poly u (fun i => iSup (f i)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp [g.nonneg]
  obtain ⟨j,e⟩ := exists_eq_ciSup_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

theorem expLin_ciSup {f : ∀ i, J i → ℝ}
    (h : ExpLin (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    ExpLin u (fun i => iSup (f i)) := by
  obtain ⟨g,h0,hg⟩ := h
  refine ⟨g,h0,fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp
    positivity
  obtain ⟨j,e⟩ := exists_eq_ciSup_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

theorem poly_ciInf {f : ∀ i, J i → ℝ}
    (h : Poly (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    Poly u (fun i => iInf (f i)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp [g.nonneg]
  obtain ⟨j,e⟩ := exists_eq_ciInf_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

theorem expLin_ciInf {f : ∀ i, J i → ℝ}
    (h : ExpLin (fun p : Sigma J => u p.1) (fun p => f p.1 p.2)) :
    ExpLin u (fun i => iInf (f i)) := by
  obtain ⟨g,h0,hg⟩ := h
  refine ⟨g,h0,fun i => ?_⟩
  cases isEmpty_or_nonempty (J i)
  · simp
    positivity
  obtain ⟨j,e⟩ := exists_eq_ciInf_of_finite (f:=f i)
  simpa only [e] using hg ⟨i,j⟩

theorem Width.sum (H : Width (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Width u (fun i => sum P (X i)) := by
  intro K w r e q hq
  have h := H (fun p : Sigma (J ∘ r) => ⟨r p.1,p.2⟩) (e.comp Sigma.fst) (hq.comp Sigma.fst)
  exact ⟨expLin_ciSup h.1, expLin_ciInf h.2⟩

theorem Tight.sum (H : Tight (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) :
    Tight u (fun i => sum P (X i)) where
  ceil q := poly_ciSup (H.ceil q)
  floor q := poly_ciInf (H.floor q)

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
