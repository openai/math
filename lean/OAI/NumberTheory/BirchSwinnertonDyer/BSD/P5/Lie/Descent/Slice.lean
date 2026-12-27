module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Wires
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR.SliceRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR.SliceFrac

/-!

# Operators on a slice

We need to reason with the slice arrows used in the mobilization hypothesis
(`MovesD`/`MovesN`), evaluated not just integrally but on the adic object.
As operator algebra we use the ℚ_[p]-linear endomorphisms on that slice.

Any endomorphism on the lattice on a slice extends through
completion and localization to that ring. It preserves rational sections.
We shall also need to establish equations involving such operators together
with ordinary p-adic operators. For this we reduce equations to frozen
precision (`atLevel`), after clearing denominators.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat SliceR Limits
open scoped ENNReal

attribute [-simp] End.one_def End.mul_def

section Completion
variable {P : Probe.{0}} {X : P.RAb} {U : P.C} (q : ℕ)

open Adic

lemma extend_hat (x : X.over U ⟶ X.over U) :
    ∃ y, (P.over U).map (Adic.ι q X) ≫ y = x ≫ (P.over U).map (Adic.ι q X) := by
  let t := isLimitOfPreserves (P.over U) (limit.isLimit (tower q X))
  let z : tower q X ⋙ P.over U ⟶ tower q X ⋙ P.over U :=
    { app := fun n => (modulo U (q^n.unop)).map x
      naturality := by
        intro n m a
        let f := (P.over U).map (Red.restrict (pow_dvd_pow q a.unop.le) X)
        have h : quotient U (q ^ n.unop) (X.over U) ≫ f =
            quotient U (q ^ m.unop) (X.over U) :=
          ((P.over U).map_comp _ _).symm.trans (congrArg _ (Red.mk_restrict _ _))
        erw [← cancel_epi (quotient U (q^n.unop) (X.over U))]
        change _ ≫ f ≫ _ = _ ≫ _ ≫ f
        erw [quot_nat_assoc,h,← Category.assoc,h,quot_nat] }
  let c := (P.over U).mapCone (limit.cone (tower q X))
  let c' : Cone (tower q X ⋙ P.over U) := ⟨c.pt,c.π ≫ z⟩
  refine ⟨t.lift c', t.hom_ext (fun n => ?_)⟩
  erw [Category.assoc,t.fac]
  change _ ≫ (P.over U).map (Hat.π q X n.unop) ≫ _ =
    _ ≫ (P.over U).map (Hat.π q X n.unop)
  erw [Category.assoc,← Category.assoc, ← Functor.map_comp,Hat.ι_π]
  exact quot_nat x

end Completion

section

variable {P : Probe.{0}} {U : P.C} {X Y : SliceR U} {f : X ⟶ Y} {q : ℕ}
  (h : SliceR.Mod q f)

private def desc (x : End X) : End Y :=
  End.coeEnd (h.desc (x.coeHom ≫ f) (by rw [← Preadditive.comp_nsmul,h.smul_zero,comp_zero]))

@[reassoc] private lemma desc_fac (x : End X) :
    f ≫ (desc h x).coeHom = x.coeHom ≫ f :=
  h.fac _ (by rw [← Preadditive.comp_nsmul,h.smul_zero,comp_zero])

private def project : End X →+* End Y :=
  have := h.epi
  { toFun := desc h
    map_zero' := End.coeHom_injective (by rw [← cancel_epi f]; simp [desc_fac])
    map_add' := fun _ _ => End.coeHom_injective (by rw [← cancel_epi f]; simp [desc_fac])
    map_one' := End.coeHom_injective (by rw [← cancel_epi f]; simp [desc_fac])
    map_mul' := fun _ _ => End.coeHom_injective (by rw [← cancel_epi f]; simp [desc_fac,desc_fac_assoc]) }

end

variable (r : Realization) (U : r.sat.C) (p : Nat.Primes) (n : ℕ)

abbrev Broad := End ((r.W.adic p).over U)
abbrev ChartOp := End ((r.W.unit p).over U)
abbrev ModOp (m) := End ((r.Wmod m).over U)
abbrev BaseOp := ModOp r U 0

def nearOp : r.F p →+* Broad r U p :=
  ((r.sat.over U).mapEndRingHom _).comp (r.fc p)

def herei : r.Fi p →+* ChartOp r U p :=
  ((r.sat.over U).mapEndRingHom _).comp (r.fci p)

def thaw : ChartOp r U p →+* Broad r U p :=
  (frac (some p.val)).mapEndRingHom _

lemma thaw_herei (x : r.Fi p) :
    thaw r U p (herei r U p x) = nearOp r U p x := by
  apply End.coeHom_injective
  change (frac _).map ((r.sat.over U).map _) = (r.sat.over U).map (r.fc p x).coeHom
  rw [frac_map_over,r.fc_val]

lemma mod_fcπ : SliceR.Mod (p.val ^ n) ((r.sat.over U).map (r.fcπ p n)) := by
  have h : Adic.IsReduction (p.val ^ n) (Adic.mk _ (r.W.unit p)) :=
    ⟨inferInstance,.cokernel _⟩
  exact .over _ (h.of_iso (.refl _) (r.fcIso p n) (by simp [r.mk_fcIso]))

@[no_expose] def atLevel : ChartOp r U p →+* ModOp r U (p.val ^ n) :=
  project (mod_fcπ r U p n)

@[reassoc] lemma atLevel_fac (x : ChartOp r U p) :
    (r.sat.over U).map (r.fcπ p n) ≫ (atLevel r U p n x).coeHom =
      x.coeHom ≫ (r.sat.over U).map (r.fcπ p n) :=
  desc_fac (mod_fcπ ..) _

lemma atLevel_ext {x y : ChartOp r U p}
    (h : ∀ n, atLevel r U p n x = atLevel r U p n y) : x = y := by
  refine End.coeHom_injective (joint_over _ (fun _ _ _ => r.fcπ_ext p) _ _ ?_)
  intro n
  rw [← atLevel_fac,← atLevel_fac,h]

lemma atLevel_herei (x : r.Fi p) :
    atLevel r U p n (herei r U p x) =
      ((r.sat.over U).mapEndRingHom _) (r.redF p n x) := by
  apply End.coeHom_injective
  rw [← cancel_epi ((r.sat.over U).map (r.fcπ p n)),atLevel_fac]
  change (r.sat.over U).map _ ≫ _ = _ ≫ (r.sat.over U).map _
  rw [← Functor.map_comp,← Functor.map_comp,r.fci_π]

/-- p-adic scalars on that slice. -/
def sliceScale : ℚ_[p] →+* Broad r U p :=
  (nearOp r U p).comp (algebraMap _ _)

/-- Ring of linear slice operators. -/
def central : Subring (Broad r U p) :=
  Subring.centralizer (Set.range (sliceScale r U p))

abbrev Operators := ↥(central r U p)

def here : r.F p →+* Operators r U p :=
  (nearOp r U p).codRestrict _ fun x _ ⟨a, ea⟩ => by
    cases ea
    exact (Commute.map (Algebra.commutes a x) (nearOp r U p)).eq

instance : Algebra ℚ_[p] (Operators r U p) :=
  ((here r U p).comp (algebraMap _ _)).toAlgebra'
    fun a x => Subtype.ext (x.property _ ⟨a, rfl⟩)

lemma thaw_central (x : ChartOp r U p) : thaw r U p x ∈ central r U p := by
  rintro _ ⟨a, rfl⟩
  apply End.coeHom_injective
  symm
  refine Frac.commPadic _ _ _ (fun z => ?_) a
  have h : Commute (herei r U p (r.scalarF p z)) x := by
    apply atLevel_ext
    intro n
    rw [map_mul, map_mul, atLevel_herei, r.redF_scalarF, map_natCast]
    exact Nat.cast_comm ..
  have e := h.symm.map (thaw r U p)
  rw [thaw_herei] at e
  exact congrArg End.coeHom e.eq

def invert : ChartOp r U p →+* Operators r U p :=
  (thaw r U p).codRestrict _ (thaw_central r U p)

lemma invert_herei (x : r.Fi p) :
    invert r U p (herei r U p x) = here r U p x :=
  Subtype.ext (thaw_herei r U p x)

def thicken (x : BaseOp r U) : ChartOp r U p :=
  End.coeEnd (extend_hat p.val x.coeHom).choose

@[reassoc] lemma thicken_fac (x : BaseOp r U) :
    (r.sat.over U).map (Adic.ι p.val r.W.disc) ≫ (thicken r U p x).coeHom =
      x.coeHom ≫ (r.sat.over U).map (Adic.ι p.val r.W.disc) :=
  (extend_hat p.val x.coeHom).choose_spec

lemma atLevel_thicken (x : BaseOp r U) :
    (r.sat.over U).map (r.trans (dvd_zero (p.val ^ n))) ≫ (atLevel r U p n (thicken r U p x)).coeHom =
      x.coeHom ≫ (r.sat.over U).map (r.trans (dvd_zero _)) := by
  erw [← r.ι_fcπ,Functor.map_comp,Category.assoc,atLevel_fac,thicken_fac_assoc]

def enter (x : BaseOp r U) : Operators r U p :=
  invert r U p (thicken r U p x)

lemma enter_disc (x : BaseOp r U) :
    (r.sat.over U).map (Frac.ι none r.W.disc ≫ r.W.toAdic p) ≫ (enter r U p x).val.coeHom =
      x.coeHom ≫ (r.sat.over U).map (Frac.ι none r.W.disc ≫ r.W.toAdic p) := by
  erw [r.W.ι_toAdic,Functor.map_comp,Category.assoc]
  change _ ≫ Fracs.ι (some p.val) ((r.W.unit p).over U) ≫ (frac _).map (thicken r U p x).coeHom = _
  rw [Fracs.ι_map,thicken_fac_assoc]
  rfl

def sectionAction : Operators r U p →+* AddMonoid.End (r.W.adic p U) where
  toFun x := x.val.coeHom.appAdd (𝟙 U)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def rationalInputs : AddSubgroup (r.W.adic p U) :=
  ((r.W.toAdic p).appAdd U).range

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
