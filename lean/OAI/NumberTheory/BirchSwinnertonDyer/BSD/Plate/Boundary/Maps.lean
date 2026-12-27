module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub

/-!
# Weight subcomplex and natural operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable (D : Boundary X) (v : View R)

/-- Weight filtration by the number of logarithmic factors. -/
def W (m : ℤ) : (D.forms v).Sub where
  at_ x := {
    carrier := {a | ∃ α, D.Weighs v x m α ∧ D.germ v x α = a}
    zero_mem' := ⟨_, .zero, D.germ_zero v x⟩
    add_mem' := by
      rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
      exact ⟨_, h.add k, h.valid.germ_add k.valid⟩
    neg_mem' := by
      rintro _ ⟨_,h,rfl⟩
      exact ⟨_, h.neg, D.germ_neg ..⟩
    d_mem' := by
      rintro _ ⟨_,h,rfl⟩
      exact ⟨_, h.d, h.valid.d_germ.symm⟩
    part_mem' := by
      rintro _ ⟨_,h,rfl⟩ i
      exact ⟨_, h.part i, (h.valid.part_germ i).symm⟩
  }
  stable' := by
    rintro x w hw ⟨_,h,e⟩
    filter_upwards [h.eventually, h.valid.good_germ.eq hw e] with _ hy hey using ⟨_,hy,hey⟩

lemma mem_W {x : v.site X} {a : (D.forms v).stalk x} {m : ℤ} :
    a ∈ D.W v m x ↔ ∃ α, D.Weighs v x m α ∧ D.germ v x α = a := .rfl

variable {D v} in
lemma Weighs.mem_W {x : v.site X} {α m} (h : D.Weighs v x m α) :
    D.germ v x α ∈ D.W v m x :=
  ⟨_,h,rfl⟩

variable {D v} in
lemma Valid.mem_W {x : v.site X} {α} (h : D.Valid v α x) (m) :
    D.germ v x α ∈ D.W v m x ↔ D.Weighs v x m α :=
  ⟨fun ⟨_,k,e⟩ => k.congr ((h.germ_eq k.valid).mp e.symm), Weighs.mem_W⟩

instance linear_W (m) : (D.W v m).Linear v.K where
  stalk x := ⟨by
    rintro c _ ⟨_,h,rfl⟩
    rw [← h.valid.germ_smul]
    exact (h.smul (.val c)).mem_W⟩

instance (m) :
    @Sheaf.Sub.Linear (no_index X.space.All) _ _ (D.W .alg m) R _ (fun _ => inferInstance) :=
  D.linear_W .alg m

instance (r : R →+* ℂ) (m) :
    @Sheaf.Sub.Linear (no_index (X.space.pt r)) _ _ (D.W (.hol r) m)
      (no_index ℂ) _ (fun _ => inferInstance) :=
  D.linear_W (.hol r) m

lemma W_mono : Monotone (D.W v) := by
  rintro _ _ le x _ ⟨_,h,rfl⟩
  exact (h.mono le).mem_W

lemma mul_W (m n : ℤ) :
    (D.mul v).Maps (D.W v m) (D.W v n) (D.W v (m+n)) := by
  rintro x _ ⟨_,h,rfl⟩ _ ⟨_,k,rfl⟩
  rw [h.valid.mul_germ k.valid]
  exact (h.mul k).mem_W

lemma one_mem_W : D.one v ∈ (D.W v 0).Γ :=
  fun _ => (Weighs.one le_rfl).mem_W

lemma W_neg {m : ℤ} (hm : m < 0) : D.W v m = ⊥ := by
  apply le_bot_iff.mp
  rintro x _ ⟨_,h,rfl⟩
  rw [h.valid.germ_eq_zero.mpr (h.vanish hm)]
  exact DG.Sub.zero_mem _

lemma part_mem_W {x : v.site X} (a : (D.forms v).stalk x) (m) :
    ((D.forms v).stalk x).part m a ∈ D.W v m x := by
  obtain ⟨_,h,rfl⟩ := D.exists_germ v a
  rw [h.part_germ]
  exact (h.part_weighs m).mem_W

lemma W_top {m : ℤ} (h : (D.forms v).LE m) : D.W v m = ⊤ := by
  apply top_le_iff.mp
  intro x a _
  refine DG.Sub.mem_of_parts _ ?_
  intro i
  rcases le_or_gt i m with le | gt
  · exact D.W_mono v le x (D.part_mem_W v a i)
  · rw [DG.vanishes_iff.mp (h x gt)]
    exact DG.Sub.zero_mem _

variable {D v}

section
variable {Y' : QP S} {E : Boundary Y'} {w : View S} {f : CMap (w.site Y') (v.site X)}

/-- A multiplicative weight-preserving map given on fields by `φ`. -/
structure Acts (g : (D.forms v).Map f (E.forms w)) (φ : X.Raw → Y'.Raw) : Prop where
  weighs {y α m} : D.Weighs v (f y) m α → E.Weighs w y m (φ α)
  germ {y α} : D.Valid v α (f y) → g y (D.germ v (f y) α) = E.germ w y (φ α)
  mul' (α β) : φ (α * β) = φ α * φ β
  one' : φ 1 = 1

namespace Acts

variable {g g' : (D.forms v).Map f (E.forms w)} {φ φ' : X.Raw → Y'.Raw}
variable (h : Acts g φ)

include h

lemma valid {y α} (ha : D.Valid v α (f y)) : E.Valid w (φ α) y :=
  let ⟨_,ha⟩ := ha; (h.weighs ha).valid

lemma maps_W (m) : g.Maps (D.W v m) (E.W w m) := by
  rintro y _ ⟨_,ha,rfl⟩
  rw [h.germ ha.valid]
  exact (h.weighs ha).mem_W

lemma mul (y a b) :
    g y (D.mul v (f y) a b) = E.mul w y (g y a) (g y b) := by
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  obtain ⟨_,hb,rfl⟩ := D.exists_germ v b
  rw [ha.mul_germ hb, h.germ (ha.mul hb), h.germ ha, h.germ hb,
    (h.valid ha).mul_germ (h.valid hb), h.mul']

lemma sec {α} (ha : ∀ x, D.Valid v α x) :
    g.Γ (D.sec v α ha) = E.sec w (φ α) (fun _ => h.valid (ha _)) :=
  Sheaf.Γ.ext fun _ => h.germ (ha _)

lemma secOn {U V} (hf : Set.MapsTo f V U) {α} (ha : ∀ x ∈ U, D.Valid v α x) :
    g.ΓOn hf (D.secOn v U α ha) =
      E.secOn w V (φ α) (fun _ hy => h.valid (ha _ (hf hy))) :=
  Sheaf.Γ.ext fun y => h.germ (ha _ (hf y.2))

lemma one_stalk (y) : g y (D.one v (f y)) = E.one w y := by
  rw [one_apply, h.germ .one, h.one', one_apply]

lemma one : g.Γ (D.one v) = E.one w := Sheaf.Γ.ext h.one_stalk

lemma eq (k : Acts g' φ') (e : ∀ α, φ α = φ' α) : g = g' := by
  ext y a
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v a
  rw [h.germ ha, k.germ ha, e]

lemma rebase {f'} (e : f = f') : Acts (g.rebase e) φ := by subst f'; exact h

lemma semilinear (a : v.K →+* w.K)
    (smul : ∀ y c α, Y'.Match (E.punct w y) (φ (v.val X c • α)) (w.val Y' (a c) • φ α)) :
    g.Semilinear a := by
  intro y c z
  obtain ⟨_,ha,rfl⟩ := D.exists_germ v z
  rw [← ha.germ_smul, h.germ (ha.smul (.val c)), h.germ ha, ← (h.valid ha).germ_smul]
  exact E.germ_congr w (smul ..)

lemma trans {Z' : QP T} {F : Boundary Z'} {u : View T}
    {j : CMap (u.site Z') (w.site Y')} {p : (E.forms w).Map j (F.forms u)}
    {ψ : Y'.Raw → Z'.Raw} (k : Acts p ψ) :
    Acts (p.comp g) (ψ ∘ φ) where
  weighs ha := k.weighs (h.weighs ha)
  germ {z _} ha := by
    change p z (g _ _) = _
    rw [h.germ ha, k.germ (h.valid ha)]
    rfl
  mul' α β := by rw [Function.comp_apply, h.mul', k.mul']; rfl
  one' := by rw [Function.comp_apply, h.one', k.one']

end Acts

variable (D v) in
lemma acts_id : Acts (D.forms v).id id where
  weighs h := h
  germ _ := rfl
  mul' _ _ := rfl
  one' := rfl

lemma exists_acts (φ : X.Raw →ₐ[ℂ] Y'.Raw)
    (weight : ∀ {y α m}, D.Weighs v (f y) m α → E.Weighs w y m (φ α))
    (part : ∀ i α, φ (X.part i α) = Y'.part i (φ α))
    (d : ∀ {y α}, D.Valid v α (f y) →
      Y'.Match (E.punct w y) (Y'.d (φ α)) (φ (X.d α))) :
    ∃ g : (D.forms v).Map f (E.forms w), Acts g φ := by
  have h : (D.pre v).IsMap f (E.pre w) 0 (fun a => ⟨φ a.un⟩) :=
    .mk₀ (fun _ _ ⟨_,ha⟩ => (weight ha).valid)
      (fun _ _ ha => (weight (Weighs.of_vanish (m := -1) ha)).vanish (by decide))
      (fun _ _ => View.Paper.inj (map_add φ _ _))
      (fun _ _ => View.Paper.inj (part ..))
      (fun _ _ ha => (E.pre_rel ..).mpr (d ha))
  exact ⟨h.map, weight, fun ha => h.map_germ _ ha.pre_good, map_mul φ, map_one φ⟩

end

variable (D)

section Pull
variable (E : Boundary Y) (v : View R) (u : X ⟶ Y)

lemma exists_formsPull (h : D.MapsTo E u) :
    ∃ g : (E.forms v).Map (v.map u) (D.forms v), Acts g u.raw :=
  exists_acts u.raw (fun ha => ha.pull u (h.reaches _))
    (u.raw_part) (fun ha => ha.d_pull u (h.reaches _))

def formsPull (h : D.MapsTo E u) : (E.forms v).Map (v.map u) (D.forms v) :=
  (D.exists_formsPull E v u h).choose

lemma actsPull (h : D.MapsTo E u) : Acts (D.formsPull E v u h) u.raw :=
  (D.exists_formsPull E v u h).choose_spec

lemma formsPull_linear (h : D.MapsTo E u) : (D.formsPull E v u h).Linear v.K :=
  (D.actsPull E v u h).semilinear _ (fun _ _ _ =>
    .of_eq (by rw [QP.Hom.raw_smul, v.comp_val]; rfl))

end Pull

section

variable (B : Boundary X) (v : View R)

/-- Enlarging the boundary. -/
def formsIncl (h : D.MapsTo B (𝟙 X)) : (B.forms v).Hom (D.forms v) :=
  (D.formsPull B v (𝟙 X) h).rebase (congrArg CMap.ofContinuousMap (v.map_id _))

lemma actsIncl (h : D.MapsTo B (𝟙 X)) : Acts (D.formsIncl B v h) id := by
  rw [show (id : X.Raw → _) = QP.Hom.raw (𝟙 X) from (funext QP.Hom.id_raw).symm]
  exact (D.actsPull B v (𝟙 X) h).rebase _

lemma formsIncl_linear (h : D.MapsTo B (𝟙 X)) : (D.formsIncl B v h).Linear v.K :=
  (D.actsIncl B v h).semilinear _ (fun _ _ _ => .rfl)

lemma formsPull_id :
    D.formsIncl D v (.id D) = (D.forms v).id :=
  (D.actsIncl ..).eq (D.acts_id v) (fun _ => rfl)

lemma formsPull_comp {E : Boundary Y} {F : Boundary Z} (u : X ⟶ Y) (w : Y ⟶ Z)
    (h : D.MapsTo E u) (k : E.MapsTo F w) :
    (D.formsPull F v (u ≫ w) (h.comp k)).rebase
         (congrArg CMap.ofContinuousMap (v.map_comp _ _)) =
      (D.formsPull E v u h).comp (E.formsPull F v w k) :=
  ((D.actsPull ..).rebase _).eq ((E.actsPull ..).trans (D.actsPull ..))
    (QP.Hom.comp_raw u w)

end

section BC
variable (a : R →+* S)

lemma exists_formsBC :
    ∃ g : (D.forms .alg).Map (X.bcAll a) ((D.bc a).forms .alg), Acts g (X.rawBC a) :=
  exists_acts (X.rawBC a) (fun ha => ha.bc a)
    (X.rawBC_part a) (fun _ => .of_eq (X.d_rawBC a _))

/-- Algebraic base change. -/
def formsBC : (D.forms .alg).Map (X.bcAll a) ((D.bc a).forms .alg) :=
  (D.exists_formsBC a).choose

lemma actsBC : Acts (v := .alg) (w := .alg) (D.formsBC a) (X.rawBC a) :=
  (D.exists_formsBC a).choose_spec

lemma formsBC_semilinear : (D.formsBC a).Semilinear a :=
  (D.actsBC a).semilinear a (fun _ _ _ => .rfl)

lemma formsBC_id : D.formsBC (.id R) = (D.forms .alg).id :=
  (D.actsBC ..).eq (D.acts_id ..) (fun _ => rfl)

lemma formsBC_comp (b : S →+* T) :
    D.formsBC (b.comp a) = ((D.bc a).formsBC b).comp (D.formsBC a) :=
  (D.actsBC ..).eq ((D.actsBC ..).trans ((D.bc a).actsBC ..)) (fun _ => rfl)

lemma formsBC_naturality {E : Boundary Y} (u : X ⟶ Y) (h : D.MapsTo E u) :
    (D.formsBC a).comp (D.formsPull E .alg u h) =
      ((D.bc a).formsPull (E.bc a) .alg (u.bc a) (h.bc a)).comp (E.formsBC a) :=
  ((D.actsPull ..).trans (D.actsBC ..)).eq
    ((E.actsBC ..).trans ((D.bc a).actsPull ..)) (fun _ => rfl)

end BC

section Hol
variable (r : R →+* ℂ)

lemma exists_formsHol :
    ∃ g : (D.forms .alg).Map (X.fiberAll r) (D.forms (.hol r)), Acts g id :=
  exists_acts (D := D) (E := D) (v := .alg) (w := .hol r) (f := X.fiberAll r)
    (AlgHom.id ℂ _) (fun ha => ha.of_alg)
    (fun _ _ => rfl) (fun _ => .rfl)

/-- Passage to holomorphic forms. -/
def formsHol : (D.forms .alg).Map (X.fiberAll r) (D.forms (.hol r)) :=
  (D.exists_formsHol r).choose

lemma actsHol : Acts (v := .alg) (w := .hol r) (D.formsHol r) id :=
  (D.exists_formsHol r).choose_spec

lemma formsHol_semilinear : (D.formsHol r).Semilinear r :=
  (D.actsHol r).semilinear r (fun _ _ _ => (D.eventually_punct _).mpr
    (Eventually.of_forall fun _ _ => rfl))

lemma formsHol_naturality {E : Boundary Y} (u : X ⟶ Y) (h : D.MapsTo E u) :
    (D.formsHol r).comp (D.formsPull E .alg u h) =
      (D.formsPull E (.hol r) u h).comp (E.formsHol r) :=
  ((D.actsPull ..).trans (D.actsHol ..)).eq
    ((E.actsHol ..).trans (D.actsPull ..)) (fun _ => rfl)

end Hol
end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
