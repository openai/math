module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

/-!
# Selmer groups via coefficient slices of geometric points

Take the preimage of Sha in H¹. For the coefficients we usually take a
functorial subgroup (`Slice`), e.g. the n-torsion or the p-primary part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

/-- A rule selecting a subgroup, preserved by all group homomorphisms. -/
structure Slice where
  cut (A : Type) [AddCommGroup A] : AddSubgroup A
  maps : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B),
    ∀ ⦃x⦄, x ∈ cut A → f x ∈ cut B

namespace Slice
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (D D' : Slice)

/-- n-torsion. -/
abbrev lev (n : ℕ) : Slice where
  cut A _ := ntors A n
  maps f x hx := (ntors.map n f ⟨x,hx⟩).property

/-- p-primary. -/
abbrev pri (p : Nat.Primes) : Slice where
  cut A _ := PPrimary.part A p
  maps f x hx := (PPrimary.map p f ⟨x,hx⟩).property

/-- Restricted map. -/
def map (f : A →+ B) : D.cut A →+ D.cut B :=
  (f.comp (D.cut A).subtype).codRestrict (D.cut B) fun x => D.maps f x.property

@[simp]
lemma val_map (f : A →+ B) (x : D.cut A) : (D.map f x : B) = f x := rfl

instance : Preorder Slice where
  le D D' := ∀ (M : Type) [AddCommGroup M], D.cut M ≤ D'.cut M
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ := le_trans (h _) (h' _)

lemma lev_mono {m n : ℕ} (h : m ∣ n) : lev m ≤ lev n := by
  intro M _ x hx
  change m • x = 0 at hx
  change n • x = 0
  obtain ⟨_,rfl⟩ := h
  rw [mul_comm, mul_smul, hx, smul_zero]

lemma pow_le_pri (p : Nat.Primes) (i : ℕ) : lev (p.val ^ i) ≤ pri p :=
  fun _ _ => PPrimary.le_part ..

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (M : CRep ℤ Γ)

/-- Slice of a representation. Compatible by defeq with restriction along
group homomorphisms; `(lev n).rep M` is `M.ctors n` (all at ordinary,
not reducible-only, transparency). -/
abbrev rep : CRep ℤ Γ :=
  CRep.of (W := D.cut M) {
    toFun := fun g => (D.map (M.ρ g).toAddMonoidHom).toIntLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl
  } ((M.cont.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

lemma rep_lev (n : ℕ) : (lev n).rep M = M.ctors n := rfl

@[simp]
lemma rep_ρ_val (σ : Γ) (x : D.rep M) : ((D.rep M).ρ σ x : M) = M.ρ σ x := rfl

/-- Inclusion. -/
def incl : D.rep M ⟶ M :=
  CRep.Hom.ofAdd (D.cut M).subtype (fun _ _ => rfl) continuous_subtype_val

lemma incl_lev (n : ℕ) : (lev n).incl M = M.ctorsIncl n := rfl

@[simp] lemma incl_apply (x : D.rep M) : D.incl M x = x := rfl

/-- Change of slice. -/
def raise {D D' : Slice} (h : D ≤ D') : D.rep M ⟶ D'.rep M :=
  CRep.Hom.ofAdd (AddSubgroup.inclusion (h M)) (fun _ _ => rfl)
    (continuous_subtype_val.subtype_mk _)

@[simp] lemma raise_val {D D' : Slice} (h : D ≤ D') (x : D.rep M) :
    (raise M h x : M) = x := rfl

variable {M} {M' M'' : CRep ℤ Γ}

/-- Restricted morphism between representations. -/
def repMap (f : M ⟶ M') : D.rep M ⟶ D.rep M' :=
  CRep.Hom.ofAdd (D.map f.hom.toAddMonoidHom) (fun _ _ => Subtype.ext (f.comm _ _))
    ((f.cont.comp continuous_subtype_val).subtype_mk _)

lemma repMap_lev (f : M ⟶ M') (n : ℕ) : (lev n).repMap f = f.ctors n := rfl

@[simp] lemma repMap_val (f : M ⟶ M') (x : D.rep M) :
    (D.repMap f x : M') = f x := rfl

@[simp] lemma repMap_id : D.repMap (𝟙 M) = 𝟙 _ := rfl

lemma repMap_comp (f : M ⟶ M') (g : M' ⟶ M'') :
    D.repMap (f ≫ g) = D.repMap f ≫ D.repMap g := rfl

@[simp] lemma repMap_zero : D.repMap (0 : M ⟶ M') = 0 := rfl

lemma repMap_add (f g : M ⟶ M') : D.repMap (f + g) = D.repMap f + D.repMap g := rfl

lemma repMap_incl (f : M ⟶ M') :
    D.repMap f ≫ D.incl M' = D.incl M ≫ f := rfl

lemma incl_H1_repMap (f : M ⟶ M') (x : (D.rep M).H1) :
    (D.incl M').H1 ((D.repMap f).H1 x) = f.H1 ((D.incl M).H1 x) := by cases x; rfl

variable {D D'}

lemma raise_incl (h : D ≤ D') : raise M h ≫ D'.incl M = D.incl M := rfl

lemma raise_repMap (h : D ≤ D') (f : M ⟶ M') :
    raise M h ≫ D'.repMap f = D.repMap f ≫ raise M' h := rfl

lemma incl_H1_raise (h : D ≤ D') (x : (D.rep M).H1) :
    (D'.incl M).H1 ((raise M h).H1 x) = (D.incl M).H1 x := by cases x; rfl

end
end Slice

namespace GS
variable {K : Type} [Field K] [NumberField K] [Places K]
  (G : GS K) {H J : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType] [J.LocallyFiniteType]

section
variable {M : CRep ℤ (GalAbs K)} (i : M ⟶ G.galPts)

/-- Classes with vanishing local obstructions. -/
def selSub : AddSubgroup M.H1 :=
  G.sha.comap i.H1.toAddMonoidHom

abbrev SelSub : Type := G.selSub i

lemma mem_selSub (x : M.H1) : x ∈ G.selSub i ↔ i.H1 x ∈ G.sha := Iff.rfl

/-- Global obstruction. -/
def selObs : G.SelSub i →+ G.Sha :=
  (i.H1.toAddMonoidHom.comp (G.selSub i).subtype).codRestrict
    G.sha fun x => x.property

@[simp] lemma val_selObs (x : G.SelSub i) : (G.selObs i x).val = i.H1 x.val := rfl
end

variable (D : Slice)

abbrev selSlice := G.selSub (D.incl G.galPts)
abbrev SelSlice : Type := G.selSlice D

lemma mem_selSlice (x : (D.rep G.galPts).H1) :
    x ∈ G.selSlice D ↔ (D.incl G.galPts).H1 x ∈ G.sha := Iff.rfl

/-- Global obstruction. -/
def selObsSlice : G.SelSlice D →+ G.Sha :=
  G.selObs (D.incl G.galPts)

@[simp] lemma val_selObsSlice (x : G.SelSlice D) :
    (G.selObsSlice D x).val = (D.incl G.galPts).H1 x.val := rfl

/-- Sel_n. -/
abbrev SelLev (n : ℕ) := G.SelSlice (.lev n)

/-- Sel_{p∞}. -/
abbrev SelPri (p : Nat.Primes) := G.SelSlice (.pri p)

variable {G}

lemma maps_selSlice (f : G ⟶ H) {x : (D.rep G.galPts).H1}
    (hx : x ∈ G.selSlice D) : (D.repMap f.onGalPts).H1 x ∈ H.selSlice D := by
  rw [mem_selSlice, D.incl_H1_repMap]
  exact f.maps_sha hx

/-- Functoriality. -/
def NatHom.onSel (f : G ⟶ H) : G.SelSlice D →+ H.SelSlice D :=
  ((D.repMap f.onGalPts).H1.toAddMonoidHom.comp (G.selSlice D).subtype).codRestrict
    (H.selSlice D)
    fun x => maps_selSlice D f x.property

@[simp] lemma val_onSel (f : G ⟶ H) (x : G.SelSlice D) :
    (f.onSel D x).val = (D.repMap f.onGalPts).H1 x.val := rfl

lemma selObs_onSel (f : G ⟶ H) (x : G.SelSlice D) :
    H.selObsSlice D (f.onSel D x) = f.onSha (G.selObsSlice D x) :=
  Subtype.ext (D.incl_H1_repMap ..)

@[simp] lemma onSel_id : (𝟙 G : G ⟶ G).onSel D = .id _ := by
  ext x
  simp

lemma onSel_comp (f : G ⟶ H) (g : H ⟶ J) :
    (f ≫ g).onSel D = (g.onSel D).comp (f.onSel D) := by
  ext x
  simp [onGalPts_comp, D.repMap_comp, CRep.Hom.H1_comp]

@[simp] lemma onSel_zero : (0 : G ⟶ H).onSel D = 0 := by
  ext x
  simp

lemma onSel_add (f g : G ⟶ H) : (f+g).onSel D = f.onSel D + g.onSel D := by
  ext x
  simp [onGalPts_add, D.repMap_add, CRep.Hom.H1_add]

def onSelHom : (G ⟶ H) →+ (G.SelSlice D →+ H.SelSlice D) where
  toFun := NatHom.onSel D
  map_zero' := onSel_zero D
  map_add' := onSel_add D

@[simp] lemma onSelHom_apply (f : G ⟶ H) : onSelHom D f = f.onSel D := rfl

lemma onSel_sub (f g : G ⟶ H) : (f-g).onSel D = f.onSel D - g.onSel D := map_sub (onSelHom D) f g

lemma onSel_nsmul (k : ℕ) (f : G ⟶ H) : (k • f).onSel D = k • f.onSel D := map_nsmul (onSelHom D) k f

/-- Induced isomorphism. -/
def selCongr (e : G ≅ H) : G.SelSlice D ≃+ H.SelSlice D where
  __ := e.hom.onSel D
  invFun := e.inv.onSel D
  left_inv x := by
    change e.inv.onSel D (e.hom.onSel D x) = x
    rw [← AddMonoidHom.comp_apply, ← onSel_comp, e.hom_inv_id, onSel_id]
    rfl
  right_inv x := by
    change e.hom.onSel D (e.inv.onSel D x) = x
    rw [← AddMonoidHom.comp_apply, ← onSel_comp, e.inv_hom_id, onSel_id]
    rfl

lemma selCongr_apply (e : G ≅ H) (x : G.SelSlice D) :
    selCongr D e x = e.hom.onSel D x := rfl

lemma selCongr_symm (e : G ≅ H) : (selCongr D e).symm = selCongr D e.symm := rfl

variable (G)

def selRingHom : End G →+* AddMonoid.End (G.SelSlice D) where
  toFun f := f.asHom.onSel D
  map_one' := onSel_id D
  map_mul' f g := onSel_comp D g.asHom f.asHom
  map_zero' := onSel_zero D
  map_add' f g := onSel_add D f.asHom g.asHom

lemma selRingHom_apply (f : End G) : G.selRingHom D f = f.asHom.onSel D := rfl

variable {D} {D' D'' : Slice} (h : D ≤ D') (h' : D' ≤ D'')

lemma raises_selSlice {x : (D.rep G.galPts).H1} (hx : x ∈ G.selSlice D) :
    (Slice.raise _ h).H1 x ∈ G.selSlice D' := by
  rw [mem_selSlice, Slice.incl_H1_raise]
  exact hx

def selRaise : G.SelSlice D →+ G.SelSlice D' :=
  ((Slice.raise G.galPts h).H1.toAddMonoidHom.comp (G.selSlice D).subtype).codRestrict
    (G.selSlice D')
    fun x => G.raises_selSlice h x.property

@[simp] lemma val_selRaise (x : G.SelSlice D) :
    (G.selRaise h x).val = (Slice.raise _ h).H1 x.val := rfl

lemma selObs_selRaise (x : G.SelSlice D) :
    G.selObsSlice D' (G.selRaise h x) = G.selObsSlice D x :=
  Subtype.ext (Slice.incl_H1_raise h x.val)

lemma selRaise_trans (x : G.SelSlice D) :
    G.selRaise h' (G.selRaise h x) = G.selRaise (h.trans h') x := by
  apply Subtype.ext
  simp only [val_selRaise, ← LinearMap.comp_apply, ← CRep.Hom.H1_comp]
  rfl

lemma onSel_selRaise (f : G ⟶ H) (x : G.SelSlice D) :
    f.onSel D' (G.selRaise h x) = H.selRaise h (f.onSel D x) := by
  apply Subtype.ext
  simp only [val_selRaise, val_onSel, ← LinearMap.comp_apply,
    ← CRep.Hom.H1_comp, Slice.raise_repMap]

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
