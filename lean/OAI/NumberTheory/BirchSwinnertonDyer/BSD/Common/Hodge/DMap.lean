module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D

/-!
# Functoriality of period modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open CategoryTheory

variable {p : Nat.Primes} (k : Kind) (K : Base p)
  {V W X : CRep ℚ_[p] (GalAbs K)}

namespace D

lemma map_mem (f : V →ₗ[ℚ_[p]] W)
    (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v))
    {x : Periods p V} (hx : x ∈ space k K V) :
    Periods.map p f x ∈ space k K W := by
  refine ⟨fun g => ?_, fun l => hx.2 (l.comp f)⟩
  rw [Periods.gal_map K V W g f (hf g), hx.1]

/-- Functorial action on periods. -/
def map (f : V ⟶ W) : D k K V →ₗ[k.coeff K] D k K W where
  toFun x := ⟨Periods.map p f.hom x.val, map_mem k K f.hom f.comm x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma val_map (f : V ⟶ W) (x : D k K V) :
    (map k K f x).val = Periods.map p f.hom x.val :=
  rfl

lemma map_comp (f : V ⟶ W) (g : W ⟶ X) :
    map k K (f ≫ g) = (map k K g).comp (map k K f) :=
  rfl

lemma map_id : map k K (𝟙 V) = LinearMap.id := rfl

lemma map_zero : map k K (0 : V ⟶ W) = 0 :=
  LinearMap.ext fun _ => D.ext (Periods.map_zero_left _ _)

lemma map_add (f g : V ⟶ W) :
    map k K (f+g) = map k K f + map k K g :=
  LinearMap.ext fun _ => D.ext (Periods.map_add_left _ _ _ _)

lemma map_smul (a : ℚ_[p]) (f : V ⟶ W) :
    map k K (a • f) = a • map k K f :=
  LinearMap.ext fun _ => D.ext (Periods.map_smul_left _ _ _ _)

def mapIso (e : V ≅ W) : D k K V ≃ₗ[k.coeff K] D k K W where
  __ := map k K e.hom
  invFun := map k K e.inv
  left_inv x := by
    change (map k K e.inv) (map k K e.hom x) = _
    rw [← LinearMap.comp_apply, ← map_comp, e.hom_inv_id, map_id, LinearMap.id_apply]
  right_inv x := by
    change (map k K e.hom) (map k K e.inv x) = _
    rw [← LinearMap.comp_apply, ← map_comp, e.inv_hom_id, map_id, LinearMap.id_apply]

end D

abbrev DR.map (f : V ⟶ W) : DR K V →ₗ[K] DR K W := D.map .dr K f

abbrev Cris.map (f : V ⟶ W) : Cris K V →ₗ[K.unr] Cris K W := D.map .cris K f

abbrev ST.map (f : V ⟶ W) : ST K V →ₗ[K.unr] ST K W := D.map .st K f

lemma DR.map_mem_fil (f : V ⟶ W) {i : ℤ} {x : DR K V} (hx : x ∈ fil K V i) :
    map K f x ∈ fil K W i :=
  Periods.map_mem_fil _ hx

namespace Tangent

lemma mk_eq_zero (x : DR K V) : mk K V x = 0 ↔ x ∈ DR.fil K V 0 := by
  rw [← LinearMap.mem_ker, ker_mk]

section Lift

variable {Y : Type*} [AddCommGroup Y] [Module K Y]
  (f : DR K V →ₗ[K] Y) (hf : DR.fil K V 0 ≤ LinearMap.ker f)

private lemma exists_lift (hf : DR.fil K V 0 ≤ LinearMap.ker f) :
    ∃ g : Tangent K V →ₗ[K] Y, ∀ x, g (mk K V x) = f x := by
  obtain ⟨s, hs⟩ := (mk K V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (mk_surjective K V))
  refine ⟨f.comp s, fun x => ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  apply hf
  rw [← mk_eq_zero, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]

@[no_expose] def lift : Tangent K V →ₗ[K] Y :=
  (exists_lift K f hf).choose

lemma lift_mk (x : DR K V) : lift K f hf (mk K V x) = f x :=
  (exists_lift K f hf).choose_spec x

end Lift

def map (f : V ⟶ W) : Tangent K V →ₗ[K] Tangent K W :=
  lift K ((mk K W).comp (DR.map K f)) (fun _ hx =>
    (mk_eq_zero K _).mpr (DR.map_mem_fil K f hx))

lemma map_mk (f : V ⟶ W) (x : DR K V) :
    map K f (mk K V x) = mk K W (DR.map K f x) :=
  lift_mk ..

lemma map_id : map K (𝟙 V) = LinearMap.id := by
  ext x
  obtain ⟨x,rfl⟩ := mk_surjective K V x
  rw [map_mk]; rfl

lemma map_comp (f : V ⟶ W) (g : W ⟶ X) :
    map K (f ≫ g) = (map K g).comp (map K f) := by
  ext x
  obtain ⟨x,rfl⟩ := mk_surjective K V x
  rw [LinearMap.comp_apply, map_mk, map_mk, map_mk]
  rfl

end Tangent

variable (V)

lemma D.mem_space_res (L : Base p) (h : K ≤ L) {x : Periods p V}
    (hx : x ∈ space k K V) :
    x ∈ space k L (V.res (K.res L h)) :=
  ⟨fun g => by rw [Periods.gal_res, hx.1], hx.2⟩

/-- Restriction, as a ℚ_p-linear map. -/
def D.res (L : Base p) (h : K ≤ L) :
    D k K V →ₗ[ℚ_[p]] D k L (V.res (K.res L h)) where
  toFun x := ⟨x.val, mem_space_res k K V L h x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D.resBase (V : CRep ℚ_[p] (Gp p)) :
    D k (base p) V →ₗ[ℚ_[p]] D k K (V.res K.iota) where
  toFun x := ⟨x.val, fun _ => x.property.1 _, x.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D.toDR : D k K V →ₗ[ℚ_[p]] DR K V where
  toFun x := ⟨x.val, D_DR k K V x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Cris.toST : Cris K V →ₗ[K.unr] ST K V where
  toFun x := ⟨x.val, Cris_le_ST K V x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ST.toDR : ST K V →ₗ[K.unr] DR K V where
  toFun x := D.toDR .st K V x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Cris.toDR : Cris K V →ₗ[K.unr] DR K V :=
  (ST.toDR K V).comp (Cris.toST K V)

lemma D.smul_mem_span {x : Periods p V} (hx : x ∈ space k K V)
    {b : BDR p} (hb : b ∈ k.ring p) :
    b • x ∈ span k K V :=
  Submodule.subset_span ⟨x,hx,b,hb,rfl⟩

variable {k K V}

lemma IsAdm.mono (ha : IsAdm k K V) {k' : Kind} (h : k.ring p ≤ k'.ring p) :
    IsAdm k' K V where
  finite := ha.finite
  spans v := by
    have hs : D.span k K V ≤ D.span k' K V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,b,hb,rfl⟩
      exact D.smul_mem_span _ _ _ ⟨hx.1, fun l => h (hx.2 l)⟩ (h hb)
    exact hs (ha.spans v)

lemma IsAdm.isDR (ha : IsAdm k K V) : IsDR K V := ha.mono le_top

lemma IsCris.isST (ha : IsCris K V) : IsST K V := ha.mono (BDR.cris_le_st p)

lemma IsAdm.res (ha : IsAdm k K V) (L : Base p) (h : K ≤ L) :
    IsAdm k L (V.res (K.res L h)) where
  finite := ha.finite
  spans v := by
    have hs : D.span k K V ≤ D.span k L (V.res (K.res L h)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,b,hb,rfl⟩
      exact D.smul_mem_span _ _ _ (D.mem_space_res k K V L h hx) hb
    exact hs (ha.spans v)

lemma IsAdm.resBase {V : CRep ℚ_[p] (Gp p)} (ha : IsAdm k (base p) V) (L : Base p) :
    IsAdm k L (V.res L.iota) := by
  rw [← L.res_base]
  exact ha.res L L.base_le

lemma IsAdm.of_surjective (ha : IsAdm k K V)
    (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v))
    (hs : Function.Surjective f) :
    IsAdm k K W where
  finite := have := ha.finite; Module.Finite.of_surjective f hs
  spans w := by
    have h : D.span k K V ≤ (D.span k K W).comap ((Periods.map p f).restrictScalars ℚ_[p]) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,b,hb,rfl⟩
      exact D.smul_mem_span k K W (D.map_mem k K f hf hx) hb
    obtain ⟨v,rfl⟩ := hs w
    exact h (ha.spans v)

lemma IsAdm.surj (ha : IsAdm k K V) (f : V ⟶ W)
    (hf : Function.Surjective f.hom) :
    IsAdm k K W :=
  ha.of_surjective f.hom f.comm hf

lemma IsAdm.iso (ha : IsAdm k K V) (e : V ≅ W) : IsAdm k K W :=
  ha.surj e.hom (fun x =>
    ⟨e.inv.hom x, congrArg (fun (f : W ⟶ W) => f.hom x) e.inv_hom_id⟩)

lemma IsPotST.finite (h : IsPotST K V) : FiniteDimensional ℚ_[p] V :=
  let ⟨_,_,ha⟩ := h; ha.finite

lemma IsST.isPotST (h : IsST K V) : IsPotST K V := ⟨_, _, h.res K le_rfl⟩

lemma IsCris.isPotST (h : IsCris K V) : IsPotST K V := h.isST.isPotST

lemma IsPotST.of_surjective (ha : IsPotST K V)
    (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v))
    (hs : Function.Surjective f) : IsPotST K W :=
  let ⟨L,h,had⟩ := ha
  ⟨L,h, had.of_surjective f (fun _ => hf _) hs⟩

lemma IsPotST.surj (ha : IsPotST K V) (f : V ⟶ W)
    (hf : Function.Surjective f.hom) :
    IsPotST K W :=
  ha.of_surjective f.hom f.comm hf

lemma IsPotST.iso (ha : IsPotST K V) (e : V ≅ W) : IsPotST K W :=
  ha.surj e.hom (fun x =>
    ⟨e.inv.hom x, congrArg (fun (f : W ⟶ W) => f.hom x) e.inv_hom_id⟩)

lemma isPotST_base {V : CRep ℚ_[p] (Gp p)} :
    IsPotST (base p) V ↔ ∃ L : Base p, IsST L (V.res L.iota) := by
  constructor
  · rintro ⟨L,h,ha⟩
    rw [Base.res_base] at ha
    exact ⟨L,ha⟩
  · rintro ⟨L,ha⟩
    exact ⟨L,L.base_le, by rwa [Base.res_base]⟩

lemma IsPotST.of_res {L : Base p} {h : K ≤ L}
    (ha : IsPotST L (V.res (K.res L h))) : IsPotST K V := by
  obtain ⟨M,h',ha⟩ := ha
  exact ⟨M,h.trans h', by rw [K.res_trans L M h h']; exact ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
