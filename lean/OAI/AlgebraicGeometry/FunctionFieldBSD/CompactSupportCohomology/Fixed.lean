module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Slot
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Model

/-!
# Splitting fixed-point counts

Semilinear fixed points split over the two ends and interior.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {V U : Scheme.{0}} {k : Type} [Field k]

abbrev Fixed (π : U ⟶ Sp k) (b : U ⟶ U) (σ : k →+* k) :=
  {x : Sp k ⟶ U // x ≫ π = 𝟙 _ ∧ x ≫ b = Sp.map σ ≫ x}


private theorem count {π : U ⟶ Sp k} {b : U ⟶ U}
    {f : V ⟶ U} {a : V ⟶ V} {σ : k →+* k}
    [IsAlgClosed k] [IsFinite f] [Fintype (Fixed π b σ)] (sq : f ≫ b = a ≫ f) :
    Nat.card (Fixed (f ≫ π) a σ) =
      ∑ x : Fixed π b σ, Nat.card (Hits f x.val a σ) := by
  let v : (Σ x : Fixed π b σ, Hits f x.val a σ) → Fixed (f ≫ π) a σ :=
    fun ⟨x,y⟩ => ⟨y.val.val, by rw [← Category.assoc, y.val.property, x.property.1], y.property⟩
  have hv : Bijective v := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have e : y.val.val = y'.val.val := congrArg Subtype.val h
      have : x = x' := Subtype.ext (by rw [← y.val.property, ← y'.val.property, e])
      subst x'
      exact congrArg _ (Subtype.ext (Subtype.ext e))
    · intro y
      let x : Fixed π b σ :=
        ⟨y.val ≫ f, by rw [Category.assoc, y.property.1], by
          rw [Category.assoc, sq, ← Category.assoc, y.property.2, Category.assoc]⟩
      exact ⟨⟨x, ⟨y.val,rfl⟩, y.property.2⟩, rfl⟩
  have (x : Fixed π b σ) : Finite (Slots f x.val) := Slot.finite
  rw [← Nat.card_congr (Equiv.ofBijective v hv), Nat.card_sigma]


namespace Coast

variable {C : Coast k U} {σ : k →+* k}

private lemma split (m : C.Motion σ) :
    ∃ e : Fixed C.base m.main σ ⊕ Bool ≃ Fixed C.π m.total σ,
      (∀ x, (e (.inl x)).val = x.val ≫ C.j) ∧
      (∀ v, (e (.inr v)).val = C.edge v) := by
  let a (x : Fixed C.base m.main σ) : Fixed C.π m.total σ :=
    ⟨x.val ≫ C.j, by rw [Category.assoc]; exact x.property.1, by
      rw [Category.assoc, m.sq, ← Category.assoc, x.property.2, Category.assoc]⟩
  let b (v) : Fixed C.π m.total σ := ⟨C.edge v, C.secn v, m.edge v⟩
  suffices h : Bijective (Sum.elim a b) from
    ⟨Equiv.ofBijective _ h, fun _ => rfl, fun _ => rfl⟩
  constructor
  · refine Sum.elim_injective.mpr
      ⟨fun _ _ h => Subtype.ext ((cancel_mono C.j).mp (congrArg Subtype.val h)),
       fun _ _ h => C.ends (congrArg (fun y => y.val default) h),
       fun x v h => C.out v ⟨x.val default, congrArg (fun y => y.val default) h⟩⟩
  · intro y
    by_cases h : y.val default ∈ Set.range C.j
    · have hr : Set.range y.val ⊆ Set.range C.j := by
        rintro _ ⟨z,rfl⟩
        rwa [Subsingleton.elim z default]
      let x := IsOpenImmersion.lift C.j y.val hr
      have hx : x ≫ C.j = y.val := IsOpenImmersion.lift_fac ..

      exact ⟨.inl ⟨x, by rw [base, ← Category.assoc, hx, y.property.1], by
        rw [← cancel_mono C.j, Category.assoc, ← m.sq, ← Category.assoc, hx,
          Category.assoc (Sp.map _), hx, y.property.2]⟩, Subtype.ext hx⟩
    · obtain ⟨v,hv⟩ := C.cmp.le h
      refine ⟨.inr v, Subtype.ext ?_⟩
      have h1 (z : Fixed C.π m.total σ) :
          C.π.pt ⟨z.val⟩ = Sp.pt (RingHom.id k) :=
        Scheme.pt.ext (z.property.1.trans Sp.map_id.symm)
      exact congrArg Scheme.pt.hom (Scheme.pt.rational_ext C.π (h1 (b v)) (h1 y) (by
        change (C.edge v) (IsLocalRing.closedPoint k) = y.val (IsLocalRing.closedPoint k)
        rw [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Sp k)]; exact hv))

lemma Motion.finite (m : C.Motion σ) [Finite (Fixed C.π m.total σ)] :
    Finite (Fixed C.base m.main σ) :=
  Finite.of_injective _ ((split m).choose.injective.comp Sum.inl_injective)

variable {m : C.Motion σ} {g : V ⟶ U} {M : C.Model g}

private lemma hits (s : Sail M m) (x : Sp k ⟶ U) :
    Nat.card (Hits M.f (x ≫ C.j) s.total σ) =
      Nat.card (Hits g x s.main σ) := by
  let a (y : Hits g x s.main σ) : Hits M.f (x ≫ C.j) s.total σ :=
    ⟨⟨y.val.val ≫ M.i, by rw [Category.assoc, M.pb.w, ← Category.assoc, y.val.property]⟩, by
      dsimp only; rw [Category.assoc, s.sq, ← Category.assoc, y.property, Category.assoc]⟩
  refine (Nat.card_congr (Equiv.ofBijective a ?_)).symm
  constructor
  · exact fun _ _ h => Subtype.ext (Subtype.ext ((cancel_mono M.i).mp
      (congrArg (fun z => z.val.val) h)))
  intro y
  obtain ⟨v,hv,hg⟩ := M.pb.exists_lift _ _ y.val.property
  exact ⟨⟨⟨v,hg⟩, by
    dsimp only; rw [← cancel_mono M.i, Category.assoc, ← s.sq, ← Category.assoc,
      Category.assoc (Sp.map _), hv, y.property]⟩, Subtype.ext (Subtype.ext hv)⟩


/-- Split global fixed points into local contributions. -/
lemma Sail.count [IsAlgClosed k] (s : Sail M m) [Fintype (Fixed C.base m.main σ)] :
    Nat.card (Fixed M.base s.total σ) =
      ∑ x : Fixed C.base m.main σ, Nat.card (Hits g x.val s.main σ)
      + ∑ v, Nat.card (Hits M.f (C.edge v) s.total σ) := by
  obtain ⟨e,hl,hr⟩ := split m
  let := Fintype.ofEquiv _ e
  rw [Model.base, Elle.count s.total_comm, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp_rw [hl, hr, hits]

end Coast
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
