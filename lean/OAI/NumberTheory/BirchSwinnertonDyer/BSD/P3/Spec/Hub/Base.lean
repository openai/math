module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor

/-!
# Laurent bridge: fibers and cochain models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open _root_.HomologicalComplex HomologicalComplex SharedCat

lemma ses_iff {C : Type 1} [LargeCategory C] [HasZeroMorphisms C] {X Y Z : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} :
    Ses u v ↔ IsSES u v :=
  ⟨fun ⟨_,h⟩ => h.ses, fun h => ⟨_,h.shortExact⟩⟩

section Fiber
open _root_.CochainComplex CochainComplex mappingFiber
variable {C D : Type 1} [LargeCategory C] [LargeCategory D] [Abelian C] [Abelian D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] {ι : Type}
  {X T : Cpx C} {Y : ι → Cpx C}

/-- Transport a Parts structure. -/
abbrev changeParts {Z : ι → Cpx C} (p : Parts Y T) (e : ∀ w, Y w ≅ Z w) :
    Parts Z T where
  ι w := (e w).inv ≫ p.ι w
  π w := p.π w ≫ (e w).hom
  ι_π w := by simp
  ι_π_ne h := by rw [Category.assoc, p.ι_π_ne_assoc h, zero_comp, comp_zero]
  sum_id := by simpa using p.sum_id

variable (φ : X ⟶ T) (p : Parts Y T) (loc : ∀ w, X ⟶ Y w)
  (hφ : ∀ w, φ ≫ p.π w = loc w)

abbrev gather (hφ : ∀ w, φ ≫ p.π w = loc w) : Fiber loc where
  obj := mappingFiber φ
  fst := π φ
  snd w i j h := snd φ i j h ≫ (p.π w).f j
  diff w i j h := by
    rw [← Category.assoc, d_snd φ i (i+1) j rfl h, Preadditive.sub_comp, Category.assoc,
      ← comp_f, hφ, π_f, Category.assoc, Category.assoc, (p.π w).comm]
  split i j h _ x y := by
    let t : Parts (fun w => (Y w).X j) (T.X j) := p.map (eval _ _ j)
    refine ⟨liftX φ i j h x (t.lift y), ⟨liftX_fst .., fun w => ?_⟩, fun f hf => ?_⟩
    · rw [liftX_snd_assoc]; exact t.lift_π y w
    · refine mappingFiber.hom_ext φ j h ?_ ?_
      · rw [liftX_fst]; exact hf.1
      · rw [liftX_snd]
        exact t.π_ext fun w => by rw [Category.assoc, t.lift_π]; exact hf.2 w

variable {φ p loc hφ}

abbrev gatherOver {X' T' : Cpx D} {Y' : ι → Cpx D}
    {ψ : X' ⟶ T'} {q : Parts Y' T'} {loc' : ∀ w, X' ⟶ Y' w}
    {hψ : ∀ w, ψ ≫ q.π w = loc' w}
    {W : C ⥤ D} [W.Additive] {g : (complexes W).obj X ⟶ X'}
    {l : ∀ w, (complexes W).obj (Y w) ⟶ Y' w}
    (b : (complexes W).obj T ⟶ T') (h : g ≫ ψ = (complexes W).map φ ≫ b)
    (hb : ∀ w, b ≫ q.π w = (complexes W).map (p.π w) ≫ l w) :
    FiberMap W (gather φ p loc hφ) (gather ψ q loc' hψ) g l where
  map := mapOver W φ ψ g b h
  fst := mapOver_π ..
  snd w i j e := by
    dsimp only [gather]
    rw [mapOver_f_snd_assoc, ← comp_f, hb, comp_f, W.map_comp, Category.assoc]
    rfl

end Fiber

open Raw Common
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

@[instance_reducible] def rep (M : Coeff G) : FRep G :=
  letI : TopologicalSpace M.B := M.discrete.val
  letI : DiscreteTopology M.B := ⟨M.discrete.property⟩
  FRep.of {
    V := M.B
    mod := M.B.isModule
    constSMul := @ContinuousConstSMul.mk _ _ _ M.B.isModule.toSMul fun _ => continuous_of_discreteTopology
    ρ := {
      toFun := fun g => (M.act g).hom
      map_one' := by rw [M.one]; rfl
      map_mul' := fun _ _ => by rw [M.mul]; rfl }
    cont := continuous_prod_of_discrete_right.2 fun x =>
      (M.lc.comp (fun f => f x)).continuous }

abbrev coeff (M : FRep G) : Coeff G where
  B := M.ab.obj
  act g := (M.spin g).hom
  one := by rw [FRep.spin_one]; rfl
  mul g h := by rw [FRep.spin_mul]; rfl
  lc := M.lc_spin.comp (fun f => f.hom)
  discrete := ⟨M.obj.top, M.discrete.eq_bot⟩

abbrev arrow {M N : Coeff G} (a : M.Map N) : rep M ⟶ rep N :=
  ⟨a.f.hom, fun g x =>
      congrArg (fun f => f x) (a.intertwine g), continuous_of_discreteTopology⟩

abbrev unarrow {M N : Coeff G} (f : rep M ⟶ rep N) : M.Map N where
  f := ModuleCat.ofHom f.hom.hom
  intertwine g := ModuleCat.hom_ext (LinearMap.ext (fun x => f.hom.comm g x))

lemma rep_coeff (M : FRep G) : rep (coeff M) = M := rfl
lemma rep_res (M : Coeff G) (i : H →ₜ* G) : rep (M.res i) = (rep M).res i := rfl

lemma ses_arrow {L M N : Coeff G} {a : L.Map M} {b : M.Map N}
    (h : Ses a.f b.f) : FRep.SES (arrow a) (arrow b) :=
  ses_iff.mp h

variable [IsTopologicalGroup G] [CompactSpace G]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  [SecondCountableTopology H]

abbrev cochains (i : G →ₜ* H) (hi : Function.Injective i) :
    Cochains i where
  obj M := (rep M).obj.ambient i
  map a := (arrow a).hom.ambient i
  ident M := Nonneg.hom_ext Nonneg.isZero_neg (fun _ => rfl)
  comp _ _ := Nonneg.hom_ext Nonneg.isZero_neg (fun _ => rfl)
  ses a b h := ses_iff.mpr ((ses_arrow h).strict.ambient i hi)
  neg _ _ := Nonneg.isZero_neg
  read M n := {
    toFun := fun (c : (rep M).obj.Amb i n) => c.1
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  inj M n _ _ h := Subtype.ext <| ContinuousMap.ext (congrFun h)
  ran M n f := by
    let : TopologicalSpace M.B := M.discrete.val
    let : DiscreteTopology M.B := ⟨M.discrete.property⟩
    constructor
    · rintro ⟨(c : (rep M).obj.Amb i n), rfl⟩
      exact ⟨(IsLocallyConstant.iff_continuous _).mpr (ContinuousMap.continuous c.1), c.2⟩
    · rintro ⟨lc,h⟩
      exact ⟨⟨⟨f,lc.continuous⟩, h⟩, rfl⟩
  differential M n c x := by
    rw [CRep.ambient_d]
    rfl
  natural _ _ _ _ := rfl

lemma computes [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    (i : G →ₜ* H) (hi : Function.Injective i) :
    (cochains i hi).Computes := by
  obtain ⟨s,_,hs⟩ := exists_slice i hi
  refine ⟨cochains (ContinuousMonoidHom.id G) (fun _ _ h => h), fun M => ?_⟩
  let f := CRep.ambientPull (ι := i) (j := ContinuousMonoidHom.id G)
    (rep M).obj ⟨i,i.continuous⟩ i.map_mul
  have : QuasiIso f := CRep.ambientPull_quasiIso _ _ _ s hs
  exact ⟨f, fun k => inferInstanceAs (IsIso (homologyMap f k)), fun _ _ _ => rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
