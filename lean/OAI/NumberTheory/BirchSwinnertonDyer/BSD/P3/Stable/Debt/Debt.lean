module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Regroup
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Partial


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

namespace Debt

open SharedCat

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]

variable {I T : Type*}

/-- Form parts for a family of comparisons using the two systems' projections. -/
def arrowParts [Finite I] {Z : I → Arrow A} {P : Arrow A}
    (l : Parts (fun i => (Z i).left) P.left)
    (r : Parts (fun i => (Z i).right) P.right)
    (comm : ∀ i, P.hom ≫ r.π i = l.π i ≫ (Z i).hom) : Parts Z P :=
  .ofMono
    (fun i => Arrow.homMk (l.ι i) (r.ι i)
      ((l.comm_ι_iff_comm_π r P.hom _).mpr comm i))
    (fun i => Arrow.homMk (l.π i) (r.π i) (comm i).symm)
    (fun i => Arrow.hom_ext _ _ (l.ι_π i) (r.ι_π i))
    (fun h => Arrow.hom_ext _ _ (l.ι_π_ne h) (r.ι_π_ne h))
    .finite
    (fun _ _ h => Arrow.hom_ext _ _
      (l.π_ext fun i => congrArg (·.left) (h i))
      (r.π_ext fun i => congrArg (·.right) (h i)))

structure AddsOne (u : I → T) (q : T) : Prop where
  inj : Function.Injective u
  fresh : ∀ i, u i ≠ q
  covers : ∀ t, t = q ∨ ∃ i, u i = t

variable {u : I → T} {q : T}

lemma AddsOne.parts {Z : T → A} {P P' : A} (h : AddsOne u q)
    (p : Parts (fun i => Z (u i)) P) (p' : Parts Z P') :
    IsIso (biprod.lift (p.lift (fun i => p'.π (u i))) (p'.π q)) := by
  let a := p.lift (fun i => p'.π (u i))
  let b := p.desc (fun i => p'.ι (u i))
  have aa (i) : a ≫ p.π i = p'.π (u i) := p.lift_π ..
  have bb (i) : p.ι i ≫ b = p'.ι (u i) := p.ι_desc ..
  have basis (i) : b ≫ p'.π (u i) = p.π i := by
    apply p.ι_ext
    intro j
    rw [← Category.assoc, bb]
    by_cases e : j = i
    · subst j; simp
    · rw [p.ι_π_ne e, p'.ι_π_ne (h.inj.ne e)]
  have z : b ≫ p'.π q = 0 := p.ι_ext fun i => by
    rw [← Category.assoc, bb, p'.ι_π_ne (h.fresh _), comp_zero]
  have ba : b ≫ a = 𝟙 _ := p.π_ext fun i => by rw [Category.assoc, aa, basis, Category.id_comp]
  have y : p'.ι q ≫ a = 0 := p.π_ext fun i => by
    rw [Category.assoc, aa, p'.ι_π_ne (h.fresh _).symm, zero_comp]
  change IsIso (biprod.lift a _)
  refine ⟨biprod.desc b (p'.ι q), ?_,?_⟩
  · rw [biprod.lift_desc]
    apply p'.π_ext
    intro t
    rcases h.covers t with e | ⟨i,rfl⟩
    · subst t; simp [z]
    · simp [basis, aa, p'.ι_π_ne (h.fresh i).symm]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [ba, y, z]

local notation "K" => CochainComplex A ℤ

/-- Data for a long exact sequence. -/
def Triangle (Z : K) {X Y : K} (w : X ⟶ Y) : Prop :=
  ∀ k, Nonempty (Z.homology k ≅ (mappingFiber w).homology k)

/-- When disc vanishes, adding it has no effect (local in degree). -/
lemma Triangle.remove {Z X Y : K} {w : X ⟶ Y} (t : Triangle Z w) (k : ℤ)
    (prev : Y.ExactAt (k-1)) (next : Y.ExactAt k) :
    Nonempty (Z.homology k ≅ X.homology k) := by
  have m := (mappingFiber.exact₁' w (k-1) k (by omega)).mono_iff.mpr
    (prev.isZero_homology.eq_of_src _ _)
  have e := (mappingFiber.exact₂ w k).epi_iff.mpr
    (next.isZero_homology.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (homologyMap (mappingFiber.π w) k)
  exact ⟨(t k).some ≪≫ asIso (homologyMap (mappingFiber.π w) k)⟩

lemma exciseComplex {X X' D : K} {Z : T → K} {P P' : K}
    (h : AddsOne u q) (loc : X ⟶ P) (loc' : X' ⟶ P')
    (p : Parts (fun i => Z (u i)) P) (p' : Parts Z P')
    {step : X ⟶ X'} {restrict : X ⟶ D} {incl : D ⟶ Z q} {fresh : X' ⟶ Z q}
    (sq : CommSq step restrict fresh incl) (cart : sq.HCart)
    (hit : loc' ≫ p'.π q = fresh)
    (keep : ∀ i, step ≫ loc' ≫ p'.π (u i) = loc ≫ p.π i) :
    Triangle (mappingFiber loc') (mappingFiber.π loc ≫ restrict) := by
  let a := p.lift (fun i => p'.π (u i))
  let retain := loc' ≫ a
  have ret : step ≫ retain = loc := p.π_ext fun i => by
    simp only [retain, a, Category.assoc, p.lift_π, keep]
  rw [← ret]
  let last : CommSq loc' (𝟙 _) (biprod.lift a (p'.π q)) (biprod.lift retain fresh) :=
    ⟨by apply biprod.hom_ext <;> simp [retain, hit]⟩
  have : IsIso (biprod.lift a (p'.π q)) := h.parts p p'
  have both := cart.flip.addRight retain
  let left := sq.flip.addRight retain
  have : QuasiIso left.fiberMap := both
  have : QuasiIso last.fiberMap := mappingFiber.quasiIso_map ..
  exact fun k => ⟨asIso (homologyMap last.fiberMap k) ≪≫
    (asIso (homologyMap left.fiberMap k)).symm ≪≫
    asIso (homologyMap (mappingFiber.regroup₂ _ _) k)⟩

lemma edge {X Y : Arrow K} (f : X ⟶ Y) :
    CommSq f.left X.hom Y.hom f.right := ⟨Arrow.w f⟩

/-- Excision for comparison debts and targets. -/
lemma excise {X X' D : Arrow K} {Z : T → Arrow K} {P P' : Arrow K}
    (h : AddsOne u q) (loc : X ⟶ P) (loc' : X' ⟶ P')
    (p : Parts (fun i => Z (u i)) P) (p' : Parts Z P')
    (step : X ⟶ X') (restrict : X ⟶ D) (incl : D ⟶ Z q) (fresh : X' ⟶ Z q)
    (l : CommSq step.left restrict.left fresh.left incl.left)
    (r : CommSq step.right restrict.right fresh.right incl.right)
    (hl : l.HCart) (hr : r.HCart)
    (hit : loc' ≫ p'.π q = fresh)
    (keep : ∀ i, step ≫ loc' ≫ p'.π (u i) = loc ≫ p.π i) :
    let F := mappingFiber.functor A
    Triangle (mappingFiber (F.map loc')) (mappingFiber.π (F.map loc) ≫ F.map restrict) ∧
      Triangle (mappingFiber loc'.right) (mappingFiber.π loc.right ≫ restrict.right) := by
  have apply_F (G : Arrow K ⥤ K) [G.Additive]
      (s : CommSq (G.map step) (G.map restrict) (G.map fresh) (G.map incl))
      (hs : s.HCart) :
      Triangle (mappingFiber (G.map loc')) (mappingFiber.π (G.map loc) ≫ G.map restrict) := by
    refine exciseComplex (Z := fun t => G.obj (Z t)) h (G.map loc) (G.map loc')
      (p.map G) (p'.map G) s hs ?_ ?_
    · exact (G.map_comp _ _).symm.trans (congrArg G.map hit)
    · intro i
      simpa using congrArg G.map (keep i)
  intro F
  have sq : CommSq (F.map step) (F.map restrict) (F.map fresh) (F.map incl) :=
    l.fiberSquare r (edge _) (edge _) (edge _) (edge _)
  exact ⟨apply_F F sq (l.hCart_fiberSquare r (edge _) (edge _) (edge _) (edge _) hl hr),
    apply_F Arrow.rightFunc r hr⟩

section

local notation "opp " W => CategoryTheory.Functor.mapHomologicalComplex W (ComplexShape.up ℤ)

variable (W : A ⥤ B) [W.Additive]

variable {X Y : CochainComplex A ℤ} {X' Y' : CochainComplex B ℤ}
  (f : X ⟶ Y) (g : X' ⟶ Y')
  (a : (opp W).obj X ⟶ X') (b : (opp W).obj Y ⟶ Y')
  (h : (opp W).map f ≫ b = a ≫ g)

/-- Fiber of compact evaluation over an additive functor, as fiber on
pointwise debts. -/
def over :
    mappingFiber (mappingFiber.mapOver W f g a b h.symm) ≅
      mappingFiber ((mappingFiber.functor B).map
        (Arrow.homMk ((opp W).map f) g h : Arrow.mk a ⟶ Arrow.mk b)) :=
  let sq : CommSq ((opp W).map f) a b g := ⟨h⟩
  let last := asIso sq.fiberSwap
  asIso (mappingFiber.map _ sq.fiberMap (mappingFiber.comm W f) (𝟙 _)
      (by rw [Category.comp_id]; rfl)) ≪≫ last

/-- Applying an exact functor preserves the excision condition. -/
lemma map_cart [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {X Y Z T : K} {a : X ⟶ Y} {b : X ⟶ Z} {c : Y ⟶ T} {d : Z ⟶ T}
    (s : CommSq a b c d) (h : s.HCart) : (s.map (opp W)).HCart := by
  let t := s.map (opp W)
  have : QuasiIso s.fiberMap := h
  have e : (opp W).map s.fiberMap ≫ mappingFiber.comm W d =
      mappingFiber.comm W a ≫ t.fiberMap :=
    mappingFiber.comm_natural W a d b c s.w.symm
  show QuasiIso t.fiberMap
  rw [← quasiIso_iff_comp_left (mappingFiber.comm W a), ← e, quasiIso_iff_comp_right]
  infer_instance

end

/-- Length in the center of an exact sequence, expressed at its edges. -/
lemma plen_five [PartialLength A] {X Y Z U V : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ U} {k : U ⟶ V}
    (e : ExactPair f g) (m : ExactPair g h) (r : ExactPair h k)
    (a : AdmitsLen (kernel k)) :
    plen Z = plen (cokernel f) + plen (kernel k) := by
  have q : ExactPair f (factorThruImage g) := by
    rw [← exactPair_comp_mono_iff (image.ι g), image.fac]
    exact e
  have s : ExactPair (image.ι h) k := by
    rw [← exactPair_epi_comp_iff (factorThruImage h), image.fac]
    exact r
  let l : cokernel f ≅ image g :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso q.isCokernel
  let r' : kernel k ≅ image h :=
    (kernelIsKernel k).conePointUniqueUpToIso s.isKernel
  rw [plen_iso l, plen_iso r']
  exact plen_exact_of m.exact (a.iso r')

/-- Cost of the debt by cohomology. Allow transfer by given isomorphisms
on the source side in each degree (changing Galois cochain models). -/
lemma flen_fiber [PartialLength A] {X Y : K} (f : X ⟶ Y) (i j : ℤ) (h : i+1 = j)
    {Xi Xj : A} (ai : Xi ⟶ Y.homology i) (aj : Xj ⟶ Y.homology j)
    (ei : Xi ≅ X.homology i) (ej : Xj ≅ X.homology j)
    (hi : ei.hom ≫ homologyMap f i = ai) (hj : ej.hom ≫ homologyMap f j = aj)
    (a : FinLen (cokernel ai)) (b : FinLen (kernel aj)) :
    FinLen ((mappingFiber f).homology j) ∧
    flen ((mappingFiber f).homology j) = flen (cokernel ai) + flen (kernel aj) := by
  suffices plen ((mappingFiber f).homology j) = plen (cokernel ai) + plen (kernel aj) by
    rw [FinLen, flen, this]
    exact ⟨ENNReal.add_ne_top.mpr ⟨a,b⟩, ENNReal.toReal_add a b⟩
  refine plen_five (g := mappingFiber.δ' f i j h)
    (h := homologyMap (mappingFiber.π f) j ≫ ej.inv) ?_ ?_ ?_ b.admitsLen
  · rw [← hi, exactPair_epi_comp_iff]
    exact mappingFiber.exact₃' ..
  · rw [exactPair_comp_mono_iff]
    exact mappingFiber.exact₁' ..
  · exact (mappingFiber.exact₂ f j).of_iso (Iso.refl _) ej.symm (Iso.refl _)
      (by simp) (by simp [← hj])

/-- For getting the local disc input. -/
lemma exact_debt {X Y : K} {f : X ⟶ Y} {k : ℤ}
    (p : QuasiIsoAt f (k-1)) (q : QuasiIsoAt f k) :
    (mappingFiber f).ExactAt k :=
  (mappingFiber.exactAt_iff f (k-1) k (by omega)).mpr
    ⟨inferInstance,inferInstance⟩

variable [PartialLength A]

lemma Triangle.finite {Z X Y : K} {w : X ⟶ Y} (t : Triangle Z w)
    (i : ℤ) (a : FinLen (X.homology i)) (b : FinLen (X.homology (i+1)))
    (c : FinLen (Z.homology i)) (d : FinLen (Z.homology (i+1))) :
    FinLen (Y.homology i) := by
  have r := (d.iso (t _).some).kernel (homologyMap (mappingFiber.π w) (i+1)) b
  rw [FinLen, plen_five (mappingFiber.exact₂ w i) (mappingFiber.exact₃' w i (i+1) rfl)
    (mappingFiber.exact₁' w i (i+1) rfl) r.admitsLen]
  exact ENNReal.add_ne_top.mpr ⟨(c.iso (t _).some).cokernel _ a,r⟩

lemma Triangle.delta {Z X Y : K} {w : X ⟶ Y} (t : Triangle Z w)
    (i j : ℤ) (h : i+1 = j)
    (a : FinLen (X.homology i)) (b : FinLen (X.homology j))
    (c : FinLen (Y.homology i)) (d : FinLen (Y.homology j)) :
    flen (Z.homology j) - flen (X.homology j) =
      flen (cokernel (homologyMap w i)) + flen (cokernel (homologyMap w j)) -
      flen (Y.homology j) := by
  rw [flen_iso (t j).some, (flen_fiber w i j h _ _ (.refl _) (.refl _)
    (Category.id_comp _) (Category.id_comp _) (a.cokernel _ c) (b.kernel _ d)).2]
  linarith [flen_add_cokernel (homologyMap w j) b d]

lemma Triangle.low {Z X Y : K} {w : X ⟶ Y} (t : Triangle Z w)
    (a : ∀ i ≤ (2 : ℤ), FinLen (X.homology i)) (b : ∀ i ≤ (2 : ℤ), FinLen (Y.homology i))
    (x : IsZero (X.homology 0)) (y : IsZero (Y.homology 2)) (p : ℝ)
    (l : flen (Y.homology 0) = p) (r : flen (Y.homology 1) = p) :
    let c := flen (cokernel (homologyMap w 1))
    c ∈ Set.Icc 0 p ∧
    flen (Z.homology 1) - flen (X.homology 1) = c ∧
    flen (Z.homology 2) - flen (X.homology 2) = c := by
  have h : (0:ℤ) ≤ 2 := by decide
  have g : (1:ℤ) ≤ 2 := by decide
  refine ⟨⟨flen_nonneg _, LE.le.trans (flen_le_of_epi (cokernel.π _)
    (b 1 g) ((a 1 g).cokernel _ (b 1 g))) r.le⟩, ?_, ?_⟩
  · have e := flen_add_cokernel (homologyMap w 0) (a _ h) (b _ h)
    rw [flen_of_isZero x, flen_of_isZero (x.of_mono (kernel.ι _)), zero_add, zero_add, l] at e
    rw [t.delta 0 1 rfl (a _ h) (a _ g) (b _ h) (b _ g), e, r, add_sub_cancel_left]
  · rw [t.delta 1 2 rfl (a _ g) (a _ le_rfl) (b _ g) (b _ le_rfl),
      flen_of_isZero y, flen_of_isZero (y.of_epi (cokernel.π _)), add_zero, sub_zero]

end Debt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
