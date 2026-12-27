module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.RawPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cells

/-! # Tide sum as Calm sum -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open Wide Log P2

namespace Shore

abbrev pack (R : Realization) : Pack (Raw R.A) :=
  Raw.pack _

variable {R : Realization} {I : Type} [Finite I] (X : I → Shore R)


private theorem isoDiag {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D]
    (P : Pack C) (F : C ⥤ D) [F.Additive] {A B : I → C}
    (f : ∀ i, A i ⟶ B i) (h : ∀ i, IsIso (F.map (f i))) :
    IsIso (F.map (P.diag f)) := by
  let _ := Fintype.ofFinite I
  refine ⟨∑ i, F.map (P.π B i) ≫ inv (F.map (f i)) ≫ F.map (P.ι A i), ?_, ?_⟩
  · rw [Preadditive.comp_sum, ← F.map_id, ← P.total, F.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← F.map_comp_assoc, P.diag_π, F.map_comp, Category.assoc,
      IsIso.hom_inv_id_assoc, F.map_comp]
  · rw [Preadditive.sum_comp, ← F.map_id, ← P.total, F.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Category.assoc, Category.assoc, ← F.map_comp, P.ι_diag, F.map_comp,
      IsIso.inv_hom_id_assoc, F.map_comp]

lemma family_tame (u : I → ℝ) : Tame u X :=
  Tame.finite _ _

theorem sumRegular :
    ((Tide.sum (pack R) (fun i => (X i).toTide)).push (rat R)).Regular := by
  intro q r h v k l
  rw [Tide.push_alphaBand,Tide.sum_alphaBand]
  refine isoDiag _ _ _ fun i => ?_
  rw [← Tide.push_alphaBand]
  exact (X i).regular h v k l


/-- Finite sum, via Tide sum. -/
@[instance_reducible] def fleet : Shore R where
  toXTide := XTide.sum (pack R) (fun i => (X i).toXTide)
  tame := XTide.Tame.sum (X := fun _ : Unit => fun i => (X i).toXTide)
    _ (.const ..) (family_tame (fun p : Σ _ : Unit, I => X p.2) _)
  regular := sumRegular X

end Shore

namespace Calm

open Shore (pack)
variable {R : Realization}

abbrev fleet {I : Type} [Finite I] (X : I → Calm R) : Calm R :=
  (Shore.fleet (fun i => (X i).toShore)).calm

section
variable {I : Type} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]
variable {X : ∀ i, J i → Calm R}
    (hc : Moderate u (fun i => Nat.card (J i)))
    (hx : Tame (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
include hc hx

theorem Tame.fleet : Tame u (fun i => fleet (X i)) :=
  XTide.Tame.sum (pack R) hc hx

theorem stillι (j : ∀ i, J i) :
    Still u (fun i => (X i (j i)).toShore) (fun i => (fleet (X i)).toShore)
      (fun i => Tide.sum.ι (pack R) (fun k => (X i k).toTide) (j i)) 0 where
  source := hx.reindex (fun i => ⟨i,j i⟩)
  target := Tame.fleet hc hx
  small := .zero ..
  flat i q := by
    rw [Pi.zero_apply, Fee.shift_zero,Tide.sum.ι_app]
    exact Wide.sum.ι_fits _ _ _
  steady := by
    intro K w r e q mq
    let J' := fun k => J (r k)
    have tx := (hx.reindex (fun p : Sigma J' => ⟨r p.1,p.2⟩)).mono (e.comp Sigma.fst)

    exact (MapTame.ι (J := J') (P := pack R)
      (F := fun k i => (X (r k) i).frame (q k)) ((hc.comp r).mono e)
      (tx.frame (mq.comp Sigma.fst))).reindex (fun k => ⟨k,j (r k)⟩)

theorem stillπ (j : ∀ i, J i) :
    Still u (fun i => (fleet (X i)).toShore) (fun i => (X i (j i)).toShore)
      (fun i => Tide.sum.π (pack R) (fun k => (X i k).toTide) (j i)) 0 where
  source := Tame.fleet hc hx
  target := hx.reindex (fun i => ⟨i,j i⟩)
  small := .zero ..
  flat i q := by
    rw [Pi.zero_apply, Fee.shift_zero,Tide.sum.π_app]
    exact Wide.sum.π_fits _ _ _
  steady := by
    intro K w r e q mq
    let J' := fun k => J (r k)
    have tx := (hx.reindex (fun p : Sigma J' => ⟨r p.1,p.2⟩)).mono (e.comp Sigma.fst)

    exact (MapTame.π (J := J') (P := pack R)
      (F := fun k i => (X (r k) i).frame (q k)) ((hc.comp r).mono e)
      (tx.frame (mq.comp Sigma.fst))).reindex (fun k => ⟨k,j (r k)⟩)
end

section
variable {I : Type} [Finite I] (X : I → Calm R)

/-- Structural arrows of the Calm fleet sum. -/
def ι (i : I) : X i ⟶ fleet X :=
  ofSingle (Tide.sum.ι (pack R) (fun k => (X k).toTide) i)
    ⟨0, stillι (X := fun _ => X) (.const ..) (Shore.family_tame _ _) (fun _ => i)⟩

def π (i : I) : fleet X ⟶ X i :=
  ofSingle (Tide.sum.π (pack R) (fun k => (X k).toTide) i)
    ⟨0, stillπ (X := fun _ => X) (.const ..) (Shore.family_tame _ _) (fun _ => i)⟩

theorem ι_app (i q) :
    (ι X i).app q = Wide.sum.ι (pack R) (fun k => (X k).X q) i := rfl
theorem π_app (i q) :
    (π X i).app q = Wide.sum.π (pack R) (fun k => (X k).X q) i := rfl

theorem fits_ι (i) : Fits (ι X i) 0 := by
  intro q; rw [Fee.shift_zero]; exact Wide.sum.ι_fits _ _ _
theorem fits_π (i) : Fits (π X i) 0 := by
  intro q; rw [Fee.shift_zero]; exact Wide.sum.π_fits _ _ _

theorem ι_betti (i) :
    (ι X i).betti = Band.sum.ι (pack R) (fun k => (X k).port.B) i := by
  rw [← cancel_epi ((X i).port.beta 0), beta_betti, ι_app, Wide.sum.ι_localMap]
  exact Band.sum.ι_diag (pack R) i (fun k => (X k).port.beta 0)

theorem π_betti (i) :
    (π X i).betti = Band.sum.π (pack R) (fun k => (X k).port.B) i := by
  rw [← cancel_epi ((fleet X).port.beta 0), beta_betti, π_app, Wide.sum.π_localMap]
  exact (Band.sum.diag_π (pack R) i (fun k => (X k).port.beta 0)).symm

@[reassoc (attr := simp)]
theorem ι_π_self (i) : ι X i ≫ π X i = 𝟙 _ :=
  ext (Tide.sum.ι_π_self (pack R) (fun k => (X k).toTide) i)

@[reassoc (attr := simp)]
theorem ι_π_ne {i j} (h : i ≠ j) : ι X i ≫ π X j = 0 :=
  ext (Tide.sum.ι_π_ne (pack R) (fun k => (X k).toTide) h)

theorem total [Fintype I] : ∑ i, π X i ≫ ι X i = 𝟙 _ := by
  apply ext; rw [sum_tide]; exact Tide.sum.total (pack R) (fun k => (X k).toTide)

variable {X} {Y : Calm R}

theorem ι_ext {f g : fleet X ⟶ Y} (h : ∀ i, ι X i ≫ f = ι X i ≫ g) : f = g :=
  ext <| Tide.sum.ι_ext (pack R) (fun i => congrArg Hom.tide (h i))
theorem π_ext {f g : Y ⟶ fleet X} (h : ∀ i, f ≫ π X i = g ≫ π X i) : f = g :=
  ext <| Tide.sum.π_ext (pack R) (fun i => congrArg Hom.tide (h i))

variable {Z : I → Calm R}

def diag (f : ∀ i, X i ⟶ Z i) : fleet X ⟶ fleet Z :=
  let _ := Fintype.ofFinite I
  ∑ i, π X i ≫ f i ≫ ι Z i

@[reassoc (attr := simp)]
theorem ι_diag (f : ∀ i, X i ⟶ Z i) (i) : ι X i ≫ diag f = f i ≫ ι Z i := by
  let _ := Fintype.ofFinite I
  rw [diag, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ι_π_self_assoc]
  · intro j _ h
    simp [h.symm]

@[reassoc (attr := simp)]
theorem diag_π (f : ∀ i, X i ⟶ Z i) (i) : diag f ≫ π Z i = π X i ≫ f i := by
  apply ι_ext; intro j
  obtain rfl|h := eq_or_ne j i
  · simp
  · simp [h]

theorem diag_app (f : ∀ i, X i ⟶ Z i) (q) :
    (diag f).app q = Wide.sum.diag (pack R) (fun i => (f i).app q) := by
  apply Wide.sum.ι_ext (pack R)
  intro i; rw [Wide.sum.ι_diag]
  exact congrArg (fun g => Hom.app g q) (ι_diag f i)

theorem fits_diag (f : ∀ i, X i ⟶ Z i) {a} (h : ∀ i, Fits (f i) a) :
    Fits (diag f) a := by
  intro q
  change ((diag f).app q).Fits _
  rw [diag_app, Wide.sum.diag_fits]
  exact fun i => h i q

theorem diag_betti (f : ∀ i, X i ⟶ Z i) :
    (diag f).betti = Band.sum.diag (pack R) (fun i => (f i).betti) := by
  apply Band.sum.ι_ext (pack R)
  intro i; rw [Band.sum.ι_diag]
  rw [← ι_betti,← ι_betti,← comp_betti,ι_diag,comp_betti]

end

section
variable {I : Type} {u : I → ℝ} {J : I → Type} [∀ i, Finite (J i)]
variable {X Z : ∀ i, J i → Calm R}
    (hc : Moderate u (fun i => Nat.card (J i)))
    (hx : Tame (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
include hc hx

theorem good_ι (j : ∀ i, J i) : Good u (fun i => ι (X i) (j i)) 0 :=
  stillι hc hx j
theorem good_π (j : ∀ i, J i) : Good u (fun i => π (X i) (j i)) 0 :=
  stillπ hc hx j

omit hx in
theorem good_diag {f : ∀ i j, X i j ⟶ Z i j} {a}
    (ha : SmallPole Place.sizeR u a)
    (hf : Good (fun p : Sigma J => u p.1) (fun p => f p.1 p.2) (fun p => a p.1)) :
    Good u (fun i => diag (f i)) a where
  small := ha
  source := Tame.fleet hc hf.source
  target := Tame.fleet hc hf.target
  flat i := fits_diag (f i) (fun j => hf.flat ⟨i,j⟩)
  steady := by
    intro K w r e q mq
    let J' := fun k => J (r k)
    have hh := (hf.reindex (fun p : Sigma J' => ⟨r p.1,p.2⟩)).mono (e.comp Sigma.fst)
    refine MapTame.congr (f := fun k => Wide.sum.diag (pack R)
      (fun j => (f (r k) j).app (q k))) ?_ (fun i => (diag_app _ _).symm)
    exact MapTame.diag ((hc.comp r).mono e) (hh.source.frame (mq.comp Sigma.fst)).obj
      (hh.target.frame (mq.comp Sigma.fst)).obj (hh.steady.app (mq.comp Sigma.fst))

end

end Calm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
