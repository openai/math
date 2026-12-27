module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Restriction and inclusion

For a cell embedding `f`, restriction is a cochain map if the image
is lower-closed and inclusion (padding by zero) is a cochain map if
the image is upper-closed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell.Embedding

variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
  {c : Cell I} {d : Cell J} {e : Cell K}
  {C : Type*} [Category* C] [Preadditive C]
  (f : Embedding c d)

section cochain

variable [c.HasCochain C] [d.HasCochain C] (X : J ⥤ C)

/-- Projection of terms. -/
def resTerm (n) : (d.cochain X).X n ⟶ (c.cochain (f.pull X)).X n :=
  c.lift _ n (fun i _ => d.π X n (f i))

@[reassoc]
lemma resTerm_π (n i) :
    f.resTerm X n ≫ c.π (f.pull X) n i = d.π X n (f i) := by
  by_cases h : c.deg i = n
  · exact c.lift_π _ _ _ h
  · rw [π_zero _ _ h, π_zero _ _ (by rwa [← f.deg]), comp_zero]

/-- Inclusion of terms. -/
def inclTerm (n) : (c.cochain (f.pull X)).X n ⟶ (d.cochain X).X n :=
  d.lift X n (fun j _ =>
    f.pad (A := fun k => _ ⟶ X.obj k) (c.π (f.pull X) n) j)

@[reassoc]
lemma inclTerm_π (n i) :
    f.inclTerm X n ≫ d.π X n (f i) = c.π (f.pull X) n i := by
  by_cases h : d.deg (f i) = n
  · rw [inclTerm, lift_π _ _ _ _ h, pad_apply]
  · rw [π_zero _ _ h, π_zero _ _ (by rwa [f.deg]), comp_zero]

@[reassoc]
lemma inclTerm_π_zero (n j) (hj : j ∉ Set.range f) :
    f.inclTerm X n ≫ d.π X n j = 0 := by
  by_cases h : d.deg j = n
  · rw [inclTerm, lift_π _ _ _ _ h, pad_zero _ _ _ hj]
  · rw [π_zero _ _ h, comp_zero]

lemma inclTerm_resTerm (n) : f.inclTerm X n ≫ f.resTerm X n = 𝟙 _ := by
  apply π_ext
  intros
  rw [Category.assoc, resTerm_π, inclTerm_π, Category.id_comp]

section

variable {X} {Y : J ⥤ C} (a : X ⟶ Y)

@[reassoc]
lemma resTerm_naturality (n) :
    (d.cochainMap a).f n ≫ f.resTerm Y n =
      f.resTerm X n ≫ (c.cochainMap (f.pullMap a)).f n := by
  apply π_ext
  intros
  rw [Category.assoc, resTerm_π, cochainMap_π, Category.assoc, cochainMap_π, resTerm_π_assoc]

@[reassoc]
lemma inclTerm_naturality (n) :
    (c.cochainMap (f.pullMap a)).f n ≫ f.inclTerm Y n =
      f.inclTerm X n ≫ (d.cochainMap a).f n := by
  apply π_ext
  intro j _
  rw [Category.assoc, Category.assoc, cochainMap_π]
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [inclTerm_π, cochainMap_π, inclTerm_π_assoc]
  · rw [inclTerm_π_zero _ _ _ _ hj, comp_zero, inclTerm_π_zero_assoc _ _ _ _ hj,
      zero_comp]

end

@[reassoc]
lemma ι_inclTerm (n i) :
    c.ι (f.pull X) n i ≫ f.inclTerm X n = d.ι X n (f i) := by
  apply π_ext
  intro j hj
  rw [Category.assoc]
  by_cases hr : j ∈ Set.range f
  · obtain ⟨i',rfl⟩ := hr
    rw [inclTerm_π]
    obtain rfl | hne := eq_or_ne i i'
    · rw [ι_π _ _ hj, ι_π _ _ (by rwa [f.deg])]
    · rw [ι_π_ne _ _ _ hne, ι_π_ne _ _ _ (f.injective.ne hne)]
  · rw [inclTerm_π_zero _ _ _ _ hr, comp_zero, ι_π_ne _ _ _ (fun h => hr ⟨_,h⟩)]

@[reassoc]
lemma ι_resTerm (n i) :
    d.ι X n (f i) ≫ f.resTerm X n = c.ι (f.pull X) n i := by
  rw [← ι_inclTerm, Category.assoc, inclTerm_resTerm, Category.comp_id]

@[reassoc]
lemma ι_resTerm_zero (n j) (hj : j ∉ Set.range f) :
    d.ι X n j ≫ f.resTerm X n = 0 := by
  apply π_ext
  intros
  rw [Category.assoc, resTerm_π, zero_comp]
  exact ι_π_ne _ _ _ (fun h => hj ⟨_,h.symm⟩)

/-- Restriction to a lower-closed part. -/
def res (h : f.Lower) : d.cochain X ⟶ c.cochain (f.pull X) where
  f := f.resTerm X
  comm' := by
    rintro n _ rfl
    apply π_ext
    intro i _
    rw [Category.assoc, d_π, comp_δ, Category.assoc, resTerm_π, d_π]
    simp only [resTerm_π]
    rw [δ_lower f X h]

@[reassoc]
lemma res_π (h : f.Lower) (n i) :
    (f.res X h).f n ≫ c.π (f.pull X) n i = d.π X n (f i) :=
  resTerm_π ..

variable {X} in
@[reassoc]
lemma res_naturality (h : f.Lower) {Y : J ⥤ C} (a : X ⟶ Y) :
    d.cochainMap a ≫ f.res Y h =
      f.res X h ≫ c.cochainMap (f.pullMap a) := by
  ext
  exact f.resTerm_naturality a _

/-- Inclusion of an upper-closed part. -/
def incl (h : f.Upper) : c.cochain (f.pull X) ⟶ d.cochain X where
  f := f.inclTerm X
  comm' := by
    rintro n _ rfl
    apply π_ext
    intro j _
    rw [Category.assoc, d_π, comp_δ, Category.assoc]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [inclTerm_π, d_π, f.δ _ _ _
        (fun _ _ => f.inclTerm_π_zero X n _)]
      simp only [inclTerm_π]
    · rw [inclTerm_π_zero _ _ _ _ hj, comp_zero]
      exact f.δ_zero_upper X h _ (f.inclTerm_π_zero X n) j hj

@[reassoc]
lemma incl_π (h : f.Upper) (n i) :
    (f.incl X h).f n ≫ d.π X n (f i) = c.π (f.pull X) n i :=
  inclTerm_π ..

@[reassoc]
lemma incl_π_zero (h : f.Upper) (n j) (hj : j ∉ Set.range f) :
    (f.incl X h).f n ≫ d.π X n j = 0 :=
  f.inclTerm_π_zero X n j hj

variable {X} in
@[reassoc]
lemma incl_naturality (h : f.Upper) {Y : J ⥤ C} (a : X ⟶ Y) :
    c.cochainMap (f.pullMap a) ≫ f.incl Y h =
      f.incl X h ≫ d.cochainMap a := by
  ext
  exact f.inclTerm_naturality a _

section

variable [e.HasCochain C] (g : Embedding d e) (Y : K ⥤ C)

set_option backward.isDefEq.respectTransparency false

lemma resTerm_trans (n) :
    (f.trans g).resTerm Y n = g.resTerm Y n ≫ f.resTerm (g.pull Y) n := by
  apply π_ext
  intro i _
  rw [resTerm_π, Category.assoc]
  change e.π Y n (g (f i)) =
    _ ≫ f.resTerm (g.pull Y) n ≫ c.π (f.pull (g.pull Y)) n i
  rw [resTerm_π, resTerm_π]

lemma inclTerm_trans (n) :
    (f.trans g).inclTerm Y n = f.inclTerm (g.pull Y) n ≫ g.inclTerm Y n := by
  apply π_ext
  intro k _
  rw [Category.assoc]
  by_cases hk : k ∈ Set.range (f.trans g)
  · obtain ⟨i,rfl⟩ := hk
    rw [inclTerm_π]
    change c.π (f.pull (g.pull Y)) n i =
      f.inclTerm _ n ≫ g.inclTerm Y n ≫ e.π Y n (g (f i))
    rw [inclTerm_π, inclTerm_π]
  rw [inclTerm_π_zero _ _ _ _ hk]
  by_cases hj : k ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hj
    rw [inclTerm_π, inclTerm_π_zero]
    rintro ⟨i,rfl⟩; exact hk ⟨_,rfl⟩
  · rw [inclTerm_π_zero _ _ _ _ hj, comp_zero]

lemma res_trans (h : f.Lower) (h' : g.Lower) :
    (f.trans g).res Y (f.lower_trans g h h') = g.res Y h' ≫ f.res (g.pull Y) h := by
  ext
  exact resTerm_trans ..

lemma incl_trans (h : f.Upper) (h' : g.Upper) :
    (f.trans g).incl Y (f.upper_trans g h h') = f.incl (g.pull Y) h ≫ g.incl Y h' := by
  ext
  exact inclTerm_trans ..

end
end cochain

section total

variable [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C] (X : ChDiagram J C)

/-- Projection of terms. -/
def totalResTerm (n) : (d.total X).X n ⟶ (c.total (f.pull X)).X n :=
  c.totalLift _ n (fun q i _ => d.totalπ X n q (f i))

@[reassoc]
lemma totalResTerm_totalπ (n q i) :
    f.totalResTerm X n ≫ c.totalπ (f.pull X) n q i = d.totalπ X n q (f i) := by
  by_cases h : n - c.deg i = q
  · exact c.totalLift_totalπ _ _ _ _ h
  · rw [totalπ_zero _ _ h, totalπ_zero _ _ (by rwa [← f.deg]), comp_zero]

/-- Inclusion of terms. -/
def totalInclTerm (n) : (c.total (f.pull X)).X n ⟶ (d.total X).X n :=
  d.totalLift X n (fun q j _ =>
    f.pad (A := fun k => _ ⟶ (X.obj k).X q) (c.totalπ (f.pull X) n q) j)

@[reassoc]
lemma totalInclTerm_totalπ (n q i) :
    f.totalInclTerm X n ≫ d.totalπ X n q (f i) = c.totalπ (f.pull X) n q i := by
  by_cases h : n - d.deg (f i) = q
  · rw [totalInclTerm, totalLift_totalπ _ _ _ _ _ h, pad_apply]
  · rw [totalπ_zero _ _ h, totalπ_zero _ _ (by rwa [f.deg]), comp_zero]

@[reassoc]
lemma totalInclTerm_totalπ_zero (n q j) (hj : j ∉ Set.range f) :
    f.totalInclTerm X n ≫ d.totalπ X n q j = 0 := by
  by_cases h : n - d.deg j = q
  · rw [totalInclTerm, totalLift_totalπ _ _ _ _ _ h, pad_zero _ _ _ hj]
  · rw [totalπ_zero _ _ h, comp_zero]

lemma totalInclTerm_totalResTerm (n) : f.totalInclTerm X n ≫ f.totalResTerm X n = 𝟙 _ := by
  apply totalπ_ext
  intros
  rw [Category.assoc, totalResTerm_totalπ, totalInclTerm_totalπ, Category.id_comp]

section

variable {X} {Y : ChDiagram J C} (a : X ⟶ Y)

@[reassoc]
lemma totalResTerm_naturality (n) :
    (d.totalMap a).f n ≫ f.totalResTerm Y n =
      f.totalResTerm X n ≫ (c.totalMap (f.pullMap a)).f n := by
  apply totalπ_ext
  intros
  rw [Category.assoc, totalResTerm_totalπ, totalMap_totalπ, Category.assoc, totalMap_totalπ, totalResTerm_totalπ_assoc]

@[reassoc]
lemma totalInclTerm_naturality (n) :
    (c.totalMap (f.pullMap a)).f n ≫ f.totalInclTerm Y n =
      f.totalInclTerm X n ≫ (d.totalMap a).f n := by
  apply totalπ_ext
  intro q j _
  rw [Category.assoc, Category.assoc, totalMap_totalπ]
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [totalInclTerm_totalπ, totalMap_totalπ, totalInclTerm_totalπ_assoc]
  · rw [totalInclTerm_totalπ_zero _ _ _ _ _ hj, comp_zero, totalInclTerm_totalπ_zero_assoc _ _ _ _ _ hj,
      zero_comp]

end

@[reassoc]
lemma totalι_totalInclTerm (n q i) :
    c.totalι (f.pull X) n q i ≫ f.totalInclTerm X n = d.totalι X n q (f i) := by
  apply totalπ_ext
  intro r j hj
  rw [Category.assoc]
  by_cases hr : j ∈ Set.range f
  · obtain ⟨i',rfl⟩ := hr
    rw [totalInclTerm_totalπ]
    obtain rfl | hne := eq_or_ne i i'
    · obtain rfl | hne := eq_or_ne q r
      · rw [totalι_totalπ _ _ hj, totalι_totalπ _ _ (by rwa [f.deg])]
      · rw [totalι_totalπ_ne' _ _ _ (by tauto), totalι_totalπ_ne' _ _ _ (by tauto)]
    · rw [totalι_totalπ_ne _ _ _ _ _ hne, totalι_totalπ_ne _ _ _ _ _ (f.injective.ne hne)]
  · rw [totalInclTerm_totalπ_zero _ _ _ _ _ hr, comp_zero, totalι_totalπ_ne _ _ _ _ _ (fun h => hr ⟨_,h⟩)]

@[reassoc]
lemma totalι_totalResTerm (n q i) :
    d.totalι X n q (f i) ≫ f.totalResTerm X n = c.totalι (f.pull X) n q i := by
  rw [← totalι_totalInclTerm, Category.assoc, totalInclTerm_totalResTerm, Category.comp_id]

@[reassoc]
lemma totalι_totalResTerm_zero (n q j) (hj : j ∉ Set.range f) :
    d.totalι X n q j ≫ f.totalResTerm X n = 0 := by
  apply totalπ_ext
  intros
  rw [Category.assoc, totalResTerm_totalπ, zero_comp]
  exact totalι_totalπ_ne _ _ _ _ _ (fun h => hj ⟨_,h.symm⟩)

/-- Restriction to a lower-closed part. -/
def totalRes (h : f.Lower) : d.total X ⟶ c.total (f.pull X) where
  f := f.totalResTerm X
  comm' := by
    rintro n _ rfl
    apply totalπ_ext
    intro q i _
    rw [Category.assoc, d_totalπ, comp_Δ, Category.assoc, totalResTerm_totalπ, d_totalπ]
    simp only [totalResTerm_totalπ]
    rw [Δ, Δ, δRow, δRow, δ_lower f (_ ⋙ _) h, f.deg]
    rfl

@[reassoc]
lemma totalRes_totalπ (h : f.Lower) (n q i) :
    (f.totalRes X h).f n ≫ c.totalπ (f.pull X) n q i = d.totalπ X n q (f i) :=
  totalResTerm_totalπ ..

variable {X} in
@[reassoc]
lemma totalRes_naturality (h : f.Lower) {Y : ChDiagram J C} (a : X ⟶ Y) :
    d.totalMap a ≫ f.totalRes Y h =
      f.totalRes X h ≫ c.totalMap (f.pullMap a) := by
  ext
  exact f.totalResTerm_naturality a _

/-- Inclusion of an upper-closed part. -/
def totalIncl (h : f.Upper) : c.total (f.pull X) ⟶ d.total X where
  f := f.totalInclTerm X
  comm' := by
    rintro n _ rfl
    apply totalπ_ext
    intro q j _
    rw [Category.assoc, d_totalπ, comp_Δ, Category.assoc]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [totalInclTerm_totalπ, d_totalπ, Δ, Δ, δRow, δRow, f.deg, f.δ _ _ _
        (fun _ _ => f.totalInclTerm_totalπ_zero X n _ _)]
      simp only [totalInclTerm_totalπ]
      rfl
    · rw [totalInclTerm_totalπ_zero _ _ _ _ _ hj, comp_zero]
      rw [Δ, δRow, f.δ_zero_upper _ h _ (f.totalInclTerm_totalπ_zero X n q) j hj,
        totalInclTerm_totalπ_zero _ _ _ _ _ hj, zero_comp, smul_zero]
      exact zero_add _

@[reassoc]
lemma totalIncl_totalπ (h : f.Upper) (n q i) :
    (f.totalIncl X h).f n ≫ d.totalπ X n q (f i) = c.totalπ (f.pull X) n q i :=
  totalInclTerm_totalπ ..

@[reassoc]
lemma totalIncl_totalπ_zero (h : f.Upper) (n q j) (hj : j ∉ Set.range f) :
    (f.totalIncl X h).f n ≫ d.totalπ X n q j = 0 :=
  f.totalInclTerm_totalπ_zero X n q j hj

variable {X} in
@[reassoc]
lemma totalIncl_naturality (h : f.Upper) {Y : ChDiagram J C} (a : X ⟶ Y) :
    c.totalMap (f.pullMap a) ≫ f.totalIncl Y h =
      f.totalIncl X h ≫ d.totalMap a := by
  ext
  exact f.totalInclTerm_naturality a _

section

variable [HasLimitsOfShape (Discrete K) C] (g : Embedding d e) (Y : ChDiagram K C)

set_option backward.isDefEq.respectTransparency false

lemma totalResTerm_trans (n) :
    (f.trans g).totalResTerm Y n = g.totalResTerm Y n ≫ f.totalResTerm (g.pull Y) n := by
  apply totalπ_ext
  intro q i _
  rw [totalResTerm_totalπ, Category.assoc]
  change e.totalπ Y n q (g (f i)) =
    _ ≫ f.totalResTerm (g.pull Y) n ≫ c.totalπ (f.pull (g.pull Y)) n q i
  rw [totalResTerm_totalπ, totalResTerm_totalπ]

lemma totalInclTerm_trans (n) :
    (f.trans g).totalInclTerm Y n = f.totalInclTerm (g.pull Y) n ≫ g.totalInclTerm Y n := by
  apply totalπ_ext
  intro q k _
  rw [Category.assoc]
  by_cases hk : k ∈ Set.range (f.trans g)
  · obtain ⟨i,rfl⟩ := hk
    rw [totalInclTerm_totalπ]
    change c.totalπ (f.pull (g.pull Y)) n q i =
      f.totalInclTerm _ n ≫ g.totalInclTerm Y n ≫ e.totalπ Y n q (g (f i))
    rw [totalInclTerm_totalπ, totalInclTerm_totalπ]
  rw [totalInclTerm_totalπ_zero _ _ _ _ _ hk]
  by_cases hj : k ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hj
    rw [totalInclTerm_totalπ, totalInclTerm_totalπ_zero]
    rintro ⟨i,rfl⟩; exact hk ⟨_,rfl⟩
  · rw [totalInclTerm_totalπ_zero _ _ _ _ _ hj, comp_zero]

lemma totalRes_trans (h : f.Lower) (h' : g.Lower) :
    (f.trans g).totalRes Y (f.lower_trans g h h') = g.totalRes Y h' ≫ f.totalRes (g.pull Y) h := by
  ext
  exact totalResTerm_trans ..

lemma totalIncl_trans (h : f.Upper) (h' : g.Upper) :
    (f.trans g).totalIncl Y (f.upper_trans g h h') = f.totalIncl (g.pull Y) h ≫ g.totalIncl Y h' := by
  ext
  exact totalInclTerm_trans ..

end

end total
end Cell.Embedding
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
