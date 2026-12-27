module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SeamTuple.Bill
import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]
variable {W : Type*} [AddCommGroup W] [PartialOrder W] [Mass S W]
variable [Apart S] [Nulls S]
variable [Mass P W] [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]

namespace Twist
open SeamTuple (due)

variable {D E : Twist I P S} {U V : Set I} {m m' : I → W}

omit [IsOrderedAddMonoid S] in
theorem bigOn_iff [IsOrderedAddMonoid S]
    {D : Twist I P S} {U : Set I} {m : I → W} : D.BigOn U m ↔
    ∃ c, D.seam.Bill U c ∧ ∀ i ∈ U, due U c i + m i ≤ D.width i := by
  simp [BigOn,SeamTuple.fits_def,le_sub_iff_add_le]

theorem wideWith_iff : D.WideWith m ↔
    ∃ c, D.seam.Bill Set.univ c ∧ due Set.univ c + m ≤ D.width := by
  simp [WideWith,bigOn_iff,Pi.le_def]

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem wide_iff_fits [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} : D.Wide ↔ D.seam.Fits Set.univ D.width := by
  simp [Wide,WideWith,BigOn]

theorem wide_iff : D.Wide ↔
    ∃ c, D.seam.Bill Set.univ c ∧ due Set.univ c ≤ D.width := by
  simp [Wide,wideWith_iff]

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
@[simp] theorem wideWith_zero [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} : D.WideWith 0 ↔ D.Wide := Iff.rfl

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
@[simp] theorem bigOn_empty [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} {m : I → W} : D.BigOn ∅ m := SeamTuple.Fits.empty

@[simp] theorem bigOn_singleton (i : I) : D.BigOn {i} m ↔ m i ≤ D.width i := by
  simp [BigOn]

namespace BigOn

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem fits [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} {U : Set I} {m : I → W} (h : D.BigOn U m) : D.seam.Fits U (D.width - m) := h
omit [IsOrderedAddMonoid S] in
theorem of_null [IsOrderedAddMonoid S]
    {D : Twist I P S} {U : Set I} {m : I → W} (hn : ∀ i ∈ U, ∀ j ∈ U, D.seam i j ∈ nulls S)
    (h : ∀ i ∈ U, m i ≤ D.width i) : D.BigOn U m :=
  SeamTuple.Fits.of_null hn (fun _ hi => sub_nonneg.mpr (h _ hi))

theorem le_width (h : D.BigOn U m) {i} (hi : i ∈ U) : m i ≤ D.width i :=
  sub_nonneg.mp (h.fits.nonneg hi)

theorem subset (h : D.BigOn U m) (hv : V ⊆ U) : D.BigOn V m :=
  h.fits.subset hv

theorem mono (h : D.BigOn U m) (h' : ∀ i ∈ U, m' i ≤ m i) : D.BigOn U m' :=
  h.fits.mono (fun _ hi => sub_le_sub le_rfl (h' _ hi))

theorem change (h : D.BigOn U m)
    (hs : ∀ i ∈ U, ∀ j ∈ U, E.seam i j - D.seam i j ∈ nulls S)
    (hw : ∀ i ∈ U, D.width i - m i ≤ E.width i - m' i) : E.BigOn U m' :=
  (h.fits.congr hs).mono hw

theorem mono_width (h : D.BigOn U m)
    (hs : ∀ i ∈ U, ∀ j ∈ U, E.seam i j - D.seam i j ∈ nulls S)
    (hw : ∀ i ∈ U, D.width i ≤ E.width i) : E.BigOn U m :=
  h.change hs (fun _ hi => sub_le_sub (hw _ hi) le_rfl)

theorem of_le [Finite I] (h : D.BigOn U m) (hn : (E-D).Null) (hle : D ≤ E) :
    E.BigOn U m :=
  h.mono_width (fun _ _ _ _ => hn _ _) (fun _ _ => width_mono hle _)
theorem add_null [Finite I] (h : D.BigOn U m) (hn : E.Null)
    (hw : ∀ i ∈ U, 0 ≤ E.width i) : (D+E).BigOn U m :=
  h.mono_width (fun i _ j _ => by simpa using hn i j)
    (fun i hi => by simpa using hw i hi)

theorem add_rectangle (h : D.BigOn U m) {p : I → P} (hp : 0 ≤ p) :
    (D + rectangle p).BigOn U m :=
  h.mono_width (by simp) (fun i _ => by
    rw [width_add_rectangle]; exact le_add_of_nonneg_right (map_nonneg _ (hp i)))

theorem add_unary (h : D.BigOn U m) (i : I) {p : P} (hp : 0 ≤ p) :
    (D + unary i p).BigOn U m :=
  h.add_rectangle (pole_nonneg (unary_nonneg (S := S) i hp))

theorem union (h : D.BigOn U m) (h' : D.BigOn V m) (hd : Disjoint U V)
    (hz : ∀ i ∈ U, ∀ j ∈ V, D.seam i j = 0) : D.BigOn (U ∪ V) m :=
  h.fits.union_of_zero h'.fits hd hz

end BigOn

namespace WideWith

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem big [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} {m : I → W} (h : D.WideWith m) : D.BigOn Set.univ m := h

theorem le_width (h : D.WideWith m) : m ≤ D.width :=
  fun _ => h.big.le_width (Set.mem_univ _)

theorem bigOn (h : D.WideWith m) (U) : D.BigOn U m :=
  h.big.subset (Set.subset_univ _)

theorem mono (h : D.WideWith m) (h' : m' ≤ m) : D.WideWith m' :=
  h.big.mono (fun _ _ => h' _)
theorem mono_width (h : D.WideWith m)
    (hn : (E-D).Null) (hw : D.width ≤ E.width) : E.WideWith m :=
  h.big.mono_width (fun _ _ _ _ => hn _ _) (fun _ _ => hw _)

theorem of_le [Finite I] (h : D.WideWith m) (hn : (E-D).Null) (hle : D ≤ E) :
    E.WideWith m :=
  h.big.of_le hn hle

theorem add_null [Finite I] (h : D.WideWith m) (hn : E.Null) (hw : 0 ≤ E.width) :
    (D+E).WideWith m :=
  h.big.add_null hn (fun _ _ => hw _)

theorem add_rectangle (h : D.WideWith m) {p : I → P} (hp : 0 ≤ p) :
    (D + rectangle p).WideWith m :=
  h.big.add_rectangle hp

theorem add_unary (h : D.WideWith m) (i : I) {p : P} (hp : 0 ≤ p) :
    (D + unary i p).WideWith m :=
  h.big.add_unary i hp

end WideWith

namespace Wide

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem wideWith [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} (h : D.Wide) : D.WideWith 0 := h

omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem big [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} (h : D.Wide) : D.BigOn Set.univ 0 := h

theorem fits (h : D.Wide) : D.seam.Fits Set.univ D.width :=
  wide_iff_fits.mp h

theorem width_nonneg (h : D.Wide) : 0 ≤ D.width :=
  h.wideWith.le_width

theorem bigOn (h : D.Wide) (U) : D.BigOn U 0 :=
  h.wideWith.bigOn U

theorem mono_width (h : D.Wide)
    (hn : (E-D).Null) (hw : D.width ≤ E.width) : E.Wide :=
  h.big.mono_width (fun _ _ _ _ => hn _ _) (fun _ _ => hw _)

theorem of_le [Finite I] (h : D.Wide) (hn : (E-D).Null) (hle : D ≤ E) :
    E.Wide :=
  h.big.of_le hn hle

theorem add_null [Finite I] (h : D.Wide) (hn : E.Null) (hw : 0 ≤ E.width) :
    (D+E).Wide :=
  h.big.add_null hn (fun _ _ => hw _)

theorem add_rectangle (h : D.Wide) {p : I → P} (hp : 0 ≤ p) :
    (D + rectangle p).Wide :=
  h.big.add_rectangle hp

theorem add_unary (h : D.Wide) (i : I) {p : P} (hp : 0 ≤ p) :
    (D + unary i p).Wide :=
  h.big.add_unary i hp

end Wide
theorem bigOn_iff_of_null (hn : ∀ i ∈ U, ∀ j ∈ U, D.seam i j ∈ nulls S) :
    D.BigOn U m ↔ ∀ i ∈ U, m i ≤ D.width i :=
  ⟨fun h _ => h.le_width, BigOn.of_null hn⟩

theorem Null.bigOn_iff (h : D.Null) : D.BigOn U m ↔ ∀ i ∈ U, m i ≤ D.width i :=
  bigOn_iff_of_null (fun _ _ _ _ => h _ _)

theorem Null.wideWith_iff (h : D.Null) : D.WideWith m ↔ m ≤ D.width := by
  simp [WideWith,h.bigOn_iff,Pi.le_def]

theorem Null.wide_iff (h : D.Null) : D.Wide ↔ 0 ≤ D.width :=
  h.wideWith_iff

theorem Null.wide_of_nonneg (h : D.Null) (h' : 0 ≤ D) : D.Wide :=
  h.wide_iff.mpr (width_nonneg h')

@[simp] theorem wide_rectangle (p : I → P) :
    (rectangle (S := S) p).Wide ↔ ∀ i, 0 ≤ mass (p i) := by
  simp [(Null.rectangle _).wide_iff,Pi.le_def]

theorem wideWith_rectangle (p : I → P) :
    (rectangle (S := S) p).WideWith m ↔ ∀ i, m i ≤ mass (p i) := by
  simp [(Null.rectangle _).wideWith_iff,Pi.le_def]

@[simp] theorem wide_zero : Wide (0 : Twist I P S) :=
  Null.zero.wide_of_nonneg le_rfl
omit [IsOrderedAddMonoid W] [IsOrderedAddMonoid S] in
theorem bigOn_restrict_iff [IsOrderedAddMonoid W] [IsOrderedAddMonoid S]
    {D : Twist I P S} {m : I → W} (f : J ↪ I) (V : Set J)
    (h : ∀ j ∈ V, ∀ k ∉ Set.range f, D.seam (f j) k = 0) :
    (D.restrict f).BigOn V (m ∘ f) ↔ D.BigOn (f '' V) m := by
  have he : ∀ j ∈ V, ((D.restrict f).width - m ∘ f) j = ((D.width - m) ∘ f) j :=
    fun j hj => congrArg (· - m (f j)) (width_restrict_of_zero f j (h _ hj))
  unfold BigOn
  rw [seam_restrict, ← SeamTuple.fits_restrict_iff]
  exact ⟨fun h' => h'.mono (fun j hj => (he j hj).le),
    fun h' => h'.mono (fun j hj => (he j hj).ge)⟩

theorem WideWith.restrict (h : D.WideWith m) (f : J ↪ I)
    (hz : ∀ j, ∀ k ∉ Set.range f, D.seam (f j) k = 0) :
    (D.restrict f).WideWith (m ∘ f) :=
  (bigOn_restrict_iff f _ (fun _ _ => hz _)).mpr (h.bigOn _)

theorem Wide.restrict (h : D.Wide) (f : J ↪ I)
    (hz : ∀ j, ∀ k ∉ Set.range f, D.seam (f j) k = 0) :
    (D.restrict f).Wide := h.wideWith.restrict f hz

theorem bigOn_iff_restrict (f : J ↪ I)
    (hz : ∀ k ∉ Set.range f, ∀ i, D.seam i k = 0) :
    D.BigOn U m ↔
      (D.restrict f).BigOn (f ⁻¹' U) (m ∘ f) ∧
      ∀ i ∈ U, i ∉ Set.range f → m i ≤ D.width i := by
  rw [bigOn_restrict_iff f _ (fun _ _ _ hk => hz _ hk _),
    Set.image_preimage_eq_inter_range]
  refine ⟨fun h => ⟨h.subset Set.inter_subset_left,fun _ hi _ => h.le_width hi⟩, ?_⟩
  rintro ⟨h,hw⟩
  have hn i (hi : i ∈ U \ (U ∩ Set.range f)) : i ∉ Set.range f :=
    fun e => hi.2 ⟨hi.1,e⟩
  exact h.fits.enlarge_of_zero Set.inter_subset_left
    (fun _ _ _ hj => hz _ (hn _ hj) _)
    (fun _ hi => sub_nonneg.mpr (hw _ hi.1 (hn _ hi)))

theorem bigOn_extend_iff (f : I ↪ J) (V : Set J) (m : J → W) :
    (D.extend f).BigOn V m ↔
      D.BigOn (f ⁻¹' V) (m ∘ f) ∧ ∀ j ∈ V, j ∉ Set.range f → m j ≤ 0 := by
  rw [bigOn_iff_restrict f (fun k hk => by simp [hk])]
  simp +contextual

theorem wideWith_extend_iff (f : I ↪ J) (m : J → W) :
    (D.extend f).WideWith m ↔ D.WideWith (m ∘ f) ∧ ∀ j ∉ Set.range f, m j ≤ 0 := by
  simp [WideWith, bigOn_extend_iff]

@[simp] theorem wide_extend_iff (f : I ↪ J) : (D.extend f).Wide ↔ D.Wide := by
  unfold Wide
  rw [wideWith_extend_iff]
  exact and_iff_left (fun _ _ => le_rfl)

theorem Wide.extend (h : D.Wide) (f : I ↪ J) : (D.extend f).Wide :=
  (wide_extend_iff f).mpr h
variable [Finite I] [SeamSite S]

/-- Once the seam packets are fixed, sufficiently large widths suffice. -/
theorem exists_wideWith_bound (D : Twist I P S) (m : I → W) :
    ∃ b : I → W, ∀ E : Twist I P S, (E - D).Null → b ≤ E.width → E.WideWith m := by
  obtain ⟨c,hc⟩ := D.seam.exists_bill
  exact ⟨_,fun _ hn hw => wideWith_iff.mpr ⟨c,hc.congr (fun _ _ _ _ => hn _ _),hw⟩⟩

variable [IsDirectedOrder W]

/-- Large increases of primal widths suffice; one common threshold. -/
theorem exists_wideWith_gain (D : Twist I P S) (m : I → W) :
    ∃ w : W, 0 ≤ w ∧ ∀ E : Twist I P S, E.Null → (∀ i, w ≤ E.width i) →
      (D + E).WideWith m := by
  obtain ⟨b,hb⟩ := D.exists_wideWith_bound m
  obtain ⟨w,hw⟩ := ((Set.finite_range (b - D.width)).insert 0).bddAbove
  refine ⟨w,hw (Set.mem_insert _ _),fun E hn he => hb _ (by simpa) ?_⟩
  rw [width_add]
  intro i
  exact sub_le_iff_le_add'.mp ((hw (Set.mem_insert_of_mem _ ⟨i,rfl⟩)).trans (he i))

theorem exists_rectangle_wideWith [Apart P] [PoleSite P]
    (D : Twist I P S) (m : I → W) :
    ∃ p : I → P, 0 ≤ p ∧ (D + rectangle p).WideWith m := by
  obtain ⟨w,h,hw⟩ := D.exists_wideWith_gain m
  obtain ⟨q,hq,_,he⟩ := PoleSite.fresh (le_refl (0 : P)) h
  exact ⟨fun _ => q,fun _ => hq,hw _ (Null.rectangle _) (by simp [he])⟩

theorem exists_ge_wideWith [IsOrderedAddMonoid P] [Apart P] [PoleSite P]
    (D : Twist I P S) (m : I → W) :
    ∃ E, D ≤ E ∧ E.WideWith m := by
  obtain ⟨_,hp,h⟩ := D.exists_rectangle_wideWith m
  exact ⟨_,le_add_of_nonneg_right (rectangle_nonneg hp),h⟩

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
