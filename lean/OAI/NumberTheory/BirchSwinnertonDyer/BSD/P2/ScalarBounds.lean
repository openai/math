module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ScalarWide

/-!
# Upper bounds in layouts

Directedness, also with prescribed support and in families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log Filter

variable {ι : Type} {u : ι → ℝ} {b : Budget ι}

lemma Layout.HasBounds.mono {A P S : Type*} [AddCommGroup P] [PartialOrder P]
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P} {G H : Layout A P S r}
    (h : G.HasBounds) (hle : G ≤ H)
    (hcof : ∀ {ι : Type} {b : Budget ι} {Ω D}, H.Fits b Ω D → ∃ E, G.Fits b Ω E ∧ D ≤ E) :
    H.HasBounds := by
  intro _ _ _ D E hD hE
  obtain ⟨D', hD', hD⟩ := hcof hD
  obtain ⟨E', hE', hE⟩ := hcof hE
  obtain ⟨F, hF, d, e⟩ := h hD' hE'
  exact ⟨F, hle.fits hF, hD.trans d, hE.trans e⟩

namespace Palette

variable {P Q R : Type*} [AddCommGroup P] [Controls P]
  [AddCommGroup Q] [Controls Q] [AddCommGroup R] [Controls R]
variable {s : ι → Set P} {t : ι → Set Q}

lemma image (hs : Palette u s) (f : ι → P → Q)
    (hf : ∀ x : Ctrl u P, Controlled u (fun i => f i (x i))) :
    Palette u (fun i => f i '' (s i)) := by
  obtain ⟨a, ha, hs⟩ := hs
  refine ⟨_, ha.image (fun x => ⟨_, hf x⟩), ?_⟩
  rintro i _ ⟨x, hx, rfl⟩
  obtain ⟨x', hx', rfl⟩ := hs i hx
  exact ⟨_, ⟨_, hx', rfl⟩, rfl⟩

lemma image2 (hs : Palette u s) (ht : Palette u t) (f : ι → P → Q → R)
    (hf : ∀ (x : Ctrl u P) (y : Ctrl u Q), Controlled u (fun i => f i (x i) (y i))) :
    Palette u (fun i => Set.image2 (f i) (s i) (t i)) := by
  obtain ⟨a, ha, hs⟩ := hs
  obtain ⟨d, hd, ht⟩ := ht
  refine ⟨_, (ha.prod hd).image (fun x => ⟨_, hf x.1 x.2⟩), ?_⟩
  rintro i _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x', hx', rfl⟩ := hs i hx
  obtain ⟨y', hy', rfl⟩ := ht i hy
  exact ⟨_, ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩, rfl⟩

end Palette

variable {A P S : Type*} [AddCommGroup P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] {r : P}

namespace Twist

variable {D E : Twist A P S}

lemma live_rectangle_pole_subset (r : P) (D : Twist A P S) :
    (rectangle D.pole : Twist A P S).live r ⊆ D.live r := by
  intro a
  contrapose
  simp only [notMem_live]
  exact fun h => ⟨h.1, fun _ => rfl⟩

variable [Lattice P]

/-- A common upper for twists with nonnegative seams.
The extra join with r ensures nonnegative pole mass when r has it. -/
def cover (r : P) (D E : Twist A P S) : Twist A P S :=
  ⟨fun a => D.pole a ⊔ E.pole a ⊔ r, D.seam + E.seam⟩

lemma live_cover_subset (r : P) (D E : Twist A P S) :
    (D.cover r E).live r ⊆ D.live r ∪ E.live r := by
  intro a
  contrapose
  simp only [Set.mem_union, not_or, notMem_live]
  rintro ⟨⟨h,h'⟩,k,k'⟩
  constructor
  · simp [cover, h, k]
  · intro b
    change D.seam a b + E.seam a b = _
    rw [h', k', add_zero]

omit [AddCommGroup P] in
lemma le_cover [IsOrderedAddMonoid S]
    (h : 0 ≤ D.seam) (k : 0 ≤ E.seam) : D ≤ D.cover r E ∧ E ≤ D.cover r E :=
  ⟨⟨fun _ => le_sup_left.trans le_sup_left, le_add_of_nonneg_right k⟩,
   ⟨fun _ => le_sup_right.trans le_sup_left, le_add_of_nonneg_left h⟩⟩

end Twist

variable [Controls P] [Controls S] {D E : ι → Twist A P S} {Ω : ι → Set A}

lemma LocalFam.rectangle (h : LocalFam r u D) :
    LocalFam r u (fun i => (Twist.rectangle (D i).pole : Twist A P S)) where
  bound := h.bound.imp fun _ hn i =>
    (Set.encard_mono (Twist.live_rectangle_pole_subset ..)).trans (hn i)
  pole := h.pole
  seam := by
    apply (Palette.const _ (Set.finite_singleton 0)).mono
    rintro i _ ⟨_,rfl⟩; exact rfl

lemma fits_rect (h : (LocalLayout A S r).Fits b Ω D) :
    (RectLayout A S r).Fits b Ω (fun i => Twist.rectangle (D i).pole) :=
  ⟨⟨Eventually.mono h.fam fun _ h => h.rectangle, fun _ => rfl⟩,
    fun i => (Twist.live_rectangle_pole_subset ..).trans (h.span i)⟩

section

variable [Lattice P] [ControlsLattice P]

lemma LocalFam.cover (h : LocalFam r u D) (k : LocalFam r u E) :
    LocalFam r u (fun i => (D i).cover r (E i)) where
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    obtain ⟨m, hm⟩ := k.bound
    refine ⟨n+m, fun i => (Set.encard_mono (Twist.live_cover_subset ..)).trans ?_⟩
    rw [Nat.cast_add]
    exact (Set.encard_union_le ..).trans (add_le_add (hn i) (hm i))
  pole := by
    apply (h.pole.image2 k.pole (fun _ x y => x ⊔ y ⊔ r)
      (fun x y => (x ⊔ y ⊔ Ctrl.const u r).controlled)).mono
    rintro i _ ⟨a, rfl⟩
    exact ⟨_, ⟨a,rfl⟩, _, ⟨a,rfl⟩, rfl⟩
  seam := by
    apply (h.seam.image2 k.seam (fun _ x y => x + y) (fun x y => (x + y).controlled)).mono
    rintro i _ ⟨a, rfl⟩
    exact ⟨_, ⟨a,rfl⟩, _, ⟨a,rfl⟩, rfl⟩

lemma fits_cover (h : (LocalLayout A S r).Fits b Ω D) (k : (LocalLayout A S r).Fits b Ω E) :
    (LocalLayout A S r).Fits b Ω (fun i => (D i).cover r (E i)) :=
  ⟨(Eventually.and h.fam k.fam).mono (fun _ p => p.1.cover p.2),
   fun i => (Twist.live_cover_subset ..).trans (Set.union_subset (h.span i) (k.span i))⟩

lemma rect_hasBounds : (RectLayout A S r).HasBounds := by
  intro ι b Ω D E h k
  have hx := fits_cover (Layout.cut_le.fits h) (Layout.cut_le.fits k)
  have hz i : ((D i).cover r (E i)).seam = 0 := by
    simp [Twist.cover, (h.good i).2, (k.good i).2]
  exact ⟨_, ⟨⟨hx.fam, hz⟩, hx.span⟩,
    fun i => ⟨fun _ => le_sup_left.trans le_sup_left, ((h.good i).2.trans (hz i).symm).le⟩,
    fun i => ⟨fun _ => le_sup_right.trans le_sup_left, ((k.good i).2.trans (hz i).symm).le⟩⟩

variable [IsOrderedAddMonoid S] [Nulls S]

lemma neg_hasBounds : (NegLayout A S r).HasBounds := by
  apply rect_hasBounds.mono rect_le_neg
  intro ι b Ω D h
  exact ⟨_, fits_rect (Layout.cut_le.fits h), fun i => ⟨le_rfl, (h.good i).2.2⟩⟩

lemma fits_pos_cover (h : (PosLayout A S r).Fits b Ω D) (k : (PosLayout A S r).Fits b Ω E) :
    (PosLayout A S r).Fits b Ω (fun i => (D i).cover r (E i)) ∧
    (∀ i, D i ≤ (D i).cover r (E i)) ∧ (∀ i, E i ≤ (D i).cover r (E i)) := by
  have hx := fits_cover (Layout.cut_le.fits h) (Layout.cut_le.fits k)
  have hd i := Twist.le_cover (r := r) (h.good i).2.2 (k.good i).2.2
  exact ⟨⟨⟨hx.fam, fun i =>
    ⟨fun a b => (nulls S).add_mem ((h.good i).2.1 a b) ((k.good i).2.1 a b),
     add_nonneg (h.good i).2.2 (k.good i).2.2⟩⟩, hx.span⟩,
    fun i => (hd i).1, fun i => (hd i).2⟩

lemma pos_hasBounds : (PosLayout A S r).HasBounds :=
  fun h k => ⟨_, fits_pos_cover h k⟩

end

variable [Nulls S]

variable (S) in
/-- A controlled null upper envelope. -/
structure NullCeiling where
  roof : S → S
  le : ∀ s, s ≤ roof s
  nonneg : ∀ s, 0 ≤ roof s
  null : ∀ s, roof s ∈ nulls S
  zero : roof 0 = 0
  rev_roof : ∀ s, rev (roof s) = roof (rev s)
  controlled : ∀ {ι : Type} {u : ι → ℝ} {s}, Controlled u s → Controlled u (fun i => roof (s i))

namespace NullCeiling

variable (H : NullCeiling S)

def ceiling (D : Twist A P S) : Twist A P S where
  pole := D.pole
  seam := {
    atPair := fun i j => H.roof (D.seam i j)
    diagonal := by simp [H.zero]
    symm := by simp [H.rev_roof]
  }

omit [Controls P] in
lemma live_subset (r : P) (D : Twist A P S) : (H.ceiling D).live r ⊆ D.live r := by
  intro i
  contrapose
  rw [Twist.notMem_live, Twist.notMem_live]
  exact fun h => ⟨h.1, fun j => (congrArg H.roof (h.2 j)).trans H.zero⟩

omit [AddCommGroup P] [Controls P] in
lemma le_ceiling [PartialOrder P] (D : Twist A P S) : D ≤ H.ceiling D :=
  ⟨le_rfl, fun _ _ => H.le _⟩

lemma localFam (h : LocalFam r u D) : LocalFam r u (fun i => H.ceiling (D i)) where
  bound := h.bound.imp fun _ hn i => (Set.encard_mono (H.live_subset ..)).trans (hn i)
  pole := h.pole
  seam := by
    apply (h.seam.image (fun _ => H.roof) (fun x => H.controlled x.controlled)).mono
    rintro i _ ⟨a,rfl⟩
    exact ⟨_, ⟨a,rfl⟩, rfl⟩

variable [IsOrderedAddMonoid S]

lemma fits_pos (h : (LocalLayout A S r).Fits b Ω D) :
    (PosLayout A S r).Fits b Ω (fun i => H.ceiling (D i)) where
  fam := ⟨Eventually.mono h.fam (fun _ => H.localFam),
    fun _ => ⟨fun _ _ => H.null _, fun _ _ => H.nonneg _⟩⟩
  span i := (H.live_subset ..).trans (h.span i)

variable [Lattice P] [ControlsLattice P]
include H

lemma null_hasBounds : (NullLayout A S r).HasBounds :=
  pos_hasBounds.mono pos_le_null
    (fun h => ⟨_, H.fits_pos (Layout.cut_le.fits h), fun _ => H.le_ceiling _⟩)

variable [Mass P ℝ] [Mass S ℝ]

lemma exists_wide_upper (hr : 0 ≤ mass r) (h : (LocalLayout A S r).Fits b Ω D)
    (k : (LocalLayout A S r).Fits b Ω E) :
    ∃ F, (WideNullLayout A S hr).Fits b Ω F ∧ D ≤ F ∧ E ≤ F := by
  let F i := (H.ceiling (D i)).cover r (H.ceiling (E i))
  obtain ⟨hf, d, e⟩ := fits_pos_cover (H.fits_pos h) (H.fits_pos k)
  have hw (i) (a) : 0 ≤ (F i).width a := by
    apply add_nonneg
    · exact hr.trans (mass.monotone' le_sup_right)
    · apply finsum_nonneg
      intro j
      rw [← map_zero (mass (P := S))]
      exact mass.monotone' ((hf.good i).2.2 a j)
  exact ⟨F, ⟨⟨hf.fam.1, fun i => ⟨(hf.good i).2.1, hw i⟩⟩, hf.span⟩,
    fun i => (H.le_ceiling _).trans (d i),
    fun i => (H.le_ceiling _).trans (e i)⟩

lemma wideNull_hasBounds (hr : 0 ≤ mass r) : (WideNullLayout A S hr).HasBounds :=
  fun h k => H.exists_wide_upper hr (Layout.cut_le.fits h) (Layout.cut_le.fits k)

lemma wide_hasBounds [Apart S] (hr : 0 ≤ mass r) : (WideLayout A S hr).HasBounds := by
  intro ι b Ω D E h k
  obtain ⟨F, hf, hk⟩ := H.exists_wide_upper hr
    ((wide_le_local _).fits h) ((wide_le_local _).fits k)
  exact ⟨_, (wideNull_le_wide _).fits hf, hk⟩

end NullCeiling
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
