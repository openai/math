module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
# Nonvanishing locus of a section
-/

open AlgebraicGeometry CategoryTheory

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]

namespace LineMod

variable (M : LineMod R)

def coeff (x : M) : Ideal R := (M.pair' x).range

lemma mem_coeff {x : M} {a : R} : a ∈ M.coeff x ↔ ∃ d, M.pair d x = a := .rfl

lemma pair_mem_coeff (d x) : M.pair d x ∈ M.coeff x := ⟨_,rfl⟩

lemma coeff_bot (x) : M.coeff x = ⊥ ↔ x = 0 := by
  constructor
  · intro h; refine M.ext_pair fun d => ?_
    rw [map_zero]; exact show M.pair d x ∈ (⊥ : Ideal R) from h ▸ M.pair_mem_coeff d x
  · rintro rfl; simp [coeff]

def IsFrame (x : M) : Prop := ∀ y : M, ∃ a : R, a • x = y

lemma isFrame_iff_exists (x) : M.IsFrame x ↔ ∃ e : M.Frame, e.val = x :=
  ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨e,rfl⟩; exact e.spans⟩

lemma isFrame_iff_coeff (x) : M.IsFrame x ↔ M.coeff x = ⊤ := by
  rw [isFrame_iff_exists,Ideal.eq_top_iff_one,mem_coeff]
  exact ⟨by rintro ⟨e,rfl⟩; exact ⟨e.dual.val,e.coord_val⟩,
    fun ⟨_,h⟩ => Frame.of_pair h⟩

lemma isFrame_field (M : LineMod K) (x) : M.IsFrame x ↔ x ≠ 0 := by
  rw [isFrame_iff_coeff, ne_eq, ← M.coeff_bot]
  rcases eq_bot_or_eq_top (M.coeff x) with h|h <;> simp [h]

lemma isFrame_one (x : R) : (1 : LineMod R).IsFrame x ↔ IsUnit x := by
  change (∀ y : R, ∃ a : R, a * x = y) ↔ _
  constructor
  · intro h; obtain ⟨a,e⟩ := h 1
    exact isUnit_iff_exists_inv.mpr ⟨a,(mul_comm ..).trans e⟩
  · rintro ⟨u,rfl⟩ y
    exact ⟨y * ↑(u⁻¹), by simp⟩

variable {M} {N : LineMod S} {i : R →+* S}

lemma Trans.coeff (t : Trans i M N) (x : M) :
    N.coeff (t x) = (M.coeff x).map i := by
  apply le_antisymm
  · rintro _ ⟨d,rfl⟩
    induction d using t.dual.ind with
    | map d =>
      rw [pair'_apply,t.pair_dual]
      exact Ideal.mem_map_of_mem _ (M.pair_mem_coeff ..)
    | zero => simp
    | add _ _ a b => rw [map_add]; exact Ideal.add_mem _ a b
    | smul _ _ a => rw [_root_.map_smul]; exact Ideal.mul_mem_left _ _ a
  · rw [Ideal.map_le_iff_le_comap]
    rintro _ ⟨d,rfl⟩
    exact ⟨t.dual d,t.pair_dual d x⟩

lemma Trans.isFrame (t : Trans i M N) {x : M} (h : M.IsFrame x) :
    N.IsFrame (t x) := (t.frame ⟨x,h⟩).spans

lemma isFrame_equiv {P : LineMod R} (f : M.LEq P) (x : M) :
    P.IsFrame (f x) ↔ M.IsFrame x :=
  ⟨fun h => (f.symm_apply_apply x) ▸ (Trans.ofEquiv f.symm).isFrame h,
   (Trans.ofEquiv f).isFrame⟩

lemma ne_zero_tmul {M N : LineMod K} (x : M) (y : N) :
    tmul x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun e => h (e.symm ▸ TensorProduct.zero_tmul ..),
      fun e => h (e.symm ▸ TensorProduct.tmul_zero ..)⟩
  · rintro ⟨hx,hy⟩
    rw [← isFrame_field] at *
    exact (Frame.mul ⟨x,hx⟩ ⟨y,hy⟩).spans

end LineMod

namespace LineBundle

variable {X Y : Sch R} {L M : LineBundle X}
variable {f : R →+* S} {g : R →+* T}

namespace Section

open PrimeSpectrum in
lemma range_spMap_iff (I : Ideal S) (i : S →+* T) :
    Set.range (spMap i) ⊆ (zeroLocus I)ᶜ ↔ I.map i = ⊤ := by
  rw [← zeroLocus_empty_iff_eq_top,Ideal.map,zeroLocus_span,← preimage_comap_zeroLocus,
    Set.eq_empty_iff_forall_notMem]
  exact Set.range_subset_iff

/-- Nonvanishing (frame) locus. -/
def basicOpen (s : L.Section) : X.OpenSub where
  contains x := (L.fiber x).IsFrame (s.app x)
  definesOpen := by
    refine Sch.DefinesOpen.of_affine _ ?_
    intro S _ a x
    let I := (L.fiber x).coeff (s.app x)
    refine ⟨⟨(PrimeSpectrum.zeroLocus I)ᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩,?_⟩
    intro T _ i
    rw [LineMod.isFrame_iff_coeff,← s.naturality i rfl rfl,LineMod.Trans.coeff]
    exact (range_spMap_iff I i).symm

lemma mem_basicOpen (s : L.Section) (x : X.pt f) :
    s.basicOpen.contains x ↔ (L.fiber x).IsFrame (s.app x) := .rfl

lemma mem_basicOpen_field (s : L.Section) {a : R →+* K} (x : X.pt a) :
    s.basicOpen.contains x ↔ s.app x ≠ 0 :=
  LineMod.isFrame_field ..

lemma mem_basicOpen_one (s : (1 : LineBundle X).Section) (x : X.pt f) :
    s.basicOpen.contains x ↔ IsUnit (s.app x : S) := LineMod.isFrame_one _

lemma basicOpen_pull (s : L.Section) (u : Y ⟶ X) :
    (s.pull u).basicOpen = s.basicOpen.pull u := rfl

lemma basicOpen_bc (s : L.Section) (a : R →+* S) :
    (s.bc a).basicOpen = s.basicOpen.bc a := rfl

@[simp] lemma basicOpen_sections (e : L.Iso M) (s : L.Section) :
    (e.sections s).basicOpen = s.basicOpen :=
  Sch.OpenSub.ext fun x => LineMod.isFrame_equiv (e.app x) _

@[simp] lemma basicOpen_zero : (0 : L.Section).basicOpen = ⊥ := by
  refine le_bot_iff.mp (Sch.OpenSub.le_of_field ?_)
  intro _ _ _ x h
  exact ((mem_basicOpen_field _ _).mp h rfl).elim

lemma basicOpen_mul (s : L.Section) (t : M.Section) :
    (s.mul t).basicOpen = s.basicOpen ⊓ t.basicOpen := by
  have e {K} [Field K] {a : R →+* K} (x : X.pt a) :
      (s.mul t).basicOpen.contains x ↔ (s.basicOpen ⊓ t.basicOpen).contains x := by
    rw [Sch.OpenSub.contains_inf]
    simp only [mem_basicOpen_field]
    exact LineMod.ne_zero_tmul ..
  exact le_antisymm
    (Sch.OpenSub.le_of_field fun h => (e _).mp h)
    (Sch.OpenSub.le_of_field fun h => (e _).mpr h)

variable (s : L.Section)

/-- Nowhere vanishing. -/
def IsFrame : Prop := s.basicOpen = ⊤

lemma IsFrame.app {s : L.Section} (h : s.IsFrame) (x : X.pt f) :
    (L.fiber x).IsFrame (s.app x) :=
  show s.basicOpen.contains x from h.symm ▸ Sch.OpenSub.contains_top x

lemma isFrame_iff :
    s.IsFrame ↔ ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f),
      (L.fiber x).IsFrame (s.app x) :=
  ⟨fun h => fun x => h.app x,
   fun e => top_unique (Sch.OpenSub.le_of_field fun _ => e _)⟩

lemma isFrame_iff_field :
    s.IsFrame ↔ ∀ {K : Type} [Field K] {f : R →+* K} (x : X.pt f), s.app x ≠ 0 :=
  ⟨fun h => fun x => (LineMod.isFrame_field ..).mp (h.app x),
   fun e => top_unique (Sch.OpenSub.le_of_field fun _ => (mem_basicOpen_field ..).mpr (e _))⟩

lemma IsFrame.pull {s : L.Section} (h : s.IsFrame) (u : Y ⟶ X) : (s.pull u).IsFrame :=
  (isFrame_iff _).mpr fun x => h.app (u.app _ x)

lemma IsFrame.bc {s : L.Section} (h : s.IsFrame) (a : R →+* S) : (s.bc a).IsFrame :=
  (isFrame_iff _).mpr fun x => h.app x

lemma isFrame_basicOpen : (s.pull s.basicOpen.ι).IsFrame :=
  (isFrame_iff _).mpr fun x => x.property

variable {s}

def IsFrame.frame (h : s.IsFrame) (x : X.pt f) : (L.fiber x).Frame := ⟨_,h.app x⟩

lemma IsFrame.frame_map (h : s.IsFrame) {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (w : i.comp f = g) (e : X.map i w x = y) :
    (L.map i w e).frame (h.frame x) = h.frame y :=
  LineMod.Frame.ext (s.naturality i w e)

/-- Trivialization by the nowhere vanishing section. -/
def IsFrame.trivialize (h : s.IsFrame) : L.Iso 1 where
  app x := (h.frame x).coord
  naturality i w e a :=
    ((L.map i w e).coord (h.frame _) a).trans (by rw [h.frame_map]; rfl)

lemma IsFrame.trivialize_val (h : s.IsFrame) (x : X.pt f) :
    h.trivialize.app x (s.app x) = (1:S) :=
  (h.frame x).coord_val

end Section

namespace Iso

def frameSection (e : L.Iso 1) : L.Section where
  app x := (e.app x).symm (1 : _)
  naturality := by intro S T _ _ f g x y i w a; apply (e.app y).injective; rw [← e.naturality]; simp; exact map_one i

lemma frameSection_val (e : L.Iso 1) (x : X.pt f) :
    e.app x (e.frameSection.app x) = (1:S) :=
  (e.app x).apply_symm_apply _

lemma frameSection_isFrame (e : L.Iso 1) :
    e.frameSection.IsFrame :=
  (Section.isFrame_iff _).mpr fun x => (LineMod.Frame.ofEquiv (e.app x).symm).spans

@[simp] lemma frameSection_trivialize (s : L.Section) (h : s.IsFrame) :
    h.trivialize.frameSection = s :=
  Section.ext fun x => (h.trivialize.app x).injective
    ((frameSection_val _ x).trans (h.trivialize_val x).symm)

@[simp] lemma trivialize_frameSection (e : L.Iso 1) :
    e.frameSection_isFrame.trivialize = e := by
  ext S _ f x a
  obtain ⟨r,rfl⟩ := e.frameSection_isFrame.app x a
  rw [map_smul,map_smul,Section.IsFrame.trivialize_val, frameSection_val]

lemma nonempty_one_iff :
    Nonempty (L.Iso 1) ↔ ∃ s : L.Section, s.IsFrame :=
  ⟨fun ⟨e⟩ => ⟨_,e.frameSection_isFrame⟩, fun ⟨_,h⟩ => ⟨h.trivialize⟩⟩

end Iso

open PrimeSpectrum in
lemma LineMod_exists_coeff (M : LineMod S) (q : PrimeSpectrum S) :
    ∃ x, q ∉ zeroLocus (M.coeff x) := by
  by_contra! h
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (M.pair_ind 1
    (P := fun a => a ∈ q.asIdeal)
    (fun d x => h x (M.pair_mem_coeff d x)) (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _)))

lemma exists_frame_neighborhood (L : LineBundle X) (x : X.pt f) (q : Spec (.of S)) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T),
      IsOpenImmersion (spMap i) ∧ q ∈ Set.range (spMap i) ∧
      Nonempty ((L.fiber (X.map (g := i.comp f) i rfl x)).Frame) := by
  obtain ⟨a,ha⟩ := LineMod_exists_coeff (L.fiber x) q
  let V : (Spec (.of S)).Opens :=
    ⟨_,(PrimeSpectrum.isClosed_zeroLocus ((L.fiber x).coeff a)).isOpen_compl⟩
  obtain ⟨W,hW,hq,h⟩ := exists_isAffineOpen_mem_and_subset (show q ∈ V from ha)
  let i := spPreimage hW.fromSpec
  have e : spMap i = hW.fromSpec := spMap_spPreimage _
  have range : Set.range (spMap i) = W := by rw [e]; exact hW.range_fromSpec
  refine ⟨_,_,i,?_,range.symm ▸ hq, ⟨⟨L.map i rfl rfl a, ?_⟩⟩⟩
  · rw [e]; exact inferInstanceAs (IsOpenImmersion hW.fromSpec)
  · apply ((L.fiber _).isFrame_iff_coeff _).mpr
    rw [LineMod.Trans.coeff, ← Section.range_spMap_iff,range]
    exact h

lemma exists_frame_chart_le (L : LineBundle X) {V : X.scheme.left.Opens}
    {p : X.scheme.left} (hp : p ∈ V) :
    ∃ c : X.AffChart, p ∈ c.opens ∧ c.opens ≤ V ∧ Nonempty ((L.fiber c.pt).Frame) := by
  obtain ⟨c,hc,hV⟩ := Sch.exists_affChart_le hp
  obtain ⟨q,rfl⟩ := hc
  obtain ⟨T,_,i,hi,⟨q,rfl⟩,e⟩ := L.exists_frame_neighborhood c.pt q
  let d : X.AffChart := ⟨_,_,X.map i rfl c.pt,by rw [Sch.probe_map]; infer_instance⟩
  have hd : X.probe d.pt = spMap i ≫ X.probe c.pt := Sch.probe_map _ _ _
  refine ⟨d, ⟨q,?_⟩, ?_, e⟩
  · rw [hd]; rfl
  · rintro _ ⟨r,rfl⟩
    rw [hd]
    exact hV ⟨_,rfl⟩

/-- Extending a fiber vector to a section on the affine probe. -/
def ofPtSection (L : LineBundle X) (x : X.pt f) (a : L.fiber x) :
    (L.pull (X.ofPt x)).Section where
  app i := L.map i.val i.property rfl a
  naturality := by
    intro T U _ _ g k i z j w hz
    subst z
    exact L.map_map i.val i.property rfl j w _ _

lemma ofPtSection_app (L : LineBundle X) (x : X.pt f) (a : L.fiber x)
    (i : (Sch.spec f).pt g) :
    (L.ofPtSection x a).app i = L.map i.val i.property rfl a := rfl

lemma ofPtSection_pull (s : L.Section) (x : X.pt f) :
    L.ofPtSection x (s.app x) = s.pull (X.ofPt x) :=
  Section.ext fun i => s.naturality i.val i.property rfl

lemma ofPtSection_isFrame (L : LineBundle X) (x : X.pt f) (e : (L.fiber x).Frame) :
    (L.ofPtSection x e.val).IsFrame :=
  (Section.isFrame_iff _).mpr fun i => ((L.map i.val i.property rfl).frame e).spans

def trivializeOfPt (L : LineBundle X) (x : X.pt f) (e : (L.fiber x).Frame) :
    (L.pull (X.ofPt x)).Iso 1 :=
  (L.ofPtSection_isFrame x e).trivialize

lemma exists_frame_atlas (L : LineBundle X) :
    ∃ (ι : Type) (c : ι → X.AffChart), Sch.IsAtlas c ∧ ∀ j, Nonempty ((L.fiber (c j).pt).Frame) := by
  choose c hp hV e using fun (p : X.scheme.left) =>
    L.exists_frame_chart_le (p := p) (V := ⊤) (by trivial)
  exact ⟨_,c,fun p => ⟨p,hp p⟩,e⟩

lemma exists_trivial_atlas (L : LineBundle X) :
    ∃ (ι : Type) (c : ι → X.AffChart), Sch.IsAtlas c ∧
      ∀ j, Nonempty ((L.pull (c j).hom).Iso 1) := by
  obtain ⟨ι,c,h,e⟩ := L.exists_frame_atlas
  exact ⟨_,c,h,fun j => ⟨L.trivializeOfPt _ (e j).some⟩⟩

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
