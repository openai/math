module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineLoc

/-!
# Sections generating fibers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]

namespace LineMod
variable {M : LineMod S} {N : LineMod T}

/-- A generator of the line. -/
def Generates (x : M) : Prop := ∀ y : M, ∃ a : S, a • x = y

theorem Frame.generates (e : M.Frame) : Generates e.val := e.spans

namespace Generates
variable {x : M}

def frame (h : Generates x) : M.Frame := ⟨x,h⟩

@[simp] theorem frame_val (h : Generates x) : h.frame.val = x := rfl

theorem ne_zero [Nontrivial S] (h : Generates x) : x ≠ 0 := by
  intro hz
  have : h.frame.val = 0 := hz
  exact one_ne_zero (by rw [← h.frame.coord_val, this, map_zero])

theorem iff_coord (e : M.Frame) : Generates x ↔ IsUnit (e.coord x) := by
  constructor
  · intro h; exact (h.frame.ratio e).isUnit
  · rintro ⟨u,hu⟩
    have : (u • e).val = x := by rw [Frame.val_smul, hu, Frame.coord_smul_val]
    exact this ▸ (u • e).generates

theorem iff_ne_zero {M : LineMod K} {x : M} : Generates x ↔ x ≠ 0 := by
  rw [iff_coord (Classical.ofNonempty : M.Frame)]
  simp

theorem map (h : Generates x) {i : S →+* T} (f : Trans i M N) :
    Generates (f x) := (f.frame h.frame).generates

theorem of_map [IsLocalRing S] {i : S →+* T} [IsLocalHom i]
    (f : Trans i M N) (h : Generates (f x)) : Generates x := by
  let e : M.Frame := Classical.ofNonempty
  rw [iff_coord e]
  apply isUnit_of_map_unit i
  rw [f.coord]
  exact (iff_coord _).mp h

end Generates

theorem tmul_eq_zero {M N : LineMod K} (x : M) (y : N) :
    tmul x y = 0 ↔ x = 0 ∨ y = 0 := by
  let e : M.Frame := Classical.ofNonempty
  let d : N.Frame := Classical.ofNonempty
  rw [← (e.mul d).coord.injective.eq_iff]
  simp

end LineMod

namespace LineBundle
variable {X : Sch R} {L : LineBundle X}
variable {f : R →+* S} {g : R →+* T}

namespace Section

/-- The section generates at the point. -/
def SpansAt (s : L.Section) (x : X.pt f) : Prop := LineMod.Generates (s.app x)

theorem spansAt_field {f : R →+* K} (s : L.Section) (x : X.pt f) :
    s.SpansAt x ↔ s.app x ≠ 0 := LineMod.Generates.iff_ne_zero

namespace SpansAt

variable {s : L.Section} {x : X.pt f} {y : X.pt g}

def frame (h : s.SpansAt x) : (L.fiber x).Frame := ⟨_,h⟩

@[simp] theorem val_frame (h : s.SpansAt x) : h.frame.val = s.app x := rfl

abbrev total (h : s.SpansAt x) : L.Total f := ⟨x,h.frame⟩

@[simp] theorem coord (h : s.SpansAt x) : h.total.coord s = 1 := h.frame.coord_val

theorem map (h : s.SpansAt x) (i : S →+* T) (hi : i.comp f = g) (e : X.map i hi x = y) :
    s.SpansAt y := by
  rw [SpansAt, ← s.naturality i hi e]
  exact LineMod.Generates.map h _

theorem of_map [IsLocalRing S] (i : S →+* T) [IsLocalHom i] (hi : i.comp f = g)
    (e : X.map i hi x = y) (h : s.SpansAt y) : s.SpansAt x := by
  apply LineMod.Generates.of_map (L.map i hi e)
  rw [s.naturality]
  exact h

theorem frame_map (h : s.SpansAt x) (h' : s.SpansAt y)
    (i : S →+* T) (hi : i.comp f = g) (e : X.map i hi x = y) :
    (L.map i hi e).frame h.frame = h'.frame :=
  LineMod.Frame.ext (s.naturality ..)

theorem total_map (h : s.SpansAt x) (h' : s.SpansAt y)
    (i : S →+* T) (hi : i.comp f = g) (e : X.map i hi x = y) :
    L.mapTotal i hi h.total = h'.total := by
  subst y; exact congrArg (TotalRaw.mk _) (h.frame_map h' ..)

end SpansAt
end Section

open TensorProduct

variable {ι : Type*}

theorem span_eq_top_of_field (s : ι → L.Section) (x : X.pt f)
    (h : ∀ {K : Type} [Field K] (i : S →+* K), ∃ j, (s j).app (X.map i rfl x) ≠ 0) :
    Submodule.span S (Set.range (fun j => (s j).app x)) = ⊤ := by
  have hl {T : Type} [CommRing T] [IsLocalRing T] (i : S →+* T) :
      ∃ j, (s j).SpansAt (X.map i rfl x) := by
    let k := IsLocalRing.residue T
    obtain ⟨j,hj⟩ := h (k.comp i)
    exact ⟨_, Section.SpansAt.of_map k rfl (X.map_map ..) ((Section.spansAt_field ..).mpr hj)⟩
  refine Submodule.eq_top_of_localization_maximal
    (fun P _ => Localization.AtPrime P) _
    (fun P _ => TensorProduct.mk S (Localization.AtPrime P) _ 1) _ ?_
  intro P _
  rw [eq_top_iff]
  intro z _
  let i := algebraMap S (Localization.AtPrime P)
  let e := (L.map i rfl (x := x) rfl).baseEquiv
  obtain ⟨j,hj⟩ := hl i
  obtain ⟨a,ha⟩ := hj (e z)
  have hz : a • ((1 : Localization.AtPrime P) ⊗ₜ[S] (s j).app x) = z := by
    apply e.injective
    rw [map_smul, LineMod.Trans.baseEquiv_tmul, one_smul, (s j).naturality, ha]
  rw [← hz]
  apply Submodule.smul_mem
  rw [Submodule.mem_localized']
  exact ⟨(s j).app x, Submodule.subset_span ⟨j,rfl⟩, 1, by rw [IsLocalizedModule.mk'_one]; rfl⟩

theorem Section.spansAt_of_field (s : L.Section) (x : X.pt f)
    (h : ∀ {K : Type} [Field K] (i : S →+* K), s.app (X.map i rfl x) ≠ 0) :
    s.SpansAt x := by
  have he := span_eq_top_of_field (fun _ : Unit => s) x (fun i => ⟨(), h i⟩)
  rw [Set.range_const] at he
  intro y
  rw [← Submodule.mem_span_singleton, he]
  trivial

theorem Generated.field {s : ι → L.Section} (h : Generated s)
    {f : R →+* K} (x : X.pt f) : ∃ j, (s j).app x ≠ 0 := by
  by_contra! hz
  have le : (⊤ : Submodule K (L.fiber x)) ≤ ⊥ := by
    rw [← h x, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact hz j
  let e : (L.fiber x).Frame := Classical.ofNonempty
  exact e.generates.ne_zero (le (Submodule.mem_top (x := e.val)))

theorem Generated.of_field (s : ι → L.Section)
    (h : ∀ {K : Type} [Field K] {f : R →+* K} (x : X.pt f), ∃ j, (s j).app x ≠ 0) :
    Generated s := fun x => span_eq_top_of_field s x (fun _ => h _)

theorem Generated.exists_spansAt {s : ι → L.Section} (h : Generated s)
    [IsLocalRing S] (x : X.pt f) : ∃ j, (s j).SpansAt x := by
  obtain ⟨j,hj⟩ := h.field (X.map (IsLocalRing.residue S) rfl x)
  exact ⟨j, Section.SpansAt.of_map _ _ rfl ((Section.spansAt_field ..).mpr hj)⟩

theorem Generated.bc {s : ι → L.Section} (h : Generated s) (f : R →+* S) :
    Generated (fun j => (s j).bc f) :=
  fun x => h x

open CategoryTheory in
theorem Generated.pull {s : ι → L.Section} (h : Generated s) {Y : Sch R} (u : Y ⟶ X) :
    Generated (fun j => (s j).pull u) :=
  fun x => h (u.app _ x)

theorem Generated.coords {s : ι → L.Section} (h : Generated s) (u : L.Total f) :
    Ideal.span (Set.range fun j => u.coord (s j)) = ⊤ := by
  have e := congrArg (Submodule.map u.frame.coord.toLinearMap) (h u.point)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearEquiv.range] at e
  exact e

namespace Section

/-- A nowhere zero section. -/
def Everywhere (s : L.Section) : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f), s.SpansAt x

theorem Everywhere.of_field (s : L.Section)
    (h : ∀ {K : Type} [Field K] {f : R →+* K} (x : X.pt f), s.app x ≠ 0) :
    s.Everywhere := fun x => s.spansAt_of_field x (fun _ => h _)

def Everywhere.iso {s : L.Section} (h : s.Everywhere) : Iso L 1 where
  app x := (h x).frame.coord
  naturality {_} {_} _ _ {_} {_} {x} {y} i hi e a := by
    have H := (L.map i hi e).coord (h x).frame a
    rw [(h x).frame_map (h y)] at H
    exact H

end Section
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
