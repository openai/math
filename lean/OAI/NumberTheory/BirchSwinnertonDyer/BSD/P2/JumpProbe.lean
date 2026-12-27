module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfMetric

/-! # Rank probes

The sensor is faithful and complete (closed in rank distance) on represented arrows.
Thus arrows in matrix categories are closed under taking limits. A simple criterion
will guarantee continuity of changes of coefficients on such arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD.P2
open SharedCat
open scoped ERankMetric ENNReal

variable {C D A B : Type*} [Category* C] [Category* D] [Category* A] [Category* B]
variable [Abelian A] [LengthInf A] [Abelian B] [LengthInf B]

/-- Sensor on an arbitrary (e.g. projective) category. -/
structure RankProbe (F : C ⥤ A) : Prop where
  finite (X) : elen (F.obj X) ≠ ⊤
  faithful : F.Faithful
  closed (X Y) : IsClosed (Set.range (F.map (X := X) (Y := Y)))

/-- The second measuring system is bounded in terms of the first. -/
def RankProbe.Bounds (F : C ⥤ A) (G : C ⥤ B) : Prop :=
  ∀ X Y, ∃ n : ℕ, ∀ f : X ⟶ Y, erk (G.map f) ≤ n • erk (F.map f)

abbrev PMatProbe [Preadditive C] (P : Obj C ⥤ A) : Prop :=
  RankProbe (reps _ ⋙ P)

abbrev PMatProbe.Continues [Preadditive C] [Preadditive D]
    (P : Obj C ⥤ A) (Q : Obj D ⥤ B) (F : Obj C ⥤ Obj D) : Prop :=
  RankProbe.Bounds (reps _ ⋙ P) (reps _ ⋙ F ⋙ Q)

namespace RankProbe

variable {F F' : C ⥤ A} {G G' : C ⥤ B}

lemma of_iso (e : F ≅ F') (h : RankProbe F) : RankProbe F' where
  finite X := by rw [← elen_iso (e.app X)]; apply h.finite
  faithful := by
    have := h.faithful
    exact ⟨fun he => F.map_injective (by
      rw [← NatIso.naturality_2 e, ← NatIso.naturality_2 e, he])⟩
  closed X Y := by
    let φ (f : F'.obj X ⟶ F'.obj Y) := e.hom.app X ≫ f ≫ e.inv.app Y
    convert (h.closed X Y).preimage (show Continuous φ by unfold φ; fun_prop) using 1
    ext f
    change (∃ g, F'.map g = f) ↔ ∃ g, F.map g = φ f
    refine exists_congr fun g => ?_
    unfold φ
    rw [← NatIso.naturality_2 e g, cancel_epi, cancel_mono]

lemma erk_map_eq (e : F ≅ F') {X Y} (f : X ⟶ Y) :
    erk (F.map f) = erk (F'.map f) := by
  rw [← NatIso.naturality_2 e f, erk_epi_comp, erk_comp_mono]

lemma Bounds.of_iso (e : F ≅ F') (d : G ≅ G') (h : Bounds F G) : Bounds F' G' := by
  simpa only [Bounds, ← erk_map_eq e, ← erk_map_eq d] using h

lemma Bounds.refl (F : C ⥤ A) : Bounds F F :=
  fun _ _ => ⟨1, fun _ => by simp⟩

lemma finite_essImage {I : D ⥤ C} (h : RankProbe (I ⋙ F)) {X} (hx : I.essImage X) :
    elen (F.obj X) ≠ ⊤ := by
  obtain ⟨x,e⟩ := hx
  rw [← elen_iso (F.mapIso e.some)]
  exact h.finite x

variable {I : D ⥤ C} [I.Full]

lemma injective_essImage (h : RankProbe (I ⋙ F)) {X Y} (hx : I.essImage X) (hy : I.essImage Y) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨d⟩⟩ := hy
  have := h.faithful
  intro f g eq
  have e' : I.preimage (e.hom ≫ f ≫ d.inv) = I.preimage (e.hom ≫ g ≫ d.inv) :=
    (I ⋙ F).map_injective (by simp [eq])
  simpa only [I.map_preimage, cancel_epi, cancel_mono] using congrArg I.map e'

lemma closed_essImage (h : RankProbe (I ⋙ F)) {X Y} (hx : I.essImage X) (hy : I.essImage Y) :
    IsClosed (Set.range (F.map (X := X) (Y := Y))) := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨d⟩⟩ := hy
  let φ (f : F.obj X ⟶ F.obj Y) := F.map e.hom ≫ f ≫ F.map d.inv
  convert (h.closed x y).preimage (show Continuous φ by unfold φ; fun_prop) using 1
  ext f
  change (∃ g, F.map g = f) ↔ ∃ a : x ⟶ y, F.map (I.map a) = φ f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨I.preimage (e.hom ≫ g ≫ d.inv), by simp [φ]⟩

  · rintro ⟨a,ha⟩
    refine ⟨e.inv ≫ I.map a ≫ d.hom, ?_⟩
    rw [F.map_comp, F.map_comp, ha]
    simp [φ]

lemma Bounds.essImage (h : Bounds (I ⋙ F) (I ⋙ G)) {X Y} (hx : I.essImage X) (hy : I.essImage Y) :
    ∃ n : ℕ, ∀ f : X ⟶ Y, erk (G.map f) ≤ n • erk (F.map f) := by
  obtain ⟨x,⟨e⟩⟩ := hx
  obtain ⟨y,⟨d⟩⟩ := hy
  obtain ⟨n,hn⟩ := h x y
  refine ⟨n, fun f => ?_⟩
  let a := I.preimage (e.hom ≫ f ≫ d.inv)
  have hn : erk (G.map (I.map a)) ≤ n • erk (F.map (I.map a)) := hn a
  unfold a at hn
  rw [I.map_preimage, F.map_comp, F.map_comp,
    G.map_comp, G.map_comp, erk_epi_comp, erk_comp_mono, erk_epi_comp, erk_comp_mono] at hn
  exact hn

lemma Bounds.tendsto_essImage [Preadditive C] [F.Additive] [G.Additive]
    (h : Bounds (I ⋙ F) (I ⋙ G)) {X Y} (hx : I.essImage X) (hy : I.essImage Y)
    {ι : Type*} {f : ι → (X ⟶ Y)} {l : Filter ι} {g : X ⟶ Y}
    (hf : Tendsto (fun i => F.map (f i)) l (𝓝 (F.map g))) :
    Tendsto (fun i => G.map (f i)) l (𝓝 (G.map g)) := by
  obtain ⟨n,hn⟩ := h.essImage hx hy
  rw [tendsto_iff_edist_tendsto_0] at hf ⊢
  have hm : Tendsto (fun i => n • edist (F.map (f i)) (F.map g)) l (𝓝 0) := by
    simp only [nsmul_eq_mul]
    simpa using ENNReal.Tendsto.const_mul hf (.inr (ENNReal.natCast_ne_top n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ => zero_le) ?_
  intro i
  simpa only [F.map_sub, G.map_sub, edist_eq_erk] using hn (f i - g)

end RankProbe
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
