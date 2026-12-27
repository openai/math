module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Carry

/-!
# Floating compact to open

`K` is from `Landing.Dock` and imposed integrally.
We compare the compact lattices with the open flag.
After rationalization they have a common residue target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Local Splice Landing SharedCat FM
set_option maxHeartbeats 30000

variable {C V : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
  [Category* V] [Abelian V]
variable {I : Type} [Finite I] {v : I} {A : Lines I C} {p : Nat.Primes}
  {U : ∀ i, Slot p ((A.L v).complex.X i)}
  {R : CochainComplex C ℤ} {c t : ℝ}
  (s : Press A v) (d : Seal (A.L v).complex U R c t)

abbrev spur := (Pair.complexFunctor _ ℤ).map s.fin
abbrev crest := (Pair.complexFunctor _ ℤ).map s.arch

abbrev boat := Arrow.mk (d.entry (spur s) (crest s))

def mast : (boat s d).left ⟶ A.plumb.G :=
  down.map (d.globals (spur s)) ≫ (air C).map s.emb

instance : Mono (mast s d) := by unfold mast; infer_instance

/-- Restricting the integral data to Betti fiber, as in `Exit.kd`. -/
def sail : boat s d ⟶ Arrow.mk A.plumb.arch :=
  Arrow.homMk (mast s d) biprod.fst (by
    change _ ≫ (air C).map A.arch = d.entry _ _ ≫ biprod.fst
    rw [d.entry_fst, mast, assoc, ← (air C).map_comp]; rfl)

variable (Y : Wedge v A)

/-- Compatibility between the compact residue condition of a seal
and the open residue condition in Y. -/
structure FitsDock (adapter : d.netC ⟶ (Y.o v).full)
    (ζ : d.MC ⟶ Y.R) : Prop where
  away q : q ≠ v → s.U q = (Y.c q).lan
  depth : d.net = (A.L v).totals (Y.c v).lan
  range : adapter ≫ (Y.o v).stable.isSub.ι = d.net_sub.ι
  residue : adapter ≫ Y.residue = d.cross ≫ ζ

variable {s d Y} {adapter : d.netC ⟶ (Y.o v).full} {ζ : d.MC ⟶ Y.R}

namespace FitsDock
variable (h : FitsDock s d Y adapter ζ)
include h

lemma ses_mast : IsSES (mast s d) Y.roll := by
  refine IsSES.of_f fun n => ses_of_ap _ _ fun x => ?_
  have pt (y : aelem s.G n) :
      (∃ z, ap ((down.map (d.globals (spur s))).f n) z = y) ↔
      ap ((A.plumb.fin v).f n) (ap (((air C).map s.emb).f n) y) ∈
        (A.L v).totals (Y.c v).lan (n+1) := by
    rw [← h.depth]
    change _ ↔ ap (((air C).map (A.fin v)).f n) _ ∈ _
    rw [← ap_comp, ← comp_f, ← (air C).map_comp]
    exact d.ap_globals ..
  rw [Y.ap_roll, mast, comp_f]
  simp only [ap_comp]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := (in_press s n x).mpr fun q he => by rw [h.away _ he]; exact hx q
    obtain ⟨z, rfl⟩ := (pt y).mpr (hx v)
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩ q
    by_cases e : q = v
    · subst q
      exact (pt _).mp ⟨_, rfl⟩
    · rw [← h.away _ e]
      exact (in_press s n _).mp ⟨_, rfl⟩ q e

abbrev pole (_ : FitsDock s d Y adapter ζ) : (boat s d).left ⟶ Y.flag.T :=
  down.map (d.localize (spur s) ≫ adapter)

abbrev bottom (_ : FitsDock s d Y adapter ζ) :
    (boat s d).right ⟶ Y.flag.B ⊞ Y.flag.R :=
  biprod.map (𝟙 _) (down.map ζ)

lemma ses : IsSES (biprod.lift (mast s d) h.pole) Y.flag.g := by
  refine Y.ses_g _ _ h.ses_mast ?_
  change mast s d ≫ (air C).map _ = down.map _ ≫ down.map _
  rw [mast, assoc, ← (air C).map_comp, ← down.map_comp, assoc, h.range, d.localize_ι,
      down.map_comp]
  rfl

lemma square : biprod.lift (mast s d) h.pole ≫ Y.flag.h = (boat s d).hom ≫ h.bottom := by
  unfold Flag.h bottom
  apply biprod.hom_ext
  · erw [assoc, biprod.map_fst, biprod.lift_fst_assoc, assoc (boat s d).hom,
       biprod.map_fst, comp_id]
    exact Arrow.w (sail s d)
  · erw [assoc, biprod.map_snd, biprod.lift_snd_assoc, assoc, biprod.map_snd]
    change down.map _ ≫ down.map _ = d.entry _ _ ≫ biprod.snd ≫ down.map ζ
    rw [← down.map_comp, assoc, h.residue, d.entry_snd_assoc, down.map_comp, down.map_comp]

def float : boat s d ⟶ Y.flag.O :=
  Arrow.homMk (Flag.tighten h.ses) (h.bottom ≫ biprod.inl) (by
    change _ ≫ biprod.lift _ _ = _
    apply biprod.hom_ext
    · rw [assoc, biprod.lift_fst, Flag.tighten_pair_assoc, h.square, assoc (boat s d).hom,
        assoc h.bottom, biprod.inl_fst, comp_id]
    · rw [assoc, biprod.lift_snd, (Flag.series h.ses).zero, assoc (boat s d).hom, assoc h.bottom,
        biprod.inl_snd, comp_zero, comp_zero])

lemma sail_eq : h.float ≫ Y.flag.enter ≫ Y.flag.forget = sail s d := by
  apply Arrow.hom_ext
  · change Flag.tighten h.ses ≫ Y.flag.pair ≫ biprod.fst = mast s d
    rw [Flag.tighten_pair_assoc, biprod.lift_fst]
  · change (h.bottom ≫ biprod.inl) ≫ biprod.map (𝟙 _) _ ≫ biprod.fst ≫ biprod.fst = biprod.fst
    rw [assoc, biprod.inl_map_assoc, id_comp, biprod.inl_fst_assoc,
      bottom, biprod.map_fst, comp_id]

lemma betti :
    biprod.inl ≫ h.float.right = Y.flag.left := by
  change biprod.inl ≫ h.bottom ≫ biprod.inl = _
  rw [bottom, biprod.inl_map_assoc, id_comp]
  rfl

variable (F : C ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit h in
private lemma pre {X' X Y Z : V} (i : X' ⟶ X) [IsIso i] {f : X ⟶ Y} {g : Y ⟶ Z}
    (k : IsSES f g) : IsSES (i ≫ f) g := by
  have := k.mono
  exact ⟨(exactPair_epi_comp_iff _).mpr k.toExactPair, inferInstance, k.epi⟩

lemma cuts (full : ∀ n, IsIso (F.map (ζ.f n))) :
    Cuts F h.float biprod.snd where
  left j := by
    change IsSES ((term F j).map (Flag.tighten h.ses))
      ((term F j).map (biprod.lift _ _ ≫ biprod.snd))
    rw [biprod.lift_snd]
    exact (Flag.series h.ses).map (term F j)
  right j := by
    have : IsIso ((term F j).map h.bottom) := by
      have : IsIso ((term F j).map (down.map ζ)) := full _
      erw [bottom, ← BinSum.std_map, BinSum.image_map]
      infer_instance
    change IsSES ((term F j).map (h.bottom ≫ biprod.inl)) _
    rw [(term F j).map_comp]
    exact pre _ ((IsSES.biprod_inl ..).map _)

end FitsDock

variable (F : C ⥤ V) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' A'' : Lines I C} {Y' : Wedge v A} {E : Wedge v A'} {Unit : Wedge v A''}
  {i : Hom Y' E} {m : Hom E Unit}
  (h : FitsDock s d Y adapter ζ)
  (full : ∀ n, IsIso (F.map (ζ.f n)))
  (σ : SES i m) (u : Mono A''.plumb.arch)
  (r : Hom Y' Y)
  (hg : r.G = 𝟙 _) (hb : r.B = 𝟙 _)
  {W : V}
  {l : W ⟶ (term F 0).obj A'.plumb.B}
  {γ : ∀ q, W ⟶ (term F 0).obj (E.head q)}
  {b : W ⟶ (term F 0).obj A.plumb.B}
  {x : W ⟶ (term F 0).obj A'.plumb.G}
  {y : ∀ q, W ⟶ (term F 0).obj (E.o q).cx}

include h full σ u r hg hb

/-- Transport of the prescribed class, including its Betti coordinate. -/
theorem anchor (f : Fits F i l γ b x y) :
    ∃ a : W ⟶ center F (boat s d),
      Relative F i.flag.D m.flag.D l (a ≫ centerMap F (sail s d)) ∧
      Seal.Mark F d (spur s) (crest s) b 0 a := by
  have eb : r.flag.B = 𝟙 _ := by
    change (air C).map r.B = 𝟙 _
    rw [hb, (air C).map_id]
  have e : r.flag.D = 𝟙 _ := by
    apply Arrow.hom_ext
    · change (air C).map r.G = 𝟙 _
      rw [hg, (air C).map_id]
    · exact eb
  have k : centerMap F r.flag.D = 𝟙 _ := by
    have t : mf (𝟙 Y'.flag.D) = 𝟙 _ := (mappingFiber.functor C).map_id _
    erw [e, centerMap, t, homologyMap_id, F.map_id]
  obtain ⟨a, ⟨c, hc, he⟩, g⟩ := Flag.carry σ.flag (Unit.mono_L u) f.matching r.flag h.float
    (h.cuts F full) (b ≫ (term F 0).map biprod.inl) (by
      erw [assoc, ← (term F 0).map_comp, h.betti, eb, id_comp])
  erw [h.sail_eq, k, comp_id] at he
  refine ⟨a, ?_, ?_⟩
  · erw [he]
    exact hc
  · rw [Seal.Mark, Seal.oar, zero_comp, add_zero]
    exact g
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge
