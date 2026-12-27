module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Reciprocity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Artin

/-!
# A range lemma and the forward direction for finite characters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin

open CFT Common Filter Topology Function

variable {K : Type} [Field K] [NumberField K] [Places K]

variable {G H : Type} [Group G] [TopologicalSpace G] [CommGroup H]

def Small (f : G →* H) := IsOpen (f.ker : Set G)

lemma Small.comp [IsTopologicalGroup G] {H' : Type} [CommGroup H'] {f : G →* H}
    (hf : Small f) (g : H →* H') : Small (g.comp f) :=
  Subgroup.isOpen_mono (by intro x hx; simp [show f x = 1 from hx]) hf

lemma Small.continuous [TopologicalSpace H] [IsTopologicalGroup H]
    [IsTopologicalGroup G] {f : G →* H} (hf : Small f) : Continuous f := by
  apply continuous_of_continuousAt_one _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [hf.mem_nhds f.ker.one_mem] with x hx
  exact (map_one f).trans (show f x = 1 from hx).symm

/-- Weak matching of characters. -/
structure Weak (θ : GalAbs K →* H) (A : Classes K →* H) : Prop where
  g : Small θ
  c : Small A
  tail : ∀ᶠ v : FPlace K in cofinite,
    ∀ x, A (lip (.finite v) x) = θ v.arithFrob ^ DVR.ord v x

variable {θ : GalAbs K →* H} {A : Classes K →* H}

lemma Weak.range (h : Weak θ A) : θ.range = A.range := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    let p := QuotientGroup.mk' A.range
    apply (QuotientGroup.eq_one_iff _).mp
    change Additive.ofMul (p (θ σ)) = 0
    refine QModZ.eq_zero (fun χ => ?_)
    let d : H ⧸ A.range →* QZ := AddMonoidHom.toMultiplicative χ
    let m : GChar K := ⟨_, h.g.comp (d.comp p)⟩
    refine m.frob_detect ?_ σ
    filter_upwards [h.tail] with v hv
    have e := hv (DVR.π v)
    rw [DVR.ord_pi, zpow_one] at e
    have z : p (θ v.arithFrob) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, e⟩
    change d (p (θ _)) = 1
    rw [z, map_one]
  · have e : θ.range.comap A = ⊤ := by
      refine top_of_tail _ (Subgroup.isOpen_mono ?_ h.c) (Place.eventually_cofinite_iff.mpr ?_)
      · intro x hx
        rw [Subgroup.mem_comap, show A x = 1 from hx]
        exact Subgroup.one_mem _
      · filter_upwards [h.tail] with v hv x
        rw [Subgroup.mem_comap, hv]
        exact θ.range.zpow_mem ⟨_, rfl⟩ _
    rintro _ ⟨x, rfl⟩
    exact show x ∈ θ.range.comap A by rw [e]; trivial

/-- Uniqueness on the Galois side (for ℚ/ℤ). -/
lemma Weak.unique {a b : GalAbs K →* QZ} {A} (ha : Weak a A) (hb : Weak b A) : a = b := by
  have s : Small (a / b) := Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) (by
    rintro σ ⟨(ha : a σ = 1), (hb : b σ = 1)⟩
    simp [ha, hb]) (ha.g.inter hb.g)
  let m : GChar K := ⟨_, s⟩
  ext σ
  apply div_eq_one.mp (m.frob_detect ?_ σ)
  filter_upwards [ha.tail, hb.tail] with v f g
  have eq := (f (DVR.π v)).symm.trans (g _)
  rw [DVR.ord_pi, zpow_one, zpow_one] at eq
  exact div_eq_one.mpr eq

structure ExactMatch (θ : GalAbs K →* QZ) (A : Classes K →* QZ) : Prop
  extends Weak θ A where
  linked : Linked θ (A.comp q)

lemma forward (θ : GalAbs K →* QZ) (h : Small θ) : ∃ A, ExactMatch θ A := by
  obtain ⟨b⟩ := exists_artinLift θ h
  let m : GChar K := ⟨θ, h⟩
  have norm v x : x ∈ m.N v → b.loc v x = 1 := (b.norm v x).mpr
  have s v : Small (b.loc v) := Subgroup.isOpen_mono (fun x => norm v x) (m.N_open v)
  obtain ⟨A, _, prod, loc⟩ := assemble b.loc (fun v => (s v).continuous)
    (m.N_tail.mono fun v hv x hx => norm v x (hv hx)) b.prod
  refine ⟨A, ⟨h, Subgroup.isOpen_mono ?_ m.classNorm_open, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have e v := norm v _ (hx v)
    exact (prod x).trans (by simp [e])
  · filter_upwards [m.tail] with v hv x using
      (loc _ _).trans (b.frob v hv _ _ (DVR.mod v x))
  · constructor
    · intro v
      simp only [Calm, MonoidHom.comp_apply, loc]
      exact b.unram v
    · exact fun v hv x m hx => (loc _ _).trans (b.frob v hv x m hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Artin
