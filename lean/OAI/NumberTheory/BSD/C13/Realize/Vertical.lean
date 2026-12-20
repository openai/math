module

public import OAI.NumberTheory.BSD.C13.Joint.Defs
public import OAI.NumberTheory.BSD.C13.Realize.Glass
public import OAI.NumberTheory.BSD.C13.Light.Criterion
public import OAI.NumberTheory.BSD.C07.Profile.Generic
import OAI.NumberTheory.BSD.C13.Layout.Paste
import OAI.NumberTheory.BSD.Cat.Conj
import OAI.NumberTheory.BSD.C11.C.Lift.DiagLabel

noncomputable section

namespace OAI.NumberTheory.BSD.C13.Realize
open ShaFiniteness Stage Obj AC C07

variable [RFClosed] {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
  {D : Kit S X.E G (Fin d)} (J : Joint X D) (B : Box) (w : ℝ)

@[expose] public def HasGlass (c : Cost G) : Prop :=
  ∃ O : Glass c B (J.V B w),
    O.mask = J.mask B w ∧
    ∀ {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (u : Shade c B),
      (O.cut u).eval (vWidth X a 0) =
        (J.diag B w ha).fiber.hom.comap ((D.mask (.diag a)).slotKer B w u.p)

/-- Profile kernels. -/
private def pk (P : Profile G) : (J.V B w).gen.Cut :=
  ⨅ (C : Box) (h : C ≤ B) (_ : C.h < B.h),
    (J.res h w).gen.comap (J.mask C w (Masks.testSet C P)).ker

/-- On diagonal slots, this kernel reads off precisely the strict
tests defining the profile kernel of the slot. -/
private theorem pk_diag {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) (P : Profile G) :
    (pk J B w P).eval (vWidth X a 0) =
      (J.diag B w ha).fiber.hom.comap ((D.mask (.diag a)).slotKer B w P) := by
  simp only [pk, Masks.slotKer, LexMod.Cut.iInf_eval, Hom.comap_iInf,
    LexMod.Hom.comap_eval, LexMod.Hom.ker_eval]
  refine iInf_congr fun C => iInf_congr fun h => iInf_congr fun _ => ?_
  let e := (J.diag C w ha).fiber
  let U := Masks.testSet C P
  have hr :
      ((D.pkt.R (.diag a)).res h w).fiber ∘ₒ (J.diag B w ha).fiber.hom =
      e.hom ∘ₒ (J.res h w).gen.eval (vWidth X a 0) :=
    congrArg Bundle.Hom.fiber (J.diag_res h w ha).symm
  rw [← Hom.comp_comap, hr, Hom.comp_comap]
  apply congrArg
  let p := ((D.mask (.diag a)).label C w).proj U
  have ep := J.diag_mask C w ha (Masks.measurableSet_testSet C P)
  change e.hom ∘ₒ _ = p ∘ₒ e.hom at ep
  rw [show (D.mask (.diag a)).mask C w U = p.ker from (Cell.ker_proj _).symm,
    ← Hom.ker_comp, ← ep, Hom.ker_comp, Hom.ker_eq_bot.mpr e.injective]
  rfl

omit [RFClosed] in
private theorem v_pos {a : Axis → ℚ} (ha : (vSplit X d).Positive (a-0)) (i : Fin d) :
    0 < (a ∘ y X) i := by
  rw [sub_zero] at ha
  exact ha _ (by rw [vSplit_m, mem_yScope]; exact ⟨i, rfl⟩)

variable [LexLength]

private theorem blind : (J.V B w).gen.Blind (vSplit X d) :=
  LexMod.blind_of_good _ _ fun _ h => (J.good B w h).gen

variable [SplitRank]

private theorem detect {P Q : (J.V B w).gen.Cut}
    (h : ∀ (a : Fin d → ℚ), (∀ i, 0 < a i) →
      P.eval (vWidth X a 0) ≤ Q.eval (vWidth X a 0)) : P ≤ Q :=
  SplitRank.le_of_diag (blind J B w) 0 (fun _ ha => by rw [v_diag]; exact h _ (v_pos ha))

private theorem pk_rational (P : Profile G)
    (h : ∀ (a : Fin d → ℚ), (∀ i, 0 < a i) → (D.mask (.diag a)).SlotGood B P) :
    (J.V B w).Rational (pk J B w P) := by
  refine SplitRank.rational_of_diag _ (blind J B w) 0 (fun _ ha => ?_)
  rw [v_diag, pk_diag J B w (v_pos ha)]
  exact (h _ (v_pos ha) w).comap (J.diag B w (v_pos ha)).hom

/-- Endomorphisms read through a slot. -/
private def read {a : Fin d → ℚ} (ha : ∀ i, 0 < a i) :
    (J.V B w).gen.Hom (J.V B w).gen →+* (D.pkt.slot (.diag a) B w).fiber.End :=
  (J.diag B w ha).fiber.conj.toRingHom.comp {
    toFun f := f.eval (vWidth X a 0)
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
  }

private theorem read_ext {f g : (J.V B w).gen.Hom (J.V B w).gen}
    (h : ∀ (a : Fin d → ℚ) (ha : ∀ i, 0 < a i),
      read J B w ha f = read J B w ha g) : f = g := by
  have hk : ⊤ ≤ (f-g).ker := by
    refine detect J B w (fun a ha => ?_)
    have e : f.eval (vWidth X a 0) = g.eval (vWidth X a 0) :=
      (J.diag B w ha).fiber.conj.injective (h _ ha)
    rw [LexMod.Hom.ker_eval]
    change ⊤ ≤ (f.eval _ - g.eval _).ker
    simp [e]
  rw [← sub_eq_zero]
  exact LexMod.Hom.ext fun U => Hom.ext fun x =>
    Hom.mem_ker.mp (hk U (show x ∈ (⊤ : (J.V B w).gen.Cut).obj U from trivial))

private theorem diag_mask {ι : Type} [Fintype ι] (U : ι → Set (Z G))
    (hu : ∀ i, MeasurableSet (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : ⋃ i, U i = Set.univ) :
    Diag (fun i => J.mask B w (U i)) := by
  have d (a : Fin d → ℚ) (ha : ∀ i, 0 < a i) :
      Diag (fun i => read J B w ha (J.mask B w (U i))) := by
    let x := (D.mask (.diag a)).label B w
    have e i : read J B w ha (J.mask B w (U i)) = x.proj (U i) :=
      Iso.conj_eq_iff.mpr (J.diag_mask B w ha (hu i))
    simp_rw [e]
    exact x.diag_proj U hu hd (.of_forall fun z => Set.mem_iUnion.mp (by rw [hc]; trivial))
  refine Diag.of_orth ?_ ?_
  · intro i j hne
    apply read_ext J B w; intro a ha
    rw [map_mul, map_zero]
    exact (d a ha).orth hne
  · apply read_ext J B w; intro a ha
    rw [finsum_eq_sum_of_fintype, map_sum, map_one]
    exact (d a ha).sum_univ

variable [Masks.GenericAPI] {K : ℝ} (h : D.Valid K)
include h

private theorem locality {U} (hU : MeasurableSet U) (P Q : Profile G)
    (hpq : ∀ z ∈ U, P z ≤ Q z) :
    pk J B w Q ≤ (J.mask B w U).comap (pk J B w P) := by
  refine detect J B w (fun a ha => ?_)
  rw [LexMod.Hom.comap_eval, pk_diag J B w ha, pk_diag J B w ha,
    ← Hom.comp_comap, J.diag_mask B w ha hU, Hom.comp_comap]
  apply Hom.comap_mono
  rw [← Hom.gc, Label.proj, Cell.map_proj]
  have k := (h.mask (.diag a)).slot
  rw [(k.preserves_slotKer B w Q U).image_eq]
  exact k.local_slotKer B w hU hpq

public theorem vertical {c : Cost G}
    (hg : ∀ (a : Fin d → ℚ), (∀ i, 0 < a i) →
      ∀ u : Shade c B, (D.mask (.diag a)).SlotGood B u.p) :
    HasGlass J B w c := by
  refine ⟨{
    cut := fun u => ⟨pk J B w u.p,
      pk_rational J B w u.p (fun a ha => hg a ha u)⟩
    anti := ?_
    box := ?_
    zero := ?_
    mask := J.mask B w
    diag := diag_mask J B w
    locality := fun hU u v => locality J B w h hU u.p v.p
  }, rfl, fun ha u => pk_diag J B w ha u.p⟩
  · intro u v huv
    change pk J B w v.p ≤ pk J B w u.p
    refine detect J B w (fun a ha => ?_)
    rw [pk_diag J B w ha, pk_diag J B w ha]
    exact Hom.comap_mono _ ((h.mask _).slot.slotKer_anti B w huv)
  · intro u e
    apply le_bot_iff.mp
    change pk J B w u.p ≤ ⊥
    refine detect J B w (fun a ha => ?_)
    rw [pk_diag J B w ha, e, (h.mask _).slot.slotKer_box, Hom.comap_bot]
    exact (Hom.ker_eq_bot.mpr (J.diag B w ha).fiber.injective).le
  · intro u e
    apply top_le_iff.mp
    change ⊤ ≤ pk J B w u.p
    refine detect J B w (fun a ha => ?_)
    rw [pk_diag J B w ha, e, (h.mask _).slot.slotKer_zero, Hom.comap_top]
    exact le_top

end OAI.NumberTheory.BSD.C13.Realize
