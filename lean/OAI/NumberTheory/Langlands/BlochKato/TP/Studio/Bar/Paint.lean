module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lining
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DyeCast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit

/-!
# Vertical descent by generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar

open DC Function Lens

variable {R M N L : Type} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
  {f : M →ₗ[R] N} {g : N →ₗ[R] L}

private lemma vertical_sections {D : Type} [PartialOrder D]
    {F G H : Fabric R D} {a : F.A ⟶d G.A} {b : G.A ⟶d H.A}
    (v : F.Vertical G H a b) (pos : H.Pos) {d}
    (h : (F.w d).cx.Van 1) :
    H.W d ≤ (G.W d).map b.f := by
  have ex := (DC.Short.ofSES (v.ses d)).exact_H_δ 0 1 rfl
  intro z hz
  let z' := H.Wcycles d ⟨z,hz⟩
  obtain ⟨y,hy⟩ := surj_of_van ex h ((H.w d).cx.mkH 0 z')
  obtain ⟨y,rfl⟩ := DC.mkH_surjective _ _ y
  rw [Hom.H_mkH] at hy
  exact ⟨_, ((G.Wcycles d).symm y).2,
    congrArg (fun x => x.val.val) ((pos.w d).inj hy)⟩

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {t : Bar P S B} {X : Twist P S → Submodule R M} {Y : Twist P S → Submodule R N} {Z : Twist P S → Submodule R L}
variable (hx : t.Source X) (hy : t.Source Y) (hz : t.Source Z)
  {s : Score (Twist P S)} (loud : s.Loud t.bed)
  (coat : ∀ d, t.High d → Coat f g (X d) (Y d) (Z d))

local notation "F" => t.paint X s
local notation "G" => t.paint Y s
local notation "H" => t.paint Z s

include coat in
omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
lemma sat_right (d) :
    (t.sat Y d).map g ≤ t.sat Z d :=
  Submodule.map_le_iff_le_comap.mpr (sat_maps g (fun e he =>
    Submodule.map_le_iff_le_comap.mp (coat_iff.mp (coat e he)).2.le) d)

include hx hy loud coat

private lemma paint_vert
    (sur : ∀ d, ((H).w d) ≤ ((G).w d).map (Lens.map g)) :
    (F).Vertical (G) (H) (Lens.map f) (Lens.map g) := by
  refine vertical_of_coat (fun d => coat_iff.mpr ⟨?_, ?_⟩)
  · unfold paint
    dsimp only
    exact s.lift_lining (f := f) (g := g) (((dye_paint X loud).reveals hx.toSeed).ramp d)
      (((dye_paint Y loud).reveals hy.toSeed).ramp d) (fun u =>
        sat_lining hx.toSeed (fun e he => (coat_iff.mp (coat e he)).1) (d+u))
  · rw [← DC.Sub.map_space]
    congr 1
    refine le_antisymm ?_ (sur d)
    unfold paint
    dsimp only
    rw [← s.lift_map]
    exact s.lift_mono (fun _ _ => sat_right coat _)

omit hx hy coat in
include hz in
private lemma paint_sur (g : N →ₗ[R] L) (d : D)
    (sur : ∀ e, e.2 = d.2 → t.bed.Wide e → t.sat Z e ≤ (t.sat Y e).map g) :
    ((H).w d) ≤ ((G).w d).map (Lens.map g) := by
  unfold paint
  dsimp only
  rw [← s.lift_map]
  apply s.late_mono (((dye_paint Z loud).reveals hz.toSeed).ramp d)
  filter_upwards [loud.late_wide hz.ok.bed d,s.late_can] with u hw hu
  exact sur _ (by simp [(loud.cost hu).2]) hw

include hz in
lemma vertical_of_wide
    (sur : ∀ d, t.bed.Wide d → t.sat Z d ≤ (t.sat Y d).map g) :
    (F).Vertical (G) (H) (Lens.map f) (Lens.map g) :=
  paint_vert hx hy loud coat fun d => paint_sur hz loud g d (fun e _ => sur e)

lemma vertical_of_fueled {w : t.Wind} (fuel : t.Fueled Z w) :
    (F).Vertical (G) (H) (Lens.map f) (Lens.map g) := by
  apply paint_vert hx hy loud coat
  intro d
  have gen := (((dye_paint Z loud).cast fuel.toSource).start fuel).generated d
  apply gen
  intro e ne ed
  have su := paint_sur (Y := Y) fuel.toSource loud g e (fun v ve hv => by
    have high : t.High v := ⟨fun r => by rw [ve]; exact ne r, fuel.ok.pay_none hv⟩
    rw [fuel.sat_eq high, hy.sat_eq high]
    exact (coat_iff.mp (coat v high)).2.ge)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := su hz
  exact ⟨y,(G).mono ed hy,rfl⟩

lemma wide_of_fueled {w : t.Wind} (fuel : t.Fueled Z w)
    (al : (F).Alit t.bed) {d} (wd : t.bed.Wide d) :
    t.sat Z d ≤ (t.sat Y d).map g := by
  have dy := dye_paint Y loud
  have dz := dye_paint Z loud
  have k := vertical_sections (vertical_of_fueled hx hy loud coat fuel) dz.pos
    (al.wide wd 1 (by decide))
  rw [(dz.reveals fuel.toSeed).W,(dy.reveals hy.toSeed).W] at k
  intro z hz
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := k ⟨z,hz,rfl⟩
  exact ⟨y,hy,eta_inj R L ((map_eta g y).symm.trans e)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar
