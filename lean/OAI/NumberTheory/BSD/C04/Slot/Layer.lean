module

public import OAI.NumberTheory.BSD.C03.LocalStage
public import OAI.NumberTheory.BSD.C03.Place.Prefix
public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.BSD.C04.Slot.Defs

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof

variable {A : AC}

open scoped HeckeWeil.AR.DualLen
open OrderDual

variable (v : A.BarePlace) (D : ℝ)
  {B C E F : A.Bundle}

/-- Reduction in the local stage. -/
def rd (f : B ⟶ᵦ C) : v.RL D B ⟶ₒ v.RL D C :=
  (v.redL D).map f.obj

/-- Prefix in dual orientation (suffix quotient in primal). -/
def seg (B : A.Bundle) (z : ℝ) : (v.RL D B).DCut :=
  toDual (v.wrapR D B (v.ideal z (v.R D B)))

theorem rd_comp (g : C ⟶ᵦ E) (f : B ⟶ᵦ C) :
    rd v D (g ∘ᵦ f) = rd v D g ∘ₒ rd v D f :=
  (v.redL D).map_comp g.obj f.obj

theorem rd_id (B : A.Bundle) : rd v D B.id = (v.RL D B).id :=
  (v.redL D).map_id _

theorem surj_rd {f : B ⟶ᵦ C} (h : Surjective (f.red v D)) :
    Surjective (rd v D f) := h

theorem drange_comp_le (g : C ⟶ᵦ E) (f : B ⟶ᵦ C) :
    (rd v D (g ∘ᵦ f)).drange ≤ (rd v D f).drange := by
  rw [rd_comp, Hom.drange, Hom.comp_dmap]
  apply Hom.dmap_le_drange

theorem dker_le_comp (g : C ⟶ᵦ E) (f : B ⟶ᵦ C) :
    (rd v D g).dker ≤ (rd v D (g ∘ᵦ f)).dker := by
  rw [rd_comp, Hom.dker, Hom.dker, Hom.comp_dcomap]
  apply Hom.dcomap_mono _ bot_le

theorem drange_sq {f : B ⟶ᵦ C} {g : E ⟶ᵦ F} {r : B ⟶ᵦ E} {s : C ⟶ᵦ F}
    (h : g ∘ᵦ r = s ∘ᵦ f) :
    (rd v D r).dmap (rd v D g).drange ≤ (rd v D f).drange := by
  rw [Hom.drange, ← Hom.comp_dmap, ← rd_comp, h, Hom.dmap_top]
  apply drange_comp_le

section

variable {S : Stage} {X Y : S.Obj}

theorem len_drange {f : X ⟶ₒ Y} (h : Surjective f) :
    len f.drange = Y.vol :=
  (Hom.len_dmap_of_injective (Hom.injective_dapply.mpr h) ⊤).trans DCut.len_top

theorem len_dker (f : X ⟶ₒ Y) :
    len f.dker = len f.ker + (Y.vol - X.vol) := by
  have h := f.rank ⊤
  rw [Hom.map_top, top_inf_eq, Obj.len_top] at h
  rw [DCut.len_def, Hom.ofDual_dker]
  linarith

private theorem len_inf_kernel {Z W : S.Obj}
    {f : X ⟶ₒ Y} {g : Z ⟶ₒ W} {r : X ⟶ₒ Z} {s : Y ⟶ₒ W}
    (hf : Surjective f) (hg : Surjective g) (h : g ∘ₒ r = s ∘ₒ f) :
    len (g.drange ⊓ r.dker) = len s.dker := by
  rw [← Hom.dmap_dcomap, Hom.len_dmap_of_injective (Hom.injective_dapply.mpr hg),
    Hom.dker, ← Hom.comp_dcomap, h, Hom.comp_dcomap, Hom.dcomap_bot,
    Hom.dker_eq_bot.mpr (Hom.injective_dapply.mpr hf), Hom.dcomap_bot]

end

/-- Square with horizontal epis identifies intersection length with
vertical kernel length. -/
theorem len_inf_drop {f : B ⟶ᵦ C} {g : E ⟶ᵦ F} {r : B ⟶ᵦ E} {s : C ⟶ᵦ F}
    (h : g ∘ᵦ r = s ∘ᵦ f) (hf : Surjective (f.red v D)) (hg : Surjective (g.red v D))
    (hn : v.n = 1) (hr : C.rank = F.rank) :
    len ((rd v D g).drange ⊓ (rd v D r).dker) = s.drop v D := by
  have comm : rd v D g ∘ₒ rd v D r = rd v D s ∘ₒ rd v D f := by
    rw [← rd_comp, ← rd_comp, h]
  rw [len_inf_kernel (surj_rd v D hf) (surj_rd v D hg) comm,
    len_dker, v.vol_RL, v.vol_RL, hr, sub_self, add_zero]
  change len (v.wrapR _ _ (s.red v D).ker) = _
  rw [v.len_wrapR, v.ord_len, hn, div_one]
  rfl

theorem seg_mono (B : A.Bundle) : Monotone (seg v D B) :=
  fun _ _ h => (v.wrapR D B).monotone (v.ideal_anti _ h)

theorem seg_zero (B : A.Bundle) : seg v D B 0 = ⊥ := by simp [seg]

theorem seg_eq {z : ℝ} (hz : z ≤ D) (B : A.Bundle) :
    seg v D B z = (v.shorterL hz B.obj).drange :=
  congrArg (fun x => toDual (v.wrapR _ _ x)) (v.ker_shorter hz B.obj).symm

theorem seg_natural (f : B ⟶ᵦ C) (z : ℝ) :
    (rd v D f).dmap (seg v D C z) ≤ seg v D B z :=
  Hom.dmap_le_iff_le_dcomap.mpr (v.map_ideal_le z (f.red v D))

/-- Strictness under local epi. -/
theorem drange_inf_seg {f : B ⟶ᵦ C} (hf : Surjective (f.red v D)) (z : ℝ) :
    (rd v D f).drange ⊓ seg v D B z = (rd v D f).dmap (seg v D C z) := by
  rw [← Hom.dmap_dcomap]
  congr 1
  exact congrArg (fun x => toDual (v.wrapR _ _ x)) (v.map_ideal z hf)

theorem len_evalRect {f : B ⟶ᵦ C} (hf : Surjective (f.red v D)) {z : ℝ} (hz : z ≤ D) :
    len ((rd v D f).drange ⊓ seg v D B z) = max z 0 * C.rank := by
  rw [drange_inf_seg v D hf, Hom.len_dmap_of_injective
    (Hom.injective_dapply.mpr (surj_rd v D hf)), seg_eq v D hz,
    len_drange (v.shorterL_surjective hz _)]
  exact v.vol_RL z C

theorem len_kerRect {f : B ⟶ᵦ C} {z : ℝ} (hz : z ≤ D) (hf : Injective (f.red v z)) :
    len ((rd v D f).dker ⊓ seg v D C z) = max z 0 * (C.rank - B.rank) := by
  have hf' : Injective (rd v z f) := hf
  have comm : v.shorterL hz C.obj ∘ₒ rd v D f = rd v z f ∘ₒ v.shorterL hz B.obj :=
    v.shorterL_natural hz f.obj
  rw [inf_comm, seg_eq v D hz,
    len_inf_kernel (v.shorterL_surjective hz _) (v.shorterL_surjective hz _) comm,
    len_dker, Hom.ker_eq_bot.mpr hf', Cut.len_bot, zero_add, v.vol_RL, v.vol_RL, mul_sub]

/-- Primal kernel describing the rectangle. -/
theorem evalRect_eq {f : B ⟶ᵦ C} (hf : Surjective (f.red v D)) {z : ℝ} (hz : z ≤ D) :
    (rd v D f).drange ⊓ seg v D B z =
      toDual (v.wrapR D B ((f.red v z).comp (v.shorter hz _)).ker) := by
  have eq : (f.red v z).comp (v.shorter hz _) =
      (v.shorter hz _).comp (f.red v D) := (v.shorter_natural hz f.obj).symm
  rw [drange_inf_seg v D hf, seg_eq v D hz, eq]
  rfl

section

variable {z y : ℝ}

private theorem earlier_apply (hy : 0 ≤ y) {d} (hd : 0 ≤ d) (e : z = y+d)
    (f : B ⟶ᵦ C) (x) :
    f.red v z (v.earlier hy hd e B.obj x) =
      v.earlier hy hd e C.obj ((v.SH (-y)).map (f.red v d) x) :=
  DFunLike.congr_fun (v.earlier_natural hy hd e f.obj).symm x

private theorem middle (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ D)
    (f : B ⟶ᵦ C) (g : B ⟶ᵦ E) {k}
    (he : Obj.Hom.comp k (g.red v (z-y)) = f.red v (z-y))
    {x : v.R D B} (hx : x ∈ v.ideal y _) (hg : g.red v D x = 0) :
    f.red v z (v.shorter hz _ x) = 0 := by
  have hz' : v.shorter hz _ x ∈ v.ideal y _ :=
    v.map_ideal_le y (v.shorter hz _) (Obj.Hom.map_mem _ hx)
  have hgz : g.red v z (v.shorter hz _ x) = 0 := by
    have nat : g.red v z (v.shorter hz _ x) = v.shorter hz _ (g.red v D x) :=
      DFunLike.congr_fun (v.shorter_natural hz g.obj).symm x
    rw [nat, hg, map_zero]
  have hd := sub_nonneg.mpr h
  have e : z = y + (z-y) := by ring
  rw [← v.range_earlier hy hd e] at hz'
  obtain ⟨u, hu⟩ := Obj.Hom.mem_range.mp hz'
  rw [← hu, earlier_apply] at hgz ⊢
  have hgu : (v.SH (-y)).map (g.red v (z-y)) u = 0 := by
    apply v.earlier_injective hy hd e E.free
    rw [hgz, map_zero]
  rw [← he, AddFun.map_comp, Obj.Hom.comp_apply, hgu, map_zero, map_zero]

theorem evalRect_cross (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ D)
    {f : B ⟶ᵦ C} (hf : Surjective (f.red v D)) {g : B ⟶ᵦ E} {k}
    (he : Obj.Hom.comp k (g.red v (z-y)) = f.red v (z-y)) :
    (rd v D f).drange ⊓ seg v D B z ≤ (rd v D g).drange ⊔ seg v D B y := by
  rw [evalRect_eq v D hf hz]
  change (g.red v D).ker ⊓ v.ideal y _ ≤ (Obj.Hom.comp _ _).ker
  rintro x ⟨hg,hx⟩
  exact Hom.mem_ker.mpr (middle v D hy h hz f g he hx (Hom.mem_ker.mp hg))

private theorem middle_zero (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ D)
    (f : B ⟶ᵦ C) (he : f.red v (z-y) = 0)
    {x : v.R D B} (hx : x ∈ v.ideal y _) :
    f.red v z (v.shorter hz _ x) = 0 := by
  have hh : ((0 : B ⟶ᵦ C).red v D) = 0 := (v.red D).map_zero
  exact middle v D hy h hz f (0 : B ⟶ᵦ C) (k := 0) (by rw [Hom.zero_comp, he]) hx
    (by rw [hh]; rfl)

theorem evalRect_motion (hy : 0 ≤ y) (hz : z ≤ D)
    {f : B ⟶ᵦ C} (hf : Surjective (f.red v D))
    (u : E ⟶ᵦ B) (r : F ⟶ᵦ E) (hr : Injective (r.red v y))
    (he : y < z → (f ∘ᵦ (u ∘ᵦ r)).red v (z-y) = 0) :
    (rd v D u).dmap ((rd v D f).drange ⊓ seg v D B z) ≤ (rd v D r).dker ⊔ seg v D E y := by
  rcases le_or_gt z y with h|h
  · exact ((rd v D u).dmap_mono inf_le_right).trans ((seg_natural v D u z).trans
      ((seg_mono v D E h).trans le_sup_right))
  rw [evalRect_eq v D hf hz]
  change (r.red v D).range ⊓ v.ideal y _ ≤ (u.red v D).comap (Hom.ker _)
  have hyD := h.le.trans hz
  rw [← v.ker_shorter hyD]
  rintro b ⟨hb,hb'⟩
  obtain ⟨x, rfl⟩ := Hom.mem_range.mp hb
  have hx : x ∈ v.ideal y _ := by
    rw [← v.ker_shorter hyD, Hom.mem_ker]
    apply hr
    rw [map_zero]
    exact (DFunLike.congr_fun (v.shorter_natural hyD r.obj).symm x).trans (Hom.mem_ker.mp hb')
  rw [Hom.mem_comap, Hom.mem_ker, Hom.comp_apply, ← Hom.comp_apply (u.red ..),
    ← Bundle.Hom.red_comp]
  have hm := middle_zero v D hy h.le hz _ (he h) hx
  rw [Bundle.Hom.red_comp, Hom.comp_apply] at hm
  have nat : v.shorter hz _ ((u ∘ᵦ r).red v D x) = (u ∘ᵦ r).red v z (v.shorter hz _ x) :=
    DFunLike.congr_fun (v.shorter_natural hz _) x
  rwa [nat]

end

section

variable {ι : Type} [Fintype ι]

theorem drange_pi {S : Stage} {X : S.Obj} {Y : ι → S.Obj}
    (f : ∀ i, X ⟶ₒ Y i) :
    (Hom.pi f).drange = Finset.univ.sup (fun i => (f i).drange) := by
  let u := fun i => (f i).drange
  apply le_antisymm
  · change ofDual (Finset.univ.sup u) ≤ (Hom.pi f).ker
    intro x hx
    rw [Hom.mem_ker]
    funext i
    have h : ofDual (Finset.univ.sup u) ≤ (f i).ker :=
      Finset.le_sup (f := u) (Finset.mem_univ i)
    exact Hom.mem_ker.mp (h hx)
  · apply Finset.sup_le
    intro i _
    change (Hom.pi f).ker ≤ (f i).ker
    intro x hx
    exact Hom.mem_ker.mpr (congrFun (Hom.mem_ker.mp hx) i)

theorem len_join_drange {Y : ι → A.Bundle} (f : ∀ i, B ⟶ᵦ Y i)
    (h : Surjective (Hom.pi fun i => (f i).red v D)) :
    len (Finset.univ.sup (fun i => (rd v D (f i)).drange)) =
      ∑ i, max D 0 * (Y i).rank := by
  have h' : Surjective (Hom.pi fun i => rd v D (f i)) := h
  rw [← drange_pi, len_drange h', vol_pi]
  simp only [v.vol_RL]

end

end SlotProof
end OAI.NumberTheory.BSD
