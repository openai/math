module

public import OAI.NumberTheory.BSD.C04.Slot.Defs
public import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.Strict

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

variable {B D B' D' : A.Bundle}

abbrev Q (f : B ⟶ᵦ D) := f.obj.range.quot

section

variable (f : B ⟶ᵦ D)

theorem rank_eq (hf : Bijective f.fiber) : B.rank = D.rank :=
  (Hom.rk_eq_src.mpr hf.injective).symm.trans (Hom.rk_eq_tgt.mpr hf.surjective)

theorem vol_Q (hf : Bijective f.fiber) : (Q f).vol = 0 := by
  rw [Q, Cut.vol_quot, sub_eq_zero, D.vol_obj, ← Hom.rk]
  rw [← f.rk_fiber, Hom.rk_eq_tgt.mpr hf.surjective]
  rfl

theorem degree_Q (hf : Bijective f.fiber) :
    A.degree (Q f) = D.mass - B.mass := by
  rw [Q, A.degree_quot, A.dlen_range (f.injective_iff.mp hf.injective)]
  rfl

variable (v : A.BarePlace)

theorem drop_eq_degree (hf : Bijective f.fiber) (t : ℝ) :
    f.drop v t = A.degree ((v.red t).obj (Q f)) := by
  have h : f.obj.RExact f.obj.range.proj := ⟨f.obj.range.ker_proj.symm, Cut.proj_surjective _⟩
  let g := (v.red t).map f.obj.range.proj
  have k : (f.red v t).RExact g := AddFun.map_rexact h
  have e : (f.red v t).range = g.ker := k.exact
  have a := A.dlen_range_add_ker (f.red v t)
  have b := A.dlen_range_add_ker g
  rw [e, v.degree_R, rank_eq f hf] at a
  rw [Hom.range_eq_top.mpr k.surjective, A.dlen_top, v.degree_R] at b
  unfold Bundle.Hom.drop
  linarith

theorem drop_defect (hf : Bijective f.fiber) (t : ℝ) :
    f.drop v t = D.mass - B.mass - A.dlen (v.ideal t (Q f)) := by
  rw [drop_eq_degree f v hf, ← degree_Q f hf]; exact A.degree_quot _

theorem drop_mono
    (hf : Bijective f.fiber) : Monotone (f.drop v) := by
  intro s t h
  rw [drop_defect f v hf, drop_defect f v hf]
  exact sub_le_sub_left (A.dlen_mono (vol_Q f hf) (v.ideal_anti _ h)) _

theorem drop_le
    (hf : Bijective f.fiber) (t : ℝ) :
    f.drop v t ≤ D.mass - B.mass := by
  rw [drop_defect f v hf]
  exact sub_le_self _ (A.dlen_nonneg (by rw [v.len_ideal, vol_Q f hf]))

theorem drop_eq_killed (hf : Bijective f.fiber) (t : ℝ) :
    f.drop v t = D.mass - B.mass ↔ v.Killed t (Q f) := by
  rw [drop_defect f v hf, sub_eq_self]
  exact A.dlen_zero_iff (by rw [v.len_ideal, vol_Q f hf])

theorem drop_eq_iff
    (hf : Bijective f.fiber) (t : ℝ) :
    f.drop v t = D.mass - B.mass ↔ v.ideal t D.obj ≤ f.obj.range := by
  rw [drop_eq_killed f v hf, BarePlace.Killed, Q,
    ← v.map_ideal t f.obj.range.proj_surjective,
    ← le_bot_iff, Hom.map_le]
  change v.ideal t D.obj ≤ f.obj.range.proj.ker ↔ _
  rw [Cut.ker_proj]

theorem red_zero_iff
    (t : ℝ) :
    f.red v t = 0 ↔ f.obj.range ≤ v.ideal t D.obj := by
  constructor
  · rintro h _ hx
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hx
    rw [← v.proj_eq_zero]
    change f.red v t (v.proj t B.obj x) = 0
    rw [h]
    rfl
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := v.proj_surjective _ _ x
    exact (v.proj_eq_zero _).mpr (h (Hom.mem_range.mpr ⟨x,rfl⟩))

theorem sharp_of_drop
    (hf : Bijective f.fiber) {t : ℝ}
    (ht : f.drop v t = D.mass - B.mass) :
    f.Sharp v := by
  refine ⟨hf, tendsto_nhds_of_eventually_eq ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact (drop_le f v hf s).antisymm (ht ▸ drop_mono f v hf hs)


theorem depth_iff
    (hf : Bijective f.fiber) (lo hi : ℝ) :
    f.Depth v lo hi ↔
      0 ≤ hi ∧ v.ideal hi D.obj ≤ f.obj.range ∧ f.obj.range ≤ v.ideal lo D.obj := by
  rw [← drop_eq_iff f v hf, ← red_zero_iff]
  exact ⟨fun h => ⟨h.hi_nonneg,h.drop_hi,h.lo_zero⟩, fun h =>
    ⟨sharp_of_drop f v hf h.2.1,h.1,h.2.2,h.2.1⟩⟩

theorem depth_of_drop (hf : Bijective f.fiber) {lo hi : ℝ}
    (hhi : 0 ≤ hi) (hl : f.red v lo = 0)
    (he : f.drop v hi = D.mass - B.mass) : f.Depth v lo hi :=
  ⟨sharp_of_drop f v hf he,hhi,hl,he⟩

theorem mass_lower (hf : Bijective f.fiber) {lo : ℝ}
    (hl : f.red v lo = 0) :
    v.n * max lo 0 * B.rank ≤ D.mass - B.mass := by
  convert drop_le f v hf lo using 1
  rw [Bundle.Hom.drop, hl, Hom.ker_zero, A.dlen_top, v.degree_R]

end
variable {v : A.BarePlace} {f : B ⟶ᵦ D} {lo hi : ℝ}
section
variable (hf : f.Depth v lo hi)
include hf

theorem red_zero
    {t : ℝ} (ht : t ≤ lo) : f.red v t = 0 := by
  rw [red_zero_iff]
  exact ((red_zero_iff _ _ _).mp hf.lo_zero).trans (v.ideal_anti _ ht)

theorem drop_eq
    {t : ℝ} (ht : hi ≤ t) : f.drop v t = D.mass - B.mass :=
  (drop_le f v hf.bijective t).antisymm
    (hf.drop_hi ▸ drop_mono f v hf.bijective ht)

theorem widen
    {l u : ℝ} (hl : l ≤ lo) (hu : hi ≤ u) : f.Depth v l u :=
  depth_of_drop _ _ hf.bijective (hf.hi_nonneg.trans hu) (red_zero hf hl) (drop_eq hf hu)

theorem bounds :
    D.mass - B.mass ∈ Set.Icc
      (v.n * max lo 0 * B.rank)
      (v.n * hi * B.rank) := by
  refine ⟨mass_lower _ _ hf.bijective hf.lo_zero, ?_⟩
  rw [← hf.drop_hi]
  exact (A.dlen_le_degree (by rw [v.len_R, v.vol_R])).trans
    (by rw [v.degree_R, max_eq_left hf.hi_nonneg])

end

def Vanishes (v : A.BarePlace) (X : A.C.Obj) :=
  Tendsto (fun t => A.dlen (v.ideal t X)) atTop (𝓝 0)

theorem sharp_iff (hf : Bijective f.fiber) :
    f.Sharp v ↔ Vanishes v (Q f) := by
  constructor
  · intro h
    have h' := h.tendsto.const_sub (D.mass - B.mass)
    simpa only [Vanishes, drop_defect f v hf, sub_sub_cancel, sub_self] using h'
  · intro h
    refine ⟨hf,?_⟩
    simpa only [← drop_defect f v hf, sub_zero] using
      Tendsto.const_sub (D.mass - B.mass) h

namespace Vanishes
variable {X Y : A.C.Obj}

theorem of_injective (h : Vanishes v Y) (hx : X.vol = 0) (hy : Y.vol = 0)
    (i : X ⟶ₒ Y) (hi : Injective i) :
    Vanishes v X := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => A.dlen_nonneg (by rw [v.len_ideal, hx]))
  intro t
  dsimp
  rw [← A.dlen_map_of_injective hi]
  exact A.dlen_mono hy (v.map_ideal_le t i)

theorem of_surjective (h : Vanishes v X) (hx : X.vol = 0) (hy : Y.vol = 0)
    (j : X ⟶ₒ Y) (hj : Surjective j) :
    Vanishes v Y := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => A.dlen_nonneg (by rw [v.len_ideal, hy]))
  intro t
  dsimp
  rw [← v.map_ideal t hj]
  exact A.dlen_map_le_of_torsion j (by rw [v.len_ideal, hx])

/-- Local away from v ⇒ v-divisible; combined with vanishing ⇒ zero. -/
theorem disjoint (h : Vanishes v X) {w : A.BarePlace}
    (hc : v.coprime w) (hw : w.IsLocal X) :
    Subsingleton X := by
  apply A.subsingleton_of_degree hw.vol
  apply ge_of_tendsto (show Tendsto _ _ _ from h)
  filter_upwards with t
  have := hc.disjoint _ (v.isLocal_red t X)
    (hw.of_surjective _ (v.proj_surjective t X))
  have e := A.degree_zero this
  change A.degree (v.ideal t X).quot = 0 at e
  rw [A.degree_quot] at e
  exact (sub_eq_zero.mp e).le

end Vanishes

section

variable (hf : f.Sharp v)
include hf

theorem red_other
    {w : A.BarePlace} (hc : v.coprime w) (t : ℝ) :
    Bijective (f.red w t) := by
  have hz : f.drop w t = 0 := by
    rw [drop_eq_degree f w hf.bijective]
    apply A.degree_zero
    have hy := (sharp_iff hf.bijective).mp hf
    apply (hy.of_surjective (vol_Q f hf.bijective) (w.vol_red _ _) _
      (w.proj_surjective t _)).disjoint hc (w.isLocal_red _ _)
  have hi : Injective (f.red w t) :=
    Hom.ker_eq_bot.mp (A.bot_of_dlen (w.len_R _) hz.le)
  exact ⟨hi,A.surjective_of_degree hi (by rw [w.vol_R,w.vol_R])
    (by rw [w.degree_R,w.degree_R, rank_eq f hf.bijective])⟩

theorem bijective_of_sharp
    {w : A.BarePlace} (hw : f.Sharp w) (hc : v.coprime w) :
    Bijective f.obj := by
  apply f.bijective_obj hf.bijective
  rw [← sub_nonpos]
  apply le_of_tendsto hw.tendsto
  filter_upwards with t
  rw [Bundle.Hom.drop, Hom.ker_eq_bot.mpr (red_other hf hc t).injective, A.dlen_bot]

end

section

variable {g : B' ⟶ᵦ D'} {i : B' ⟶ᵦ B} {j : D' ⟶ᵦ D}

private theorem map_range (sq : f ∘ᵦ i = j ∘ᵦ g) :
    j.obj.map g.obj.range ≤ f.obj.range := by
  rw [← Hom.range_comp, ← Bundle.Hom.comp_obj, ← sq, Bundle.Hom.comp_obj,
    Hom.range_comp]
  exact Hom.map_le_range _ _

theorem Qinject (hf : Bijective f.fiber) (hg : Bijective g.fiber)
    (hi : i.IsStrict) (hj : Injective j.obj) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    ∃ k : Q g ⟶ₒ Q f, Injective k := by
  have e : f.fiber.map i.fiber.range = j.fiber.range := by
    rw [← Hom.range_comp, ← Bundle.Hom.comp_fiber, sq, Bundle.Hom.comp_fiber,
      Hom.range_comp, Hom.range_eq_top.mpr hg.surjective, Hom.map_top]
  have hi' : f.obj.comap j.obj.range ≤ i.obj.range := by
    rw [← hi.sat_range, B.le_sat_iff i.good_range, f.generic_comap,
      j.generic_range, ← e, Hom.comap_map_of_injective hf.injective]
  refine ⟨j.obj.quotMap _ _ (map_range sq), ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x,rfl⟩ := g.obj.range.proj_surjective x
  rw [Hom.quotMap_proj, Cut.proj_eq_zero, Hom.mem_range] at hx
  obtain ⟨y,hy⟩ := hx
  have hz : y ∈ f.obj.comap j.obj.range :=
    Hom.mem_comap.mpr (Hom.mem_range.mpr ⟨x,hy.symm⟩)
  obtain ⟨b,rfl⟩ := Hom.mem_range.mp (hi' hz)
  refine (Cut.proj_eq_zero _ _).mpr (Hom.mem_range.mpr ⟨b,hj ?_⟩)
  change (j ∘ᵦ g).obj b = _
  rw [← sq]; exact hy

theorem sharp_sub' (hf : f.Sharp v) (hg : Bijective g.fiber)
    (hi : i.IsStrict) (hj : Injective j.obj) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    g.Sharp v := by
  obtain ⟨k,hk⟩ := Qinject hf.bijective hg hi hj sq
  exact (sharp_iff hg).mpr (((sharp_iff hf.bijective).mp hf).of_injective
    (vol_Q _ hg) (vol_Q _ hf.bijective) _ hk)

theorem zero_sub (t : ℝ) (hz : f.red v t = 0)
    (hj : Injective j.obj) (hjs : j.IsStrict) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    g.red v t = 0 := by
  ext x
  apply v.red_injective_of_strict t hjs hj
  change ((j.red v t).comp (g.red v t)) x = j.red v t 0
  rw [← Bundle.Hom.red_sq v t sq, hz, map_zero]; rfl

theorem Qsurj (hj : Surjective j.obj) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    ∃ k : Q g ⟶ₒ Q f, Surjective k := by
  refine ⟨j.obj.quotMap _ _ (map_range sq), fun x => ?_⟩
  obtain ⟨x,rfl⟩ := f.obj.range.proj_surjective x
  obtain ⟨x,rfl⟩ := hj x
  exact ⟨g.obj.range.proj x,rfl⟩

theorem sharp_quot' (hg : g.Sharp v) (hf : Bijective f.fiber)
    (hj : Surjective j.obj) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    f.Sharp v := by
  obtain ⟨k,hk⟩ := Qsurj hj sq
  exact (sharp_iff hf).mpr (((sharp_iff hg.bijective).mp hg).of_surjective
    (vol_Q _ hg.bijective) (vol_Q _ hf) _ hk)

theorem zero_quot (t : ℝ) (hz : g.red v t = 0)
    (hi : Surjective i.obj) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    f.red v t = 0 := by
  ext x
  obtain ⟨x,rfl⟩ := (v.red t).map_surjective hi x
  change ((f.red v t).comp (i.red v t)) x = 0
  rw [Bundle.Hom.red_sq v t sq, hz]
  exact map_zero (j.red v t)

end
section
variable (hf : f.Sharp v)
include hf

theorem sharp_sub
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B' ⟶ᵦ B} {j : D' ⟶ᵦ D}
    (_ : Injective i.obj) (his : i.IsStrict) (hj : Injective j.obj) (_ : j.IsStrict)
    (hg : Bijective g.fiber) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    g.Sharp v :=
  sharp_sub' hf hg his hj sq

theorem sharp_quot
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B ⟶ᵦ B'} {j : D ⟶ᵦ D'}
    (_ : Surjective i.obj) (hj : Surjective j.obj)
    (hg : Bijective g.fiber) (sq : g ∘ᵦ i = j ∘ᵦ f) :
    g.Sharp v :=
  sharp_quot' hf hg hj sq

theorem of_factor
    {E : A.Bundle} {i : B ⟶ᵦ E} {j : E ⟶ᵦ D}
    (hi : Bijective i.fiber) (hs : j ∘ᵦ i = f) :
    i.Sharp v ∧ j.Sharp v := by
  have he : Bijective (j ∘ᵦ i).fiber := hs ▸ hf.bijective
  have hj : Bijective j.fiber := (hi.of_comp_iff j.fiber).mp he
  refine ⟨sharp_sub' hf hi (Bundle.Hom.id_isStrict B) (j.injective_iff.mp hj.injective) ?_,
    sharp_quot' (j := D.id) (i := i) hf hj surjective_id ?_⟩ <;> simp [hs]

end

section
variable (hf : f.Depth v lo hi)
include hf

theorem depth_sub
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B' ⟶ᵦ B} {j : D' ⟶ᵦ D}
    (_ : Injective i.obj) (his : i.IsStrict) (hj : Injective j.obj) (hjs : j.IsStrict)
    (hg : Bijective g.fiber) (sq : f ∘ᵦ i = j ∘ᵦ g) :
    g.Depth v lo hi := by
  obtain ⟨k,hk⟩ := Qinject hf.bijective hg his hj sq
  apply depth_of_drop _ _ hg hf.hi_nonneg (zero_sub _ hf.lo_zero hj hjs sq)
  rw [drop_eq_killed g v hg]
  exact ((drop_eq_killed _ _ hf.bijective _).mp hf.drop_hi).of_injective k hk

theorem depth_quot
    {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B ⟶ᵦ B'} {j : D ⟶ᵦ D'}
    (hi' : Surjective i.obj) (hj : Surjective j.obj)
    (hg : Bijective g.fiber) (sq : g ∘ᵦ i = j ∘ᵦ f) :
    g.Depth v lo hi := by
  obtain ⟨k,hk⟩ := Qsurj hj sq
  apply depth_of_drop _ _ hg hf.hi_nonneg (zero_quot _ hf.lo_zero hi' sq)
  rw [drop_eq_killed g v hg]
  exact ((drop_eq_killed _ _ hf.bijective _).mp hf.drop_hi).of_surjective k hk

end

end SlotProof
end OAI.NumberTheory.BSD
