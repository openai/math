module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Modular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

/-!
## Book: modular-family atlas

Axiomatic presentation of a complex manifold covered by the modular
family charts, in flat coordinates and with complex coordinate rule.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

abbrev flat (t : ℕ) := Room (Plane t)

/-- A holomorphic atlas for the modular family with full level-D marking
and t ordered points. Coordinates are meaningful only on positive height. -/
structure Book (D t : ℕ) {X : Type} [TopologicalSpace X] (B : Scene X) where
  ch : Label D → Plane t → X
  iso (M : Label D) (x : HolPlane t) (hx : 0 < x.1.im) :
    ∃ g, (Salon (HolPlane t)).LocalIso B (ch M ∘ ofHol) g x
  onto (q : X) : ∃ M x, 0 < x.1.im ∧ ch M x = q
  switch (γ : Mob) (M : Label D) (x : Plane t) (hx : 0 < x.1.im) :
    ch (tag γ M) (move γ x) = ch M x
  periodic (M : Label D) (n : FCoord t ℤ) (x : Plane t) (hx : 0 < x.1.im) :
    ch M (addL n x) = ch M x
  trans {M N : Label D} {x y : Plane t} (hx : 0 < x.1.im) (hy : 0 < y.1.im)
      (he : ch M x = ch N y) :
    ∃ γ n, N = tag γ M ∧ y = move γ (addL n x)

variable {D t : ℕ} {x : Plane t}

lemma near_high (hx : 0 < x.1.im) : ∀ᶠ y in 𝓝 x, 0 < y.1.im :=
  (Complex.continuous_im.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hx)

lemma toHol_iso (hx : 0 < x.1.im) :
    (flat t).LocalIso (Room (HolPlane t)) toHol ofHol x := by
  have hi : ∀ᶠ y in 𝓝 (toHol x), 0 < y.1.im :=
    (Complex.continuous_im.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hx)
  exact {
    left := (near_high hx).mono fun _ h => ofHol_toHol h
    right := hi.mono fun _ h => toHol_ofHol h
    smooth := Stage.smooth_room_iff.mpr toHol_smooth x
    smooth_inv := Stage.smoothAt_room_iff.mpr (hi.mono fun _ h => ofHol_smooth h)
  }

lemma move_smoothAt (γ : Mob) (hx : 0 < x.1.im) :
    (flat t).SmoothAt (flat t) (move γ) x :=
  Stage.smoothAt_room_iff.mpr ((near_high hx).mono fun _ h => move_smooth γ h)

lemma move_iso (γ : Mob) (hx : 0 < x.1.im) :
    (flat t).LocalIso (flat t) (move γ) (move γ⁻¹) x where
  left := (near_high hx).mono fun _ h => by simp [← move_mul _ _ h]
  right := (near_high (move_pos γ hx)).mono fun _ h => by simp [← move_mul _ _ h]
  smooth := move_smoothAt _ hx
  smooth_inv := move_smoothAt _ (move_pos γ hx)

lemma addLTranslate (n : FCoord t ℤ) :
    addL n = fun x => x + (0, latt n) :=
  funext fun _ => Prod.ext (add_zero _).symm rfl

lemma addL_smoothAt (n : FCoord t ℤ) (x : Plane t) :
    (flat t).SmoothAt (flat t) (addL n) x :=
  Stage.smooth_room_iff.mpr (addL_smooth n) x

lemma D_addL (n : FCoord t ℤ) (x : Plane t) :
    (flat t).D (flat t) (addL n) x = (LinearMap.id : Plane t →ₗ[ℝ] Plane t) := by
  rw [addLTranslate]
  exact Stage.D_translate _ _

lemma finrank_plane (t : ℕ) : finrank ℝ (Plane t) = 2 * (t+1) := by
  simp [Plane, Fiber, FCoord, finrank_prod]
  omega

namespace Book

variable {X : Type} [TopologicalSpace X] {B : Scene X} (b : Book D t B)
variable {M N : Label D} {y : Plane t}

lemma local_ch (M) (x : Plane t) (hx : 0 < x.1.im) :
    ∃ g, (flat t).LocalIso B.toStage (b.ch M) g x := by
  obtain ⟨g, hg⟩ := b.iso M (toHol x) hx
  refine ⟨_, ((toHol_iso hx).trans hg.toLocalIso).congr ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [near_high hx] with y hy using congrArg (b.ch M) (ofHol_toHol hy)

lemma smoothAt (M) (hx : 0 < x.1.im) : (flat t).SmoothAt B.toStage (b.ch M) x :=
  (b.local_ch M x hx).choose_spec.smooth

lemma map_nhds (M) (hx : 0 < x.1.im) : map (b.ch M) (𝓝 x) = 𝓝 (b.ch M x) :=
  (b.local_ch M x hx).choose_spec.homeo.map_nhds_eq

include b in
lemma dim (q : X) : B.dim q = 2 * (t+1) := by
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  rw [← (b.local_ch M x hx).choose_spec.dim_eq]
  exact finrank_plane _

include b in
lemma cdim (q : X) : B.cdim q = t + 1 := by
  have h := b.dim q
  rw [← B.two_cdim] at h
  omega

lemma through (γ : Mob) (n : FCoord t ℤ) (hx : 0 < x.1.im) :
    b.ch (tag γ M) (move γ (addL n x)) = b.ch M x :=
  (b.switch γ M (addL n x) hx).trans (b.periodic _ _ _ hx)

lemma trans' (hx : 0 < x.1.im) (hy : 0 < y.1.im) (he : b.ch M x = b.ch N y) :
    ∃ γ n, N = tag γ M ∧ y = addL n (move γ x) := by
  obtain ⟨γ,n,rfl,rfl⟩ := b.trans hx hy he
  exact ⟨_,_,rfl,move_addL ..⟩

lemma fiber_eq (hD : 4 ≤ D) {z : ℂ} (hz : 0 < z.im) {v v' : Fiber t} :
    b.ch M (z,v) = b.ch M (z,v') ↔ ∃ n, v' = v + latt n := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨γ,n,eM,ex⟩ := b.trans hz hz h
    obtain rfl : γ = 1 := Sector.free hD hz (congrArg Prod.fst ex.symm) eM.symm
    rw [move_one] at ex
    exact ⟨n, congrArg Prod.snd ex⟩
  · rintro ⟨n,rfl⟩
    exact (b.periodic M n (z,v) hz).symm

lemma cover (q : X) :
    ∃ M x, x.1 ∈ Sector.narrow ∧ x.2 ∈ closedBall 0 1 ∧ b.ch M x = q := by
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  obtain ⟨γ,hγ⟩ := Sector.cover hx
  obtain ⟨n,hn⟩ := Screen.covered (move γ x).2
  exact ⟨_, addL n (move γ x), hγ, hn,
    (b.periodic _ _ _ (move_pos γ hx)).trans (b.switch γ M x hx)⟩

lemma compact_hull [NeZero D] {S : Set X}
    (h : ∀ M, ∀ᶠ z in comap Complex.im atTop, ∀ v, b.ch M (z,v) ∉ S) :
    ∃ K : Set X, IsCompact K ∧ S ⊆ K := by
  choose H hH using fun M => eventually_atTop.1 (eventually_comap.1 (h M))
  let box : Label D → Set (Plane t) := fun M =>
    (Sector.narrow ∩ {z|z.im ≤ H M}) ×ˢ closedBall 0 1
  refine ⟨⋃ M, b.ch M '' box M, isCompact_iUnion ?_, fun q hq => ?_⟩
  · intro M
    refine ((Sector.compact Sector.narrow_closed Sector.sub (H M)).prod
      (isCompact_closedBall _ _)).image_of_continuousOn ?_
    intro x hx
    exact (b.smoothAt M (Sector.pos (Sector.sub hx.1.1))).continuousAt.continuousWithinAt
  · obtain ⟨M,x,h1,h2,rfl⟩ := b.cover q
    refine mem_iUnion.mpr ⟨M,x,⟨⟨h1,?_⟩,h2⟩,rfl⟩
    exact le_of_not_gt fun e => hH M _ e.le x.1 rfl x.2 hq

lemma compact [NeZero D] (S : Set X) (hS : IsClosed S)
    (h : ∀ M, ∀ᶠ z in comap Complex.im atTop, ∀ v, b.ch M (z,v) ∉ S) :
    IsCompact S := by
  obtain ⟨_,hk,hk'⟩ := b.compact_hull h
  exact hk.of_isClosed_subset hS hk'

lemma height {S : Set X} (h : IsCompact S) :
    ∃ H, ∀ M x, 0 < x.1.im → b.ch M x ∈ S → x.1.im ≤ H := by
  let R (q : X) (H : ℝ) :=
    ∀ M x, 0 < x.1.im → b.ch M x = q → x.1.im ≤ H
  have loc (q : X) : ∀ᶠ p in (𝓝 q) ×ˢ (atTop : Filter ℝ), R p.1 p.2 := by
    obtain ⟨M,x,hx,rfl⟩ := b.onto q
    let H := max x.1.im x.1.im⁻¹ + 1
    have ci := (Complex.continuous_im.comp continuous_fst).continuousAt (x := x)
    have near : ∀ᶠ q in 𝓝 (b.ch M x), R q H := by
      rw [← b.map_nhds M hx, eventually_map]
      have hh : ∀ᶠ y in 𝓝 x, max y.1.im y.1.im⁻¹ < H :=
        (ci.max (ci.inv₀ hx.ne')).eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [near_high hx, hh] with y hy his N z hz e
      obtain ⟨γ, n, _, rfl⟩ := b.trans hy hz e.symm
      exact le_trans (Sector.height hy γ) his.le
    filter_upwards [tendsto_fst.eventually near, tendsto_snd.eventually (eventually_ge_atTop H)]
      with p hp hle M x hx e using (hp M x hx e).trans hle
  have key : ∀ᶠ p in (𝓝ˢ S) ×ˢ atTop, R p.1 p.2 :=
    h.mem_nhdsSet_prod_of_forall (fun q _ => loc q)
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp key
  obtain ⟨H,hH⟩ := Filter.nonempty_of_mem hV
  exact ⟨H, fun M x hx hs =>
    @h (_,H) ⟨subset_of_mem_nhdsSet hU hs,hH⟩ M x hx rfl⟩

lemma avoids {S : Set X} (h : IsCompact S) (M) :
    ∀ᶠ z in comap Complex.im atTop, ∀ v, b.ch M (z,v) ∉ S := by
  obtain ⟨H,hH⟩ := b.height h
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max 0 H))] with z hz v hv
  exact (hH M (z,v) (max_lt_iff.mp hz |>.1) hv).not_gt (max_lt_iff.mp hz |>.2)

lemma exists_fn {Y : Type*} (f : Label D → Plane t → Y)
    (switch : ∀ γ M x, 0 < x.1.im → f (tag γ M) (move γ x) = f M x)
    (periodic : ∀ M n x, 0 < x.1.im → f M (addL n x) = f M x) :
    ∃ g : X → Y, ∀ M x, 0 < x.1.im → g (b.ch M x) = f M x := by
  have well (q : X) : ∃ y, ∀ M x, 0 < x.1.im → b.ch M x = q → y = f M x := by
    obtain ⟨M,x,hx,rfl⟩ := b.onto q
    refine ⟨f M x, fun N z hz e => ?_⟩
    obtain ⟨γ,n,rfl,rfl⟩ := b.trans hx hz e.symm
    exact ((switch γ M (addL n x) hx).trans (periodic _ _ _ hx)).symm
  choose g hg using well
  exact ⟨g, fun M x hx => hg _ M x hx rfl⟩

lemma fn_ext {Y : Type*} {f g : X → Y}
    (h : ∀ M x, 0 < x.1.im → f (b.ch M x) = g (b.ch M x)) : f = g := by
  funext q
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  exact h M x hx

lemma smooth_iff {Y : Type} [TopologicalSpace Y] {P : Stage Y} {f : X → Y} :
    B.Smooth P f ↔ ∀ M x, 0 < x.1.im → (flat t).SmoothAt P (f ∘ b.ch M) x := by
  refine ⟨fun h M x hx => (b.smoothAt M hx).trans (h _), fun h q => ?_⟩
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  exact (b.local_ch M x hx).choose_spec.smoothAt_iff.mpr (h M x hx)

lemma hol_onto (q : X) : ∃ M x, 0 < x.1.im ∧ b.ch M (ofHol x) = q := by
  obtain ⟨M,x,hx,rfl⟩ := b.onto q
  exact ⟨M,toHol x,hx,congrArg (b.ch M) (ofHol_toHol hx)⟩

lemma hol_iff {Y : Type} [TopologicalSpace Y] {P : Scene Y} {f : X → Y} :
    B.Hol P f ↔ ∀ M x, 0 < x.1.im →
      (Salon (HolPlane t)).HolAt P (f ∘ b.ch M ∘ ofHol) x := by
  refine ⟨fun h M x hx => (b.iso M x hx).choose_spec.hol.trans (h _), fun h q => ?_⟩
  obtain ⟨M,x,hx,rfl⟩ := b.hol_onto q
  exact (b.iso M x hx).choose_spec.holAt_iff.mpr (h M x hx)

end Book

end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
