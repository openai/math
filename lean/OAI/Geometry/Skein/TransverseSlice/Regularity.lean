import OAI.Geometry.Skein.FramedFamily.FramedPoints

/-!
Restriction to regular height slices relates transversality of a framed curve to the velocity of a
local parametrization.
-/

namespace OAI.Geometry.Skein.TransverseSlice

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter _root_.Topology
open Function hiding support
open Skein TangleCategory FramedFamily

abbrev Cylinder (Y : OpenManifold 2) : OpenManifold 3 := Y.prod R

variable {k : ℕ} {P : OpenManifold k} (Y : OpenManifold 2)

/-- Read a wire at a height, on the horizontal tangent. -/
abbrev sliceBack (w : Frame (Cylinder Y)) (t : ℝ) : Frame Y :=
  pullFrame Y (fun y => (y, t)) w

def Regular (w : Frame (Cylinder Y)) (x : Y.X × ℝ) : Prop :=
  x ∈ support w → Surjective (sliceBack Y w x.2 x.1)

/-- Nearby punctured wire points are regular and off this height. -/
def LocallyFiniteSlice (w : Frame (Cylinder Y)) (x : Y.X × ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, y ≠ x → y ∈ support w → y.2 ≠ x.2 ∧ Regular Y w y

variable {Y} {w w' : Frame (Cylinder Y)} {x : Y.X × ℝ} {s : Set P.X}
  {v : P.X → Frame (Cylinder Y)} {p : P.X} {τ : Y.X × ℝ → ℝ}

lemma Regular.congr (h : Regular Y w x) (e : w x = w' x) :
    Regular Y w' x := by
  unfold Regular sliceBack at *
  change w' x ≠ 0 → _
  erw [← pullFrame_mono (B := Cylinder Y) (b := w) (b' := w') (f := fun y : Y.X => (y, x.2))
      (x := x.1) e, ← e]
  exact h

lemma LocallyFiniteSlice.congr (h : LocallyFiniteSlice Y w x) (e : w =ᶠ[𝓝 x] w') :
    LocallyFiniteSlice Y w' x := by
  filter_upwards [h, e] with y hy e ne hw'
  have hw : w y ≠ 0 := e.symm ▸ show w' y ≠ 0 from hw'
  exact ⟨(hy ne hw).1, (hy ne hw).2.congr e⟩

lemma Regular.off (h : x ∉ support w) : Regular Y w x :=
  fun hx => (h hx).elim

lemma Regular.supp_iff (h : Regular Y w x) :
    x.1 ∈ support (sliceBack Y w x.2) ↔ x ∈ support w :=
  ⟨fun hn e => hn (pullFrame_mono (b' := 0) e), fun hs => surjective_nonzero (h hs)⟩

lemma Regular.regularFrame_slice (h : Regular Y w x) (n : RegularFrameAt (Cylinder Y) w x) :
    RegularFrameAt Y (sliceBack Y w x.2) x.1 :=
  n.pull (smoothAt_id.pair (smoothAt_const _)) h

lemma sliceBack_apply (w : Frame (Cylinder Y)) (t : ℝ) (y : Y.X) (z : ModelSpace Y) :
    sliceBack Y w t y z = w (y, t) (z, (0 : ℝ)) := by
  have e := (smoothAt_id (A := Y) (x := y)).d_pair (smoothAt_const (B := R) t)
  rw [d_id, d_const] at e
  unfold sliceBack
  erw [pullFrame_eq, e]
  rfl

lemma sliceBack_surj_iff :
    Surjective (sliceBack Y w x.2 x.1) ↔
    Surjective ((w x).prod (derivAt (Cylinder Y) R Prod.snd x)) := by
  rw [d_snd]
  constructor
  · rintro h ⟨z, u⟩
    obtain ⟨a, ha⟩ := h (z - w x (0, u))
    rw [sliceBack_apply] at ha
    refine ⟨((a, (0 : ℝ)) : ModelSpace (Cylinder Y)) + (0, u), Prod.ext ?_ ?_⟩
    · exact (map_add (w x) _ _).trans (eq_sub_iff_add_eq.mp ha)
    · exact zero_add u
  · intro h z
    obtain ⟨⟨a, u⟩, e⟩ := h (z, 0)
    obtain rfl : u = 0 := congrArg Prod.snd e
    exact ⟨a, (sliceBack_apply ..).trans (congrArg Prod.fst e)⟩

lemma pair_surj (h : Surjective (w x)) (L : ModelSpace (Cylinder Y) →L[ℝ] ℝ) {u}
    (hu : w x u = 0) (hL : L u ≠ 0) :
    Surjective ((w x).prod L) := by
  rintro ⟨z, t⟩
  obtain ⟨a, rfl⟩ := h z
  let r := (t - L a) / L u
  refine ⟨a + r • u, Prod.ext ?_ ?_⟩
  · change w x _ = _
    rw [map_add, map_smul, hu, smul_zero, add_zero]
  · change L _ = t
    rw [map_add, map_smul, smul_eq_mul]
    rw [show r * L u = _ from div_mul_cancel₀ _ hL, add_sub_cancel]

private abbrev triple := (TangleCategory.Euclidean 2).prod R

private lemma pair_smoothAt {f}
    (cut : DefinesFamilyAt P (Cylinder Y) s v f (p, x)) (hp : p ∈ s) (hx : x ∈ support (v p))
    (ht : SmoothAt (Cylinder Y) R τ x) :
    Surjective ((v p x).prod (derivAt (Cylinder Y) R τ x)) ↔
    LocalDiffeoAt (Cylinder Y) triple (fun y => (f (p, y), τ y)) x := by
  erw [← (cut.jet hp hx).2, ← cut.1.slice.d_pair ht]
  exact ⟨fun h => (cut.1.slice.pair ht).localDiffeoAt_surjective h rfl, fun h => h.bij.2⟩

lemma Regular.near (h : Regular Y (v p) x) (n : RegularFamilyAt P (Cylinder Y) s v (p, x))
    (hp : p ∈ s) :
    ∀ᶠ z in fiberNhds s (p, x), Regular Y (v z.1) z.2 := by
  by_cases hx : x ∈ support (v p)
  · obtain ⟨f, c⟩ := n
    have near := localDiffeoAt_slice_near (c.1.pair smoothAt_snd.snd)
      ((pair_smoothAt c hp hx smoothAt_snd).mp (sliceBack_surj_iff.mp (h hx)))
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [near, c.near] with z h c hp hx
    exact sliceBack_surj_iff.mpr ((pair_smoothAt c hp hx smoothAt_snd).mpr h)
  exact (n.off hp hx).mono fun _ => Regular.off

lemma Regular.around (h : Regular Y w x) (n : RegularFrameAt (Cylinder Y) w x) :
    ∀ᶠ y in 𝓝 x, Regular Y w y :=
  let hf : RegularFamilyAt R (Cylinder Y) univ (fun _ => w) ((0 : ℝ), x) := n.family
  (tends_slice (mem_univ _)).eventually (h.near hf trivial)

lemma Regular.finite (h : Regular Y w x) (n : RegularFrameAt (Cylinder Y) w x) :
    LocallyFiniteSlice Y w x := by
  by_cases hx : x ∈ support w
  · have e := (h.regularFrame_slice n).isolated (h.supp_iff.mpr hx)
    filter_upwards [h.around n, continuous_fst.continuousAt.eventually e] with y h i ne hy
    refine ⟨fun eq => ne (Prod.ext (i ?_) eq), h⟩
    rw [← eq]
    exact h.supp_iff.mpr hy
  exact (n.off hx).mono fun _ h _ hy => (h hy).elim

private lemma finite_in {Z : Type} [TopologicalSpace Z] {K S : Set Z} (c : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ≠ x → y ∉ S) :
    (K ∩ S).Finite := by
  obtain ⟨t,_,u⟩ := c.elim_nhds_subcover (fun x => {y | y ≠ x → y ∉ S}) h
  refine t.finite_toSet.subset ?_
  rintro y ⟨hy, hs⟩
  obtain ⟨x, hx, hn⟩ := mem_iUnion₂.mp (u hy)
  exact (show y = x from not_not.mp fun ne => hn ne hs).symm ▸ hx

lemma finite_critical {K : Set (Y.X × ℝ)} (c : IsCompact K)
    (h : ∀ x ∈ K, LocallyFiniteSlice Y w x) :
    (K ∩ {x | ¬ Regular Y w x}).Finite :=
  finite_in c fun x hx => (show ∀ᶠ _ in _, _ from h x hx).mono
    fun _ e ne hn => hn (fun hy => (e ne hy).2 hy)

lemma finite_supp {K : Set Y.X} (c : IsCompact K) (t : ℝ)
    (h : ∀ y ∈ K, LocallyFiniteSlice Y w (y, t)) :
    (K ∩ {y | (y,t) ∈ support w}).Finite :=
  finite_in c fun x hx =>
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (h x hx)).mono
      fun _ e ne hy => (e (fun q => ne (congrArg Prod.fst q)) hy).1 rfl

/-! Parameterized curves tracing wire germs. -/

variable {c : ℝ → Y.X × ℝ} {t : ℝ}

structure LocalParametrization (Y : OpenManifold 2) (w : Frame (Cylinder Y)) (c : ℝ → Y.X × ℝ)
    (t : ℝ) :
    Prop where
  smooth : SmoothAt R (Cylinder Y) c t
  in_supp : ∀ᶠ u in 𝓝 t, c u ∈ support w
  full {p : Y.X × ℝ → Prop} : (∀ᶠ u in 𝓝 t, p (c u)) → ∀ᶠ x in 𝓝 (c t), x ∈ support w → p x

lemma LocalParametrization.post (h : LocalParametrization Y w c t) {g : Y.X × ℝ → Y.X × ℝ}
    (m : LocalDiffeoAt (Cylinder Y) (Cylinder Y) g (c t)) (e : pullFrame (Cylinder Y)
        (B := Cylinder Y) g w' =ᶠ[𝓝 (c t)] w) :
    LocalParametrization Y w' (g ∘ c) t := by
  refine ⟨m.smoothAt.comp h.smooth, ?_, fun {p} hp => m.lift ?_⟩
  · filter_upwards [h.smooth.continuous.eventually m.near, h.smooth.continuous.eventually e,
        h.in_supp]
    exact fun _ m e h => (m.same e).mp h
  filter_upwards [m.near, e, h.full (p := p ∘ g) hp]
  exact fun _ m e hz hg => hz ((m.same e).mpr hg)

lemma regular_of_velocity (n : RegularFrameAt (Cylinder Y) w (c t))
    (hc : SmoothAt R (Cylinder Y) c t) (sits : ∀ᶠ u in 𝓝 t, c u ∈ support w)
    (ne : deriv (Prod.snd ∘ c) t ≠ 0) :
    Regular Y w (c t) := by
  intro hw
  rw [sliceBack_surj_iff]
  apply pair_surj (u := derivAt R (Cylinder Y) c t (1 : ℝ)) (n.surjective hw)
  · obtain ⟨f, hf, test⟩ := n
    have e : f ∘ c =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hc.continuous.eventually test, sits] with _ h hs using h.1.mpr hs
    erw [← (test.self_of_nhds.2 hw).2]
    exact DFunLike.congr_fun (((hf.d_comp hc).symm.trans (d_congr e)).trans (d_const _)) (1 : ℝ)
  · have nz : derivAt R R (Prod.snd ∘ c) t (1 : ℝ) ≠ 0 := by
      erw [d_self]; exact ne
    rw [smoothAt_snd.d_comp hc] at nz
    exact nz

lemma LocalParametrization.finite (h : LocalParametrization Y w c t)
    (n : RegularFrameAt (Cylinder Y) w (c t))
    (iso : ∀ᶠ u in 𝓝 t, u ≠ t → (c u).2 ≠ (c t).2 ∧ deriv (Prod.snd ∘ c) u ≠ 0) :
    LocallyFiniteSlice Y w (c t) := by
  suffices hz : ∀ᶠ x in 𝓝 (c t), x ∈ support w → x ≠ c t → x.2 ≠ (c t).2 ∧ Regular Y w x from
    hz.mono fun _ a b c => a c b

  apply h.full
  filter_upwards [iso, h.smooth.near, h.in_supp.eventually_nhds,
      h.smooth.continuous.eventually n.near]
    with _ i hc sits n ne
  obtain ⟨a, b⟩ := i (fun e => ne (congrArg c e))
  exact ⟨a, regular_of_velocity n hc sits b⟩

lemma support_chart (n : RegularFamilyAt P (Cylinder Y) s v (p, x)) (hp : p ∈ s)
    (hx : x ∈ support (v p))
    (ht : SmoothAt (Cylinder Y) R τ x)
    (pair : Surjective ((v p x).prod (derivAt (Cylinder Y) R τ x))) :
    ∃ g : P.X × ℝ → Y.X × ℝ,
      SmoothAt (P.prod R) (Cylinder Y) g (p, τ x) ∧
      (∀ᶠ u in 𝓝 (p, τ x), τ (g u) = u.2) ∧
      (∀ᶠ z in 𝓝 (p, x), z.1 ∈ s → z.2 ∈ support (v z.1) →
        g (z.1,τ z.2) = z.2 ∧ LocalParametrization Y (v z.1) (fun a => g (z.1,a)) (τ z.2)) := by
  obtain ⟨f, cut⟩ := n
  let F := fun z : P.X × (Y.X × ℝ) => (f z, τ z.2)
  have H : LocalDiffeoAt (P.prod (Cylinder Y)) (P.prod triple) («over» F) (p, x) :=
    (cut.1.pair (ht.comp (A := P.prod (Cylinder Y)) (B := Cylinder Y) (x := (p, x)) (f := Prod.snd) smoothAt_snd)).localDiffeoAt_over
      ((pair_smoothAt cut hp hx ht).mp pair)
  let i := fun u : P.X × ℝ => (u.1, (0 : Skein.Euclidean 2), u.2)
  have hi : SmoothAt (P.prod R) (P.prod triple) i (p, τ x) :=
    smoothAt_fst.pair ((smoothAt_const _).pair smoothAt_snd)
  have eq : i (p, τ x) = «over» F (p, x) :=
    Prod.ext rfl (Prod.ext ((cut.test hp).mpr hx).symm rfl)
  let g := fun u => (H.inv (i u)).2
  have hg : SmoothAt (P.prod R) (Cylinder Y) g (p, τ x) :=
    (SmoothAt.comp (by rw [eq]; exact H.localDiffeoAt_inv.smoothAt) hi).snd
  have left : ∀ᶠ z in 𝓝 (p, x), z.1 ∈ s → z.2 ∈ support (v z.1) → g (z.1, τ z.2) = z.2 := by
    filter_upwards [H.left, cut.near] with z l c hs hz
    have e : i (z.1, τ z.2) = «over» F z :=
      Prod.ext rfl (Prod.ext ((c.test hs).mpr hz).symm rfl)
    exact congrArg Prod.snd ((congrArg H.inv e).trans l)
  have right : ∀ᶠ u in 𝓝 (p, τ x), τ (g u) = u.2 ∧ (u.1 ∈ s → g u ∈ support (v u.1)) := by
    have t := hi.continuous.tendsto
    rw [eq] at t
    filter_upwards [t.eventually H.right, t.eventually (H.tendsto_inv.eventually cut.near)]
      with u r c
    refine ⟨congrArg (Prod.snd ∘ Prod.snd) r, ?_⟩
    rw [← show (H.inv (i u)).1 = u.1 from congrArg Prod.fst r]
    exact fun hs => (c.test hs).mp (congrArg (Prod.fst ∘ Prod.snd) r)

  refine ⟨g, hg, right.mono fun _ => And.left, ?_⟩
  have t : Tendsto (fun z => (z.1, τ z.2)) (𝓝 (p, x)) (𝓝 (p, τ x)) :=
    continuous_fst.continuousAt.prodMk_nhds (ht.continuous.tendsto.comp continuous_snd.continuousAt)
  filter_upwards [left, left.eventually_nhds, t.eventually hg.near,
      t.eventually right.eventually_nhds,
    continuous_snd.continuousAt.eventually ht.near] with z e L h r ht hs hz
  specialize e hs hz
  have a (q : ℝ) : Tendsto (Prod.mk z.1) (𝓝 q) (𝓝 (z.1, q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨e, h.slice, ((a _).eventually r).mono (fun _ hw => hw.2 hs), fun {p} hp => ?_⟩
  rw [e]
  filter_upwards [ht.continuous.eventually hp,
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually L]
    with y hy l hw
  exact (congrArg p (l hs hw)).mp hy

/-! Vertical isotopy maps. -/

structure Shear (Y : OpenManifold 2) where
  run : (Cylinder Y).X → Y.X × ℝ
  bij : Bijective run
  smoothAt (x : (Cylinder Y).X) : LocalDiffeoAt (Cylinder Y) (Cylinder Y) run x
  base (x : (Cylinder Y).X) : (run x).1 = x.1
  mono (y : Y.X) : StrictMono (fun t : ℝ => (run (y, t)).2)

namespace Shear

def identity (Y : OpenManifold 2) : Shear Y :=
  ⟨id, bijective_id, fun _ => localDiffeoAt_id, fun _ => rfl, fun _ => strictMono_id⟩

lemma ext {f g : Shear Y} (h : f.run = g.run) : f = g := by
  cases f; cases g; cases h; rfl

variable (f : Shear Y)

private abbrev perm := Equiv.ofBijective _ f.bij

def rev : (Cylinder Y).X → Y.X × ℝ := f.perm.symm

lemma left (x : (Cylinder Y).X) : f.rev (f.run x) = x := f.perm.symm_apply_apply x

lemma right (x : (Cylinder Y).X) : f.run (f.rev x) = x := f.perm.apply_symm_apply x

lemma smoothAt_rev (x : (Cylinder Y).X) : LocalDiffeoAt (Cylinder Y) (Cylinder Y) f.rev x :=
  f.bij.2.forall.mpr (fun y => (f.smoothAt y).of_left (Eventually.of_forall f.left)) x

lemma base_rev (x : (Cylinder Y).X) : (f.rev x).1 = x.1 :=
  (f.base _).symm.trans (congrArg Prod.fst (f.right _))

def push (w : Frame (Cylinder Y)) : Frame (Cylinder Y) :=
  pullFrame (Cylinder Y) f.rev w

lemma back_push (w : Frame (Cylinder Y)) :
    pullFrame (Cylinder Y) f.run (f.push w) = w :=
  funext fun x => ((f.smoothAt x).pullFrame_inverse (Eventually.of_forall f.left)).mpr rfl

lemma supp_push : f.run x ∈ support (f.push w) ↔ x ∈ support w :=
  ((f.smoothAt x).same (congrFun (f.back_push w) x)).symm

lemma regularFrame_push (n : RegularFrameAt (Cylinder Y) w x) :
    RegularFrameAt (Cylinder Y) (f.push w) (f.run x) :=
  (f.smoothAt x).regular_of_pullback (by rwa [back_push])

lemma localParametrization_push (h : LocalParametrization Y w c t) :
    LocalParametrization Y (f.push w) (f.run ∘ c) t :=
  h.post (f.smoothAt _) (by rw [back_push])

lemma push_fix (hx : f.run x = x) (e : derivAt (Cylinder Y) (Cylinder Y) f.run x = .id ℝ _)
    (w : Frame (Cylinder Y)) :
    f.push w x = w x := by
  have h := congrFun (f.back_push w) x
  rw [pullFrame_eq, hx, e] at h
  exact h

lemma rev_identity : (identity Y).rev = id :=
  funext fun x => (identity Y).left x

lemma push_identity (w : Frame (Cylinder Y)) : (identity Y).push w = w :=
  (identity Y).back_push w |> fun h => ((pullFrame_id _).symm.trans h)

variable {F : P.X → Shear Y}

lemma smoothOn_rev (hp : p ∈ s)
    (h : SmoothGermWithin (P.prod (Cylinder Y)) (Cylinder Y) (fun z => (F z.1).run z.2)
        (Prod.fst ⁻¹' s) (p, x)) :
    SmoothGermWithin (P.prod (Cylinder Y)) (Cylinder Y) (fun z => (F z.1).rev z.2)
      (Prod.fst ⁻¹' s) (p, (F p).run x) :=
  (FiberwiseDiffeoAt.of_left (g := fun z => (F z.1).rev z.2)
      (show FiberwiseDiffeoAt P _ _ _ _ _ from ⟨hp, h, (F p).smoothAt x⟩)
    (Eventually.of_forall fun z => Prod.ext rfl ((F z.1).left z.2))).smoothGermWithin

end Shear

/-- Properties of an isotopy through vertical diffeomorphisms. -/
structure ShearIsotopy (P : OpenManifold k) (Y : OpenManifold 2)
    (U : Set (P.X × (Y.X × ℝ))) (ε : ℝ) (F : (P.X × ℝ) → Shear Y) : Prop where
  smooth (z : _) : SmoothAt ((P.prod R).prod (Cylinder Y)) (Cylinder Y) (fun z => (F z.1).run z.2) z
  start (p : P.X) : F (p, 0) = Shear.identity Y
  fix {p : P.X} {t : ℝ} {x : Y.X × ℝ} : (p, x) ∉ U → (F (p, t)).run x = x
  deriv_eq_id {p : P.X} {t : ℝ} {x : Y.X × ℝ} : (p, x) ∉ U → derivAt (Cylinder Y) (Cylinder Y) (F (p, t)).run x = .id ℝ _
  displacementBound (z : P.X × ℝ) (x : Y.X × ℝ) : |((F z).run x).2 - x.2| < ε

/-- A wind blows a given family into finite-slicing position. -/
def LocallyFiniteAfterShear (P : OpenManifold k) (Y : OpenManifold 2) (U : Set (P.X × (Y.X × ℝ)))
    (F : (P.X × ℝ) → Shear Y)
    (s : Set P.X) (v : P.X → Frame (Cylinder Y)) : Prop :=
  ∀ ⦃p t x⦄, p ∈ s → t ≠ 0 → RegularFamilyAt P (Cylinder Y) s v (p, x) →
    ((p, x) ∉ U → Regular Y (v p) x) →
    LocallyFiniteSlice Y ((F (p, t)).push (v p)) ((F (p, t)).run x)

variable {ε : ℝ} {U : Set (P.X × (Y.X × ℝ))} {F : (P.X × ℝ) → Shear Y}

lemma ShearIsotopy.push_fix (h : ShearIsotopy P Y U ε F) (t : ℝ) (off : (p, x) ∉ U)
    (w : Frame (Cylinder Y)) :
    (F (p, t)).push w x = w x :=
  (F (p, t)).push_fix (h.fix off) (h.deriv_eq_id off) w

lemma ShearIsotopy.smooth_rev (h : ShearIsotopy P Y U ε F) (z) :
    SmoothAt ((P.prod R).prod (Cylinder Y)) (Cylinder Y) (fun z => (F z.1).rev z.2) z := by
  obtain ⟨p, x⟩ := z
  obtain ⟨x, rfl⟩ := (F p).bij.2 x
  exact (Shear.smoothOn_rev (mem_univ p) (h.smooth (p, x)).smoothGermWithin).smoothAt univ_mem

lemma ShearIsotopy.finite_off (h : ShearIsotopy P Y U ε F) (t : ℝ) (off : (p, x) ∉ U)
    (n : RegularFrameAt (Cylinder Y) w x) (r : Regular Y w x) :
    LocallyFiniteSlice Y ((F (p, t)).push w) ((F (p, t)).run x) := by
  refine Regular.finite ?_ ((F (p, t)).regularFrame_push n)
  rw [h.fix off]
  exact r.congr (h.push_fix t off w).symm

variable {Z : OpenManifold 2} {g : Z.X → Y.X} {j : ℝ → ℝ} {z : Z.X × ℝ}

lemma sliceBack_map (hg : SmoothAt Z Y g z.1) (hj : SmoothAt R R j z.2) (w : Frame (Cylinder Y)) :
    sliceBack Z (pullFrame (Cylinder Z) (B := Cylinder Y) (Prod.map g j) w) z.2 z.1 =
      pullFrame Z g (sliceBack Y w (j z.2)) z.1 := by
  have m : SmoothAt (Cylinder Z) (Cylinder Y) (Prod.map g j) z :=
    (hg.comp (A := Cylinder Z) (B := Z) smoothAt_fst).pair
      (hj.comp (A := Cylinder Z) (B := R) smoothAt_snd)
  exact ((smoothAt_id.pair (smoothAt_const _)).pullFrame_comp m w).trans
    (hg.pullFrame_comp (smoothAt_id.pair (smoothAt_const (B := R) (j z.2))) w).symm

lemma Regular.sliceSurj (h : Regular Y w (Prod.map g j z)) (hs : Prod.map g j z ∈ support w)
    (hg : LocalDiffeoAt Z Y g z.1) (hj : SmoothAt R R j z.2) :
    Surjective (sliceBack Z (pullFrame (Cylinder Z) (B := Cylinder Y) (Prod.map g j) w) z.2
        z.1) := by
  rw [sliceBack_map hg.smoothAt hj]
  exact (h hs).comp hg.bij.2

lemma Regular.map (h : Regular Y w (Prod.map g j z))
    (hg : LocalDiffeoAt Z Y g z.1) (hj : SmoothAt R R j z.2) :
    Regular Z (pullFrame (Cylinder Z) (B := Cylinder Y) (Prod.map g j) w) z :=
  fun hz => h.sliceSurj (fun e => hz (pullFrame_mono (b' := 0) e)) hg hj

lemma Regular.map_surj (h : Regular Y w (Prod.map g j z)) (hs : Prod.map g j z ∈ support w)
    (hg : LocalDiffeoAt Z Y g z.1) (hj : SmoothAt R R j z.2) :
    Surjective (pullFrame (Cylinder Z) (B := Cylinder Y) (Prod.map g j) w z) :=
  Surjective.of_comp (h.sliceSurj hs hg hj)

abbrev productFrame (Y : OpenManifold 2) (w : Frame Y) :=
  pullFrame (Cylinder Y) Prod.fst w

lemma sliceBack_productFrame (w : Frame Y) (t : ℝ) :
    sliceBack Y (productFrame Y w) t = w :=
  funext fun _ =>
    ((smoothAt_id.pair (smoothAt_const (B := R) t)).pullFrame_comp smoothAt_fst w).trans
      (congrFun (pullFrame_id w) _)

lemma productFrame_supp (w : Frame Y) (x : Y.X × ℝ) :
    x ∈ support (productFrame Y w) ↔ x.1 ∈ support w :=
  not_congr (cancel_d (A := Cylinder Y) (b := w) (b' := 0) (f := Prod.fst) (x := x) (by
    erw [d_fst]
    exact fun u => ⟨(u, 0), rfl⟩))

lemma Regular.productFrame_of_regularFrame {a : Frame Y} (n : RegularFrameAt Y a x.1) :
    Regular Y (productFrame Y a) x := by
  intro hx
  rw [sliceBack_productFrame]
  exact n.surjective ((productFrame_supp ..).mp hx)

lemma Regular.eq_productFrame (n : RegularFrameAt (Cylinder Y) w x) {a : Frame Y}
    (e : w x = productFrame Y a x) :
    Regular Y w x := by
  refine Regular.congr ?_ e.symm
  intro hx
  have sur := n.surjective (fun hz => hx (e.symm.trans hz))
  rw [e] at sur
  rw [sliceBack_productFrame]
  exact Surjective.of_comp sur

lemma productFrame_back {f : (Cylinder Y).X → (Cylinder Y).X}
    (h : SmoothAt (Cylinder Y) (Cylinder Y) f x)
    (hf : ∀ᶠ y in 𝓝 x, (f y).1 = y.1) (w : Frame Y) :
    pullFrame (Cylinder Y) f (productFrame Y w) x = productFrame Y w x :=
  (h.pullFrame_comp smoothAt_fst w).trans (pullFrame_germ w hf)

end

end OAI.Geometry.Skein.TransverseSlice
