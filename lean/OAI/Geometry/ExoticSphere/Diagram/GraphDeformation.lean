import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.ExoticSphere.Diagram.StrandTemplates

/-!
A deformation supported inside a cube moves two strand graphs while keeping their exterior
separated.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

abbrev PairPlan := Bool → ℝ → Skein.Euclidean 2

abbrev follows (f : PairPlan) (z : Solid) : Prop :=
  ∃ b, normalCoords z = f b (axisCoord z)

abbrev safe (v : Skein.Euclidean 2) := ∀ i, |v i| < 1

def blend (t : ℝ) (u v : Skein.Euclidean 2) := (1-t) • u + t • v

lemma safe_blend {t : ℝ} (r : t ∈ seg) {u v} (a : safe u) (b : safe v) :
    safe (blend t u v) := fun i =>
  abs_lt.mpr (convex_Ioo (-1 : ℝ) 1 (abs_lt.mp (a i)) (abs_lt.mp (b i))
    (sub_nonneg.mpr r.2) r.1 (sub_add_cancel _ _))

structure GraphDeformation (f g : PairPlan) : Prop where
  dom_f (b) (x : ℝ) : |x| ≤ 1 → SmoothAt R (TangleCategory.Euclidean 2) (f b) x
  dom_g (b) (x : ℝ) : |x| ≤ 1 → SmoothAt R (TangleCategory.Euclidean 2) (g b) x
  safe_f (b x) : |x| ≤ 1 → safe (f b x)
  safe_g (b x) : |x| ≤ 1 → safe (g b x)
  agree (b x) : |x| ≤ 1 → 1/2 ≤ |x| → f b x = g b x
  inj (t x) : t ∈ seg → |x| ≤ 1 →
    Injective (fun b => blend t (f b x) (g b x))

variable {M : OpenManifold 3} {o : Orientation.Field M}

abbrev OrientedCubeChart (o : Orientation.Field M) := RegionEmbedding spaceOrientation cube.block o

lemma coord_bound (v : Skein.Euclidean 2) (i) : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i

lemma barrel_cube : barrel ⊆ cube.block :=
  fun _ m => ⟨⟨abs_le.mp m.1, abs_le.mp ((coord_bound _ 0).trans m.2)⟩,
    abs_le.mp ((coord_bound _ 1).trans m.2)⟩

lemma axle_le {p} (m : p ∈ cube.block) : |axisCoord p| ≤ 1 := abs_le.mpr m.1.1

def OrientedCubeChart.cylinderChart (c : OrientedCubeChart o) : Chart o :=
  ⟨c.f, fun _ m => c.positive _ (barrel_cube m), c.inj.mono barrel_cube⟩

lemma OrientedCubeChart.localDiffeomorph (c : OrientedCubeChart o) {p} (m : p ∈ cube.block) :
    LocalDiffeoAt ambientSpace M c.f p :=
  (c.positive _ m).regular

structure SupportedInCube (c : OrientedCubeChart o) (a : Ribbon M) (S : Solid → Prop) : Prop where
  support_iff (p) : p ∈ cube.block → (c.f p ∈ a.s ↔ S p)
  up (p) : p ∈ cube.block → c.f p ∈ a.s → a.v (c.f p) = derivAt ambientSpace M c.f p Diagram.vertical

lemma SupportedInCube.supportInChart {c : OrientedCubeChart o} {a S} (h : SupportedInCube c a S) :
    SupportInChart 1 c.cylinderChart a S :=
  ⟨fun _ m => h.support_iff _ (barrel_cube m), fun _ m _ => h.up _ (barrel_cube m)⟩

abbrev centralSlab := {p ∈ cube.block | |axisCoord p| ≤ 1/2}

abbrev Change (c : OrientedCubeChart o) (a b : Ribbon M) := EqOn a.v b.v (c.f '' centralSlab)ᶜ

namespace GraphDeformation
variable {c : OrientedCubeChart o} {f g : PairPlan}

def closest (f : PairPlan) (p : Solid) : Bool :=
  if ‖normalCoords p - f false (axisCoord p)‖ < ‖normalCoords p -
    f true (axisCoord p)‖ then false else true

def slide (f g : PairPlan) (b : Bool) (t : ℝ) (p : Solid) :=
  axialPoint (axisCoord p) (normalCoords p + t • (g b (axisCoord p) - f b (axisCoord p)))

open Classical in
def isotopy (c : OrientedCubeChart o) (f g : PairPlan) (t : ℝ) (y : M.X) :=
  if m : y ∈ c.area then c.f (slide f g (closest f (Classical.choose m)) t
    (Classical.choose m)) else y

lemma read (t : ℝ) {p} (m : p ∈ cube.block) :
    isotopy c f g t (c.f p) = c.f (slide f g (closest f p) t p) := by
  have i : c.f p ∈ c.area := ⟨_, m, rfl⟩
  rw [isotopy, dite_eq_left i, c.inj (Classical.choose_spec i).1 m (Classical.choose_spec i).2]

lemma off (t : ℝ) {y} (n : y ∉ c.area) : isotopy c f g t y = y := dite_eq_right n

lemma deformation_zero : isotopy c f g 0 = id := by
  funext y
  by_cases n : y ∈ c.area
  · obtain ⟨p, m, rfl⟩ := n
    rw [read 0 m, slide, zero_smul, add_zero]
    rfl
  exact off 0 n

variable (h : GraphDeformation f g)

include h
lemma smoothAt_pair (b t p) (m : |axisCoord p| ≤ 1) :
    SmoothAt (R.prod ambientSpace) ambientSpace (uncurry (slide f g b)) (t, p) :=
  let a := smoothAt_snd (A := R) (B := ambientSpace) (z := (t, p))
  smoothAt_axialPoint (a.comp_smoothMap (smoothAt_axisCoord _))
    ((a.comp_smoothMap (smoothAt_normalCoords _)).add
      (smoothAt_fst.smul ((a.comp_smoothMap (smoothAt_axisCoord _)).comp_smoothMap ((h.dom_g b _ m).sub (h.dom_f b _ m)))))

lemma smoothAt_slide (b t p) (m : |axisCoord p| ≤ 1) :
    SmoothAt ambientSpace ambientSpace (slide f g b t) p :=
  ((smoothAt_const t (B := R)).pair smoothAt_id).comp_smoothMap (h.smoothAt_pair b t p m)

lemma imm_slide (b t p) (m : |axisCoord p| ≤ 1) :
    ImmersionAt ambientSpace ambientSpace (slide f g b t) p := by
  refine ImmersionAt.of_comp ?_ (h.smoothAt_slide b t p m) (h.smoothAt_slide b (-t) _ m)
  have e : slide f g b (-t) ∘ slide f g b t = id := by
    funext p
    change axialPoint (axisCoord p) (normalCoords (axialPoint _ _) +
        -t • (g b (axisCoord p) - f b (axisCoord p))) = p
    rw [normalCoord_axialPoint, neg_smul, add_neg_cancel_right]
    rfl
  rw [e]; exact localDiffeoAt_id.immersionAt

lemma vertical_slide (b t p) (m : |axisCoord p| ≤ 1) :
    derivAt ambientSpace ambientSpace (slide f g b t) p Diagram.vertical = vertical := by
  have s := h.smoothAt_slide b t p m
  refine extPoint ?_ ?_
  · have e := DFunLike.congr_fun ((smoothAt_axisCoord _).d_comp s) Diagram.vertical
    erw [ContinuousLinearMap.comp_apply, d_axisCoord,
      d_axisCoord] at e
    exact e.symm
  let k := fun x => t • (g b x - f b x)
  have z : SmoothAt R (TangleCategory.Euclidean 2) k (axisCoord p) :=
    (smoothAt_const t (B := R)).smul ((h.dom_g b _ m).sub (h.dom_f b _ m))
  have e := DFunLike.congr_fun ((smoothAt_normalCoords _).d_comp s) Diagram.vertical
  erw [ContinuousLinearMap.comp_apply, d_normalCoords,
    show normalCoords ∘ slide f g b t = fun x => normalCoords x + (k ∘ axisCoord) x from
      funext fun x => normalCoord_axialPoint _ _,
    (smoothAt_normalCoords _).d_add ((smoothAt_axisCoord _).comp_smoothMap z), z.d_comp (smoothAt_axisCoord _),
    add_apply, ContinuousLinearMap.comp_apply, d_axisCoord,
    show axisCoord Diagram.vertical = (0 : ℝ) from rfl, map_zero, add_zero, d_normalCoords] at e
  exact e.symm

lemma inj_f {x} (m : |x| ≤ 1) : Injective (fun b => f b x) := by
  simpa [blend] using h.inj 0 x seg_zero m

lemma close {p b} (m : |axisCoord p| ≤ 1) (y : normalCoords p = f b (axisCoord p)) :
    ∀ᶠ q in 𝓝 p, closest f q = b := by
  have C a : ContinuousAt (fun q => ‖normalCoords q - f a (axisCoord q)‖) p :=
    (continuous_normalCoords.continuousAt.sub ((h.dom_f a _ m).continuous.comp continuous_axisCoord.continuousAt)).norm
  have l : ‖normalCoords p - f b (axisCoord p)‖ < ‖normalCoords p - f (!b) (axisCoord p)‖ := by
    rw [y, sub_self, norm_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr ((h.inj_f m).ne (by cases b <;> decide)))
  filter_upwards [(C b).eventually_lt (C (!b)) l] with q l
  cases b
  · exact ite_eq_left l
  · exact ite_eq_right l.not_gt

def lerpPair (f g : PairPlan) (t : ℝ) : PairPlan :=
  fun b x => blend t (f b x) (g b x)

omit h in
lemma slid {p b} (y : normalCoords p = f b (axisCoord p)) (t : ℝ) :
    normalCoords (slide f g b t p) = lerpPair f g t b (axisCoord p) := by
  rw [slide, normalCoord_axialPoint, y, smul_sub, lerpPair, blend, sub_smul, one_smul]
  abel

lemma inside {p b} (m : p ∈ cube.block) (y : normalCoords p = f b (axisCoord p))
    {t : ℝ} (r : t ∈ seg) :
    slide f g b t p ∈ cube.block := by
  have l := axle_le m
  have s := safe_blend r (h.safe_f b _ l) (h.safe_g b _ l)
  change safe (lerpPair f g t b (axisCoord p)) at s
  rw [← slid y] at s
  exact ⟨⟨m.1.1, abs_le.mp (s 0).le⟩, abs_le.mp (s 1).le⟩

lemma follows_deformation {p} (m : p ∈ cube.block) (y : follows f p)
    {t : ℝ} (r : t ∈ seg) :
    ∃ q ∈ cube.block, axisCoord q = axisCoord p ∧ follows (lerpPair f g t) q ∧
      isotopy c f g t (c.f p) = c.f q := by
  obtain ⟨b, y⟩ := y
  rw [read _ m, (h.close (axle_le m) y).self_of_nhds]
  exact ⟨_, h.inside m y r, rfl, ⟨b, slid y _⟩, rfl⟩

lemma deformation_away {y} (n : y ∉ c.f '' centralSlab) (t : ℝ) :
    isotopy c f g t y = y := by
  by_cases l : y ∈ c.area
  swap; · exact off t l
  obtain ⟨p, m, rfl⟩ := l
  have b : 1/2 ≤ |axisCoord p| := le_of_not_gt fun l => n ⟨_,⟨m,l.le⟩,rfl⟩
  rw [read _ m, slide, h.agree _ _ (axle_le m) b, sub_self, smul_zero, add_zero]
  rfl

omit h in
lemma closed_centralSlab [T2Space M.X] (c : OrientedCubeChart o) : IsClosed (c.f '' centralSlab) :=
  ((cube.compact.inter_right
    (isClosed_le continuous_axisCoord.abs continuous_const)).image_of_continuousOn
    (fun _ m => (c.localDiffeomorph m.1).continuous.continuousWithinAt)).isClosed

lemma center_of_centralSlab {p b} (m : p ∈ centralSlab) (y : normalCoords p = f b (axisCoord p)) :
    p ∈ cube.center := by
  have s := y.symm ▸ h.safe_f b _ (axle_le m.1)
  exact ⟨⟨abs_lt.mp (m.2.trans_lt (by norm_num)), abs_lt.mp (s 0)⟩, abs_lt.mp (s 1)⟩

lemma germ {p b} (m : p ∈ centralSlab) (y : normalCoords p = f b (axisCoord p)) :
    ∀ᶠ q in 𝓝 p, ∀ t, isotopy c f g t (c.f q) = c.f (slide f g b t q) := by
  filter_upwards [cube.core_open.mem_nhds (h.center_of_centralSlab m y),
    h.close (axle_le m.1) y] with q mq e t
  rw [read _ (cube.sub mq), e]

omit h in
lemma drop_smoothAt {n k l} {A : OpenManifold n} {B : OpenManifold k} {C : OpenManifold l}
    {e : A.X → B.X} {q : B.X → C.X} {x}
    (he : LocalDiffeoAt A B e x) (h : SmoothAt A C (q ∘ e) x) : SmoothAt B C q (e x) := by
  have t : SmoothAt A C (q ∘ e) (he.inv (e x)) := he.at_inv.symm ▸ h
  exact (t.comp he.localDiffeoAt_inv.smoothAt).congr
    (he.right.mono fun _ w => congrArg q w)

omit h in
lemma drop_here {n k l} {A : OpenManifold n} {B : OpenManifold k} {C : OpenManifold l}
    {e : A.X → B.X} {q : B.X → C.X} {x}
    (he : LocalDiffeoAt A B e x) (h : LocalDiffeoAt A C (q ∘ e) x) : LocalDiffeoAt B C q (e x) := by
  have t : LocalDiffeoAt A C (q ∘ e) (he.inv (e x)) := he.at_inv.symm ▸ h
  exact (t.comp he.localDiffeoAt_inv).congr (he.right.mono fun _ w => congrArg q w)

variable [T2Space M.X] {a : Ribbon M} (w : SupportedInCube c a (follows f))

include w in
lemma smooth {t} (r : t ∈ seg) {y} (n : y ∈ a.s) :
    SmoothAt (R.prod M) M (uncurry (isotopy c f g)) (t, y) := by
  by_cases l : y ∈ c.f '' centralSlab
  swap
  · exact smoothAt_snd.congr (((continuous_snd.continuousAt (x := (t, y))).eventually
      ((closed_centralSlab c).isOpen_compl.mem_nhds l)).mono (fun _ x => (h.deformation_away x _).symm))

  obtain ⟨p, m, rfl⟩ := l
  obtain ⟨b, z⟩ := (w.support_iff _ m.1).mp n
  refine drop_smoothAt (A := R.prod ambientSpace) (B := R.prod M) (e := Prod.map id c.f)
    (x := (t, p)) ((localDiffeoAt_id (A := R) (x := t)).prod (c.localDiffeomorph m.1)) ?_
  refine ((h.smoothAt_pair b t p (axle_le m.1)).comp_smoothMap
    (c.localDiffeomorph (h.inside m.1 z r)).smoothAt).congr ?_
  filter_upwards [(continuous_snd.continuousAt (x := (t, p))).eventually
    (h.germ (c := c) m z)] with x e using (e _).symm

lemma fixed {y} (n : y ∉ c.f '' centralSlab) (t) : isotopy c f g t =ᶠ[𝓝 y] id :=
  eventually_of_mem ((closed_centralSlab c).isOpen_compl.mem_nhds n)
    (fun _ x => h.deformation_away x t)

include w in
lemma localDiffeomorph {t} (r : t ∈ seg) {y} (n : y ∈ a.s) :
    LocalDiffeoAt M M (isotopy c f g t) y := by
  by_cases l : y ∈ c.f '' centralSlab
  swap; · exact localDiffeoAt_id.congr (h.fixed l t).symm
  obtain ⟨p, m, rfl⟩ := l
  obtain ⟨b, z⟩ := (w.support_iff _ m.1).mp n
  exact drop_here (c.localDiffeomorph m.1) (((c.localDiffeomorph (h.inside m.1 z r)).comp
    ((h.imm_slide b t p (axle_le m.1)).localDiffeoAt rfl)).congr ((h.germ m z).mono fun _ eq => (eq t).symm))

omit [T2Space M.X] in
include w in
lemma inj_deformation {t} (r : t ∈ seg) : InjOn (isotopy c f g t) a.s := by
  have hit {y} (n : y ∈ a.s) : isotopy c f g t y ∈ c.area ↔ y ∈ c.area := by
    by_cases l : y ∈ c.area
    · obtain ⟨p, m, rfl⟩ := l
      obtain ⟨q, j, _, _, e⟩ := h.follows_deformation m ((w.support_iff _ m).mp n) r (c := c)
      exact iff_of_true (e ▸ (show c.f q ∈ c.area from ⟨_, j, rfl⟩)) ⟨_, m, rfl⟩
    rw [off _ l]
  intro x mx y my e
  have l := hit mx
  rw [e, hit my] at l
  by_cases u : x ∈ c.area
  swap; · rw [off _ u, off _ (mt l.mp u)] at e; exact e
  obtain ⟨q, n, rfl⟩ := l.mpr u
  obtain ⟨p, m, rfl⟩ := u
  obtain ⟨b, Y⟩ := (w.support_iff _ m).mp mx
  obtain ⟨j, Z⟩ := (w.support_iff _ n).mp my
  rw [read _ m, (h.close (axle_le m) Y).self_of_nhds, read _ n,
    (h.close (axle_le n) Z).self_of_nhds] at e
  have E := c.inj (h.inside m Y r) (h.inside n Z r) e
  have T : axisCoord p = axisCoord q := by have t := congrArg axisCoord E; exact t

  have W := congrArg normalCoords E
  rw [slid Y, slid Z, T] at W
  have bj := h.inj _ _ r (axle_le n) W
  exact congrArg c.f (extPoint T (by rw [Y, Z, bj, T]))

include w

def after : Ribbon M :=
  a.map (isotopy c f g 1) (fun _ m => (h.localDiffeomorph w seg_one m).immersionAt)
    (h.inj_deformation w seg_one)

lemma move : a.Isotopic (h.after w) := by
  have v := Ribbon.isotopic_map (N := M) a (f := uncurry (isotopy c f g))
    (fun _ r _ => h.smooth w r)
    (fun _ r _ m => (h.localDiffeomorph w r m).immersionAt)
    (fun _ r => h.inj_deformation w r)
  suffices e : a = a.map (isotopy c f g 0)
      (fun _ m => (h.localDiffeomorph w seg_zero m).immersionAt) (h.inj_deformation w seg_zero) by
    exact (congrArg (fun x => Ribbon.Isotopic x (h.after w)) e).mpr v
  refine Ribbon.ext (by simp [Ribbon.map_s, deformation_zero]) ?_
  intro x m
  nth_rw 2 [show x = isotopy c f g 0 x by rw [deformation_zero, id_eq]]
  rw [Ribbon.map_v m, deformation_zero, d_id]
  rfl

lemma change : Change c a (h.after w) := by
  intro y l
  have k := h.fixed l 1
  by_cases m : y ∈ a.s
  · calc
      _ = derivAt M M (isotopy c f g 1) y (a.v y) := by rw [d_congr k,d_id]; rfl
      _ = (h.after w).v (isotopy c f g 1 y) := (Ribbon.map_v m).symm
      _ = _ := by rw [k.eq_of_nhds,id_eq]
  rw [a.zero _ m, (h.after w).zero]
  rintro ⟨z, n, rfl⟩
  by_cases j : z ∈ c.f '' centralSlab
  · obtain ⟨p, u, rfl⟩ := j
    obtain ⟨q, v, d, _, e⟩ :=
      h.follows_deformation u.1 ((w.support_iff _ u.1).mp n) seg_one (c := c)
    exact l ⟨q, ⟨v, d.symm ▸ u.2⟩, e.symm⟩
  exact m ((h.deformation_away j 1).symm ▸ n)

omit h w in
lemma lerp_one (f g : PairPlan) : lerpPair f g 1 = g := by
  funext b x
  simp [lerpPair, blend]

lemma support_iff (q) (n : q ∈ cube.block) :
    c.f q ∈ (h.after w).s ↔ follows g q := by
  constructor
  · rintro ⟨y, v, e⟩
    have l : y ∈ c.area := by
      by_contra l
      rw [off _ l] at e
      exact l ⟨_, n, e.symm⟩

    obtain ⟨p, m, rfl⟩ := l
    obtain ⟨_, m', _, k, e'⟩ := h.follows_deformation m ((w.support_iff _ m).mp v) seg_one (c := c)
    rwa [lerp_one, c.inj m' n (e'.symm.trans e)] at k
  rintro ⟨b, z⟩
  let p := axialPoint (axisCoord q) (f b (axisCoord q))
  have y : normalCoords p = f b (axisCoord p) := normalCoord_axialPoint _ _
  have s := h.safe_f b _ (axle_le n)
  have m : p ∈ cube.block := ⟨⟨n.1.1, abs_le.mp (s 0).le⟩, abs_le.mp (s 1).le⟩
  refine ⟨_, (w.support_iff _ m).mpr ⟨b, y⟩, ?_⟩
  rw [read _ m, (h.close _ y).self_of_nhds]
  exact congrArg c.f (extPoint rfl (by rw [slid y, lerp_one, z]; rfl))
  exact axle_le m

lemma supportedInCube : SupportedInCube c (h.after w) (follows g) where
  support_iff := h.support_iff w
  up q n := by
    rintro ⟨y, v, e⟩
    by_cases l : y ∈ c.f '' centralSlab
    swap
    · rw [h.deformation_away l] at e
      subst y
      rw [← h.change w l]
      exact w.up _ n v
    obtain ⟨p, m, rfl⟩ := l
    obtain ⟨b, z⟩ := (w.support_iff _ m.1).mp v
    have u := h.inside m.1 z seg_one

    have k : isotopy c f g 1 ∘ c.f =ᶠ[𝓝 p] c.f ∘ slide f g b 1 :=
      (h.germ m z).mono (fun _ e => e _)
    have E : slide f g b 1 p = q := c.inj u n (k.eq_of_nhds.symm.trans e)
    rw [← e, after, Ribbon.map_v v, w.up _ m.1 v]
    have j := DFunLike.congr_fun (d_congr (A := ambientSpace) (B := M) k) Diagram.vertical
    erw [(h.localDiffeomorph w seg_one v).smoothAt.d_comp (c.localDiffeomorph m.1).smoothAt,
      (c.localDiffeomorph u).smoothAt.d_comp (h.smoothAt_slide b 1 p (axle_le m.1))] at j
    change _ = derivAt ambientSpace M c.f _ (derivAt ambientSpace ambientSpace _ _
        Diagram.vertical) at j
    erw [h.vertical_slide b 1 p (axle_le m.1), E] at j
    exact j

end GraphDeformation

lemma compact_separates {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {s : Set A} {f : A → B} (cp : IsCompact s) (ct : ContinuousOn f s) (i : InjOn f s)
    {x y} (xmem : x ∈ s) (ymem : y ∈ s)
    (sep : y ∉ connectedComponentIn s x) :
    f y ∉ connectedComponentIn (f '' s) (f x) := by
  let : Nonempty A := ⟨x⟩
  let g := invFunOn f s
  have gf : LeftInvOn g f s := i.leftInvOn_invFunOn
  have t : ContinuousOn g (f '' s) := by
    rintro _ ⟨a, m, rfl⟩
    rw [ContinuousWithinAt, gf m, ← compact_map cp ct i m, Tendsto, map_map,
      map_congr (show g ∘ f =ᶠ[𝓝[s] a] id from eventually_mem_nhdsWithin.mono (fun _ k => gf k)),
      _root_.Filter.map_id]
    exact nhdsWithin_le_nhds
  have l := (isPreconnected_connectedComponentIn.image g (t.mono
    (connectedComponentIn_subset _ (f x)))).subset_connectedComponentIn
    (show x ∈ g '' _ from ⟨_, mem_connectedComponentIn (mem_image_of_mem f xmem), gf xmem⟩)
    (show _ ⊆ s from image_subset_iff.mpr ((connectedComponentIn_subset _ _).trans
      (by rintro _ ⟨a,m,rfl⟩; rwa [mem_preimage,gf m])))
  exact fun k => sep (l ⟨_, k, gf ymem⟩)

lemma GraphDeformation.after_split [T2Space M.X] {c : OrientedCubeChart o} {a} {f g : PairPlan}
    (h : GraphDeformation f g) (w : SupportedInCube c a (follows f))
    (feet : ∀ r, follows f (entryPoint r)) (s : Split c.cylinderChart a) :
    Split c.cylinderChart (h.after w) := by
  have rim r := (w.support_iff _ (barrel_cube (entryPoint_mem r))).mpr (feet r)
  have fixed r : GraphDeformation.isotopy c f g 1 (c.f (entryPoint r)) = c.f (entryPoint r) :=
    h.deformation_away (by
      rintro ⟨p, ⟨m, l⟩, e⟩
      rw [c.inj m (barrel_cube (entryPoint_mem r)) e] at l
      norm_num [axisCoord] at l
      ) _
  have sep := compact_separates a.compact
    (fun _ n => (h.localDiffeomorph w seg_one n).continuous.continuousWithinAt) (h.inj_deformation w seg_one)
    (rim true) (rim false) s
  rw [fixed, fixed] at sep
  exact sep

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
