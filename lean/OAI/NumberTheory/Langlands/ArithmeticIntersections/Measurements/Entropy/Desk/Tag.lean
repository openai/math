module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Deep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API
import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Embedding sectors and testing at branch readings

Embedding in Cp is frozen along a view because the field is finite
over ℚ. Hence our branch stylus gives the correct eventual reading.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace
variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]

open Thin NumberField MeasureTheory

namespace View

variable (w : View V)

lemma stable (P : Palette) : ∃ e, ∀ᶠ σ in through, P.emb V.cross _ (w.i σ) = e := by
  have : Finite (P.F →+* Cp w.p) :=
    Finite.of_injective RingHom.toRatAlgHom (fun _ _ h => congrArg AlgHom.toRingHom h)
  exact (Ultrafilter.eventually_exists_iff
    (P := fun e σ => P.emb V.cross _ (w.i σ) = e)).mp (.of_forall fun _ => ⟨_,rfl⟩)


def emb (P : Palette) := (stable w P).choose

lemma emb_eventually (P) : ∀ᶠ σ in through, P.emb V.cross _ (w.i σ) = w.emb P :=
  (stable w P).choose_spec

def beam (P : Palette) (m : ℕ) : Stylus w.p (𝓞 P.F) :=
  .branch w.p (w.emb P) m

end View

variable {X : Type} [Finite X]

/-- Vertical apartment V.ap test at height t. -/
def chisel (P : Palette) (m : ℕ) (x : L → X) (y : X → 𝓞 P.F) (f : Plane → ℝ) (t : ℝ) :
    Pad V L :=
  fun p i =>
    ((V.cross.loc p i).test V.ap t (Reading.arith (P.emb V.cross p i) m y) f).pull x

variable {P : Palette} {m : ℕ} {x : L → X} {y : X → 𝓞 P.F} {f g : Plane → ℝ}

lemma pull_chisel (t) (a : M → L) :
    (chisel (V := V) P m x y f t).pull a = chisel P m (x ∘ a) y f t :=
  funext fun _ => funext fun _ => (State.pull_comp ..).symm


lemma chisel_zero (t) :
    chisel (V := V) P m x y 0 t = axis (info x) t := by
  rw [axis,record_info]
  funext p i
  simp [chisel,LocalScene.test_zero]

variable [SaveAPI]

lemma chisel_mono (t) (hf : IsDepth f) (h : ∀ᵐ q ∂Λ Plane, f q ≤ (g q)⁺) :
    chisel (V := V) P m x y f t ≤ chisel P m x y g t :=
  fun _ _ => State.pull_mono _ (LocalScene.test_mono _ _ _ (Reading.valid_branch ..) hf h)

lemma vert_chisel (hf : IsDepth f) (t d) :
    (chisel (V := V) P m x y f t).vert d = chisel P m x y f (t+d) := by
  funext p i
  rw [Pad.vert,chisel,chisel, Scene.vertState_pull]
  exact congrArg (State.pull _) ((V.cross.loc p i).vert_test (Reading.valid_branch ..) hf ..)

lemma chisel_site (v : Plane) (hf : IsDepth f)
    (h : ∀ᵐ q ∂Λ Plane, f q ≤ ⟪v,q⟫⁺) :
    chisel (V := V) P m x y f 0 ≤
      axis (info x) 0 ⊔ record (V.ap.site v) (info x) := by
  refine (chisel_mono 0 hf h).trans ?_
  rw [axis,record_info,record_info,← atZero]
  intro p i
  exact (V.cross.loc p i).test_site ((V.cross.loc p i).held_iff.mpr le_sup_left)
    ((V.cross.loc p i).held_iff.mpr le_sup_right) (Reading.valid_branch ..)


lemma chisel_arc (t u v : ℝ) {k} (hf : IsDepth f) (hg : IsDepth g) (hk : IsDepth k)
    (h : t ∈ Set.Icc 0 1 → ∀ᵐ q ∂Λ Plane, k q ≤ (1-t)*(f q)⁺ + t*(g q)⁺) :
    Pad.Arc (V := V) t
      (chisel P m x y k ((1-t)*u+t*v)) (chisel P m x y f u) (chisel P m x y g v) := by
  intro ht p i
  have a := ((V.cross.loc p i).blend_test (r := Reading.arith (P.emb V.cross p i) m y)
    (Reading.valid_branch ..) hk V.ap ((1-t)*u+t*v)
    (Weight.pair t ht) (fun i => if i then v else u) (by rw [Weight.pair_bary]; rfl)
    (g := fun i => if i then g else f) (by rintro (_|_) <;> assumption)
    (by simp only [Weight.pair_bary]; exact h ht)).pull x
  convert! a using 1
  funext b; cases b <;> rfl


/-- Affordable trial depth. -/
structure Cheap (f : Plane → ℝ) : Prop where
  depth : IsDepth f
  cheap : Integrable (fun q => (f q)⁺) (Λ Plane)

namespace View

open ArithmeticGeometry.Langlands

variable {w : View V} {s : Raster V L}

omit [SaveAPI] in
lemma chisel_gap (t) : w.gap s (still (chisel P m x y f t)) =
    w.window.gap (w.screen s)
      (w.window.pull x (w.window.test V.ap t ((w.beam P m).read y) f)) := by
  apply tendsto_nhds_unique (State.tendsto_gap ..)
  refine (State.tendsto_gap ..).congr' ?_
  filter_upwards [(w.oftenU).mpr (w.emb_eventually P)] with n hn
  congr 1
  dsimp only [Window.pull, Window.test, screen,showAt,still,chisel]
  rw [hn]; rfl

variable [Nonempty L]

lemma chisel_iff {t} (hf : Cheap f) :
    w.Free s (still (chisel P m x y f t)) ↔
    (w.spectrum s).Accepts V.ap t x ((w.beam P m).read y) f := by
  rw [free_iff]
  change w.gap .. = 0 ↔ _
  rw [chisel_gap]
  exact w.window.free_test_iff ((w.beam P m).valid y) hf.depth
    (fun hx => w.window.affordable_of_integrable hx hf.cheap)


lemma chisel_deep_iff (hf : Cheap f) (hx : w.Home s (info x)) :
    w.Free s (still (chisel P m x y f 0)) ↔
    ∀ᵐ q ∂Λ Plane, w.Deep s (w.beam P m) q (f q) (y ∘ x) := by
  rw [chisel_iff hf, (w.spectrum s).accepts_iff ((w.beam P m).valid y) hf.depth,
      and_iff_right hx.held]
  simp_rw [← depth_comp _ _ _ hx]
  exact eventually_congr (.of_forall fun _ =>
    ⟨fun h => ⟨hx.comp y,h⟩,Deep.bound⟩)

omit [Nonempty L] in
lemma chisel_moves (d) (hf : Cheap f) :
    w.Free (s.vert fun _ => d) (still (chisel P m x y f 0)) ↔
    w.Free s (still (chisel P m x y f (-d))) := by
  have eq : still (chisel (V := V) P m x y f 0) =
      (still (chisel P m x y f (-d))).vert (fun _ => d) := by
    funext
    simp [Raster.vert,still,vert_chisel hf.depth]
  rw [eq,free_iff,free_iff]
  change w.gap .. = 0 ↔ _
  rw [gap_vert]; rfl

/-- Same depth after translation if initialized with sufficient margin. -/
lemma chisel_get (d) (hf : Cheap f) (hx : w.Home s (info x))
    (kx : w.Home (s.vert fun _ => d) (info x))
    (h : ∀ᵐ q ∂Λ Plane, 0 < f q → w.Deep s (w.beam P m) q
      (f q - d*q.im) (y ∘ x)) :
    w.Free (s.vert fun _ => d) (still (chisel P m x y f 0)) := by

  have ky : w.Sees s (0,-d) (info x) := by
    have kz := kx.vert (-d)
    change w.Sees ((s.vert _).vert (-(fun _ => d))) _ _ at kz
    simpa [Raster.vert_neg,higher] using kz
  rw [chisel_moves d hf,chisel_iff hf,
      (w.spectrum s).accepts_iff ((w.beam P m).valid y) hf.depth]
  refine ⟨ky.held, ?_⟩
  filter_upwards [h] with q hq
  rcases le_or_gt (f q) 0 with h | h
  · simp [ENNReal.ofReal_of_nonpos h]
  rw [(w.spectrum s).profile_transport ky.held hx.held _ ((w.beam P m).valid y),
     zero_sub, neg_neg,← depth_comp _ _ _ hx]
  exact (hq h).bound

section Mono

omit [SaveAPI] in
private lemma branch_ball {n : ℕ} (hm : n ≤ m) (y : X → 𝓞 P.F) (d : ℝ) :
    ((w.beam P m).read y).ball d ≤ ((w.beam P n).read y).ball d := by
  intro f hf
  let p : ℕ := w.p
  let β := AinfOrder.branch p (w.emb P) 0
  let z := Reading.combine p (fun i => algebraMap _ (AinfOrder p P.F) (y i)) f
  change z ∈ Reading.slice p (β ^ m) d at hf
  change z ∈ Reading.slice p (β ^ n) d
  rw [Reading.mem_slice] at hf ⊢
  obtain ⟨r,hr,hz⟩ := hf
  exact ⟨r,hr,boxPair_mono (pow_dvd_pow β hm) dvd_rfl hz⟩

lemma Deep.branch {n : ℕ} {z : L → 𝓞 P.F} {q d}
    (h : w.Deep s (w.beam P m) q d z) (hm : n ≤ m) :
    w.Deep s (w.beam P n) q d z := by
  refine ⟨h.home, ((w.spectrum s).le_profile ((w.beam P n).valid _)).mpr ?_⟩
  exact nonpos_iff_eq_zero.mp ((Capacity.anti _ (branch_ball hm _ _)).trans_eq
    (((w.spectrum s).le_profile ((w.beam P m).valid _)).mp h.bound))

end Mono

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

/-!
# Open axial-band tag

-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open Thin Filter NumberField MeasureTheory
open scoped RealInnerProductSpace ENNReal

lemma axis_ne (o : Pole) : o.axis ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

lemma avoid_v (o : Pole) (c : ℝ) : ∀ᵐ q ∂Λ Plane, o.v q ≠ c := by
  simp_rw [← o.inner_axis]
  exact avoid (axis_ne o) c

/-- We explicitly mesh with the open positive band. -/
def inside (o : Pole) (a b : ℝ) : Set Plane :=
  {q | 0 < o.v q ∧ a < o.v q ∧ o.v q < b}

lemma inside_weaken {o : Pole} {a b A B : ℝ} (ha : a ≤ A) (hb : B ≤ b) :
    inside o A B ⊆ inside o a b :=
  fun _ h => ⟨h.1, ha.trans_lt h.2.1, h.2.2.trans_le hb⟩

lemma inside_ne {o : Pole} {a b : ℝ} {q} (hq : q ∈ inside o a b) :
    q ≠ 0 := fun e => (ne_of_gt hq.1) (by simp [e,Pole.v])

def tile (o : Pole) (a b d : ℝ) : Plane → ℝ :=
  (inside o a b).indicator (fun _ => d)

lemma tile_on {o : Pole} {a b d : ℝ} {q} (hq : q ∈ inside o a b) : tile o a b d q = d :=
  Set.indicator_of_mem hq _

lemma tile_off {o : Pole} {a b d : ℝ} {q} (hq : q ∉ inside o a b) : tile o a b d q = 0 :=
  Set.indicator_of_notMem hq _


lemma open_inside (o : Pole) (a b : ℝ) : IsOpen (inside o a b) :=
  (isOpen_Ioi.inter isOpen_Ioo).preimage o.continuous_v

lemma depth_tile (o : Pole) (a b d : ℝ) : IsDepth (tile o a b d) :=
  (IsDepth.const d).indicator (open_inside o a b)

lemma cheap_tile {a : ℝ} (ha : 0 < a) (o : Pole) (b d : ℝ) : Cheap (tile o a b d) := by
  have hf : Λ Plane (inside o a b) < ⊤ := by
    apply Λ_lt_top
    have hs : closure (inside o a b) ⊆ o.v ⁻¹' Set.Ici a :=
      closure_minimal (fun _ h => h.2.1.le) (isClosed_Ici.preimage o.continuous_v)
    exact fun e => ha.not_ge (by simpa [Pole.v] using hs e)
  have hi : Integrable (tile o a b d) (Λ Plane) :=
    (integrable_indicator_iff (open_inside o a b).measurableSet).mpr
      (integrableOn_const hf.ne)
  exact ⟨depth_tile o a b d, hi.pos_part⟩

variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]
  [Nonempty L] [Nonempty M]

namespace View
variable {w : View V} {s t : Raster V L} {P : Palette}

structure Tag (w : View V) (s : Raster V L) (P : Palette) (o : Pole)
    (a b : ℝ) (m : ℕ) (y : L → 𝓞 P.F) : Prop where
  home : w.Home s (info y)
  deep : ∀ ⦃q⦄, q ∈ inside o a b → ∀ d, w.Deep s (w.beam P m) q d y


variable [SaveAPI] {o : Pole} {a b : ℝ} {m : ℕ} {y z : L → 𝓞 P.F}

lemma tag_ae (hy : w.Home s (info y))
    (h : ∀ d, ∀ᵐ q ∂Λ Plane, q ∈ inside o a b → w.Deep s (w.beam P m) q d y) :
    w.Tag s P o a b m y := by
  refine ⟨hy,fun q hq d => ⟨hy,?_⟩⟩
  rw [← tile_on (d := d) hq]
  refine depth_glue (depth_tile o a b d) ?_ q (inside_ne hq)
  filter_upwards [h d] with r hr
  by_cases g : r ∈ inside o a b
  · rw [tile_on g]; exact (hr g).bound
  · simp [tile_off g]

lemma tag_const (c : 𝓞 P.F) : w.Tag s P o a b m (fun _ => c) :=
  ⟨by rw [info_const]; exact w.sees_bot ..,
    fun _ hq _ => deep_const c (inside_ne hq)⟩

lemma Face.tag (h : w.Silent s o (info y)) : w.Tag s P o a b m y :=
  ⟨h.home, fun q hq _ => h.deep (by rw [o.inner_axis]; exact hq.1)⟩


namespace Tag

variable (h : w.Tag s P o a b m y)
include h

lemma weaken {A B : ℝ} {n : ℕ} (ha : a ≤ A) (hb : B ≤ b) (hm : n ≤ m) :
    w.Tag s P o A B n y :=
  ⟨h.home,fun _ hq d => (h.deep (inside_weaken ha hb hq) d).branch hm⟩

lemma more (k : w.Free t s) : w.Tag t P o a b m y :=
  ⟨h.home.more k,fun _ hq d => (h.deep hq d).more (inside_ne hq) k⟩

lemma along {u : Raster V M} (f : M → L) (k : w.Free u (s.pull f)) :
    w.Tag u P o a b m (y ∘ f) :=
  ⟨h.home.along f k,fun _ hq d => (h.deep hq d).along (inside_ne hq) f k⟩

lemma glue {c : ℝ} (k : w.Tag s P o b c m y) :
    w.Tag s P o a c m y := by
  apply tag_ae h.home
  intro d
  filter_upwards [avoid_v o b] with q he hq
  rcases lt_or_gt_of_ne he with l | r
  · exact h.deep ⟨hq.1,hq.2.1,l⟩ _
  · exact k.deep ⟨hq.1,r,hq.2.2⟩ _

lemma add (k : w.Tag s P o a b m z) :
    w.Tag s P o a b m (y+z) :=
  ⟨(h.home.sup k.home).mono ((info_le_sup ..).mpr
    (fun _ _ e e' => congrArg₂ (· + · : 𝓞 P.F → 𝓞 P.F → 𝓞 P.F) e e')),
    fun _ hq d => (h.deep hq d).add (k.deep hq d)⟩


lemma neg : w.Tag s P o a b m (-y) :=
  ⟨h.home.comp (-·), fun _ hq d => (h.deep hq d).neg⟩

lemma sub (k : w.Tag s P o a b m z) :
    w.Tag s P o a b m (y-z) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma nsmul (n : ℕ) : w.Tag s P o a b m (n • y) := by
  induction n with
  | zero => rw [zero_smul]; exact tag_const 0
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma build {v} (ha : a ≤ v) (hp : 0 < v) (d) :
    w.Free s (still (chisel P m (Set.rangeFactorization y) Subtype.val (tile o v b d) 0)) := by
  rw [chisel_deep_iff (cheap_tile hp ..) h.home.range]
  refine .of_forall fun q => ?_
  by_cases g : q ∈ inside o v b
  · exact h.deep (inside_weaken ha le_rfl g) _
  · rw [tile_off g]; exact deep_nonpos h.home le_rfl

end Tag

lemma tag_build (hy : w.Home s (info y))
    (h : ∀ v, a ≤ v → 0 < v → ∀ d,
      w.Free s (still (chisel P m (Set.rangeFactorization y) Subtype.val (tile o v b d) 0))) :
    w.Tag s P o a b m y := by
  refine ⟨hy, fun q hq d => ?_⟩
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hq.1 hq.2.1)

  obtain ⟨hp,ha⟩ := max_lt_iff.mp hv
  have k := ((chisel_iff (cheap_tile hp ..)).mp (h _ ha.le hp d)).2 q (inside_ne hq)
  rw [tile_on (show q ∈ inside o v b from ⟨hq.1,hv',hq.2.2⟩)] at k
  exact ⟨hy,k⟩

lemma Tag.move (h : w.Tag s P o a b m y) (d) (k : w.Home (s.vert fun _ => d) (info y)) :
    w.Tag (s.vert fun _ => d) P o a b m y := by
  apply tag_build k
  intro v ha hp t
  apply chisel_get d (cheap_tile hp ..) h.home.range k.range
  refine .of_forall fun q hq => ?_
  by_cases g : q ∈ inside o v b
  · exact h.deep (inside_weaken ha le_rfl g) _
  · rw [tile_off g] at hq
    exact (lt_irrefl _ hq).elim

lemma tag_thaw {S : Scale → ℝ → Pad V L} {n : ℕ} (dry : Scale.Uses n S)
    (hy : w.Home (fun σ => S σ (σ n)) (info y))
    (h : ∀ w' : View V, ∀ d, w'.Tag (fun σ => S σ d) P o a b m y) :
    w.Tag (fun σ => S σ (σ n)) P o a b m y := by
  apply tag_build hy
  intro v ha hp t
  exact w.thaw n dry _ (fun w' d => (h w' d).build ha hp t)

end View

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
