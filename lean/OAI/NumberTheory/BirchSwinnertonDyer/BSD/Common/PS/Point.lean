module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen

/-!
# Projective points

We build projective space from its functor of points: invertible
quotients of a free module. A quotient is encoded by its kernel, so
this is small without universe gymnastics.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS

open TensorProduct

@[ext] structure Point (ι S : Type) [CommRing S] where
  ker : Submodule S (ι →₀ S)
  inv : Module.Invertible S ((ι →₀ S) ⧸ ker)

attribute [instance] Point.inv

namespace Point
variable {ι S T U : Type} [CommRing S] [CommRing T] [CommRing U]
variable (x : Point ι S)
variable {M : LineMod S} {N : LineMod T}

def line : LineMod S := LineMod.of S ((ι →₀ S) ⧸ x.ker)

def proj : (ι →₀ S) →ₗ[S] x.line := x.ker.mkQ

def coord (i : ι) : x.line := x.proj (Finsupp.single i 1)

theorem ker_proj : x.proj.ker = x.ker := x.ker.ker_mkQ

theorem proj_surjective : Function.Surjective x.proj := x.ker.mkQ_surjective

theorem linearCombination_coord :
    Finsupp.linearCombination S x.coord = x.proj := by ext; simp; rfl

theorem proj_eq_sum (v : ι →₀ S) : x.proj v = v.sum fun i a => a • x.coord i := by
  rw [← linearCombination_coord, Finsupp.linearCombination_apply]

theorem span : Submodule.span S (Set.range x.coord) = ⊤ := by
  rw [← Finsupp.range_linearCombination, linearCombination_coord]
  exact LinearMap.range_eq_top.mpr x.proj_surjective

theorem ind {P : x.line → Prop} (z : x.line)
    (coord : ∀ i, P (x.coord i))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (s : S) a, P a → P (s • a)) : P z :=
  Submodule.span_induction (p := fun a _ => P a)
    (by rintro _ ⟨i,rfl⟩; exact coord i)
    zero (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _)
    (show z ∈ Submodule.span S (Set.range x.coord) by rw [span]; trivial)

theorem eq_of_equiv (y : Point ι S) (e : x.line ≃ₗ[S] y.line)
    (h : ∀ i, e (x.coord i) = y.coord i) : x = y := by
  apply Point.ext
  rw [← ker_proj, ← ker_proj]
  ext v
  simp only [LinearMap.mem_ker, x.proj_eq_sum, y.proj_eq_sum]
  rw [← e.injective.eq_iff]
  simp [Finsupp.sum, h]

variable {x}

/-- A tuple representing this point. -/
def Rep (x : Point ι S) (M : LineMod S) (v : ι → M) : Prop :=
  ∃ e : x.line ≃ₗ[S] M, ∀ i, e (x.coord i) = v i

theorem rep_coord (x : Point ι S) : x.Rep x.line x.coord := ⟨.refl .., fun _ => rfl⟩

namespace Rep
variable {v : ι → M} (h : x.Rep M v)
include h

def equiv : x.line ≃ₗ[S] M := h.choose

@[simp] theorem equiv_coord (i : ι) : h.equiv (x.coord i) = v i := h.choose_spec i

theorem span : Submodule.span S (Set.range v) = ⊤ := by
  simpa [Submodule.map_span, ← Set.range_comp, Function.comp_def]
    using congrArg (Submodule.map h.equiv.toLinearMap) x.span

theorem unique {y : Point ι S} (hy : y.Rep M v) : x = y :=
  x.eq_of_equiv y (h.equiv.trans hy.equiv.symm) fun _ => by
    apply hy.equiv.injective
    simp

end Rep

theorem exists_rep (M : LineMod S) (v : ι → M) (hv : Submodule.span S (Set.range v) = ⊤) :
    ∃ x : Point ι S, x.Rep M v := by
  rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top] at hv
  let e := LinearMap.quotKerEquivOfSurjective _ hv
  refine ⟨⟨_, Module.Invertible.congr e.symm⟩, e, fun i => ?_⟩
  change Finsupp.linearCombination S v (Finsupp.single i 1) = _
  simp

def of (M : LineMod S) (v : ι → M) (hv : Submodule.span S (Set.range v) = ⊤) : Point ι S :=
  (exists_rep M v hv).choose

theorem rep_of (M : LineMod S) (v : ι → M) (hv : Submodule.span S (Set.range v) = ⊤) :
    (of M v hv).Rep M v := (exists_rep M v hv).choose_spec

def mkPts (v : ι → S) (h : Ideal.span (Set.range v) = ⊤) : Point ι S :=
  of 1 v h

def Maps (x : Point ι S) (f : S →+* T) (y : Point ι T) : Prop :=
  ∃ u : x.line →ₛₗ[f] y.line, ∀ i, u (x.coord i) = y.coord i

theorem maps_id (x : Point ι S) : x.Maps (.id S) x := ⟨LinearMap.id, fun _ => rfl⟩

variable {f : S →+* T} {y : Point ι T}

namespace Maps

def trans (h : x.Maps f y) : LineMod.Trans f x.line y.line where
  linear := h.choose
  spans := by
    rw [eq_top_iff, ← y.span]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩; exact ⟨_, h.choose_spec i⟩

@[simp] theorem trans_coord (h : x.Maps f y) (i : ι) :
    h.trans (x.coord i) = y.coord i := h.choose_spec i

theorem comp (h : x.Maps f y) {g : T →+* U} {z : Point ι U} (h' : y.Maps g z) :
    x.Maps (g.comp f) z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  exact ⟨v.comp u, by simp [hu,hv]⟩

theorem rep (h : x.Maps f y) (u : LineMod.Trans f x.line N) :
    y.Rep N (fun i => u (x.coord i)) := by
  let := f.toAlgebra
  change x.Maps (algebraMap S T) y at h
  change LineMod.Trans (algebraMap S T) _ _ at u
  refine ⟨h.trans.baseEquiv.symm.trans u.baseEquiv, fun i => ?_⟩
  have : y.coord i = h.trans.baseEquiv (1 ⊗ₜ[S] x.coord i) := by simp
  rw [this, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp

theorem unique (h : x.Maps f y) {y' : Point ι T} (h' : x.Maps f y') : y = y' :=
  (h.rep h.trans).unique (h'.rep h.trans)

end Maps

theorem maps_of_rep {v : ι → M} {w : ι → N} (hx : x.Rep M v) (hy : y.Rep N w)
    (u : M →ₛₗ[f] N) (hu : ∀ i, u (v i) = w i) : x.Maps f y :=
  ⟨hy.equiv.symm.toLinearMap.comp (u.comp hx.equiv.toLinearMap), fun i => by
    apply hy.equiv.injective
    simp [hu]⟩

theorem exists_maps (x : Point ι S) (f : S →+* T) : ∃ y, x.Maps f y := by
  let := f.toAlgebra
  let u : x.line →ₛₗ[algebraMap S T] T ⊗[S] x.line :=
    { TensorProduct.mk S T x.line 1 with
      map_smul' := fun r z => by
        rw [algebraMap_smul]
        exact (TensorProduct.mk S T x.line 1).map_smul _ _ }
  have hu : Submodule.span T (Set.range fun i => u (x.coord i)) = ⊤ := by
    apply top_unique
    rintro z -
    induction z using _root_.TensorProduct.inductionOn with
    | add _ _ a b => exact Submodule.add_mem _ a b
    | tmul t a =>
      rw [show t ⊗ₜ[S] a = t • u a by change _ = t • (1 ⊗ₜ[S] a); simp [smul_tmul']]
      apply Submodule.smul_mem
      induction a using x.ind with
      | coord i => exact Submodule.subset_span ⟨i,rfl⟩
      | zero => simp
      | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul _ _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
  obtain ⟨y, hy⟩ := exists_rep (LineMod.of T (T ⊗[S] x.line)) _ hu
  exact ⟨y, maps_of_rep x.rep_coord hy u (fun _ => rfl)⟩

def map (x : Point ι S) (f : S →+* T) : Point ι T := (exists_maps x f).choose

theorem maps_map (x : Point ι S) (f : S →+* T) :
    x.Maps f (x.map f) := (exists_maps x f).choose_spec

theorem map_eq_iff : x.map f = y ↔ x.Maps f y :=
  ⟨by rintro rfl; exact maps_map .., (x.maps_map f).unique⟩

@[simp] theorem map_id (x : Point ι S) : x.map (.id S) = x :=
  map_eq_iff.mpr (maps_id x)

theorem map_map (x : Point ι S) (f : S →+* T) (g : T →+* U) :
    (x.map f).map g = x.map (g.comp f) :=
  ((maps_map x f).comp (maps_map _ g)).unique (maps_map ..)

theorem Rep.map {v : ι → M} (h : x.Rep M v) (u : LineMod.Trans f M N) :
    (x.map f).Rep N (fun i => u (v i)) := by
  let g : LineMod.Trans f x.line N :=
    ⟨u.linear.comp h.equiv.toLinearMap, by
      rw [eq_top_iff, ← u.spans]
      apply Submodule.span_mono
      rintro _ ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := h.equiv.surjective y
      exact ⟨a,rfl⟩⟩
  rw [show (fun i => u (v i)) = (fun i => g (x.coord i)) by
    funext i; rw [← h.equiv_coord]; rfl]
  exact (maps_map x f).rep g

variable (x)

/-- Ordinary homogeneous coordinates (when the line is trivialized). -/
def Coords (v : ι → S) : Prop := x.Rep 1 v

theorem coords_mkPts (v : ι → S) (h : Ideal.span (Set.range v) = ⊤) :
    (mkPts v h).Coords v := rep_of 1 v h

theorem coords_frame (e : x.line.Frame) : x.Coords (fun i => e.coord (x.coord i)) :=
  ⟨e.coord, fun _ => rfl⟩

namespace Coords
variable {x} {v : ι → S} (h : x.Coords v)
include h

theorem span : Ideal.span (Set.range v) = ⊤ := Rep.span h

theorem unique {x' : Point ι S} (h' : x'.Coords v) : x = x' := Rep.unique h h'

def frame : x.line.Frame :=
  LineMod.Frame.ofEquiv (show x.line ≃ₗ[S] S from Rep.equiv h).symm

@[simp] theorem frame_coord (i : ι) : h.frame.coord (x.coord i) = v i := by
  symm
  rw [LineMod.Frame.eq_coord_iff]
  let e : x.line ≃ₗ[S] S := Rep.equiv h
  change v i • e.symm 1 = _
  apply e.injective
  simpa using (show e (x.coord i) = v i from h.equiv_coord i).symm

theorem map (f : S →+* T) : (x.map f).Coords (fun i => f (v i)) :=
  Rep.map h (LineMod.Trans.one f)

theorem cross {w : ι → S} (h' : x.Coords w) (i j : ι) :
    v i * w j = v j * w i := by
  have H (k : ι) : v k = w k * h.frame.coord h'.frame.val := by
    rw [← smul_eq_mul, ← map_smul, ← h'.frame_coord,
      LineMod.Frame.coord_smul_val, frame_coord]
  rw [H i, H j]
  ring

end Coords

def InChart (i : ι) : Prop := LineMod.Generates (x.coord i)

variable {x}

theorem Coords.inChart_iff {v : ι → S} (h : x.Coords v) (i : ι) :
    x.InChart i ↔ IsUnit (v i) := by
  rw [InChart, LineMod.Generates.iff_coord h.frame, h.frame_coord]

namespace InChart
variable {i : ι} (h : x.InChart i)
include h

def frame : x.line.Frame := ⟨_,h⟩

def normed (j : ι) : S := h.frame.coord (x.coord j)

@[simp] theorem self : h.normed i = 1 := h.frame.coord_val

theorem coords : x.Coords h.normed := x.coords_frame h.frame

theorem coords_iff (v : ι → S) (hi : v i = 1) :
    x.Coords v ↔ h.normed = v := by
  constructor
  · intro hv
    funext j
    simpa [hi] using h.coords.cross hv j i
  · rintro rfl; exact h.coords

theorem map (f : S →+* T) : (x.map f).InChart i :=
  ((h.coords.map f).inChart_iff i).mpr (by simp)

@[simp] theorem map_normed (f : S →+* T) (j : ι) :
    (h.map f).normed j = f (h.normed j) :=
  congrFun (((h.map f).coords_iff _ (by simp)).mp (h.coords.map f)) j

end InChart

theorem exists_inChart [IsLocalRing S] (x : Point ι S) :
    ∃ i, x.InChart i := by
  let e : x.line.Frame := Classical.ofNonempty
  by_contra! h
  have le : (⊤ : Ideal S) ≤ IsLocalRing.maximalIdeal S := by
    rw [← (x.coords_frame e).span, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact mt ((x.coords_frame e).inChart_iff i).mpr (h i)
  exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique le)

theorem dual_extends (u : LineMod.Trans f M N) (d : Module.Dual S M) :
    ∃ d' : Module.Dual T N, ∀ z, d' (u z) = f (d z) := by
  let := f.toAlgebra
  change LineMod.Trans (algebraMap S T) _ _ at u
  refine ⟨(((Algebra.linearMap S T).comp d).liftBaseChange T).comp
    u.baseEquiv.symm.toLinearMap, fun z => ?_⟩
  have : u.baseEquiv.symm (u z) = 1 ⊗ₜ[S] z := by
    apply u.baseEquiv.injective; simp
  simp [this]
  rfl

theorem inChart_of_dual_unit (f : S →+* T) (i : ι) (d : Module.Dual S x.line)
    (h : IsUnit (f (d (x.coord i)))) : (x.map f).InChart i := by
  let y := x.map f
  obtain ⟨e,he⟩ := dual_extends (x.maps_map f).trans d
  specialize he (x.coord i)
  rw [Maps.trans_coord] at he
  rw [← he] at h
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv'.mp h
  have hh (t : T) : e ((t*r) • y.coord i) = t := by simp [y,mul_assoc,hr]
  have eb := Module.Invertible.bijective_of_surjective (f := e) (fun t => ⟨_,hh t⟩)
  exact fun a => ⟨_,eb.1 (hh (e a))⟩

theorem span_chart (x : Point ι S) :
    Ideal.span {s : S | ∃ i, (x.map (algebraMap S (Localization.Away s))).InChart i} = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  obtain ⟨z,rfl⟩ := (Module.Invertible.bijective (R := S) (M := x.line)).2 a
  induction z with
  | add _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | tmul d b =>
    change d b ∈ _
    induction b using x.ind with
    | coord i =>
      exact Ideal.subset_span ⟨i, inChart_of_dual_unit _ i d
        (IsLocalization.Away.algebraMap_isUnit _)⟩
    | zero => simp
    | add _ _ h k => rw [map_add]; exact Ideal.add_mem _ h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-! Equality detection after jointly injective extensions. -/

theorem eq_of_ker_le (x y : Point ι S) (h : x.ker ≤ y.ker) : x = y :=
  (x.maps_id).unique ⟨x.ker.liftQ y.proj (by rw [ker_proj]; exact h), fun _ => rfl⟩

theorem trans_proj (h : x.Maps f y) (a : ι →₀ S) :
    h.trans (x.proj a) = y.proj (a.mapRange f (map_zero _)) := by
  rw [proj_eq_sum, proj_eq_sum, Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

theorem eq_of_detection (x y : Point ι S) (h : ∀ a : S,
    (∀ {T : Type} [CommRing T] (f : S →+* T), x.map f = y.map f → f a = 0) → a = 0) :
    x = y := by
  apply eq_of_ker_le
  rw [← ker_proj, ← ker_proj]
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  apply Module.eval_apply_injective S
  ext d
  change d (y.proj a) = d 0
  rw [map_zero]
  apply h
  intro T _ f e
  obtain ⟨d',hd⟩ := dual_extends (y.maps_map f).trans d
  rw [← hd, trans_proj, ← trans_proj (map_eq_iff.mp e), ha, map_zero, map_zero]

end Point
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PS
