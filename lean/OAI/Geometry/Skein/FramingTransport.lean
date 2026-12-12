import OAI.Geometry.Skein.PhasedTangle.GaugePullback

/-!
A family of regular framings determines a framed sheet in space and time. Restriction to a time
slice recovers the original framing.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine

variable {k l m n : ℕ}

namespace FramedFamily

variable {A : OpenManifold m} {B : OpenManifold n} {T : OpenManifold l}

/-- If g is locally constant on a level of a submersion f, its derivative kills the kernel. -/
lemma d_zero_of_level {C : OpenManifold k}
    {x : A.X} {f : A.X → B.X} {g : A.X → C.X}
    (sf : SmoothAt A B f x) (sub : Surjective (derivAt A B f x))
    (sg : SmoothAt A C g x)
    (van : ∀ᶠ y in 𝓝 x, f y = f x → g y = g x)
    {v} (ker : derivAt A B f x v = 0) :
    derivAt A C g x v = 0 := by
  obtain ⟨q, h⟩ := sf.split sub
  let i := fun y => (q y, f x)
  let r := h.inv ∘ i
  have e : r x = x := h.at_inv
  have sq : SmoothAt A (TangleCategory.Euclidean (m-n)) q x := h.smoothAt.fst
  have si : SmoothAt A ((TangleCategory.Euclidean (m-n)).prod B) i x := sq.pair (smoothAt_const _)
  have sr : SmoothAt A A r x :=
    h.localDiffeoAt_inv.smoothAt.comp (A := A) (B := (TangleCategory.Euclidean (m-n)).prod B) (x := x) (f := i) si
  have dv : derivAt A A r x v = v := by
    have hh := d_congr (A := A) (B := A) h.left
    rw [h.localDiffeoAt_inv.smoothAt.d_comp (A := A) (B := (TangleCategory.Euclidean (m-n)).prod B)
        (x := x)
        (f := fun y => (q y, f y)) h.smoothAt, sq.d_pair sf, d_id] at hh
    have hv := DFunLike.congr_fun hh v
    change derivAt A A (h.inv ∘ i) x v = _
    have di := sq.d_pair (smoothAt_const (B := B) (f x))
    rw [h.localDiffeoAt_inv.smoothAt.d_comp (A := A) (B := (TangleCategory.Euclidean (m-n)).prod B)
        (x := x) (f := i) si, di, d_const]
    change derivAt ((TangleCategory.Euclidean (m-n)).prod B) A h.inv (i x)
      (derivAt A (TangleCategory.Euclidean (m-n)) q x v, 0) = _
    rw [← ker]
    exact hv
  have tend : Tendsto r (𝓝 x) (𝓝 x) := by simpa [e] using sr.continuous.tendsto
  have germ : g ∘ r =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [tend.eventually van, si.continuous.eventually h.right] with y van j
    exact van (congrArg Prod.snd j)
  have hh := d_congr (A := A) (B := C) germ
  have sg' : SmoothAt A C g (r x) := e.symm ▸ sg
  rw [sg'.d_comp sr, e, d_const] at hh
  exact (congrArg _ dv.symm).trans (DFunLike.congr_fun hh v)

abbrev sliceFrame (t : T.X) (w : Frame (A.prod T)) :=
  pullFrame A (fun x => (x, t)) w

lemma sliceFrame_apply (t : T.X) (w : Frame (A.prod T)) (x v) :
    sliceFrame t w x v = w (x, t) (v, 0) := by
  have h := SmoothAt.d_pair (A := A) (x := x) smoothAt_id (smoothAt_const (B := T) t)
  change w _ (derivAt A (A.prod T) (fun x => (id x, t)) x v) = _
  rw [h, d_id, d_const]
  rfl

structure SweepEquation (w : T.X → Frame A) (z : (A.prod T).X)
    (f : (A.prod T).X → (TangleCategory.Euclidean 2).X) : Prop where
  mem : z.1 ∈ TangleCategory.support (w z.2)
  smoothAt : SmoothAt (A.prod T) (TangleCategory.Euclidean 2) f z
  cuts : ∀ᶠ y in 𝓝 z, f y = 0 ↔ y.1 ∈ TangleCategory.support (w y.2)
  surjective : Surjective (w z.2 z.1)
  test (v) : derivAt (A.prod T) (TangleCategory.Euclidean 2) f z (v, 0) = w z.2 z.1 v

open scoped Classical in

/-- Trace of a spacetime family. -/
def sweepFrame (T : OpenManifold l) (w : T.X → Frame A) : Frame (A.prod T) :=
  fun z =>
  if h : ∃ f, SweepEquation w z f then derivAt (A.prod T) (TangleCategory.Euclidean 2) h.choose z
  else (w z.2 z.1).comp (ContinuousLinearMap.fst ℝ _ _)

variable {w : T.X → Frame A} {z : A.X × T.X}

namespace SweepEquation
variable {f g : (A.prod T).X → (TangleCategory.Euclidean 2).X}

lemma zero (h : SweepEquation w z f) : f z = 0 :=
  h.cuts.self_of_nhds.mpr h.mem

lemma sub (h : SweepEquation w z f) :
    Surjective (derivAt (A.prod T) (TangleCategory.Euclidean 2) f z) := by
  intro y
  obtain ⟨v, rfl⟩ := h.surjective y
  exact ⟨(v, 0), h.test v⟩

lemma compare (h : SweepEquation w z f) (k : SweepEquation w z g) :
    derivAt (A.prod T) (TangleCategory.Euclidean 2) f z = derivAt (A.prod T)
      (TangleCategory.Euclidean 2) g z := by
  ext v : 1
  obtain ⟨u, e⟩ := h.surjective (derivAt (A.prod T) (TangleCategory.Euclidean 2) f z v)
  let u' : ModelSpace (A.prod T) := (u, 0)
  have fv : derivAt (A.prod T) (TangleCategory.Euclidean 2) f z (v - u') = 0 := by
    rw [map_sub, show u' = (u, 0) from rfl, h.test, e, sub_self]
  have gv := d_zero_of_level h.smoothAt h.sub k.smoothAt
    ((h.cuts.and k.cuts).mono fun _ r => by rw [h.zero, k.zero, r.1, r.2]; exact id) fv
  rw [map_sub, show u' = (u, 0) from rfl, k.test, e] at gv
  exact (sub_eq_zero.mp gv).symm

lemma sweep (h : SweepEquation w z f) :
    derivAt (A.prod T) (TangleCategory.Euclidean 2) f z = sweepFrame T w z := by
  have e : ∃ g, SweepEquation w z g := ⟨_, h⟩
  rw [sweepFrame, dite_eq_left e]
  exact h.compare e.choose_spec

end SweepEquation

lemma slice_sweepFrame (w : T.X → Frame A) (t : T.X) :
    sliceFrame t (sweepFrame T w) = w t := by
  funext x
  ext v : 1
  rw [sliceFrame_apply, sweepFrame]
  split
  next h => exact h.choose_spec.test v
  next => rfl

lemma supp_sweepFrame :
    z ∈ TangleCategory.support (sweepFrame T w) ↔ z.1 ∈ TangleCategory.support (w z.2) := by
  constructor
  · contrapose!
    intro h
    apply not_ne_iff.mpr
    rw [sweepFrame]
    split
    next e => exact (h e.choose_spec.mem).elim
    next =>
      rw [not_ne_iff.mp h, ContinuousLinearMap.zero_comp]
  · intro h e
    apply h
    rw [← slice_sweepFrame w z.2]
    ext v : 1
    rw [sliceFrame_apply, e]
    rfl

lemma sweepFrame_unique {b : Frame (A.prod T)}
    (hb : RegularFrameAt (A.prod T) b z)
    (same : ∀ᶠ y in 𝓝 z, y ∈ TangleCategory.support b ↔ y.1 ∈ TangleCategory.support (w y.2))
    (eq : sliceFrame z.2 b z.1 = w z.2 z.1)
    (reg : z.1 ∈ TangleCategory.support (w z.2) → Surjective (w z.2 z.1)) :
    sweepFrame T w z = b z := by
  have at_z := same.self_of_nhds
  by_cases m : z ∈ TangleCategory.support b
  · obtain ⟨f, s, c⟩ := hb
    have d_eq := (c.self_of_nhds.2 m).2
    have h : SweepEquation w z f :=
      ⟨at_z.mp m, s, (c.and same).mono (fun _ p => p.1.1.trans p.2), reg (at_z.mp m),
        fun _ => by rw [d_eq,← eq,sliceFrame_apply]; rfl⟩
    exact h.sweep.symm.trans d_eq
  · exact (not_ne_iff.mp (mt (supp_sweepFrame.trans at_z.symm).mp m)).trans
      (not_ne_iff.mp m).symm

lemma SweepEquation.congr {v : T.X → Frame A} {f}
    (h : SweepEquation w z f)
    (same : ∀ᶠ y in 𝓝 z, y.1 ∈ TangleCategory.support (w y.2) ↔ y.1 ∈ TangleCategory.support (v y.2))
    (eq : w z.2 z.1 = v z.2 z.1) :
    SweepEquation v z f :=
  ⟨same.self_of_nhds.mp h.mem, h.smoothAt,
    (h.cuts.and same).mono (fun _ p => p.1.trans p.2),
    eq ▸ h.surjective, eq ▸ h.test⟩

lemma sweepFrame_congr {v : T.X → Frame A}
    (same : ∀ᶠ y in 𝓝 z, y.1 ∈ TangleCategory.support (w y.2) ↔ y.1 ∈ TangleCategory.support (v y.2))
    (eq : w z.2 z.1 = v z.2 z.1) :
    sweepFrame T w z = sweepFrame T v z := by
  by_cases h : ∃ f, SweepEquation w z f
  · obtain ⟨f, h⟩ := h
    exact h.sweep.symm.trans (h.congr same eq).sweep
  have h' : ¬ ∃ f, SweepEquation v z f :=
    fun ⟨_, k⟩ => h ⟨_, k.congr (same.mono fun _ => Iff.symm) eq.symm⟩
  rw [sweepFrame, sweepFrame, dite_eq_right h, dite_eq_right h', eq]

lemma sweepFrame_germ {v : T.X → Frame A}
    (e : ∀ᶠ y in 𝓝 z, w y.2 y.1 = v y.2 y.1) :
    sweepFrame T w z = sweepFrame T v z :=
  sweepFrame_congr
    (e.mono fun _ h => show (_ ≠ 0) ↔ _ ≠ 0 by rw [h])
    e.self_of_nhds

private lemma decompose (v : ModelSpace (A.prod T)) :
    v = ((v.1, 0) : ModelSpace A × ModelSpace T) + (0, v.2) := by
  change (v.1, v.2) = (v.1+0, 0+v.2)
  rw [add_zero, zero_add]

lemma sweepFrame_static
    (still : z.1 ∈ TangleCategory.support (w z.2) → ∀ᶠ t in 𝓝 z.2, z.1 ∈ TangleCategory.support (w t)) :
    sweepFrame T w z = pullFrame (A.prod T) Prod.fst (w z.2) z := by
  change _ = (w z.2 z.1).comp (derivAt (A.prod T) A Prod.fst z)
  rw [d_fst]
  by_cases e : ∃ f, SweepEquation w z f
  · obtain ⟨f, h⟩ := e
    have s : SmoothAt T (A.prod T) (fun t => (z.1, t)) z.2 :=
      (smoothAt_const _).pair smoothAt_id
    have hd := d_congr (A := T) (B := TangleCategory.Euclidean 2)
      (show f ∘ (fun t => (z.1, t)) =ᶠ[𝓝 z.2] fun _ => 0 from
        (s.continuous.eventually h.cuts).mp ((still h.mem).mono fun _ m p => p.mpr m))
    have hf : SmoothAt (A.prod T) (TangleCategory.Euclidean 2) f (z.1, z.2) := h.smoothAt
    erw [hf.d_comp s,
      SmoothAt.d_pair (A := T) (x := z.2) (smoothAt_const (B := A) z.1) smoothAt_id, d_const, d_id, d_const] at hd
    have zero u : derivAt (A.prod T) (TangleCategory.Euclidean 2) f z (0, u) = 0 :=
      DFunLike.congr_fun hd u
    rw [← h.sweep]
    ext v : 1
    change _ = w z.2 z.1 v.1
    nth_rw 1 [decompose v]
    rw [map_add, h.test, zero, add_zero]
  · rw [sweepFrame, dite_eq_right e]

lemma sweepFrame_const (b : Frame A) :
    sweepFrame T (fun _ => b) = pullFrame (A.prod T) Prod.fst b :=
  funext fun _ => sweepFrame_static (fun m => Eventually.of_forall fun _ => m)

lemma supp_sliceFrame {T : OpenManifold 1} {b : Frame (A.prod T)}
    {z : (A.prod T).X} (reg : z ∈ TangleCategory.support b → Surjective (b z)) :
    z.1 ∈ TangleCategory.support (sliceFrame z.2 b) ↔ z ∈ TangleCategory.support b := by
  constructor
  · intro h e
    apply h
    ext v : 1
    rw [sliceFrame_apply]
    change b z _ = _
    rw [e]; rfl
  · intro m e
    have hor v : b z (v, 0) = 0 := by
      change b (z.1, z.2) _ = _
      rw [← sliceFrame_apply, e]
      rfl
    let f := ((b z).comp
      (ContinuousLinearMap.inr ℝ (ModelSpace A) (ModelSpace T))).toLinearMap
    have sur : Surjective f := by
      intro y
      obtain ⟨v, h⟩ := reg m y
      rw [decompose v, map_add, hor, zero_add] at h
      exact ⟨v.2, h⟩
    have h := LinearMap.finrank_le_finrank_of_surjective sur
    change Module.finrank ℝ (TangleCategory.Euclidean 2).atlas.E ≤ _ at h
    rw [(TangleCategory.Euclidean 2).atlas.dim, T.atlas.dim] at h
    omega

lemma sweepFrame_unique_scalar {T : OpenManifold 1}
    {w : T.X → Frame A} {b : Frame (A.prod T)} {z : (A.prod T).X}
    (hb : RegularFrameAt (A.prod T) b z)
    (eq : ∀ᶠ y in 𝓝 z, sliceFrame y.2 b y.1 = w y.2 y.1)
    (reg : z.1 ∈ TangleCategory.support (w z.2) → Surjective (w z.2 z.1)) :
    sweepFrame T w z = b z := by
  refine sweepFrame_unique hb ?_ eq.self_of_nhds reg
  filter_upwards [eq, hb.near] with y eq n
  rw [← eq]
  exact (supp_sliceFrame n.surjective).symm

variable {P : OpenManifold k} {s : Set P.X}

abbrev sweepRotate {P A T : Type} (z : P × A × T) : (P × T) × A :=
  ((z.1, z.2.2), z.2.1)

lemma smoothAt_sweepRotate {z} :
    SmoothAt (P.prod (A.prod T)) ((P.prod T).prod A) sweepRotate z :=
  (smoothAt_fst.pair smoothAt_snd.snd).pair smoothAt_snd.fst

lemma DefinesFamilyAt.sweep {w : P.X × T.X → Frame A} {f} {p x t}
    (h : DefinesFamilyAt (P.prod T) A (Prod.fst ⁻¹' s) w f ((p, t), x)) :
    DefinesFamilyAt P (A.prod T) s (fun q => sweepFrame T (curry w q))
      (f ∘ sweepRotate) (p, x, t) := by
  have r := smoothAt_sweepRotate (P := P) (A := A) (T := T) (z := (p, x, t))
  have hf :
      SmoothAt ((P.prod T).prod A) (TangleCategory.Euclidean 2) f (sweepRotate (p, x, t)) := h.1
  refine ⟨hf.comp (A := P.prod (A.prod T)) (B := (P.prod T).prod A)
    (f := sweepRotate) (x := (p, x, t)) r, ?_⟩
  refine (r.continuous.eventually h.near).mono ?_
  rintro ⟨q, y, u⟩ c m
  have c' : DefinesFamilyAt (P.prod T) A (Prod.fst ⁻¹' s) w f ((q, u), y) := c
  have sm := supp_sweepFrame (T := T) (A := A) (w := curry w q) (z := (y, u))
  refine ⟨(c'.test m).trans sm.symm, fun e => ?_⟩
  have mem : y ∈ TangleCategory.support (w (q, u)) := sm.mp e
  obtain ⟨sur, jet⟩ := c'.jet m mem
  let j (z : (A.prod T).X) := ((q, z.2), z.1)
  have sj : SmoothAt (A.prod T) ((P.prod T).prod A) j (y, u) :=
    ((smoothAt_const q).pair smoothAt_snd).pair smoothAt_fst
  have hf' : SmoothAt ((P.prod T).prod A) (TangleCategory.Euclidean 2) f (j (y, u)) := c'.1
  have sg := hf'.comp (A := A.prod T) (B := (P.prod T).prod A) (f := j)
    (x := (y, u)) sj
  have b : SweepEquation (T := T) (curry w q) (y, u) (f ∘ j) := by
    refine ⟨mem, sg, (sj.continuous.eventually c'.near).mono (fun _ k => k.test m), sur, ?_⟩
    intro v
    have si := SmoothAt.d_pair (A := A) (x := y) smoothAt_id (smoothAt_const (B := T) u)
    have d_eq := SmoothAt.d_comp (A := A) (B := A.prod T) (C := TangleCategory.Euclidean 2)
      (x := y) (f := fun x => (id x, u)) sg (smoothAt_id.pair (smoothAt_const _))
    rw [si, d_id, d_const] at d_eq
    exact DFunLike.congr_fun (d_eq.symm.trans jet) v
  exact ⟨show Surjective (sweepFrame T (curry w q) (y, u)) from b.sweep ▸ b.sub, b.sweep⟩

lemma RegularFamilyAt.sweep {w : P.X × T.X → Frame A} {p x t}
    (h : RegularFamilyAt (P.prod T) A (Prod.fst ⁻¹' s) w ((p, t), x)) :
    RegularFamilyAt P (A.prod T) s (fun q => sweepFrame T (curry w q)) (p, x, t) :=
  let ⟨_, h⟩ := h
  ⟨_, h.sweep⟩

lemma RegularFamilyAt.sweep_one {x t}
    (h : RegularFamilyAt T A univ w (t, x)) :
    RegularFrameAt (A.prod T) (sweepFrame T w) (x, t) := by
  have k : RegularFamilyAt (R.prod T) A (Prod.fst ⁻¹' univ)
      (w ∘ Prod.snd) ((0, t), x) :=
    h.reparam (Q := R.prod T) (i := Prod.snd) (p := (0, t)) trivial
      smoothAt_snd.smoothGermWithin (Eventually.of_forall fun _ => trivial)
  exact k.sweep.slice trivial

lemma sweepFrame_pullFrame {b : Frame B} {F : (A.prod T).X → B.X}
    (s : SmoothAt (A.prod T) B F z)
    (hb : RegularFrameAt B b (F z))
    (trans : F z ∈ TangleCategory.support b →
      Surjective (pullFrame A (fun x => F (x, z.2)) b z.1)) :
    sweepFrame T (fun t => pullFrame A (fun x => F (x, t)) b) z =
      pullFrame (A.prod T) F b z := by
  by_cases m : F z ∈ TangleCategory.support b
  · let q : (R.prod T).X := (0, z.2)
    let G (y : (R.prod T).X × A.X) := F (y.2, y.1.2)
    have sg : SmoothAt ((R.prod T).prod A) B G (q, z.1) :=
      s.comp (A := (R.prod T).prod A) (B := A.prod T) (x := (q, z.1))
        (f := fun y => (y.2, y.1.2)) (smoothAt_snd.pair smoothAt_fst.snd)
    obtain ⟨f, p, n⟩ := hb
    have h : DefinesFamilyAt (R.prod T) B (Prod.fst ⁻¹' univ) (fun _ => b) (f ∘ Prod.snd)
        («over» G (q, z.1)) :=
      ⟨p.comp (A := (R.prod T).prod B) (f := Prod.snd)
          (x := «over» G (q, z.1)) smoothAt_snd,
        (continuousAt_snd (p := «over» G (q, z.1)) |>.eventually n).mono fun _ e _ => e⟩
    have a := (h.pull (F := G) (z := (q, z.1)) trivial sg trans).sweep
    have e := (a.jet trivial ((a.test trivial).mp ((h.test trivial).mpr m))).2
    change derivAt (A.prod T) (TangleCategory.Euclidean 2) (f ∘ F) z = _ at e
    rw [p.d_comp s, (n.self_of_nhds.2 m).2] at e
    exact e.symm
  · have e : z.1 ∉ TangleCategory.support (pullFrame A (fun x => F (x, z.2)) b) :=
      not_ne_iff.mpr (pullFrame_mono (b' := 0) (not_ne_iff.mp m))
    have e' : z ∉ TangleCategory.support (sweepFrame T (fun t => pullFrame A (fun x => F (x, t)) b)) :=
      mt supp_sweepFrame.mp e
    exact (not_ne_iff.mp e').trans
      (pullFrame_mono (A := A.prod T) (f := F) (x := z) (b := b)
        (b' := 0) (not_ne_iff.mp m)).symm

end FramedFamily

namespace PhasedTangle
open FramedFamily

variable {P : OpenManifold k} {T : OpenManifold l} {A : OpenManifold m}

abbrev slice (t : T.X) (a : Field (A.prod T)) :=
  gaugePull A (fun x => (x, t)) 1 a

def sweepField (T : OpenManifold l) (a : T.X → Field A) : Field (A.prod T) :=
  makeField (sweepFrame T (fun t => (a t).frame)) (fun z => (a z.2).phase z.1)

lemma slice_sweepField (a : T.X → Field A) (t : T.X) :
    slice t (sweepField T a) = a t :=
  Field.ext (slice_sweepFrame _ _) (funext fun _ => div_one _)

variable {h : PhaseMode} {a : T.X → Field A} {z : (A.prod T).X}

lemma supp_sweepField :
    z ∈ TangleCategory.support (sweepField T a).frame ↔ z.1 ∈ TangleCategory.support (a z.2).frame :=
  supp_sweepFrame

lemma sweepField_germ {b : T.X → Field A}
    (e : ∀ᶠ y in 𝓝 z, a y.2 y.1 = b y.2 y.1) :
    sweepField T a z = sweepField T b z :=
  Fiber.ext (sweepFrame_germ (e.mono fun _ => congrArg Fiber.frame))
    (congrArg (Fiber.phase (A := A)) e.self_of_nhds)

lemma sweepField_static
    (still : z.1 ∈ TangleCategory.support (a z.2).frame → ∀ᶠ t in 𝓝 z.2, z.1 ∈ TangleCategory.support (a t).frame) :
    sweepField T a z = gaugePull (A.prod T) Prod.fst 1 (a z.2) z :=
  Fiber.ext (sweepFrame_static still) (div_one _).symm

lemma sweepField_const (T : OpenManifold l) (b : Field A) :
    sweepField T (fun _ => b) = gaugePull (A.prod T) Prod.fst 1 b :=
  funext fun _ => sweepField_static fun m => Eventually.of_forall fun _ => m

lemma sweepField_unique_scalar {T : OpenManifold 1}
    {a : T.X → Field A} {b : Field (A.prod T)} {z : (A.prod T).X}
    (hb : RegularFrameAt (A.prod T) b.frame z)
    (eq : ∀ᶠ y in 𝓝 z, slice y.2 b y.1 = a y.2 y.1)
    (reg : z.1 ∈ TangleCategory.support (a z.2).frame → Surjective ((a z.2).frame z.1)) :
    sweepField T a z = b z :=
  Fiber.ext (sweepFrame_unique_scalar hb (eq.mono fun _ => congrArg Fiber.frame) reg)
    ((congrArg Fiber.phase eq.self_of_nhds).symm.trans (div_one _))

variable {s : Set P.X}

lemma FamilyCompatibleAt.sweep
    {L : P.X × T.X → A.X → LocalPhases} {a : P.X × T.X → Field A} {p t x}
    (ha : FamilyCompatibleAt h (P.prod T) A (Prod.fst ⁻¹' s) L a
      (Prod.fst ⁻¹' (Prod.fst ⁻¹' s)) ((p, t), x))
    (m : p ∈ s) :
    FamilyCompatibleAt h P (A.prod T) s (fun q z => L (q, z.2) z.1)
      (fun q => sweepField T (curry a q)) (Prod.fst ⁻¹' s) (p, x, t) := by
  refine ⟨ha.regularFrame.sweep, ha.unphased, fun e => ?_⟩
  have ct := (smoothAt_sweepRotate (P := P) (A := A) (T := T) (z := (p, x, t))).continuous
  have r : Tendsto sweepRotate
      (𝓝[Prod.fst ⁻¹' s] (p, x, t))
      (𝓝[Prod.fst ⁻¹' (Prod.fst ⁻¹' s)] (sweepRotate (p, x, t))) :=
    ct.continuousWithinAt.tendsto_nhdsWithin (fun _ => id)
  obtain ⟨f, h⟩ := ha.regularFrame
  exact phase_pull' r
    (((h.phase m).pull' (p := sweepRotate) (y := (p, x, t)) r).symm.trans (h.sweep.phase m)) (ha.phased e)

variable {B : OpenManifold n}

lemma sweepField_gaugePull {b : Field B} {F : (A.prod T).X → B.X}
    (g : (A.prod T).X → Circle)
    (s : SmoothAt (A.prod T) B F z)
    (hb : RegularFrameAt B b.frame (F z))
    (trans : F z ∈ TangleCategory.support b.frame →
      Surjective (pullFrame A (fun x => F (x, z.2)) b.frame z.1)) :
    sweepField T (fun t => gaugePull A (fun x => F (x, t)) (fun x => g (x, t)) b) z =
      gaugePull (A.prod T) F g b z :=
  Fiber.ext (sweepFrame_pullFrame s hb trans) rfl

lemma sweepField_slice {b : Field (A.prod T)}
    (hb : RegularFrameAt (A.prod T) b.frame z)
    (trans : z ∈ TangleCategory.support b.frame → Surjective ((slice z.2 b).frame z.1)) :
    sweepField T (fun t => slice t b) z = b z :=
  (sweepField_gaugePull (z := z) (b := b) 1 smoothAt_id hb trans).trans
    (congrFun (gaugePull_id _) _)

lemma gaugePull_slice {b : Field (B.prod P)} {f : A.X → B.X}
    (g : A.X → Circle) (r : P.X) {x}
    (s : SmoothAt A B f x) :
    gaugePull A f g (slice r b) x = gaugePull A (fun y => (f y, r)) g b x := by
  have h : SmoothAt B (B.prod P) (fun y => (y, r)) (f x) :=
    smoothAt_id.pair (smoothAt_const _)
  rw [slice, gaugePull_comp s h]
  exact gaugePull_germ _ .rfl (one_mul _)

/-- Time+space naturality. -/
lemma sweepField_natural {b : P.X → Field B}
    {f : (A.prod T).X → B.X} {r : T.X → P.X}
    {x : A.X} {t : T.X}
    (g : (A.prod T).X → Circle)
    (sf : SmoothAt (A.prod T) B f (x, t)) (sr : SmoothAt T P r t)
    (hb : RegularFamilyAt P B univ (fun p => (b p).frame) (r t, f (x, t)))
    (trans : f (x, t) ∈ TangleCategory.support (b (r t)).frame →
      Surjective (pullFrame A (fun y => f (y, t)) (b (r t)).frame x)) :
    sweepField T
      (fun u => gaugePull A (fun y => f (y, u)) (fun y => g (y, u)) (b (r u))) (x, t) =
      gaugePull (A.prod T) (fun z => (f z, r z.2)) g (sweepField P b) (x, t) := by
  have e {y : A.X} {u}
      (sy : SmoothAt (A.prod T) B f (y, u)) :
      gaugePull A (fun y => f (y, u)) (fun y => g (y, u)) (b (r u)) y =
      gaugePull A (fun y => (f (y, u), r u)) (fun y => g (y, u)) (sweepField P b) y := by
    have s : SmoothAt A (A.prod T) (fun y => (y, u)) y :=
      smoothAt_id.pair (smoothAt_const _)
    rw [← slice_sweepField b (r u)]
    exact gaugePull_slice _ _ (sy.comp (A := A) (B := A.prod T) (x := y) (f := fun y => (y, u)) s)
  have s : SmoothAt (A.prod T) (B.prod P) (fun z => (f z, r z.2)) (x, t) :=
    sf.pair (sr.comp smoothAt_snd)
  refine Eq.trans (sweepField_germ ?_) (sweepField_gaugePull g s hb.sweep_one ?_)
  · exact sf.near.mono fun _ hy => e hy
  · intro m
    have d_eq := congrArg Fiber.frame (e sf)
    have h := trans (supp_sweepField.mp m)
    exact (congrArg (fun L : ModelSpace A →L[ℝ] Skein.Euclidean 2 => Surjective L) d_eq).mp h

end PhasedTangle

end

end OAI.Geometry.Skein
