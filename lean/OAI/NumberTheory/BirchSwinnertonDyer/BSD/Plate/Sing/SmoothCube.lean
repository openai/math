module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
Smooth cube shape.

We may take global smooth extensions on ℝⁿ (equivalently, smooth on
some neighborhood of the cube). In particular no corners calculus is
needed to define the integrals later.
-/

open Topology Filter
open scoped unitInterval ContDiff

variable {m n : ℕ}
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Stage X} {B : Stage Y} {C : Stage Z} {f : X → Y}

/-- Cube in ambient space. -/
def Box.toReal (x : Box n) (i : Fin n) : ℝ := x i

abbrev boxRoom (n : ℕ) := Room (Fin n → ℝ)

theorem Box.continuous_toReal : Continuous (@toReal n) :=
  continuous_pi fun _ => continuous_subtype_val.comp (continuous_apply _)

theorem Box.toReal_mem (x : Box n) : x.toReal ∈ Set.Icc 0 1 :=
  ⟨fun i => (x i).property.1,fun i => (x i).property.2⟩

theorem Box.range_toReal : Set.range (@toReal n) = Set.Icc 0 1 := by
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.toReal_mem,
    fun h => ⟨fun i => ⟨x i,h.1 i,h.2 i⟩,rfl⟩⟩

theorem Box.toReal_ins (x : Box n) (i : Fin (n+1)) (t : I) :
    (x.ins i t).toReal = i.insertNth (t : ℝ) x.toReal := by
  funext j
  induction j using Fin.succAboveCases i <;> simp [toReal]

theorem Blend.exists_contDiff {p : Box n → I} (h : Blend p) :
    ∃ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ ∀ x : Box n, u x.toReal = p x := by
  induction h with
  | proj i => exact ⟨fun z => z i,by fun_prop,fun _ => rfl⟩
  | const t => exact ⟨fun _ => t,contDiff_const,fun _ => rfl⟩
  | comb _ _ _ hf hg hh =>
    obtain ⟨u,du,eu⟩ := hf
    obtain ⟨v,dv,ev⟩ := hg
    obtain ⟨w,dw,ew⟩ := hh
    exact ⟨fun x => (1 - w x) * u x + w x * v x,by fun_prop,
      fun x => by beta_reduce; rw [eu,ev,ew]; rfl⟩

theorem Blends.exists_smooth {p : Box n → Box m} (h : Blends p) :
    ∃ u, (boxRoom n).Smooth (boxRoom m) u ∧
      ∀ x : Box n, u x.toReal = (p x).toReal := by
  choose u d e using fun i => (h i).exists_contDiff
  exact ⟨fun x i => u i x,Stage.smooth_room_iff.mpr (contDiff_pi.mpr d),
    fun x => funext fun i => e i x⟩

/-- Smooth if given by restriction of a smooth map on Euclidean space. -/
def SmoothCube (A : Stage X) (c : Box n → X) : Prop :=
  ∃ u, (boxRoom n).Smooth A u ∧ ∀ x : Box n, u x.toReal = c x

namespace SmoothCube
variable {c : Box n → X}

theorem mk {u : (Fin n → ℝ) → X} (hu : (boxRoom n).Smooth A u) :
    SmoothCube A (u ∘ Box.toReal) :=
  ⟨_,hu,fun _ => rfl⟩

theorem continuous (hc : SmoothCube A c) : Continuous c := by
  obtain ⟨u,h,e⟩ := hc
  exact (h.continuous.comp Box.continuous_toReal).congr e

theorem const (A : Stage X) (x : X) : SmoothCube A (fun _ : Box n => x) :=
  mk ((boxRoom n).smooth_const A)

theorem clamp {s : Set (Fin n → ℝ)} (h : ∀ x : Box n, s ∈ 𝓝 x.toReal) :
    ∃ g : (Fin n → ℝ) → (Fin n → ℝ), (boxRoom n).Smooth (boxRoom n) g ∧
      (∀ z, g z ∈ s) ∧ (∀ x : Box n, ∀ᶠ z in 𝓝 x.toReal, g z = z) := by
  let K := Set.range (@Box.toReal n)
  have hK : IsCompact K := isCompact_range Box.continuous_toReal
  have hu : K ⊆ interior s := by rintro _ ⟨x,rfl⟩; exact mem_interior_iff_mem_nhds.mpr (h x)
  let p (z : ℝ × (Fin n → ℝ)) := z.1 • z.2
  have hp : Set.Icc 0 1 ×ˢ K ⊆ p ⁻¹' (interior s) := by
    rintro ⟨t,z⟩ ⟨ht,x,rfl⟩
    refine hu ?_
    exact ⟨fun i => (⟨t,ht⟩ : I) * x i,rfl⟩
  obtain ⟨u,v,_,ov,su,sv,sub⟩ := generalized_tube_lemma isCompact_Icc hK
    (isOpen_interior.preimage (continuous_fst.smul continuous_snd)) hp
  obtain ⟨f,hf,bf,fv,one⟩ := (boxRoom n).cutoff hK.isClosed (fun x hx => ov.mem_nhds (sv hx))
  refine ⟨fun z => f z • z,
    Stage.smooth_room_iff.mpr (hf.contDiff.smul contDiff_id), fun z => ?_, fun x => ?_⟩
  · by_cases hz : f z = 0
    · beta_reduce; rw [hz,zero_smul]; exact interior_subset (hu ⟨0,rfl⟩)
    · exact interior_subset (@sub (f z,z) ⟨su (bf z),fv (subset_tsupport _ hz)⟩)
  · filter_upwards [one _ ⟨x,rfl⟩] with z hz
    simp [hz]

/-- Smooth near the cube suffices. -/
theorem of_near {u : (Fin n → ℝ) → X}
    (hu : ∀ x : Box n, (boxRoom n).SmoothAt A u x.toReal)
    (e : ∀ x : Box n, u x.toReal = c x) :
    SmoothCube A c := by
  obtain ⟨g,hg,hg',he⟩ := clamp (s := {x | (boxRoom n).SmoothAt A u x})
    (fun x => (hu x).eventually)
  exact ⟨u ∘ g, fun z => (hg z).trans (hg' z),
    fun x => (congrArg u (he x).self_of_nhds).trans (e x)⟩

theorem post (hc : SmoothCube A c) (hf : ∀ x, A.SmoothAt B f (c x)) :
    SmoothCube B (f ∘ c) := by
  obtain ⟨u,hu,e⟩ := hc
  exact of_near (u := f ∘ u) (fun x => (hu _).trans (by rw [e]; exact hf x))
    (fun x => congrArg f (e x))

theorem pre (hc : SmoothCube A c) {p : Box m → Box n} (hp : Blends p) :
    SmoothCube A (c ∘ p) := by
  obtain ⟨u,hu,e⟩ := hc
  obtain ⟨v,hv,ev⟩ := hp.exists_smooth
  exact ⟨u ∘ v,hv.trans hu,fun x => (congrArg u (ev x)).trans (e (p x))⟩

/-- An extension staying in a prescribed open neighborhood. -/
theorem exists_in (hc : SmoothCube A c) {s : Set X} (hs : ∀ x, s ∈ 𝓝 (c x)) :
    ∃ u, (boxRoom n).Smooth A u ∧ (∀ x : Box n, u x.toReal = c x) ∧ (∀ z, u z ∈ s) := by
  obtain ⟨u,hu,e⟩ := hc
  obtain ⟨g,hg,hg',he⟩ := clamp (s := u ⁻¹' s)
    (fun x => hu.continuous.continuousAt.preimage_mem_nhds (by rw [e]; exact hs x))
  exact ⟨u ∘ g,hg.trans hu,fun x => (congrArg u (he x).self_of_nhds).trans (e x),hg'⟩

end SmoothCube

/-- Shape for cubical chains. -/
def smShape (A : Stage X) : Shape X where
  good := SmoothCube A
  pre := fun hc => hc.pre

theorem sm_map (hf : A.Smooth B f) : (smShape A).Map (smShape B) f :=
  fun _ _ hc => SmoothCube.post hc (fun _ => hf _)

theorem sm_forget (A : Stage X) : (smShape A).Map (space X) id :=
  fun _ _ hc => SmoothCube.continuous hc

/-- Chains on smooth cubes. -/
abbrev SmCh (A : Stage X) := (smShape A).ch

abbrev smPush (hf : A.Smooth B f) : (SmCh A).Hom (SmCh B) :=
  Shape.mapCh (sm_map hf)

abbrev forgetCh (A : Stage X) : (SmCh A).Hom (Ch X) :=
  Shape.mapCh (sm_forget A)

variable {u v : (Fin n → ℝ) → X}

/-- The cube given by a smooth map ℝⁿ → X. -/
def sCube (hu : (boxRoom n).Smooth A u) : SmCh A :=
  Shape.Cube.gen ⟨_,SmoothCube.mk hu⟩

theorem sCube_congr (hu : (boxRoom n).Smooth A u) (hv : (boxRoom n).Smooth A v)
    (e : ∀ x : Box n, u x.toReal = v x.toReal) :
    sCube hu = sCube hv :=
  congrArg Shape.Cube.gen (Shape.Cube.ext e)

theorem sCube_zero (hu : (boxRoom n).Smooth A u) (h : Degen (u ∘ Box.toReal)) :
    sCube hu = 0 :=
  Shape.Cube.gen_zero _ h

theorem deg_sCube (hu : (boxRoom n).Smooth A u) :
    (SmCh A).Deg (-n) (sCube hu) :=
  Shape.Cube.deg_gen _

theorem forgetCh_sCube (hu : (boxRoom n).Smooth A u) :
    forgetCh A (sCube hu) = cube (hu.continuous.comp Box.continuous_toReal) :=
  Shape.mapCh_gen (sm_forget A) _

theorem smPush_sCube (hf : A.Smooth B f) (hu : (boxRoom n).Smooth A u) :
    smPush hf (sCube hu) = sCube (hu.trans hf) :=
  Shape.mapCh_gen (sm_map hf) _

theorem forgetCh_smPush (hf : A.Smooth B f) (z) :
    forgetCh B (smPush hf z) = push hf.continuous (forgetCh A z) := by
  rw [Shape.mapCh_mapCh, push, Shape.mapCh_mapCh]

theorem insRoom (i : Fin (n+1)) (t : ℝ) :
    (boxRoom n).Smooth (boxRoom (n+1)) (Fin.insertNth (α := fun _ => ℝ) i t) := by
  refine Stage.smooth_room_iff.mpr (contDiff_pi.mpr fun j => ?_)
  induction j using Fin.succAboveCases i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => t))
  · rename_i j
    simp only [Fin.insertNth_apply_succAbove]
    fun_prop

@[simp] theorem d_sCube_zero {u : (Fin 0 → ℝ) → X} (hu : (boxRoom 0).Smooth A u) :
    (SmCh A).d (sCube hu) = 0 := Shape.Cube.d_gen_zero _

theorem d_sCube {u : (Fin (n+1) → ℝ) → X} (hu : (boxRoom (n+1)).Smooth A u) :
    (SmCh A).d (sCube hu) =
      ∑ i : Fin (n+1), tw (i.val : ℤ)
        (sCube ((insRoom i 1).trans hu) - sCube ((insRoom i 0).trans hu)) := by
  let c : (smShape A).Cube _ := ⟨_,SmoothCube.mk hu⟩
  have h i (t : I) : (c.face i t).gen = sCube ((insRoom i t).trans hu) := by
    refine congrArg Shape.Cube.gen (Shape.Cube.ext fun x => ?_)
    exact congrArg u (Box.toReal_ins ..)
  change (SmCh A).d c.gen = _
  simp [c.d_gen,h]

theorem exists_sCube (c : (smShape A).Cube n) :
    ∃ (u : (Fin n → ℝ) → X) (hu : (boxRoom n).Smooth A u),
      c.gen = sCube hu := by
  obtain ⟨u,hu,e⟩ := c.good
  exact ⟨_,hu,(congrArg Shape.Cube.gen (Shape.Cube.ext e)).symm⟩

@[elab_as_elim]
theorem SmCh_induction {p : SmCh A → Prop} (z : SmCh A)
    (zero : p 0)
    (cube : ∀ n u (hu : (boxRoom n).Smooth A u), p (sCube hu))
    (neg : ∀ x, p x → p (-x))
    (add : ∀ x y, p x → p y → p (x+y)) : p z := by
  refine Shape.chain_ind z zero ?_ neg add
  intro n c
  obtain ⟨_,_,e⟩ := exists_sCube c
  rw [e]
  exact cube ..

theorem delRoom (i : Fin (n+1)) :
    (boxRoom (n+1)).Smooth (boxRoom n) (Fin.removeNth (α := fun _ => ℝ) i) := by
  refine Stage.smooth_room_iff.mpr (contDiff_pi.mpr fun j => ?_)
  change ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ => x (i.succAbove j))
  fun_prop

/-- Define a functional by values on smooth maps, insensitive to extension
outside the cube and zero on degeneracies. -/
theorem exists_sCube_lift {M : Type} [AddCommGroup M]
    (p : ∀ k f, (boxRoom k).Smooth A f → M)
    (same : ∀ k f g hf hg, Set.EqOn f g (Set.Icc 0 1) → p k f hf = p k g hg)
    (degenerate : ∀ k f (hf : (boxRoom k).Smooth A f) i,
      p (k+1) _ ((delRoom i).trans hf) = 0) :
    ∃ u : SmCh A →+ M, ∀ k f hf, u (sCube hf) = p k f hf := by
  have degen (k) (f : (Fin k → ℝ) → X) hf (h : Degen (f ∘ Box.toReal)) :
      p k f hf = 0 := by
    cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨i,hi⟩ := h
      symm
      refine (degenerate k _ ((insRoom i 0).trans hf) i).symm.trans ?_
      apply same
      rw [← Box.range_toReal]
      rintro _ ⟨x,rfl⟩
      have e := hi.ins_del x 0
      rw [Function.comp_apply, Box.toReal_ins] at e
      exact e
  choose u hu e using fun k (c : (smShape A).Cube k) =>
    (show SmoothCube A c from c.good)
  refine ⟨Shape.chainLift (fun k c => p k _ (hu k c)), fun k f hf => ?_⟩
  let c : (smShape A).Cube k := ⟨_,SmoothCube.mk hf⟩
  have same' : p k _ (hu k c) = p k f hf := by
    apply same
    rw [← Box.range_toReal]
    rintro _ ⟨x,rfl⟩
    exact e k c x
  refine (Shape.chainLift_gen _ c ?_).trans same'
  exact fun h => same'.trans (degen k f hf h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
