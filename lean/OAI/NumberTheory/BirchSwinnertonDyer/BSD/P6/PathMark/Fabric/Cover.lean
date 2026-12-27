module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Push
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Functorial cover by vector bundles

For maps admitting sufficiently positive twists, e.g. towers of double patches,
over an affine Dedekind base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Y Z : QP ℚ} {F G H : Fabric X}
  {p : X ⟶ Y} {q : Y ⟶ Z}

structure Abundant (p : X ⟶ Y) (l : Filter (Scale X)) : Prop where
  bright {F : Fabric X} : F.Co → ∀ᶠ d in l, F.Bright p d
  fluent {F G H : Fabric X} {f : F ⟶ G} {g : G ⟶ H} :
    Short f g → G.Co → ∀ᶠ d in l, Fluent f g p d

/-- There are arbitrarily ample twists. -/
def Ample (p : X ⟶ Y) : Prop :=
  ∃ l : Filter (Scale X), l.NeBot ∧ Abundant p l

theorem ample_id : Ample (𝟙 X) :=
  ⟨⊤,inferInstance, ⟨fun k ↦ .of_forall k.bright_id,
    fun k _ ↦ .of_forall k.fluent_id⟩⟩

theorem Ample.comp (a : Ample p) (b : Ample q) : Ample (p ≫ q) := by
  obtain ⟨l,_,hl⟩ := a
  obtain ⟨m,_,hm⟩ := b
  refine ⟨l.bind fun d ↦ m.map fun e ↦ d * Scale.pull p e, ?_, ⟨?_,?_⟩⟩
  · rw [neBot_iff,Ne, ←empty_mem_iff_bot]
    intro h
    obtain ⟨_,k⟩ := (eventually_bind.mp (show ∀ᶠ _ in _, False from h)).exists
    exact (eventually_map.mp k).exists.choose_spec
  · exact fun k ↦ eventually_bind.mpr <| (hl.bright k).mono fun _ h ↦
      eventually_map.mpr <| (hm.bright h.1).mono fun _ ↦ h.comp
  · exact fun s k ↦ eventually_bind.mpr <| ((hl.fluent s k).and (hl.bright k)).mono
      fun _ h ↦ eventually_map.mpr <| (hm.fluent h.1 h.2.1).mono fun _ ↦ fluent_comp

variable {c : Y.space.AffChart}

/-- Determination by values on a locus. -/
def Determined (F : Fabric X) (S : Set X.space.All) : Prop :=
  ∀ ⦃x v⦄, F.Valid v x → (∀ᶠ y in 𝓝 x, y ∈ S → v y = 0) → v x = 0

abbrev locus (p : X ⟶ Y) (c : Y.space.AffChart) (r : c.S) : Set X.space.All :=
  {x | c.value r (p.hom.allApp x) ≠ 0}

/-- Coherent with vertical torsion-freeness over an affine base. -/
structure Ready (F : Fabric X) (p : X ⟶ Y) (c : Y.space.AffChart) : Prop where
  co : F.Co
  det (r : c.S) : r ≠ 0 → F.Determined (locus p c r)

/-- Base hypotheses for a full resolution step. -/
structure Base (p : X ⟶ Y) (c : Y.space.AffChart) : Prop where
  full (y) : y ∈ c.region
  dedekind : IsDedekindDomain c.S
  dense (r : c.S) : r ≠ 0 → Dense (locus p c r)

theorem Ready.ker (k : F.Ready p c) (f : F ⟶ G) : (ker f).Ready p c :=
  ⟨k.co.ker f, fun r hr _ _ hv ↦ k.det r hr hv.1⟩

theorem Determined.twist {S} (h : F.Determined S) (d : Scale X) :
    (F.twist d).Determined S := by
  intro x v hv e
  rw [valid_twist,Units.smul_def] at hv
  have := h hv (e.mono fun _ k t ↦ by rw [Pi.smul_apply',k t,smul_zero])
  rw [Pi.smul_apply',smul_eq_zero] at this
  exact this.resolve_left (unitField_ne _ _)

theorem Ready.twist (h : F.Ready p c) (d : Scale X) :
    (F.twist d).Ready p c :=
  ⟨h.co.twist d,fun r hr ↦ (h.det r hr).twist d⟩

theorem Ribbon.determined (h : F.Ribbon) {S} (k : Dense S) : F.Determined S := by
  intro x v hv e
  obtain ⟨_,_,s,hs⟩ := h x
  obtain ⟨a,ha,r⟩ := hs.self_of_nhds.spans hv
  have z i : a i x = 0 := by
    by_contra t
    obtain ⟨y,⟨⟨⟨he,hr⟩,hy⟩,hn⟩,hS⟩ := mem_closure_iff_nhds.mp (k x) _
      (((e.and r).and hs).and ((ha i).eventually_ne t))
    exact hn (Fintype.linearIndependent_iff.mp hy.linear (fun j ↦ a j y) (hr.trans (he hS)) i)
  rw [← r.self_of_nhds]
  simp [z]

theorem Ribbon.ready (h : F.Ribbon) (b : Base p c) : F.Ready p c :=
  ⟨h.pack.co,fun r hr ↦ h.determined (b.dense r hr)⟩

theorem Ready.pack_push (h : F.Ready p c) (b : Base p c)
    (k : (F.push p).Co) : (F.push p).Pack := by
  have := b.dedekind
  have := k.finite c
  have z {r : c.S} (hr : r ≠ 0) (s : (F.push p).Sect c) (e : r • s = 0) : s = 0 := by
    have k x (hx : x ∈ locus p c r) : F.unpack p s.val x = 0 := by
      have eq := congrArg (fun t ↦ F.unpack p t.val x) e
      exact (smul_eq_zero.mp (show c.value r (p.hom.allApp x) • F.unpack p s.val x = 0 from eq)).resolve_left hx
    exact Sect.ext (fun _ _ ↦ push_zero fun _ _ ↦ h.det r hr
      (unpack_valid (s.valid (b.full _))) (.of_forall k))
  have : Module.IsTorsionFree c.S ((F.push p).Sect c) :=
    ⟨fun _ hr s t e ↦ sub_eq_zero.mp (z hr.ne_zero _ (by rw [smul_sub]; exact sub_eq_zero.mpr e))⟩
  have := Module.finitePresentation_of_finite c.S ((F.push p).Sect c)
  exact k.pack fun _ ↦ ⟨c,b.full _,Module.Flat.projective_of_finitePresentation⟩

/-- The polished-push evaluation. -/
def polishedEval (F : Fabric X) (p : X ⟶ Y) :
    (F.push p).polish.pull p ⟶ F :=
  (F.push p).glean.pull p ≫ F.eval p

theorem polishedEval_nat (p : X ⟶ Y) (f : F ⟶ G) :
    (f.push p).polish.pull p ≫ G.polishedEval p =
      F.polishedEval p ≫ f := by
  rw [polishedEval,polishedEval,←Category.assoc]
  change ((f.push p).polish ≫ (G.push p).glean).pull p ≫ _ = _
  rw [polish_glean]
  rfl

theorem Relative.thick (k : F.Relative p) : Thick (F.polishedEval p) :=
  ((F.push p).clean_glean.2.pull p).comp k

/-- The covering functor: on suitably positive twists,
a bundle surjecting on germs. -/
def canopy (p : X ⟶ Y) (d : Scale X) : Fabric X ⥤ Fabric X :=
  twisting d ⋙ pushing p ⋙ polishing Y ⋙ pulling p ⋙ twisting d⁻¹

def unwind (F : Fabric X) (d : Scale X) : (F.twist d).twist d⁻¹ ⟶ F :=
  ⟨fun _ ↦ .id,fun k ↦ (F.valid_untwist d _ _).mp k⟩

def canopyEval (p : X ⟶ Y) (d : Scale X) : canopy p d ⟶ 𝟭 (Fabric X) where
  app F := ((F.twist d).polishedEval p).twist d⁻¹ ≫ F.unwind d
  naturality F G f := by
    change ((((f.twist d).push p).polish.pull p ≫
      (G.twist d).polishedEval p).twist d⁻¹ ≫ G.unwind d) = _
    rw [polishedEval_nat]; rfl

/-- The syzygy functor. -/
def syzygy (p : X ⟶ Y) (d : Scale X) : Fabric X ⥤ Fabric X :=
  kerFun (canopyEval p d)

def sysInc (p : X ⟶ Y) (d : Scale X) : syzygy p d ⟶ canopy p d :=
  kerNat (canopyEval p d)

/-- Conditions on a twist for a resolution step. -/
structure Step (p : X ⟶ Y) (c : Y.space.AffChart) (d : Scale X)
    (F : Fabric X) : Prop where
  pack : ((canopy p d).obj F).Pack
  ready : Ready ((syzygy p d).obj F) p c
  short : Short ((sysInc p d).app F) ((canopyEval p d).app F)

structure StepMap (p : X ⟶ Y) (d : Scale X) (f : F ⟶ G) (g : G ⟶ H) : Prop where
  canopy_short : Short ((canopy p d).map f) ((canopy p d).map g)
  syzygy_short : Short ((syzygy p d).map f) ((syzygy p d).map g)

variable {d : Scale X}

private theorem canopy_ribbon (b : Base p c) (h : F.Ready p c) (k : F.Bright p d) :
    ((canopy p d).obj F).Ribbon :=
  (((h.twist d).pack_push b k.1).ribbon.pull p).twist _

theorem Bright.step (b : Base p c) (h : F.Ready p c) (k : F.Bright p d) : Step p c d F where
  pack := (canopy_ribbon b h k).pack
  ready := ((canopy_ribbon b h k).ready b).ker _
  short := by
    have u : Thick (F.unwind d) := fun _ v hv ↦
      ⟨v,(F.valid_untwist d _ _).mpr hv,.of_forall fun _ ↦ rfl⟩
    have e : Thick ((canopyEval p d).app F) := (k.2.thick.twist _).comp u
    exact e.short

/-- For any finite list, some twist supports a functorial
resolution step across the list. -/
theorem Ample.steps (h : Ample p) (b : Base p c) :
    ∃ l : Filter (Scale X), l.NeBot ∧
      (∀ {F}, Ready F p c → ∀ᶠ d in l, Step p c d F) ∧
      (∀ {F G H : Fabric X} {f : F ⟶ G} {g : G ⟶ H},
        Short f g → F.Ready p c → G.Ready p c → H.Ready p c →
        ∀ᶠ d in l, StepMap p d f g) := by
  obtain ⟨l,ne,a⟩ := h
  refine ⟨l,ne,fun h ↦ (a.bright h.co).mono fun _ ↦ Bright.step b h,?_⟩
  intro F G H f g s u v w
  filter_upwards [a.bright u.co, a.bright v.co, a.bright w.co, a.fluent s v.co]
    with d i j k t
  unfold Fluent at t
  have r : Short ((canopy p d).map f) ((canopy p d).map g) :=
    (t.polish.ribbon_pull ((u.twist d).pack_push b i.1).ribbon
      ((v.twist d).pack_push b j.1).ribbon ((w.twist d).pack_push b k.1).ribbon p).twist _
  exact ⟨r, ker_short r s (i.step b u).short.thick
    ((canopyEval p d).naturality f) ((canopyEval p d).naturality g)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
