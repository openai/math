module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Cart
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles

/-!
# Filled-marking cover over the root line

A filled-marking cover for us will be an algebra over the plus strip
of a `Latch` (later a root latch), finite étale. Here assume only
the analytic covering condition.

* Basic covering properties.
* Further power pullback modeled as a scheme over the field.
* Bridges lift including through this further ramification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic

/-- Filled-marking cover, topological conditions. -/
structure Fill (L : Latch) where
  S : Type
  [ring : CommRing S]
  f : L.A →+* S
  cover : IsFiniteCover (webMap f)

attribute [instance] Fill.ring

namespace Fill

variable {L : Latch} (w : Fill L)

/-- Underlying complex space. -/
abbrev E := TopPB.Obj (webMap w.f) L.plus.atPoint

def ev (e : w.E) : w.S →+* ℂ := e.1.1

def proj (e : w.E) : L.plus.U := e.1.2

lemma sq : TopPB w.ev w.proj (webMap w.f) L.plus.atPoint :=
  TopPB.obj (webMap w.f).continuous <|
    continuous_ringHom_iff.mpr L.plus.continuous_atPoint_apply

lemma cover_proj : IsFiniteCover w.proj := w.cover.pull w.sq

lemma ev_base (e : w.E) :
    (w.ev e).comp w.f = L.plus.atPoint (w.proj e) := e.2

def z (e : w.E) : ℂ := w.proj e

lemma continuous_z : Continuous w.z :=
  continuous_subtype_val.comp w.sq.continuous_snd

/-- Punctured cover. -/
abbrev P := {e : w.E // w.z e ≠ 0}

def loc (e : w.P) : L.U :=
  ⟨_, L.mem_U.mpr ⟨e.2, (w.proj e).2⟩⟩

lemma continuous_loc : Continuous w.loc :=
  (w.continuous_z.comp continuous_subtype_val).subtype_mk _

lemma loc_sq : TopPB Subtype.val w.loc w.proj L.incl where
  continuous_fst := continuous_subtype_val
  continuous_snd := w.continuous_loc
  continuous_right := w.sq.continuous_snd
  continuous_bottom := L.incl.continuous
  w _ := rfl
  exists_lift e x h :=
    have hz : w.z e = x := congrArg Subtype.val h
    ⟨⟨e, hz.trans_ne (L.mem_U.mp x.2).1⟩, rfl, Subtype.ext hz⟩
  ext h _ := Subtype.ext h
  continuous h _ := continuous_induced_rng.mpr h

lemma cover_loc : IsFiniteCover w.loc := w.cover_proj.pull w.loc_sq

abbrev param : Param L.R w.P :=
  (Log.line L).pull w.loc w.continuous_loc

def Over (e : w.E) (r : L.R →+* ℂ) : Prop :=
  (w.ev e).comp w.f = r.comp L.delete

lemma over_param (e : w.P) : w.Over e (w.param e) :=
  (w.ev_base e).trans (L.atPoint_delete (w.loc e)).symm

namespace Over

variable {w} {e : w.E} {r : L.R →+* ℂ} (h : w.Over e r)

include h

lemma eq_delete : r.comp L.delete = L.plus.atPoint (w.proj e) :=
  h.symm.trans (w.ev_base e)

lemma const : r.comp L.minus.C = L.σ :=
  RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, ← L.delete_C]
    exact (DFunLike.congr_fun h.eq_delete _).trans (L.plus.atPoint_C _ _)

lemma z : w.z e = r L.minus.z := by
  rw [← L.delete_z]
  exact ((DFunLike.congr_fun h.eq_delete _).trans (L.plus.atPoint_z _)).symm

lemma ne : w.z e ≠ 0 := h.z.trans_ne (L.unit_z.map r).ne_zero

lemma param : w.param ⟨e, h.ne⟩ = r := by
  let e' : w.P := ⟨e, h.ne⟩
  have h' := w.over_param e'
  exact L.minus.ext (DFunLike.congr_fun (h'.const.trans h.const.symm)) (h'.z.symm.trans h.z)

end Over

/-! ## Further power pullback -/

variable (n : ℕ+)

/-- After a root base change, scheme of markings over K. -/
@[instance_reducible]
def marked : Sch L.K :=
  ((Sch.spec w.f).bc (L.powerA n)).restrict (L.root n).plus.C

/-- Root ring evaluation. -/
@[instance_reducible]
def coord : (w.marked n).PointMap (L.root n).A where
  app _ x := x.1.val
  naturality _ _ _ := rfl

/-- Function evaluation. -/
@[instance_reducible]
def value : (w.marked n).PointMap w.S where
  app _ x := x.2.val
  naturality _ _ _ := rfl

abbrev Points := (w.marked n).pt L.σ

def ν (x : w.Points n) : (L.root n).plus.U :=
  ⟨(w.coord n).app _ x (L.root n).plus.z, (L.root n).plus.hom_mem x.1.2⟩

lemma continuous_ν : Continuous (w.ν n) :=
  ((w.coord n).continuous_app L.σ (L.root n).plus.z).subtype_mk _

lemma coord_eq (x : w.Points n) :
    (w.coord n).app _ x = (L.root n).plus.atPoint (w.ν n x) :=
  ((L.root n).plus.hom_eq x.1.2).symm

lemma value_base (x : w.Points n) :
    ((w.value n).app _ x).comp w.f = L.plus.atPoint (L.powPointA n (w.ν n x)) := by
  rw [← L.atPoint_powerA, ← w.coord_eq]
  exact x.2.2

def π (x : w.Points n) : w.E :=
  ⟨((w.value n).app _ x, L.powPointA n (w.ν n x)), w.value_base n x⟩

lemma points_ext {x y : w.Points n} (h : x.1.val = y.1.val) (h' : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := x
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := y
  cases h
  cases h'
  rfl

lemma continuous_points {D : Type} [TopologicalSpace D] {g : D → w.Points n}
    (hp : ∀ r, Continuous (fun d ↦ (g d).1.val r))
    (hq : ∀ r, Continuous (fun d ↦ (g d).2.val r)) :
    Continuous g := by
  let x : (w.marked n).pt (Sch.plotRing L.σ D) :=
    ⟨⟨Sch.curveHom (fun d ↦ (g d).1.val) hp,
       RingHom.ext fun r ↦ ContinuousMap.ext fun d ↦ DFunLike.congr_fun (g d).1.2 r⟩,
     ⟨Sch.curveHom (fun d ↦ (g d).2.val) hq,
       RingHom.ext fun r ↦ ContinuousMap.ext fun d ↦ DFunLike.congr_fun (g d).2.2 r⟩⟩
  refine (Sch.continuous_plotEval x).congr ?_
  intro d
  rfl

lemma sq_ν : TopPB (w.π n) (w.ν n) w.proj (L.powPointA n) where
  continuous_fst := w.sq.continuous
    ((w.value n).param L.σ).continuous_val
    ((L.powPointA n).continuous.comp (w.continuous_ν n))
  continuous_snd := w.continuous_ν n
  continuous_right := w.sq.continuous_snd
  continuous_bottom := (L.powPointA n).continuous
  w _ := rfl
  exists_lift e b h := by
    have he := w.ev_base e
    rw [h, ← L.atPoint_powerA] at he
    let x : w.Points n :=
      ⟨⟨(L.root n).plus.atPoint b, RingHom.ext ((L.root n).plus.atPoint_C b)⟩,
       ⟨w.ev e, he⟩⟩
    have hx : w.ν n x = b :=
      Subtype.ext ((L.root n).plus.atPoint_z b)
    exact ⟨x, w.sq.ext rfl ((congrArg (L.powPointA n) hx).trans h.symm), hx⟩
  ext h h' := w.points_ext n
    ((w.coord_eq n _).trans ((congrArg _ h').trans (w.coord_eq n _).symm)) (congrArg w.ev h)
  continuous h h' :=
    w.continuous_points n (fun r ↦
      (((L.root n).plus.continuous_atPoint_apply r).comp h').congr
        fun _ ↦ DFunLike.congr_fun (w.coord_eq n _).symm r)
      (continuous_ringHom_iff.mp (w.sq.continuous_fst.comp h))

lemma cover_ν : IsFiniteCover (w.ν n) := w.cover_proj.pull (w.sq_ν n)

lemma lift_center {θ : w.S →+* ℂ}
    (hθ : θ.comp w.f = L.plus.atPoint L.zero) :
    ∃ c, w.z (w.π n c) = 0 ∧ w.ev (w.π n c) = θ := by
  let e : w.E := ⟨(θ, L.zero), hθ⟩
  obtain ⟨c, hc, -⟩ := (w.sq_ν n).exists_lift e (L.root n).zero (L.powPointA_zero n).symm
  exact ⟨c, congrArg w.z hc, congrArg w.ev hc⟩

lemma z_π (x : w.Points n) :
    w.z (w.π n x) = (w.ν n x : ℂ)^(n : ℕ) := rfl

lemma exists_bridge (t : Tip L.U) (c : w.Points n) (hc : w.z (w.π n c) = 0) :
    ∃ d, Nonempty (Bridge t (w.z ∘ w.π n) c d) := by
  rw [w.z_π] at hc
  obtain ⟨d, ⟨B⟩⟩ := Bridge.exists_cover (t.root n) (w.cover_ν n).isCoveringMap
    (z := fun x ↦ (w.ν n x : ℂ)) (fun _ ↦ rfl) (eq_zero_of_pow_eq_zero hc)
  exact ⟨d, ⟨B.pow t n (fun _ ↦ rfl)⟩⟩

lemma ev_π_map (g : ℂ →+* ℂ) (hg : g.comp L.σ = L.σ)
    (x : w.Points n) :
    w.ev (w.π n ((w.marked n).map g hg x)) = g.comp (w.ev (w.π n x)) := rfl

lemma z_π_map (g : ℂ →+* ℂ) (hg : g.comp L.σ = L.σ)
    (x : w.Points n) :
    w.z (w.π n ((w.marked n).map g hg x)) = g (w.z (w.π n x)) :=
  (map_pow g (w.ν n x : ℂ) _).symm

lemma over_π_map (g : ℂ →+* ℂ) (hg : g.comp L.σ = L.σ)
    (x : w.Points n) (r : L.R →+* ℂ) :
    w.Over (w.π n ((w.marked n).map g hg x)) (g.comp r) ↔ w.Over (w.π n x) r :=
  ⟨fun h ↦ RingHom.ext (fun _ ↦ g.injective (DFunLike.congr_fun h _)),
   fun h ↦ congrArg (fun q ↦ g.comp q) h⟩

end Fill
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
