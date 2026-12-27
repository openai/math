module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.TurnAxis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FormsSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageInverse

/-!
Orientation on a manifold. Smoothness via local positive calibration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem Axis.Preserves.warm_iff {E F : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {o : Axis E} {p : Axis F} {f : E →ₗ[ℝ] F} (hf : o.Preserves p f) {c : Blade F} :
    p.Warm c ↔ o.Warm (Blade.pull f c) := by
  rw [Axis.warm_iff,Axis.warm_iff,hf.pos_iff,map_add,Blade.pull_bar]

theorem Axis.isOpen_warm (o : Axis E) : IsOpen {a | o.Warm a} := by
  obtain ⟨vs,h⟩ := o.exists_frame
  simp only [h.warm_iff]
  exact isOpen_lt continuous_const
    (Complex.continuous_re.comp (Blade.eval vs).continuous_of_finiteDimensional)

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

/-- Orientation, requiring positive orientation at 0-dimensional points. -/
structure Orientation (M : Stage X) where
  axis (x : X) : Axis (M.Tx x)
  calibrate (x : X) : ∃ a : M.Form, M.Good a x ∧ ∀ᶠ y in 𝓝 x, (axis y).Pos (a y)

namespace Orientation

variable {o o' : M.Orientation} {p : N.Orientation} {q : P.Orientation} {r : Q.Orientation}
variable {f f' : X → Y} {g : Y → Z} {u : Y → X}
variable {s t : ℝ}

@[ext]
theorem ext (h : ∀ x, o.axis x = o'.axis x) : o = o' := by
  cases o; cases o'; congr; exact funext h

abbrev Pos (o : M.Orientation) (x : X) : Blade (M.Tx x) → Prop := (o.axis x).Pos
abbrev Nonneg (o : M.Orientation) (x : X) : Blade (M.Tx x) → Prop := (o.axis x).Nonneg
abbrev Warm (o : M.Orientation) (x : X) : Blade (M.Tx x) → Prop := (o.axis x).Warm

theorem Warm.eventually {a : M.Form} (hx : o.Warm x (a x)) (ha : M.Good a x) :
    ∀ᶠ y in 𝓝 x, o.Warm y (a y) := by
  obtain ⟨b,hb,hpos⟩ := o.calibrate x
  have h := M.chart x
  let t : Axis (M.Model x) := (o.axis x).map h.equiv
  have hp : t.Preserves (o.axis x) h.equiv.symm.toLinearMap := Axis.preserves_map_symm ..
  have aux {c : M.Form} (hc : M.Good c x) (hw : o.Warm x (c x)) :
      ∀ᶠ y in 𝓝 x, t.Warm (M.screen (M.coord x) (M.param x) y (c y)) :=
    (h.good_screen_iff.mp hc).continuousAt.eventually
      (t.isOpen_warm.eventually_mem (hp.warm_iff.mp hw))
  filter_upwards [aux ha hx, aux hb hpos.self_of_nhds.warm, hpos,h.eventually]
    with y hya hyb hy k
  have hky : t.Preserves (o.axis y) k.equiv.symm.toLinearMap := by
    apply (hy.warm.signed_iff k.dim_eq.symm (by simp)).mpr
    rw [one_smul]
    exact hyb
  exact hky.warm_iff.mpr hya

/-- Smooth with invertible differential at x of sign s. -/
structure SignedAt (o : M.Orientation) (p : N.Orientation) (f : X → Y) (x : X) (s : ℝ) :
    Prop where
  smooth : M.SmoothAt N f x
  signed : (o.axis x).Signed (p.axis (f x)) (M.D N f x) s

/-- Orientation-preserving at x. -/
abbrev PreservesAt (o : M.Orientation) (p : N.Orientation) (f : X → Y) (x : X) : Prop :=
  o.SignedAt p f x 1

def Preserves (o : M.Orientation) (p : N.Orientation) (f : X → Y) : Prop :=
  ∀ x, o.PreservesAt p f x

theorem signedAt_iff (he : f x = y) :
    o.SignedAt p f x s ↔ M.SmoothAt N f x ∧
      (o.axis x).Signed (p.axis y) (M.DTo N f x y) s := by
  subst y
  exact ⟨fun h => ⟨h.smooth,h.signed⟩, fun h => ⟨h.1,h.2⟩⟩

theorem SignedAt.signedTo (hf : o.SignedAt p f x s) (he : f x = y) :
    (o.axis x).Signed (p.axis y) (M.DTo N f x y) s :=
  ((signedAt_iff he).mp hf).2

theorem SignedAt.bijective (hf : o.SignedAt p f x s) : Bijective (M.D N f x) :=
  hf.signed.bijective

theorem SignedAt.abs (hf : o.SignedAt p f x s) : |s| = 1 := hf.signed.abs

theorem SignedAt.sq (hf : o.SignedAt p f x s) : s * s = 1 := hf.signed.sq

theorem SignedAt.unique (hf : o.SignedAt p f x s) (h : o.SignedAt p f x t) : s = t :=
  hf.signed.unique h.signed

theorem SignedAt.dim_eq (hf : o.SignedAt p f x s) : M.dim x = N.dim (f x) :=
  hf.signed.dim_eq

theorem SignedAt.localIso (hf : o.SignedAt p f x s) : ∃ u, M.LocalIso N f u x :=
  hf.smooth.localIso hf.bijective

theorem SignedAt.continuousAt (hf : o.SignedAt p f x s) : ContinuousAt f x :=
  hf.smooth.continuousAt

theorem PreservesAt.preserves (hf : o.PreservesAt p f x) :
    (o.axis x).Preserves (p.axis (f x)) (M.D N f x) := hf.signed

theorem PreservesAt.preservesTo (hf : o.PreservesAt p f x) (he : f x = y) :
    (o.axis x).Preserves (p.axis y) (M.DTo N f x y) := hf.signedTo he

theorem SignedAt.congr (hf : o.SignedAt p f x s) (he : f =ᶠ[𝓝 x] f') :
    o.SignedAt p f' x s := by
  rw [signedAt_iff he.eq_of_nhds.symm, ← M.DTo_congr N he]
  exact ⟨hf.smooth.congr he,hf.signed⟩

theorem SignedAt.trans (hf : o.SignedAt p f x s) (hg : p.SignedAt q g (f x) t) :
    o.SignedAt q (fun x => g (f x)) x (s*t) := by
  refine ⟨hf.smooth.trans hg.smooth, ?_⟩
  rw [hf.smooth.D_trans hg.smooth]
  exact hf.signed.trans hg.signed

theorem PreservesAt.trans (hf : o.PreservesAt p f x) (hg : p.PreservesAt q g (f x)) :
    o.PreservesAt q (fun x => g (f x)) x := by
  simpa using SignedAt.trans hf hg

theorem SignedAt.symm (hf : o.SignedAt p f x s) (h : M.LocalIso N f u x) :
    p.SignedAt o u (f x) s := by
  rw [signedAt_iff h.eq]
  exact ⟨h.smooth_inv, hf.signed.symm (h.DTo_left rfl)⟩

theorem PreservesAt.symm (hf : o.PreservesAt p f x) (h : M.LocalIso N f u x) :
    p.PreservesAt o u (f x) :=
  SignedAt.symm hf h

theorem preserves_id (o : M.Orientation) : o.Preserves o (fun x => x) :=
  fun x => ⟨M.smoothAt_id, by rw [M.D_id]; exact Axis.preserves_id _⟩

theorem Preserves.smooth (hf : o.Preserves p f) : M.Smooth N f :=
  fun x => (hf x).smooth

theorem Preserves.trans (hf : o.Preserves p f) (hg : p.Preserves q g) :
    o.Preserves q (fun x => g (f x)) :=
  fun x => (hf x).trans (hg _)

theorem PreservesAt.pos_iff (hf : o.PreservesAt p f x) (c : N.Form) :
    p.Pos (f x) (c (f x)) ↔ o.Pos x (M.pull N f c x) :=
  hf.preserves.pos_iff

theorem PreservesAt.nonneg_iff (hf : o.PreservesAt p f x) (c : N.Form) :
    p.Nonneg (f x) (c (f x)) ↔ o.Nonneg x (M.pull N f c x) :=
  hf.preserves.nonneg_iff

theorem SignedAt.eventually (hf : o.SignedAt p f x s) :
    ∀ᶠ z in 𝓝 x, o.SignedAt p f z s := by
  obtain ⟨c,hc,hpos⟩ := p.calibrate (f x)
  have ha : M.Good (s • M.pull N f c) x := (hc.pull hf.smooth).smul (s : ℂ)
  have hx : o.Warm x ((s • M.pull N f c) x) := (hf.signed.pos hpos.self_of_nhds).warm
  obtain ⟨u,h⟩ := hf.localIso
  filter_upwards [hx.eventually ha, hf.continuousAt.eventually hpos, h.eventually] with z hw hp k
  exact ⟨k.smooth,(hp.warm.signed_iff k.dim_eq hf.abs).mpr hw⟩

theorem PreservesAt.eventually (hf : o.PreservesAt p f x) :
    ∀ᶠ z in 𝓝 x, o.PreservesAt p f z :=
  SignedAt.eventually hf

theorem exists_signedAt (o : M.Orientation) (p : N.Orientation)
    (hf : M.SmoothAt N f x) (hd : Bijective (M.D N f x)) :
    ∃ s, o.SignedAt p f x s := by
  obtain ⟨s,h⟩ := Axis.exists_signed (o.axis x) (p.axis (f x)) hd
  exact ⟨s,hf,h⟩

theorem isOpen_signedAt (o : M.Orientation) (p : N.Orientation) (f : X → Y) (s : ℝ) :
    IsOpen {x | o.SignedAt p f x s} :=
  isOpen_iff_mem_nhds.mpr fun _ h => SignedAt.eventually h

theorem SignedAt.propagate (hf : o.SignedAt p f x s) {S : Set X}
    (hS : IsPreconnected S) (hx : x ∈ S)
    (hl : ∀ z ∈ S, ∃ u, M.LocalIso N f u z) :
    ∀ z ∈ S, o.SignedAt p f z s := by
  let U (t) := {z | o.SignedAt p f z t}
  let V := ⋃ t, ⋃ (_ : s ≠ t), U t
  have hopen : IsOpen V :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_signedAt ..
  have hc : S ⊆ U s ∪ V := by
    intro z hz
    obtain ⟨_,h⟩ := hl z hz
    obtain ⟨t,ht⟩ := o.exists_signedAt p h.smooth h.bijective
    rcases eq_or_ne s t with rfl|hne
    · exact .inl ht
    exact .inr (mem_iUnion₂.mpr ⟨t,hne,ht⟩)
  intro z hz
  refine (hc hz).resolve_right ?_
  intro hv
  obtain ⟨_,_,h₁,h₂⟩ := hS (U s) V (isOpen_signedAt ..) hopen hc ⟨x,hx,hf⟩ ⟨z,hz,hv⟩
  obtain ⟨t,hne,h₂⟩ := mem_iUnion₂.mp h₂
  exact hne (SignedAt.unique h₁ h₂)

theorem SignedAt.global [PreconnectedSpace X] (hf : o.SignedAt p f x s)
    (hl : ∀ z, ∃ u, M.LocalIso N f u z) (z : X) : o.SignedAt p f z s :=
  hf.propagate isPreconnected_univ (mem_univ _) (fun w _ => hl w) z (mem_univ _)

theorem PreservesAt.global [PreconnectedSpace X] (hf : o.PreservesAt p f x)
    (hl : ∀ z, ∃ u, M.LocalIso N f u z) : o.Preserves p f :=
  SignedAt.global hf hl

theorem preservesAt_id_iff : o.PreservesAt o' (fun x => x) x ↔ o.axis x = o'.axis x := by
  rw [PreservesAt, signedAt_iff rfl, M.DTo_eq_D,M.D_id]
  refine ⟨fun h => h.2.eq_source (Axis.preserves_id _), fun e => ⟨M.smoothAt_id,?_⟩⟩
  rw [e]
  exact Axis.preserves_id _

theorem eq_of_axis_eq [PreconnectedSpace X] (h : o.axis x = o'.axis x) : o = o' :=
  ext fun z => preservesAt_id_iff.mp
    ((preservesAt_id_iff.mpr h).global (fun w => ⟨_,LocalIso.refl M w⟩) z)

end Orientation
end Stage

/-- Constant orientation on a vector space. -/
def Axis.room (o : Axis E) : (Room E).Orientation where
  axis _ := o
  calibrate _ := by
    obtain ⟨a,ha⟩ := o.exists_pos
    exact ⟨fun _ => a, Stage.good_const _, Eventually.of_forall (fun _ => ha)⟩

theorem Axis.room_axis (o : Axis E) (x : E) : o.room.axis x = o := rfl

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

namespace Orientation

variable {o o' : M.Orientation} {p : N.Orientation} {q : P.Orientation} {r : Q.Orientation}
variable {f f' : X → Y} {g : Y → Z} {u : Y → X}
variable {s t : ℝ}

theorem eq_room (o : (Room E).Orientation) (x : E) : o = (show Axis E from o.axis x).room :=
  eq_of_axis_eq (x := x) rfl

theorem signedAt_room {a : Axis E} {b : Axis F} {f : E → F} {x : E} :
    a.room.SignedAt b.room f x s ↔ (Room E).SmoothAt (Room F) f x ∧
      a.Signed b (fderiv ℝ f x).toLinearMap s :=
  signedAt_iff rfl

theorem preservesAt_room {a : Axis E} {b : Axis F} {f : E → F} {x : E} :
    a.room.PreservesAt b.room f x ↔ (Room E).SmoothAt (Room F) f x ∧
      a.Preserves b (fderiv ℝ f x).toLinearMap :=
  signedAt_room

/-- Positive local coordinates with domain whole Euclidean space. -/
theorem exists_window (o : M.Orientation) (a : Axis E) {S : Set X} (hS : S ∈ 𝓝 x)
    (hd : M.dim x = Module.finrank ℝ E) :
    ∃ f, (Room E).Window M f ∧ a.room.Preserves o f ∧ f 0 = x ∧ range f ⊆ S := by
  obtain ⟨e,he⟩ := a.equiv (o.axis x) hd.symm
  obtain ⟨f,w,h0,hf,hD⟩ := M.exists_window_D hS e
  have hp : a.room.PreservesAt o f 0 := by
    rw [PreservesAt,signedAt_iff h0,hD]
    exact ⟨w.smooth _,he⟩
  exact ⟨f,w,hp.global w.local,h0,hf⟩

theorem exists_tuple (o : M.Orientation) {S : Set X} (hS : S ∈ 𝓝 x) :
    ∃ f, (Room (Fin (M.dim x) → ℝ)).Window M f ∧
      (Axis.tuple _).room.Preserves o f ∧ f 0 = x ∧ range f ⊆ S :=
  o.exists_window _ hS (by simp)

/-- Helper for constructing an orientation from local oriented maps. -/
theorem calibrate_of_map (ax : ∀ z, Axis (M.Tx z)) (p : N.Orientation)
    (hf : M.SmoothAt N f x)
    (hp : ∀ᶠ z in 𝓝 x, (ax z).Preserves (p.axis (f z)) (M.D N f z)) :
    ∃ a : M.Form, M.Good a x ∧ ∀ᶠ z in 𝓝 x, (ax z).Pos (a z) := by
  obtain ⟨b,hb,h⟩ := p.calibrate (f x)
  refine ⟨_,hb.pull hf,?_⟩
  filter_upwards [hp,hf.continuousAt.eventually h] with z h₁ h₂ using h₁.pos h₂

theorem exists_preserving (p : N.Orientation)
    (hl : ∀ x, ∃ u, M.LocalIso N f u x) : ∃ o : M.Orientation, o.Preserves p f := by
  choose u h using hl
  let ax := fun x => (p.axis (f x)).map (h x).equiv.symm
  have hp (x) : (ax x).Preserves (p.axis (f x)) (M.D N f x) :=
    Axis.preserves_map_symm _ _
  exact ⟨⟨ax,fun x => calibrate_of_map ax p (h x).smooth (Eventually.of_forall hp)⟩,
    fun x => ⟨(h x).smooth, hp x⟩⟩

theorem Preserves.unique (h : o.Preserves p f) (h' : o'.Preserves p f) : o = o' :=
  ext fun x => (h x).signed.eq_source (h' x).signed

section Lift
variable [T2Space X] [SecondCountableTopology X] (p : N.Orientation) (hf : IsLocalHomeomorph f)

def lift : (N.lift hf).Orientation where
  axis x := p.axis (f x)
  calibrate x := by
    apply calibrate_of_map _ p (N.smooth_lift hf x)
    filter_upwards with z
    rw [D_lift]
    exact Axis.preserves_id _

theorem preserves_lift : (p.lift hf).Preserves p f := by
  intro x
  refine ⟨N.smooth_lift hf x,?_⟩
  rw [D_lift]
  exact Axis.preserves_id _

end Lift

def cut (o : M.Orientation) (U : Opens X) : (M.cut U).Orientation :=
  letI := M.t2
  letI := M.secondCountable
  o.lift (cut_homeo U)

theorem cut_axis (o : M.Orientation) (U : Opens X) (x : U) :
    (o.cut U).axis x = o.axis x := rfl

theorem preserves_cut (o : M.Orientation) (U : Opens X) :
    (o.cut U).Preserves o Subtype.val := by
  let := M.t2
  let := M.secondCountable
  exact o.preserves_lift (cut_homeo U)

/-- Product orientation. -/
def prod (o : M.Orientation) (p : N.Orientation) : (M.prod N).Orientation where
  axis z := (o.axis z.1).prod (p.axis z.2)
  calibrate z := by
    obtain ⟨a,ha,h⟩ := o.calibrate z.1
    obtain ⟨b,hb,k⟩ := p.calibrate z.2
    refine ⟨_, (ha.pull (M.smooth_fst N z)).mul (hb.pull (M.smooth_snd N z)), ?_⟩
    filter_upwards [continuousAt_fst.eventually h, continuousAt_snd.eventually k]
      with z' h' k'
    rw [Pi.mul_apply,pull_apply,pull_apply,D_fst,D_snd]
    exact h'.prod k'

theorem prod_axis (o : M.Orientation) (p : N.Orientation) (z : X × Y) :
    (o.prod p).axis z = (o.axis z.1).prod (p.axis z.2) := rfl

theorem prod_room (a : Axis E) (b : Axis F) :
    a.room.prod b.room = (a.prod b).room := rfl

theorem SignedAt.prod {v : Z → W}
    (hf : o.SignedAt p f x s) (hv : q.SignedAt r v z t) :
    (o.prod q).SignedAt (p.prod r) (fun a => (f a.1, v a.2)) (x,z) (s*t) := by
  refine ⟨hf.smooth.prodMap hv.smooth, ?_⟩
  rw [hf.smooth.D_prodMap hv.smooth]
  exact hf.signed.prod hv.signed

theorem PreservesAt.prod {v : Z → W}
    (hf : o.PreservesAt p f x) (hv : q.PreservesAt r v z) :
    (o.prod q).PreservesAt (p.prod r) (fun a => (f a.1, v a.2)) (x,z) := by
  simpa using SignedAt.prod hf hv

theorem Preserves.prod {v : Z → W} (hf : o.Preserves p f) (hv : q.Preserves r v) :
    (o.prod q).Preserves (p.prod r) (fun a => (f a.1, v a.2)) :=
  fun a => (hf a.1).prod (hv a.2)

theorem signedAt_swap (o : M.Orientation) (p : N.Orientation) (x : X) (y : Y) :
    (o.prod p).SignedAt (p.prod o) (fun a => (a.2,a.1)) (x,y)
      ((-1) ^ (M.dim x * N.dim y)) := by
  have h := M.smooth_snd N (x,y)
  have k := M.smooth_fst N (x,y)
  refine ⟨h.prodMk k,?_⟩
  rw [h.D_prodMk k,D_fst,D_snd]
  exact Axis.signed_swap _ _

end Orientation
end Stage

variable {H K L : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

namespace Scene

variable {M : Scene X} {N : Scene Y} {P : Scene Z} {Q : Scene W}
variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y}
variable {x : X} {y : Y} {z : Z}

/-- Complex orientation. -/
def orientation (M : Scene X) : M.toStage.Orientation where
  axis x := (M.J x).axis
  calibrate x := by
    obtain ⟨f,g,h,_⟩ := M.exists_chart x
    apply Stage.Orientation.calibrate_of_map _ (Turn.std _).axis.room h.hol.smooth
    filter_upwards [h.eventually] with y k
    exact k.hol.respects.preserves k.bijective

theorem orientation_axis (M : Scene X) (x : X) :
    M.orientation.axis x = (M.J x).axis := rfl

theorem HolAt.preservesAt (hf : M.HolAt N f x) (hd : Bijective (M.D N f x)) :
    M.orientation.PreservesAt N.orientation f x :=
  ⟨hf.smooth,hf.respects.preserves hd⟩

theorem LocalIso.preservesAt (h : M.LocalIso N f g x) :
    M.orientation.PreservesAt N.orientation f x :=
  h.hol.preservesAt h.bijective

theorem orientation_salon : (Salon H).orientation = (Turn.std H).axis.room := rfl

theorem orientation_prod (M : Scene X) (N : Scene Y) :
    (M.prod N).orientation = M.orientation.prod N.orientation :=
  Stage.Orientation.ext fun z => (M.J z.1).axis_prod (N.J z.2)

theorem orientation_lift (N : Scene Y) [T2Space X] [SecondCountableTopology X]
    (hf : IsLocalHomeomorph f) : (N.lift hf).orientation = N.orientation.lift hf := rfl

theorem orientation_cut (M : Scene X) (U : Opens X) :
    (M.cut U).orientation = M.orientation.cut U := rfl

theorem signedAt_opp (M : Scene X) (x : X) :
    M.orientation.SignedAt M.opp.orientation (fun x => x) x ((-1) ^ M.cdim x) := by
  refine ⟨M.smoothAt_id, ?_⟩
  erw [M.D_id]
  exact (M.J x).signed_neg

theorem orientation_pos_iff (M : Scene X) (x : X) (a : Blade (M.Tx x)) :
    M.orientation.Pos x a ↔
      ∃ vs : List (M.Tx x), vs.length = M.cdim x ∧ 0 < Blade.eval ((M.J x).pairs vs) a :=
  (M.J x).axis_pos_iff

theorem orientation_nonneg_iff (M : Scene X) (x : X) (a : Blade (M.Tx x)) :
    M.orientation.Nonneg x a ↔
      ∀ vs : List (M.Tx x), vs.length = M.cdim x → 0 ≤ Blade.eval ((M.J x).pairs vs) a :=
  (M.J x).axis_nonneg_iff

end Scene
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
