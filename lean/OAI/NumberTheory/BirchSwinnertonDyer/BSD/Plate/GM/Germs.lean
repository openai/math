module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Wedge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GM.Horizontal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Holo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sweep

/-!
# Germ generators and analytic fibers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace GM

open BSD.Common _root_.Topology Topology Filter
open scoped BSD.Common.Analytic

namespace Axis

variable {X Y : QP ℂ} (A : Axis X)

def tPt (x : Pt X) := A.t ⟨.id ℂ,x⟩

lemma hol_t : (X.space.scene (.id ℂ)).Hol (Salon ℂ) A.tPt :=
  fun x => (X.reg_hol ..).mp (A.reg hol x)

variable {f : ℂ → ℂ} {x : Pt X}

lemma reg_f (h : AnalyticAt ℂ f (A.tPt x)) : hol.Reg (f ∘ A.t) x :=
  (X.reg_hol ..).mpr ((A.hol_t x).trans (Scene.holAt_salon_iff.mpr h))


lemma df_f (h : AnalyticAt ℂ f (A.tPt x)) :
    X.df (f ∘ A.t) ⟨.id ℂ,x⟩ =
      deriv f (A.tPt x) • X.df A.t ⟨.id ℂ,x⟩ := by
  rw [X.df_apply _ _ _ (A.reg_f h), X.df_apply _ _ _ (A.reg hol x)]
  refine Eq.trans (congrArg Blade.of ?_) (map_smul Blade.of _ _)
  have k := Scene.holAt_salon_iff.mpr h
  refine ((A.hol_t x).smooth.dv_trans k.smooth).trans (LinearMap.ext fun v => ?_)
  erw [LinearMap.comp_apply, Stage.dv, k.D_salon]
  exact (fderiv_eq_smul_deriv _).trans (mul_comm _ _)

def letter (f : ℂ → ℂ) (x : Pt X) : (AForms X hol).stalk x :=
  (emptyB X).germ hol x (X.fn (f ∘ A.t))

lemma good_letter (h : AnalyticAt ℂ f (A.tPt x)) :
    (AForms X hol).Good x (A.letter f) :=
  (Boundary.Valid.fn (A.reg_f h)).good_germ

lemma deg_letter (f x) : ((AForms X hol).stalk x).Deg 0 (A.letter f x) :=
  (emptyB X).deg_germ hol x (X.deg_fn _)

lemma d_letter (h : AnalyticAt ℂ f (A.tPt x)) :
    ((AForms X hol).stalk x).d (A.letter f x) =
      A.holomorphic.op x (A.letter (deriv f) x) := by
  rw [letter,(Boundary.Valid.fn (A.reg_f h)).d_germ,X.d_fn,
    A.holomorphic_op,letter,A.wedge_germ (.fn (A.reg_f h.deriv))]
  apply (emptyB X).germ_congr
  rw [Boundary.punct_none,X.mul_fn]
  exact hol.eventually_nh.mpr ((((A.hol_t x).continuousAt).eventually
    (isOpen_analyticAt ℂ f |>.eventually_mem h)).mono fun y hy => A.df_f hy)

def note (f : ℂ → ℂ) (x : Pt X) : A.holomorphic.Q.stalk x :=
  A.holomorphic.π x (A.letter f x)

lemma note_deg (f x) : (A.holomorphic.Q.stalk x).Deg 0 (A.note f x) :=
  (A.holomorphic.π x).deg₀ (A.deg_letter f x)

lemma note_cycle (h : AnalyticAt ℂ f (A.tPt x)) :
    (A.holomorphic.Q.stalk x).Cycle (A.note f x) := by
  erw [DG.Cycle,note,DG.Hom.d_apply₀,A.d_letter h,A.holomorphic.π_op]

lemma note_congr {g} (h : f =ᶠ[𝓝 (A.tPt x)] g) :
    A.note f x = A.note g x := by
  apply congrArg (A.holomorphic.π x)
  apply (emptyB X).germ_congr
  rw [Boundary.punct_none]
  exact .fn (hol.eventually_nh.mpr ((A.hol_t x).continuousAt.eventually h))

lemma note_add {g} (h : AnalyticAt ℂ f (A.tPt x)) (k : AnalyticAt ℂ g (A.tPt x)) :
    A.note (f+g) x = A.note f x + A.note g x := by
  unfold note letter
  rw [← map_add,← (Boundary.Valid.fn (A.reg_f h)).germ_add (.fn (A.reg_f k)),← map_add]
  rfl

lemma note_smul (h : AnalyticAt ℂ f (A.tPt x)) (c : ℂ) :
    A.note (c • f) x = c • A.note f x := by
  unfold note letter
  erw [← A.holomorphic.lin_π.map_smul,← (Boundary.Valid.fn (A.reg_f h)).germ_smul,
    ← X.fn_mul,← map_mul]
  rfl

lemma df_ne (x) : (X.space.scene (.id ℂ)).df A.tPt x ≠ 0 := by
  have e := congrFun (X.slice_df (.id ℂ) A.t) x
  exact e ▸ (show X.slice (.id ℂ) (X.df A.t) x ≠ 0 from A.dt_ne _)

lemma nhds_t (x) : 𝓝 (A.tPt x) ≤ Filter.map A.tPt (𝓝 x) := by
  have h := A.hol_t x
  obtain ⟨u,_,hu,ex,e,_⟩ := h.relativeUnwind (h.surjective_dv (A.df_ne x))
  have k : Tendsto u (𝓝 (A.tPt x)) (𝓝 x) := by
    simpa only [ContinuousAt,ex] using hu.continuousAt
  intro s hs
  filter_upwards [k (show (A.tPt ⁻¹' s) ∈ 𝓝 x from hs), e] with z hz he
  exact he ▸ (show A.tPt (u z) ∈ s from hz)

lemma π_germ_eq_zero {α : X.Raw} (h : (emptyB X).Valid hol α x) :
    A.holomorphic.π x ((emptyB X).germ hol x α) = 0 ↔
    X.Match (hol.nh x) (X.df A.t * α) 0 := by
  erw [A.holomorphic.π_eq_zero,A.holomorphic_op,A.wedge_germ h,
    ((A.valid_dt hol x).mul h).germ_eq_zero,Boundary.punct_none]

lemma note_inj (h : AnalyticAt ℂ f (A.tPt x))
    (b : (A.holomorphic.Q.stalk x).Boundary (A.note f x)) :
    f =ᶠ[𝓝 (A.tPt x)] 0 := by
  have ge : (A.holomorphic.Q.stalk x).GE 0 :=
    ((emptyB X).forms_ge hol x).of_surjective (A.holomorphic.π x) (A.holomorphic.ses.surj x)
  have z : A.note f x = 0 := by
    obtain ⟨y,d,e⟩ := b.lift_deg (A.note_deg f x)
    rw [← e,ge (by decide) d,map_zero]
  erw [note,letter,A.π_germ_eq_zero (.fn (A.reg_f h)),X.mul_fn] at z
  apply Filter.Eventually.filter_mono (A.nhds_t x)
  exact eventually_map.mpr ((hol.eventually_nh.mp z).mono fun y hy =>
    (smul_eq_zero.mp hy).resolve_right (A.dt_ne _))

lemma germ_eq {α β : X.Raw} (h : (emptyB X).Valid hol α x)
    (k : (emptyB X).Valid hol β x) :
    A.holomorphic.π x ((emptyB X).germ hol x α) =
      A.holomorphic.π x ((emptyB X).germ hol x β) ↔
    (X.space.scene (.id ℂ)).Agree x
      ((X.space.scene (.id ℂ)).df A.tPt * X.slice _ α)
      ((X.space.scene (.id ℂ)).df A.tPt * X.slice _ β) := by
  erw [← sub_eq_zero,← map_sub,← h.germ_sub k,A.π_germ_eq_zero (h.sub k),mul_sub]
  unfold tPt
  rw [← X.slice_df]
  exact eventually_map.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))

lemma germ_poincare {α : X.Raw} (h : (emptyB X).Valid hol α x)
    (e : A.holomorphic.π x ((emptyB X).germ hol x (X.d α)) = 0) :
    ∃ (f : ℂ → ℂ) (β : X.Raw), AnalyticAt ℂ f (A.tPt x) ∧
      (emptyB X).Valid hol β x ∧
      A.holomorphic.π x ((emptyB X).germ hol x α) =
        A.holomorphic.π x ((emptyB X).germ hol x (X.fn (f ∘ A.t) + X.d β)) := by
  have c := (A.germ_eq h.d (β:=0) .zero).mp (by erw [Boundary.germ_zero,map_zero]; exact e)
  rw [map_zero,mul_zero,X.slice_d] at c
  obtain ⟨f,B,hf,hB,k⟩ := (A.hol_t x).poincare (A.df_ne x)
    (Boundary.valid_holo.mp h) c
  obtain ⟨β,rfl⟩ := X.slice_surjective (.id ℂ) B
  have d := Boundary.valid_holo.mpr hB
  refine ⟨f,β,hf.analyticAt,d,
    (A.germ_eq h ((Boundary.Valid.fn (A.reg_f hf.analyticAt)).add d.d)).mpr ?_⟩
  rw [map_add, X.slice_d, X.slice_fn]
  exact k

lemma note_surj {z} (h : (A.holomorphic.Q.stalk x).Cycle z) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (A.tPt x) ∧ (A.holomorphic.Q.stalk x).Boundary (z - A.note f x) := by
  obtain ⟨a,rfl⟩ := A.holomorphic.ses.surj x z
  obtain ⟨α,ha,rfl⟩ := (emptyB X).exists_germ hol a
  erw [DG.Cycle,DG.Hom.d_apply₀,ha.d_germ] at h
  obtain ⟨f,β,hf,k,e⟩ := A.germ_poincare ha h
  refine ⟨f,hf,A.holomorphic.π x ((emptyB X).germ hol x β),?_⟩
  erw [DG.Hom.d_apply₀,k.d_germ,e,(Boundary.Valid.fn (A.reg_f hf)).germ_add k.d,
    map_add,note,letter,add_sub_cancel_left]

end Axis

/-- A vector space of representatives of analytic germs. -/
structure Page (b : ℂ) where
  W : Submodule ℂ (ℂ → ℂ)
  analytic (f : W) : AnalyticAt ℂ f.val b
  separation (f : W) : f.val =ᶠ[𝓝 b] 0 → f = 0
  lifting {g : ℂ → ℂ} : AnalyticAt ℂ g b → ∃ f : W, g =ᶠ[𝓝 b] f.val

instance (b) : Nonempty (Page b) := by
  let N : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | f =ᶠ[𝓝 b] 0}
      zero_mem' := .rfl
      add_mem' := fun hf hg => (hf.add hg).trans (EventuallyEq.of_eq (zero_add _))
      smul_mem' := fun c _ hf => hf.mono (fun _ h => (congrArg (c • ·) h).trans (smul_zero _)) }
  let S : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | AnalyticAt ℂ f b}
      zero_mem' := analyticAt_const
      add_mem' := AnalyticAt.add
      smul_mem' := fun c _ h => analyticAt_const.smul h }
  obtain ⟨V,h⟩ := N.exists_isCompl
  refine ⟨⟨V ⊓ S,fun f => f.prop.2,fun f e =>
    Subtype.ext (Submodule.disjoint_def.mp h.disjoint _ e f.prop.1),?_⟩⟩
  intro g hg
  have : g ∈ N ⊔ V := by rw [h.sup_eq_top]; trivial
  obtain ⟨f,hf,v,hv,rfl⟩ := Submodule.mem_sup.mp this
  have e : f+v =ᶠ[𝓝 b] v := by simpa using hf.add (EventuallyEq.refl _ v)
  exact ⟨⟨v,hv,hg.congr e⟩,e⟩

namespace Axis.Slice

variable {X Y : QP ℂ} {A : Axis X} {b : ℂ} (s : A.Slice Y b)
  (p : Page b)
open Sheaf

lemma mapPt_t (y : Pt Y) : A.tPt (s.mapPt y) = b :=
  sub_eq_zero.mp (s.shift_zero ⟨.id ℂ,y⟩)

lemma an (f : p.W) (y) : AnalyticAt ℂ f.val (A.tPt (s.mapPt y)) := by
  rw [mapPt_t]
  exact p.analytic f

/-- The constant germ comparison. -/
def sheet : (constant (Pt Y) p.W).Hom (A.holomorphic.Q.pull s.mapPt) where
  at_ y := (A.holomorphic.Q.stalk _).ofSingle 0
    (.mk' (fun f : p.W => A.note f.val _) (fun f g =>
      A.note_add (s.an p f y) (s.an p g y)))
    (fun _ => A.note_deg ..) (fun f => A.note_cycle (s.an p f y))
  good' {y g} h := by
    have k : A.holomorphic.Q.Good (s.mapPt y) (A.note (g y : p.W).val) :=
      A.holomorphic.π.good (A.good_letter (s.an p _ y))
    exact ((A.holomorphic.Q.toPull s.mapPt).good k).congr (h.mono fun z e =>
      congrArg (fun f : p.W => A.note f.val (s.mapPt z)) e.symm)

lemma sheet_qi : (s.sheet p).QI := by
  intro y
  rw [DG.Hom.qi_iff, DG.Hom.H_injective_iff, DG.Hom.H_surjective_iff]
  constructor
  · intro f _ h
    have e := A.note_inj (s.an p f y) h
    rw [mapPt_t] at e
    have k : (f : p.W) = 0 := p.separation f e
    exact ⟨0,k.symm⟩
  · intro z h
    obtain ⟨g,hg,e⟩ := A.note_surj (x:=s.mapPt y) h
    obtain ⟨f,k⟩ := p.lifting (s.mapPt_t y ▸ hg)
    rw [A.note_congr (g:=f.val) (by rwa [mapPt_t])] at e
    exact ⟨f,rfl,e⟩

end Axis.Slice

/-! ## Active generators -/

open Sheaf
variable {X : QP ℂ} (A : Axis X) {S : Set (Pt X)} {f : ℂ → ℂ}
    {U : Set ℂ} {Y : U → QP ℂ}

def base (X : QP ℂ) : (constant (Pt X) ℂ).Hom (AForms X hol) :=
  (AForms X hol).point ℂ _ ((emptyB X).deg_one hol) ((emptyB X).cycle_one hol)

namespace Axis

def msg (h : ∀ x ∈ S, AnalyticAt ℂ f (A.tPt x)) :
    ((AForms X hol).restrict S).Γ :=
  Γ.mk (fun x => A.letter f x.val)
    (fun x => ((AForms X hol).toPull (.subtype S)).good (A.good_letter (h x x.prop)))
    (DG.joint_of_deg 0 (fun _ => A.deg_letter ..))

lemma msg_deg (h : ∀ x ∈ S, AnalyticAt ℂ f (A.tPt x)) :
    ((AForms X hol).restrict S).Γ.Deg 0 (A.msg h) :=
  (Γ.deg_iff _).mpr (fun _ => A.deg_letter ..)

def flux (h : ∀ x ∈ S, AnalyticAt ℂ f (A.tPt x)) :
    (A.holomorphic.pull (.subtype S)).Flux where
  s := A.msg h
  deg := A.msg_deg _
  ds := A.msg (fun x hx => (h x hx).deriv)
  deg' := A.msg_deg _
  d_eq := Γ.ext fun x => A.d_letter (h x x.prop)


lemma flux_value (h : ∀ x ∈ S, AnalyticAt ℂ f (A.tPt x)) (x : S) (c : ℂ) :
    (A.flux h).value x c = c • A.note f x.val :=
  (A.flux h).value_apply ..

lemma flux_rate (h : ∀ x ∈ S, AnalyticAt ℂ f (A.tPt x)) (x : S) (c : ℂ) :
    (A.flux h).rate x c = c • A.note (deriv f) x.val :=
  (A.flux h).rate_apply ..

variable {A}

namespace Slice
variable {Y : QP ℂ} {b : ℂ}
    (s : A.Slice Y b) (y : Pt Y) (h : AnalyticAt ℂ f (A.tPt (s.mapPt y)))

include h in
lemma ev_note :
    s.evHol y (A.note f (s.mapPt y)) = f b • (emptyB Y).one hol y := by
  erw [note, evHol_π, letter,pull, ((emptyB Y).actsPull ..).germ (.fn (A.reg_f h)),
    QP.Hom.raw_fn, Boundary.one_apply, ← Boundary.Valid.one.germ_smul, ← Y.fn_mul,mul_one]
  apply (emptyB Y).germ_congr
  rw [Boundary.punct_none]
  exact .fn (hol.eventually_nh.mpr (.of_forall fun z => congrArg f (s.mapPt_t z)))

include h in
lemma ev_scalar (c : ℂ) :
    s.evHol y (c • A.note f (s.mapPt y)) = f b • base Y y c := by
  erw [s.evHol_linear.map_smul,s.ev_note y h,smul_comm,base, point_apply]
  rfl

end Slice
end Axis

/-- Coefficient inclusion. -/
abbrev coef (Z : Type) [TopologicalSpace Z] {W : Type}
    [AddCommGroup W] [Module ℂ W] (w : W) :
    (constant Z ℂ).Hom (constant Z W) :=
  constantMap _ ((LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight w).toAddMonoidHom

namespace Axis

variable {A} (s : ∀ z : U, A.Slice (Y z) z) (l : Lasts (fun z => (s z).mapPt))

def horizon : Horizon A.holomorphic (fun z => (s z).mapPt) (fun z => AForms (Y z) hol) where
  ev z := (s z).evHol
  base _ := base _
  persist := l

lemma available (b : U) (p : Page (b:ℂ)) (g : p.W) :
    (horizon s l).Available (((s b).sheet p).comp (coef _ g)) := by
  refine ⟨_,(isOpen_analyticAt ℂ g.val).preimage A.hol_t.continuous,
    Set.range_subset_iff.mpr (fun y => (s b).an p g y), ?_⟩
  intro S k _ h
  have a : ∀ x ∈ S, AnalyticAt ℂ g.val (A.tPt x) := fun _ hx => k hx
  refine ⟨A.flux a, g.val,?_,p.analytic g, .of_forall ?_,?_⟩
  · intro y c
    erw [flux_value]
    exact (A.note_smul ((s b).an p g y) c).symm
  · intro z hz y c
    erw [flux_value]
    exact (s z).ev_scalar y (a _ (hz ⟨y,rfl⟩)) c
  · intro y c
    erw [flux_rate]
    exact (s b).ev_scalar y ((s b).an p g y).deriv c

end Axis
end GM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
