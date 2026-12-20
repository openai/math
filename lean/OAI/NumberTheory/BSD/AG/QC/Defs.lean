module
public import OAI.NumberTheory.BSD.AG.QC.Basic
public import OAI.NumberTheory.BSD.AG.QC.BC

/-!
# Intrinsic pull, push and quasi-coherence

For a morphism of spaces `f : Y → X`, instead of computing with
canonical pullbacks and pushforwards we can recognize them by properties
of `φ : Map f M N`. These properties say respectively that `φ` exhibits
`N` as pullback of `M` and `M` as pushforward of `N`.

A convenient way to express commutativity of squares over equalities of
space morphisms is to use equality after `act`: this tests the square on
all raw sections, which is well-typed even when the base morphisms are
only propositionally equal, and checks all stalks.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology
variable {X Y Z : Space} {M : Sh X} {N : Sh Y} {P : Sh Z}
variable {f : Hom Y X} {g : Hom Z Y}

abbrev above (f : Hom Y X) (x : Point X) : Filter (Point Y) :=
  comap f.point (𝓝 x)

namespace Map

/-- Exhibits pullback: on each stalk base change. -/
def IsPull (φ : Map f M N) : Prop := ∀ y, BC (φ.semi y)

/-- Exhibits pushforward: identifies sections as germs over each point. -/
structure IsPush (φ : Map f M N) : Prop where
  inj {x s t} : M.RegAt x s → M.RegAt x t →
    (∀ᶠ y in above f x, φ.act s y = φ.act t y) →
    s x = t x
  surj {x t} : (∀ᶠ y in above f x, N.RegAt y t) →
    ∃ s, M.RegAt x s ∧ ∀ᶠ y in above f x, φ.act s y = t y

end Map

/-- A module over global functions presents the sheaf on every stalk. -/
def IsChart {V : Type*} [AddCommGroup V] [Module (O X) V]
    (l : V →ₗ[O X] M.Γ) : Prop :=
  ∀ x, IsBaseChange (Germ x) ((M.eval x).comp l)

def Charted (M : Sh X) : Prop :=
  ∃ (V : Type 1) (_ : AddCommGroup V) (_ : Module (O X) V)
    (l : V →ₗ[O X] M.Γ), IsChart l

/-- Quasi-coherence: locally presented by a module. We phrase this
purposely universally (over maps into the local chart) to make locality
and preservation under pull transparent. It's enough to supply a chart
on an open neighborhood of each point. -/
def QC (M : Sh X) : Prop :=
  ∀ x, ∃ U : Open X, x ∈ U ∧
    ∀ {Y : Space} (f : Hom Y X), (∀ y, f.point y ∈ U) →
      ∀ {N} (φ : Map f M N), φ.IsPull → N.Charted

def IsFrame (R : Type*) [CommSemiring R] {V : Type*} [AddCommMonoid V]
    [Module R V] {ι : Type*} (s : ι → V) : Prop :=
  ∃ b : Module.Basis ι R V, ∀ i, b i = s i

/-- Locally free of fixed rank. -/
def LocallyFree (M : Sh X) (ι : Type) : Prop :=
  ∀ x, ∃ s : ι → M.Raw, ∀ᶠ y in 𝓝 x,
    (∀ i, M.RegAt y (s i)) ∧ IsFrame (Germ y) (fun i => s i y)

/-! ### Calculus of maps -/

namespace Map

def cast {f' : Hom Y X} (φ : Map f M N) (e : f = f') : Map f' M N := e ▸ φ

@[simp] theorem cast_act {f' : Hom Y X} (φ : Map f M N) (e : f = f') :
    (φ.cast e).act = φ.act := by subst e; rfl

@[simp] theorem cast_Γ {f' : Hom Y X} (φ : Map f M N) (e : f = f') (s) :
    (φ.cast e).Γ s = φ.Γ s := by subst e; rfl

theorem congr_Γ {f' : Hom Y X} {φ : Map f M N} {ψ : Map f' M N}
    (h : ∀ s, φ.act s = ψ.act s) (s) : φ.Γ s = ψ.Γ s := Subtype.ext (h s.val)

theorem reg_act (φ : Map f M N) {y s} (hs : M.RegAt (f.point y) s) :
    N.RegAt y (φ.act s) := φ.reg hs

theorem germ_reg (f : Hom Y X) (y : Point Y) (a : O X) :
    f.germ y (algebraMap _ _ a) = algebraMap _ _ (f.reg a) :=
  f.germ_mouth _ (a.reg.regAt _)

section spans

variable (l : ∀ y, M.stalk (f.point y) →ₛₗ[f.germ y] N.stalk y)

/-- Germs on which a candidate map preserves regularity form a submodule. -/
def regularSource (y : Point Y) : Submodule (Germ (f.point y)) (M.stalk (f.point y)) where
  carrier := {a | ∃ s, M.RegAt (f.point y) s ∧ s (f.point y) = a ∧
    N.RegAt y (fun z => l z (s (f.point z)))}
  zero_mem' := ⟨0, M.zero, rfl, by simp; exact N.zero⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl, ks⟩ ⟨t, ht, rfl, kt⟩
    exact ⟨s+t, hs.add ht, rfl, by simpa only [Pi.add_apply, LinearMap.map_add] using! ks.add kt⟩
  smul_mem' := by
    rintro r a ⟨s, hs, rfl, ks⟩
    obtain ⟨v, hv, rfl⟩ := Germ.mouth_surj r
    refine ⟨_, hs.smul hv, rfl, (ks.smul hv.pull).congr ?_⟩
    filter_upwards [(f.continuous_point.tendsto y).eventually hv.eventually] with z hz
    rw [LinearMap.map_smulₛₗ, Hom.germ_mouth _ _ hz]

theorem reg_of_mem {y s} (hs : M.RegAt (f.point y) s)
    (h : s (f.point y) ∈ regularSource l y) :
    N.RegAt y (fun z => l z (s (f.point z))) := by
  obtain ⟨t, ht, e, k⟩ := h
  exact k.congr <| ((f.continuous_point.tendsto y).eventually
    (ht.determines hs e)).mono fun z => congrArg (l z)

def ofRegularSource (h : ∀ y, regularSource l y = ⊤) : Map f M N where
  app y := l y
  map_add y := (l y).map_add
  map_smul y := (l y).map_smulₛₗ
  reg hs := reg_of_mem l hs (by rw [h]; trivial)

end spans

variable {φ : Map f M N}

theorem IsPull.comp_iff (h : φ.IsPull) (ψ : Map g N P) :
    (ψ.comp φ).IsPull ↔ ψ.IsPull := forall_congr' fun z =>
  (h _).comp_iff_of (ψ.semi z) ((ψ.comp φ).semi z)
    (RingHom.congr_fun (Hom.germ_comp f g z).symm) (fun _ => rfl)

theorem IsPull.comp {ψ : Map g N P} (hψ : ψ.IsPull) (hφ : φ.IsPull) :
    (ψ.comp φ).IsPull := (hφ.comp_iff _).mpr hψ

theorem IsPull.congr {f' : Hom Y X} {φ' : Map f' M N}
    (h : φ.IsPull) (e : f = f') (e' : ∀ s, φ.act s = φ'.act s) :
    φ'.IsPull := by
  subst e
  exact ext_act e' ▸ h

theorem isPull_iff_bijective (h : ∀ y, Function.Bijective (f.germ y)) :
    φ.IsPull ↔ φ.Bijective := by
  refine ⟨fun hp => ?_, fun hb y => (BC.iff_bijective (h y)).mpr (hb.app y)⟩
  exact ⟨fun y => ((BC.iff_bijective (h y)).mp (hp y)).1,
    fun y => ((BC.iff_bijective (h y)).mp (hp y)).2⟩

theorem isPull_id_iff {L : Sh X} {u : Arrow M L} : u.IsPull ↔ u.Bijective :=
  isPull_iff_bijective (fun x => by rw [Hom.germ_id]; exact Function.bijective_id)

@[simp] theorem isPull_id : (Sh.id M).IsPull := isPull_id_iff.mpr bijective_id

theorem IsPull.cancel (h : φ.IsPull) {u v : Map g N P}
    (e : u.comp φ = v.comp φ) : u = v :=
  ext fun z => LinearMap.congr_fun <| (h _).hom_ext (g := u.semi z) (h := v.semi z)
    (fun a => congrArg (fun k : Map (f.comp g) M P => k.app z a) e)

theorem IsPull.cancel_act (h : φ.IsPull) {g' : Hom Z Y} {u : Map g N P} {v : Map g' N P}
    (he : g = g') (e : ∀ s, u.act (φ.act s) = v.act (φ.act s)) : ∀ t, u.act t = v.act t := by
  subst he
  have hu : u = v := h.cancel (ext_act e)
  rw [hu]
  exact fun _ => rfl

theorem IsPull.unique (h : φ.IsPull) (g : Hom Z Y) (u : Map (f.comp g) M P) :
    ∃! v : Map g N P, v.comp φ = u := by
  choose l hl using fun z => ((h _).extend (g.germ z) (u.semi z)
    (RingHom.congr_fun (f.germ_comp g z).symm)).exists
  have hr (z) : regularSource l z = ⊤ := by
    apply top_unique
    rw [← (h (g.point z)).span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨s, hs, rfl⟩ := M.repr a
    exact ⟨φ.act s, φ.reg hs, rfl, (u.reg hs).congr
      (Eventually.of_forall fun w => (hl w _).symm)⟩
  exact ⟨ofRegularSource l hr, ext hl, fun v hv => h.cancel (hv.trans (ext hl).symm)⟩

def IsPull.desc (h : φ.IsPull) (g : Hom Z Y) (u : Map (f.comp g) M P) : Map g N P :=
  (h.unique g u).exists.choose

theorem IsPull.desc_comp (h : φ.IsPull) (g : Hom Z Y) (u : Map (f.comp g) M P) :
    (h.desc g u).comp φ = u := (h.unique g u).exists.choose_spec

end Map

/-! ### Charts -/

section

variable {V : Type*} [AddCommGroup V] [Module (O X) V] {l : V →ₗ[O X] M.Γ}

/-- Semilinear evaluation. -/
def evalS (M : Sh X) (x : Point X) : M.Γ →ₛₗ[algebraMap (O X) (Germ x)] M.stalk x :=
  BC.semilin _ (M.eval x)

@[simp] theorem evalS_apply (M : Sh X) (x) (s) : M.evalS x s = s.val x := rfl

theorem isChart_iff : IsChart l ↔ ∀ x, BC ((M.evalS x).comp l) :=
  forall_congr' fun _ => (BC.semilin_iff _).symm

theorem IsChart.bc (hl : IsChart l) (x) : BC ((M.evalS x).comp l) :=
  isChart_iff.mp hl x

/-- Maps out of a charted sheaf are classified by maps on the presenting
module. -/
theorem IsChart.rep (hl : IsChart l) (u : V →ₛₗ[f.reg] N.Γ) :
    ∃! φ : Map f M N, ∀ a, φ.Γ (l a) = u a := by
  have (y : Point Y) : RingHomCompTriple f.reg (algebraMap (O Y) (Germ y))
      ((algebraMap (O Y) (Germ y)).comp f.reg) := ⟨rfl⟩
  choose v hv hu using fun y =>
    (hl.bc _).extend (f.germ y) ((N.evalS y).comp u) (Map.germ_reg f y)

  have hr (y) : Map.regularSource v y = ⊤ := by
    apply top_unique
    rw [← (hl.bc (f.point y)).span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨(l a).val, (l a).property _, rfl, ((u a).property y).congr
      (Eventually.of_forall fun z => (hv z a).symm)⟩
  refine ⟨Map.ofRegularSource v hr, fun a => Γ.ext (fun y => hv y a), fun ψ hψ => ?_⟩
  exact Map.ext fun y => LinearMap.congr_fun (hu y (ψ.semi y)
    (fun a => congrArg (fun t => t.val y) (hψ a)))

/-- Pulling a chart: in a compatible square, after base change on the
presenting module, being a pullback is equivalent to being a chart. -/
theorem IsChart.change_iff (hl : IsChart l) (φ : Map f M N)
    {W : Type*} [AddCommGroup W] [Module (O Y) W] {v : V →ₛₗ[f.reg] W}
    (hv : BC v) {k : W →ₗ[O Y] N.Γ} (e : ∀ a, φ.Γ (l a) = k (v a)) :
    φ.IsPull ↔ IsChart k := by
  rw [Map.IsPull, isChart_iff]
  apply forall_congr'
  intro y
  have : RingHomCompTriple f.reg (algebraMap (O Y) (Germ y))
      ((algebraMap (O Y) (Germ y)).comp f.reg) := ⟨rfl⟩
  rw [← hv.comp_iff]
  exact ((hl.bc _).comp_iff_of _ _ (Map.germ_reg f y)
    (fun a => congrArg (fun t => t.val y) (e a))).symm

end

theorem Charted.pull (h : M.Charted) {φ : Map f M N} (hφ : φ.IsPull) :
    N.Charted := by
  obtain ⟨V, _, _, l, hl⟩ := h
  obtain ⟨k, hk, -⟩ := (BC.bc_tensor V f.reg).lift_unique (φ.Γ.comp l)
  exact ⟨_, _, _, k, (hl.change_iff φ (BC.bc_tensor V f.reg) (fun a => (hk a).symm)).mp hφ⟩

theorem Charted.qc (h : M.Charted) : M.QC := by
  intro x
  refine ⟨⊤, trivial, ?_⟩
  intro _ _ _ _ _ hφ
  exact h.pull hφ

theorem QC.pull (h : M.QC) {φ : Map f M N} (hφ : φ.IsPull) : N.QC := by
  intro y
  obtain ⟨U, hy, hU⟩ := h (f.point y)
  refine ⟨f.pre U, hy, ?_⟩
  intro _ g hg _ ψ hψ
  exact hU (f.comp g) hg _ (hψ.comp hφ)

/-! ### Pushforward calculus -/

theorem tendsto_above (f : Hom Y X) (x) : Tendsto f.point (above f x) (𝓝 x) :=
  tendsto_comap

theorem tendsto_toAbove (f : Hom Y X) (g : Hom Z Y) (x) :
    Tendsto g.point (above (f.comp g) x) (above f x) :=
  tendsto_comap_iff.mpr (tendsto_above _ _)

theorem nhds_le_above (f : Hom Y X) (y) : 𝓝 y ≤ above f (f.point y) :=
  map_le_iff_le_comap.mp (f.continuous_point.tendsto y)

theorem spread_above {x} {P : Point Y → Prop} (h : ∀ᶠ y in above f x, P y) :
    ∀ᶠ z in 𝓝 x, ∀ᶠ y in above f z, P y := by
  obtain ⟨U, hU, hu⟩ := h
  exact (eventually_eventually_nhds.mpr hU).mono fun _ hz => ⟨U, hz, hu⟩

theorem above_comp_iff (f : Hom Y X) (g : Hom Z Y) (x) (P : Point Z → Prop) :
    (∀ᶠ z in above (f.comp g) x, P z) ↔
      ∀ᶠ y in above f x, ∀ᶠ z in above g y, P z := by
  constructor
  · rintro ⟨U, hU, hu⟩
    filter_upwards [(tendsto_above f x).eventually
      (eventually_eventually_nhds.mpr hU)] with y hy
    exact ⟨f.point ⁻¹' U, (f.continuous_point.tendsto y).eventually hy, hu⟩
  · intro h
    filter_upwards [(tendsto_toAbove f g x).eventually h] with z hz
    exact (hz.filter_mono (nhds_le_above g z)).self_of_nhds

namespace Map

theorem act_above (φ : Map f M N) {x s} (hs : M.RegAt x s) :
    ∀ᶠ y in above f x, N.RegAt y (φ.act s) :=
  ((tendsto_above f x).eventually hs.spread).mono fun _ => φ.reg_act

theorem above_eq (φ : Map f M N) {x} {s t : M.Raw} (h : ∀ᶠ z in 𝓝 x, s z = t z) :
    ∀ᶠ y in above f x, φ.act s y = φ.act t y :=
  ((tendsto_above f x).eventually h).mono fun y => congrArg (φ.app y)

namespace IsPush
variable {φ : Map f M N}

open Classical in
/-- Lift of a raw section, correct wherever that section is compatible
with some regular lift. -/
def down (_h : φ.IsPush) (t : N.Raw) : M.Raw :=
  fun x => if h : ∃ s, M.RegAt x s ∧ ∀ᶠ y in above f x, φ.act s y = t y
    then h.choose x else 0

theorem down_eq (h : φ.IsPush) {x s} {t : N.Raw} (hs : M.RegAt x s)
    (e : ∀ᶠ y in above f x, φ.act s y = t y) : h.down t x = s x := by
  unfold down
  split
  next hv =>
    apply h.inj hv.choose_spec.1 hs
    exact (hv.choose_spec.2.and e).mono fun _ hz => hz.1.trans hz.2.symm
  next hv => exact (hv ⟨s, hs, e⟩).elim

theorem spec (h : φ.IsPush) {x} {t : N.Raw}
    (ht : ∀ᶠ y in above f x, N.RegAt y t) :
    M.RegAt x (h.down t) ∧ ∀ᶠ y in above f x, φ.act (h.down t) y = t y := by
  obtain ⟨s, hs, e⟩ := h.surj ht
  have d : ∀ᶠ z in 𝓝 x, s z = h.down t z := by
    filter_upwards [hs.spread, spread_above e] with z hz ez
    exact (h.down_eq hz ez).symm
  exact ⟨hs.congr d, ((φ.above_eq d).and e).mono fun _ hz => hz.1.symm.trans hz.2⟩

theorem Γ (h : φ.IsPush) : Function.Bijective (fun s => φ.Γ s) := by
  constructor
  · intro s t e
    exact Sh.Γ.ext fun x => h.inj (s.property x) (t.property x)
      (Eventually.of_forall fun y => congrArg (fun a : N.Γ => a.val y) e)
  · intro t
    have H := fun x => h.spec (x := x) (Eventually.of_forall t.property)
    exact ⟨⟨h.down t.val, fun x => (H x).1⟩, Sh.Γ.ext fun y =>
      ((H _).2.filter_mono (nhds_le_above f y)).self_of_nhds⟩

theorem cancel (h : φ.IsPush) {g : Hom X Z} {u v : Map g P M}
    (e : φ.comp u = φ.comp v) : u = v := by
  apply ext
  intro x a
  obtain ⟨s, hs, rfl⟩ := P.repr a
  exact h.inj (u.reg_act hs) (v.reg_act hs) (Eventually.of_forall fun y =>
    congrArg (fun k : Map (g.comp f) P N => k.act s y) e)

theorem cancel_act (h : φ.IsPush) {g g' : Hom X Z}
    {u : Map g P M} {v : Map g' P M} (he : g = g')
    (e : ∀ s, φ.act (u.act s) = φ.act (v.act s)) : ∀ s, u.act s = v.act s := by
  subst he
  have hu : u = v := h.cancel (ext_act e)
  rw [hu]
  exact fun _ => rfl

theorem unique (h : φ.IsPush) (g : Hom X Z) (u : Map (g.comp f) P N) :
    ∃! v : Map g P M, φ.comp v = u := by
  have H {x s} (hs : P.RegAt (g.point x) s) :
      M.RegAt x (h.down (u.act s)) ∧
        ∀ᶠ y in above f x, φ.act (h.down (u.act s)) y = u.act s y := by
    apply h.spec
    filter_upwards [(tendsto_above f x).eventually
      ((g.continuous_point.tendsto x).eventually hs.spread)] with y hy
    exact u.reg hy
  choose r hr er using fun x => @P.repr (g.point x)
  let v (x : Point X) (a : P.stalk (g.point x)) := h.down (u.act (r x a)) x
  have hv {x s} (hs : P.RegAt (g.point x) s) :
      v x (s (g.point x)) = h.down (u.act s) x := by
    apply h.down_eq (H hs).1
    filter_upwards [(H hs).2, (tendsto_above f x).eventually
      ((g.continuous_point.tendsto x).eventually
        (hs.determines (hr x _) (er x _).symm))] with y hy ey
    exact hy.trans (congrArg (u.app y) ey)

  have hadd (x) (a b) : v x (a + b) = v x a + v x b := by
    obtain ⟨s, hs, rfl⟩ := P.repr a
    obtain ⟨t, ht, rfl⟩ := P.repr b
    rw [hv hs, hv ht, ← Pi.add_apply s t, hv (hs.add ht)]
    apply h.down_eq ((H hs).1.add (H ht).1)
    filter_upwards [(H hs).2, (H ht).2] with y hy ey
    simp only [act_apply, Pi.add_apply, map_add] at *
    rw [hy, ey]
  have hsmul (x) (c : Germ (g.point x)) (a) :
      v x (c • a) = g.germ x c • v x a := by
    obtain ⟨m, hm, rfl⟩ := Germ.mouth_surj c
    obtain ⟨s, hs, rfl⟩ := P.repr a
    rw [hv hs, g.germ_mouth x hm]
    refine (hv (hs.smul hm)).trans (h.down_eq ((H hs).1.smul hm.pull) ?_)
    filter_upwards [(H hs).2, (tendsto_above f x).eventually
      ((g.continuous_point.tendsto x).eventually hm.eventually)] with y hy hmy
    rw [act_apply, act_apply, map_smul, map_smul,
      f.germ_mouth _ hmy.pull, (g.comp f).germ_mouth _ hmy]
    exact congrArg (Germ.mouth y (f.val (g.val m)) • ·) hy

  let w : Map g P M := ⟨v, hadd, hsmul, by
    intro x s hs
    apply (H hs).1.congr
    filter_upwards [(g.continuous_point.tendsto x).eventually hs.spread] with z hz
    exact (hv hz).symm⟩
  have hw : φ.comp w = u := by
    apply ext
    intro y a
    obtain ⟨s, hs, rfl⟩ := P.repr a
    change φ.app y (v _ (s (g.point (f.point y)))) = _
    change P.RegAt (g.point (f.point y)) s at hs
    rw [hv hs]
    exact ((H hs).2.filter_mono (nhds_le_above f y)).self_of_nhds
  exact ⟨w, hw, fun z hz => h.cancel (hz.trans hw.symm)⟩

def lift (h : φ.IsPush) (g : Hom X Z) (u : Map (g.comp f) P N) : Map g P M :=
  (h.unique g u).exists.choose

theorem comp_lift (h : φ.IsPush) (g : Hom X Z) (u : Map (g.comp f) P N) :
    φ.comp (h.lift g u) = u := (h.unique g u).exists.choose_spec

theorem congr {f' : Hom Y X} {φ' : Map f' M N}
    (h : φ.IsPush) (e : f = f') (e' : ∀ s, φ.act s = φ'.act s) :
    φ'.IsPush := by
  subst e
  exact ext_act e' ▸ h

variable {ψ : Map g N P}

theorem eq_above_iff (h : ψ.IsPush) {x} {s t : N.Raw}
    (hs : ∀ᶠ y in above f x, N.RegAt y s)
    (ht : ∀ᶠ y in above f x, N.RegAt y t) :
    (∀ᶠ z in above (f.comp g) x, ψ.act s z = ψ.act t z) ↔
      ∀ᶠ y in above f x, s y = t y := by
  constructor
  · intro e
    filter_upwards [hs, ht, (above_comp_iff _ _ _ _).mp e] with y hy ky ey
    exact h.inj hy ky ey
  · intro e
    exact ((tendsto_toAbove f g x).eventually e).mono fun z => congrArg (ψ.app z)

theorem comp (hψ : ψ.IsPush) (hφ : φ.IsPush) : (ψ.comp φ).IsPush := by
  constructor
  · intro x s t hs ht e
    exact hφ.inj hs ht ((hψ.eq_above_iff (φ.act_above hs) (φ.act_above ht)).mp e)

  · intro x t ht
    have H := ((above_comp_iff _ _ _ _).mp ht).mono fun _ => hψ.spec
    obtain ⟨s, hs, e⟩ := hφ.surj (H.mono fun _ => And.left)
    refine ⟨s, hs, ?_⟩
    filter_upwards [(tendsto_toAbove f g x).eventually e,
      (above_comp_iff f g x _).mpr (H.mono fun _ => And.right)] with z hz ez
    exact (congrArg (ψ.app z) hz).trans ez

theorem comp_iff (hψ : ψ.IsPush) (φ : Map f M N) :
    (ψ.comp φ).IsPush ↔ φ.IsPush := by
  refine ⟨fun h => ?_, hψ.comp⟩
  constructor
  · intro x s t hs ht e
    exact h.inj hs ht ((hψ.eq_above_iff (φ.act_above hs) (φ.act_above ht)).mpr e)
  · intro x t ht
    have ht' : ∀ᶠ z in above (f.comp g) x, P.RegAt z (ψ.act t) :=
      ((tendsto_toAbove f g x).eventually ht).mono fun _ => ψ.reg_act
    obtain ⟨s, hs, e⟩ := h.surj ht'
    exact ⟨s, hs, (hψ.eq_above_iff (φ.act_above hs) ht).mp e⟩

end IsPush

theorem isPush_id_iff {L : Sh X} {u : Arrow M L} : u.IsPush ↔ u.Bijective := by
  have e (x : Point X) : above (Hom.id X) x = 𝓝 x := comap_id

  constructor
  · intro h
    constructor
    · intro x a b hab
      obtain ⟨s, hs, rfl⟩ := M.repr a
      obtain ⟨t, ht, rfl⟩ := M.repr b
      apply h.inj hs ht
      rw [e]
      exact (u.reg_act hs).determines (u.reg_act ht) hab
    · intro x a
      obtain ⟨t, ht, rfl⟩ := L.repr a
      obtain ⟨s, -, he⟩ := h.surj (x := x) (t := t) (by rw [e]; exact ht.spread)
      rw [e] at he
      exact ⟨s x, he.self_of_nhds⟩
  · intro h
    constructor
    · intro x s t _ _
      rw [e]
      exact fun he => h.1 x he.self_of_nhds
    · intro x t
      rw [e]
      exact fun ht => h.2.local_lift ht.self_of_nhds

@[simp] theorem isPush_id : (Sh.id M).IsPush := isPush_id_iff.mpr bijective_id

end Map
end OAI.NumberTheory.BSD.AG.Sh
