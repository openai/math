module

import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Transport.Form
import OAI.NumberTheory.BSD.C06.Decor.WidthGrid
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
public import OAI.NumberTheory.BSD.C08.Ext.Prepare
public import OAI.NumberTheory.BSD.C08.Ext.Vertical
public import OAI.NumberTheory.BSD.C08.Replace.API
public import OAI.NumberTheory.BSD.C08.Replace.Juxtapose

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

section

/-!
## The neutral spectator in vertical extension

We have adjusted the diagrams in `Prepare`. A second realization via
their clear approximations gives the generic template for all the lifts,
and itself gives a neutral arithmetic family `J`.

Crucially we keep the *same generic family*: for each line we identify
this second realization with the original generic value by endpoint
comparison. This ensures graphs match for all arrows (no countability
needed), and later ensures that at all slot lifts the matching of graphs
and cuts is obtained simply by tensoring the originals.

Here we construct `Spectator` from a ready site; also prove two tools for
the lift step, `extend_forms` (pencil criterion with upper price bound)
and `relaxGraph`.
-/

open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C08.Ext
open AC AG Deck Screen

section
variable {A : AC} {E : Geo} {i : Axis}

private theorem column_strict {X Y : A.G.Obj} {m : A.Form X} {n : A.Form Y}
    {f : X ⟶ₒ Y ×ₒ Y}
    (inj : Function.Injective f)
    (int : m.Integral (n.prod n) f)
    (upper : (n.bundle ×ᵦ n.bundle).price f.range ≤ m.mass) :
    m.IsStrict (n.prod n) f := by
  refine ⟨int, le_antisymm ?_ int.lift.mass_le_deg⟩
  rw [Hom.ker_eq_bot.mpr inj, Form.deg_bot, zero_add, Form.prod, Bundle.form_deg]
  exact (Bundle.deg_le_price ..).trans (WithBot.coe_le_coe.mpr upper)

/-- A convenient version of the pencil criterion. -/
theorem extend_forms [DecorGridAPI] {F : LexMod (widthChart E {i}) A.G} (h : F.Exact)
    (m : ∀ u : Tag i, A.Form (F.eval u.w))
    (maps : ∀ u v s, (m u).Integral (m v) (F.act u.w v.w s))
    (upper : ∀ u : Tag i, ((m u.step).bundle ×ᵦ (m u.step).bundle).price
      (F.stepCol u.w i).range ≤ (m u).mass)
    (a b : ℝ) (mass : ∀ u, (m u).mass = a + u.t * b) :
    ∃ p : BLex.Form A F, p.Exact ∧ ∀ u : Tag i, p.eval u.w = m u := by
  suffices ∃ p : BLex.Form A F, p.Exact ∧ ∀ W hw, p.eval W = m ⟨W,hw⟩ by
    exact this.imp fun p h => ⟨h.1, fun u => h.2 u.w u.valid⟩
  refine BLex.Form.exists_exact_of_grid F h (fun W hw => m ⟨W,hw⟩)
    (fun U V hu hv s _ => maps ⟨U,hu⟩ ⟨V,hv⟩ s) ?_
  intro W hw j hj
  obtain rfl : j = i := by simpa using hj
  let u : Tag j := ⟨W,hw⟩
  constructor
  · exact column_strict ((DecorGridAPI.facts F).short hw hj (h _)).injective
      ((maps u u.step _).prod (maps u u.step _)) (upper u)
  · change (m u).mass + (m u.step.step).mass = 2 * (m u.step).mass
    rw [mass, mass, mass, Tag.t_step, Tag.t_step]
    ring
end

section
variable {A B : AC} [A.Tensor] [B.Tensor] {I : Type} {u : Ultrafilter I}
variable {T : AC.Transport u (fun _ => A) B}
variable {X : I → A.Bundle} {y z : B.Bundle}

/-- Lift a generic link to a bundle link (in skeletal form). -/
theorem has_form (h : UI u X) {v} (k : T.G.Link (fun j => (X j).fiber) v) :
    ∃ (m : B.Form v) (l : T.Link X m.bundle), l.fiber = k := by
  let l := T.imageLink h (T.C.root (T.adm_ui h)) k
  refine ⟨(T.image h (T.C.root (T.adm_ui h)) k).form, T.ofForm _ _ k ?_, rfl⟩
  rw [Form.bundle_form]
  exact l.form

omit [B.Tensor] in
theorem integral_price_graph {f : y.fiber ⟶ₒ z.fiber} (h : y.Integral z f) :
    (y ×ᵦ z).price f.graph = y.mass :=
  ((Bundle.deg_eq_coe _).mp ((Bundle.integral_iff_graph _ _ _).mp h)).2

/-- Realizing a graph, given its expected price. -/
theorem relaxGraph (l : T.Link X (y ×ᵦ z))
    {f : y.fiber ⟶ₒ z.fiber} {U : ∀ j, (X j).Cut}
    (rel : l.fiber.relCut U f.graph)
    (good : ∀ j, (X j).Good (U j))
    (price : Tendsto (fun j => (X j).price (U j)) u (𝓝 y.mass)) :
    y.Integral z f ∧ l.Recover U f.graph := by
  have h := l.upper_tendsto U (.of_forall good) price
  rw [(l.fiber.rel_cut U).unique rel] at h
  have int := (y.integral_iff_le_deg z f).mpr ((y ×ᵦ z).coe_le_deg.mpr h)
  exact ⟨int, good, rel, h.1, by rw [integral_price_graph int]; exact price⟩
end

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G}
variable {E : Geo} {i : Axis}

/-- Clear realization at the same generic fiber, via covered identity. -/
structure Veil (y : s.B.Bundle) (r : s.Rep .ver y.fiber) where
  seq : I → D.A.Bundle
  pose (j) : (r.amb j).Pose (seq j)
  shadow : Bundle.Pose.Shadow s.u (fun j => r.pose j 1) pose
  link : s.tr.Link seq y
  covers : Pose.Covers (fun j => (pose j).fiber) (fun j => (r.pose j 1).fiber)
    (fun j => (r.amb j).fiber.id) link.fiber (r.link 1).fiber (.refl _)
  neutral : y.Neutral

namespace Veil
variable {c : I → ℝ} {t : ℝ}

/-- Exists if at one the representation satisfies Run hypotheses. -/
theorem exists_form {X} {r : s.Rep .ver X}
    (a : R.Runnable s.u c t (fun j => r.pose j 1)) :
    ∃ m : s.B.Form X, Nonempty (Veil m.bundle r) := by
  obtain ⟨Y,Q,run⟩ := a
  obtain ⟨k,h⟩ := run.shadow.near.exists_refl_left s.tr.limit
    (s.tr.adm_fiber run.shadow_ui) (r.link 1).fiber
  obtain ⟨m,l,rfl⟩ := has_form run.shadow_ui k
  exact ⟨m, ⟨Y,Q,run.shadow,l,h,run.shadow_neutral l⟩⟩

variable {y z : s.B.Bundle} {r : s.Rep .ver y.fiber} {q : s.Rep .ver z.fiber}
variable (v : Veil y r) (w : Veil z q)

theorem run (a : R.Runnable s.u c t (fun j => r.pose j 1)) :
    R.Run s.u c t (fun j => r.pose j 1) v.pose := by
  obtain ⟨_,_,run⟩ := a
  exact ⟨run.esc,run.lo,run.hi,v.shadow,run.law,run.put⟩

@[implicit_reducible] def prod : Veil (y ×ᵦ z) (r.prod q) where
  seq j := v.seq j ×ᵦ w.seq j
  pose j := (v.pose j).prod (w.pose j)
  shadow := v.shadow.prod w.shadow
  link := v.link.prod w.link
  covers := without_expected_type v.covers.prod w.covers
  neutral := v.neutral.prod w.neutral

/-- A synchronized cut has corresponding realization on the shadow. -/
theorem matches_cut {c : r.Cuts} {U}
    (sync : D.SyncPre s.rate .ver r.pose c)
    (rel : (r.link 1).fiber.relCut (fun j => c j 1) U) :
    ∃ d, Bundle.Pose.ShadowCut s.u (fun j => r.pose j 1) v.pose (fun j => c j 1) d ∧
      v.link.fiber.relCut d U := by
  obtain ⟨d,h⟩ := sync.exists_shadowCut v.shadow
  refine ⟨d,h,?_⟩
  have k := (v.covers.close s.tr.limit h.close (v.link.fiber.rel_cut d)).unique rel
  rw [Iso.refl_hom, Hom.id_map] at k
  rw [← k]
  exact v.link.fiber.rel_cut d

include v w in
/-- Consequently diagram arrows are integral in the clear realization. -/
theorem integral {f} (hf : r.Good q f) : y.Integral z f := by
  obtain ⟨c,a⟩ := hf.witness
  obtain ⟨d,h,e⟩ := (v.prod w).matches_cut a.sync (a.rel 1)
  have cl := h.in_interval (v.prod w).shadow
  refine (relaxGraph (v.prod w).link e (fun j => (cl j).good) ?_).1
  rw [v.neutral.mass_zero]
  exact tendsto_const_nhds.congr fun j => (cl j).price_zero.symm

end Veil

namespace Site
variable {L : Site s E i}

/-- The neutral spectator family with its matching realizations. -/
structure Spectator (L : Site s E i) where
  form : BLex.Form s.B L.F
  exact : form.Exact
  veil (u : Tag i) : Veil (form.eval u.w).bundle (L.rep u)

theorem Ready.exists_spectator [DecorGridAPI] (h : L.Ready R) :
    Nonempty (Spectator L) := by
  choose m' a using fun u => Veil.exists_form (h.run u)
  let m (u : Tag i) : s.B.Form (L.F.eval u.w) := m' u
  let v (u) : Veil (m u).bundle (L.rep u) := Classical.choice (a u)
  have ms (u) : (m u).mass = 0 := (v u).neutral.mass_zero
  obtain ⟨f,ex,eq⟩ := extend_forms L.exact m
    (fun u t a => (v u).integral (v t) (L.act u t a))
    (fun u => by
      rw [ms]
      exact ((v u.step).neutral.prod (v u.step).neutral).price_nonpos _)
    0 0 (fun u => by rw [ms, mul_zero, add_zero])
  exact ⟨f,ex,fun u => by rw [eq u]; exact v u⟩

end Site
end OAI.NumberTheory.BSD.C08.Ext

end

section

open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD
open AC Deck Screen

variable {G : PhaseGroup} {pr : Set Nat.Primes}

namespace VerticalSlot

variable {A : AC} [A.Tensor] {V : PlaceEnv A pr} {R : Rot V G}
variable (σ : VerticalSlot R)

/-- Scale (rho times comass). -/
def scale : ℝ := σ.x.x.rho * (σ.K.profile σ.B).comass

/-- Price law for a cut, in terms of length and price on a line. -/
def cost (l p : ℝ) : ℝ := l * σ.bag.mass + p * σ.scale

abbrev shiftBag (c : ℝ) := σ.x.bag σ.B σ.K (σ.w + c)

end VerticalSlot

variable {D : Deck G} {I : Type} {s : D.Screen I}
variable {V : PlaceEnv D.A pr} {V' : PlaceEnv s.B pr} {R : Rot V G} {R' : Rot V' G}
variable {S : AC.Strong D.A s.B}

abbrev ReSetting.carrier (_K : ReSetting R R' S s.tr) (σ : VerticalSlot R) :=
  S.G.obj σ.bag.fiber

namespace C08.Ext

variable (K : ReSetting R R' S s.tr) (σ : VerticalSlot R) (c : I → ℝ)
variable {x : s.B.Bundle} {r : s.Rep .ver x.fiber} (v : Veil x r)

/-- Lift to a slot, allowing for redistributions. -/
structure Track (y : s.B.Bundle)
    {C : I → D.A.Bundle}
    (ℓ : ∀ j, σ.shiftBag (c j) ⊗ᵦ r.amb j ≅ᵦ C j)
    (e : K.carrier σ ⊗ₒ x.fiber ≅ₒ y.fiber) where
  seq : I → D.A.Bundle
  pose (j) : (C j).Pose (seq j)
  lift j : σ.x.LiftPos σ.B σ.K (σ.w + c j) (ℓ j) (r.pose j 1) (pose j)
  link : s.tr.Link seq y
  real : K.Realized σ.x σ.B σ.K σ.w c ℓ v.pose pose v.link.fiber link.fiber e

/-- Lift to a slot (one line, identity comparisons). -/
abbrev Lane (m : s.B.Form (K.carrier σ ⊗ₒ x.fiber)) :=
  Track K σ c v m.bundle (fun _ => .refl _) (.refl _)

namespace Track

variable {K σ c v}
variable {y : s.B.Bundle} {C : I → D.A.Bundle}
variable {ℓ : ∀ j, σ.shiftBag (c j) ⊗ᵦ r.amb j ≅ᵦ C j}
variable {e : K.carrier σ ⊗ₒ x.fiber ≅ₒ y.fiber}
variable (a : Track K σ c v y ℓ e)

/-- A lifted cut sequence. -/
abbrev Lifts (U : r.Cuts) (W : ∀ j, (a.seq j).Cut) :=
  ∀ j, σ.x.LiftCut σ.B σ.K (σ.w + c j) (ℓ j) (r.pose j 1) (a.pose j) (U j 1) (W j)

variable [R.Rich] [InduceAPI] [CoreAPI]

/-- Any synchronized cut lifts. -/
theorem exists_lift (split : D.Split R) {U : r.Cuts}
    (sync : D.SyncPre s.rate .ver r.pose U) : ∃ W, a.Lifts U W :=
  Classical.skolem.mp fun j => (a.lift j).exists_cut (split.code (sync.sync.code j 1))

/-- Lifting of synchronized cuts amounts generically to tensoring. -/
theorem relCut (hn : ∀ j, 0 ≤ c j)
    {U W} (lift : a.Lifts U W) (sync : D.SyncPre s.rate .ver r.pose U)
    {u} (rel : (r.link 1).fiber.relCut (fun j => U j 1) u) :
    a.link.fiber.relCut W (e.hom.map (⊤ ⊗ₛ u)) := by
  obtain ⟨_,h,d⟩ := v.matches_cut sync rel
  exact a.real.relCut (.of_forall hn) h lift d

omit [CoreAPI]

private theorem price (hr : r.Valid c)
    {U W} (lift : a.Lifts U W) (j) :
    (a.seq j).price (W j) =
      σ.cost (len (U j 1)) ((r.val j 1).price (U j 1)) := by
  have h := (a.lift j).lo.law.bag_mass σ.w (σ.w + c j)
  rw [add_sub_cancel_left] at h
  have hu := (lift j).good
  rw [(lift j).price (a.lift j), h, VerticalSlot.cost,
    ← Bundle.form_price (r.val j 1), hr.shift_one,
    D.v.price_shift _ _ ((Bundle.form_good _ _).mpr hu),
    Bundle.form_price, D.v_n, one_mul, VerticalSlot.scale, VerticalSlot.bag]
  ring

/-- Expected price in the limit if the represented cut was recovering. -/
theorem tendsto_price (hr : r.Valid c)
    {U W} (lift : a.Lifts U W) {u}
    (h : (r.link 1).Recover (fun j => U j 1) u) :
    Tendsto (fun j => (a.seq j).price (W j)) s.u
      (𝓝 (σ.cost (len u) ((r.bundle 1).price u))) :=
  (((s.tr.limit.tendsto_len_one h.rel).mul_const σ.bag.mass).add
    (h.tendsto.mul_const σ.scale)).congr fun j => (a.price hr lift j).symm

include a in
theorem mass (hr : r.Valid c) :
    y.mass = σ.cost x.rank (r.bundle 1).mass := by
  have h := a.tendsto_price hr (U := fun _ _ => ⊤) (fun j => (a.lift j).top)
    (r.link 1).recover_top
  simp only [Bundle.price_top, len_top] at h
  exact tendsto_nhds_unique a.link.tendsto_mass h

end Track

namespace Lane
variable {K σ c v}

section

variable {x' : s.B.Bundle} {r' : s.Rep .ver x'.fiber} {v' : Veil x' r'}
variable {m : s.B.Form (K.carrier σ ⊗ₒ x.fiber)} {n : s.B.Form (K.carrier σ ⊗ₒ x'.fiber)}
variable (a : Lane K σ c v m) (b : Lane K σ c v' n)
variable [R.Rich] [InduceAPI] [CoreAPI]

@[implicit_reducible] def prod :
    Track K σ c (v.prod v') (m.bundle ×ᵦ n.bundle)
      (fun _ => (Bundle.Iso.refl _).tensPair (.refl _)) (tensProd _ _ _) where
  seq j := a.seq j ×ᵦ b.seq j
  pose j := (a.pose j).prod (b.pose j)
  lift j := (a.lift j).prod (b.lift j)
  link := a.link.prod b.link
  real := by
    have h := a.real.prod b.real
    rw [Iso.prod_refl, Iso.trans_refl] at h
    exact h

omit [InduceAPI] [CoreAPI] in
private theorem graph_eq_range {C : Stage} {X Y : C.Obj} (f : X ⟶ₒ Y) :
    f.graph = (X.id.prod f).range := by
  ext p
  rw [Hom.mem_graph, Hom.mem_range]
  exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, by rintro ⟨t,rfl⟩; rfl⟩

omit [InduceAPI] [CoreAPI] in
private theorem graph_tens {C : Stage} [C.Tensor] {X Y : C.Obj} (f : X ⟶ₒ Y) (W : C.Obj) :
    (tensProd W X Y).hom.map (⊤ ⊗ₛ f.graph) = (W.id ⊗ₕ f).graph := by
  rw [graph_eq_range, map_tensProd_range, id_tens_id, graph_eq_range]

/-- Given diagram arrow witness, the lift is a recovering graph.
This also supplies the input for the mixed pairing. -/
theorem recover_graph (hn : ∀ j, 0 ≤ c j) (hr : r.Valid c) (hr' : r'.Valid c)
    {f} (hf : r.Good r' f)
    {U} (wit : (r.prod r').Witnesses f.graph U)
    {W} (lift : (a.prod b).Lifts U W) :
    m.Integral n ((K.carrier σ).id ⊗ₕ f) ∧
    (a.link.prod b.link).Recover W ((K.carrier σ).id ⊗ₕ f).graph := by
  have rel := (a.prod b).relCut hn lift wit.sync (wit.rel 1)
  rw [graph_tens] at rel
  refine relaxGraph (a.link.prod b.link) rel (fun j => (lift j).good') ?_
  have t := (a.prod b).tendsto_price (hr.prod hr') lift (wit.recovers 1)
  rw [a.mass hr]
  have len : len f.graph = x.rank := by
    simpa [Hom.graphOn, Bundle.rank] using f.len_graphOn ⊤
  have p : ((r.prod r').bundle 1).price f.graph = (r.bundle 1).mass :=
    integral_price_graph (hf.integral_bundle 1)
  rw [p, len] at t
  exact t

include a b in
theorem integral (split : D.Split R) (hn : ∀ j, 0 ≤ c j)
    (hr : r.Valid c) (hr' : r'.Valid c)
    {f} (hf : r.Good r' f) : m.Integral n ((K.carrier σ).id ⊗ₕ f) := by
  obtain ⟨_,wit⟩ := hf.witness
  obtain ⟨_,lift⟩ := (a.prod b).exists_lift split wit.sync
  exact (a.recover_graph b hn hr hr' hf wit lift).1

end
end Lane

/-! ## Lifting -/

section
variable [R.Rich] [InduceAPI] [CoreAPI] [ReplacementAPI]

include K in
private theorem exists_lift_ui {c : I → ℝ} {C X Y : I → D.A.Bundle} {t : ℝ}
    {P : ∀ j, (C j).Pose (X j)} {Q : ∀ j, (C j).Pose (Y j)}
    (a : R.Run s.u c t P Q) :
    ∃ (Z : I → D.A.Bundle) (p : ∀ j, (σ.shiftBag (c j) ⊗ᵦ C j).Pose (Z j)),
      (∀ j, σ.x.LiftPos σ.B σ.K (σ.w + c j) (.refl _) (P j) (p j)) ∧ UI s.u Z := by
  choose Z p h using fun j => MObj.LiftPos.exists
    (w := σ.w + c j) (.refl _) (P j) σ.good (a.lo j) (a.hi j)
  exact ⟨Z, p, h, K.replacement.ui a h⟩

variable {c}

theorem Veil.exists_lane [BagAPI] {t : ℝ}
    (h : R.Runnable s.u c t (fun j => r.pose j 1)) :
    ∃ m, Nonempty (Lane K σ c v m) := by
  have a := v.run h
  obtain ⟨Z,p,l,ui⟩ := exists_lift_ui K σ a
  let k := s.tr.G.root (s.tr.adm_fiber ui)
  obtain ⟨e,real⟩ := v.shadow.realized K a.eventually_nonneg l v.link.fiber k
  obtain ⟨m,b,d⟩ := has_form ui (k.relink e.symm)
  exact ⟨m, ⟨Z,p,l,b,by rw [d]; exact real.refl_right⟩⟩

variable {K σ v}

/-- A cut tied via runnable ends has its tensor priced by the left end. -/
theorem Track.price_tied (split : D.Split R) (hn : ∀ j, 0 ≤ c j)
    {y : s.B.Bundle} {C : I → D.A.Bundle}
    {ℓ : ∀ j, σ.shiftBag (c j) ⊗ᵦ r.amb j ≅ᵦ C j}
    {e : K.carrier σ ⊗ₒ x.fiber ≅ₒ y.fiber}
    (a : Track K σ c v y ℓ e)
    {u t t'} (h : Tied R c r u t t') :
    y.price (e.hom.map (⊤ ⊗ₛ u)) = σ.bag.mass + t * σ.scale := by
  obtain ⟨l,r,U,sync,rel,mid⟩ := h
  obtain ⟨_,_,al⟩ := l.run
  obtain ⟨_,_,ar⟩ := r.run
  obtain ⟨_,_,L,ul⟩ := exists_lift_ui K σ al
  obtain ⟨_,_,R,ur⟩ := exists_lift_ui K σ ar
  obtain ⟨W,lift⟩ := a.exists_lift split sync
  obtain ⟨_,⟨l'⟩⟩ := s.tr.has ul
  obtain ⟨_,⟨r'⟩⟩ := s.tr.has ur
  have trans := HasShort.transport
    (fun j => ((mid j).lift (L j) (a.lift j) (R j) (lift j)).hasShort) l' a.link r'
  rw [← (a.link.fiber.rel_cut W).unique (a.relCut hn lift sync rel), trans.price]
  exact al.link_mass L l'

end

/-! ## The lifted family -/

namespace Site
variable {E : Geo} {i : Axis} {L : Site s E i}

abbrev SlotForm (L : Site s E i) :=
  BLex.Form s.B (L.F.tensLeft (K.carrier σ))

abbrev Spectator.LaneAt (J : Spectator L) (u : Tag i) :=
  Lane K σ L.c (J.veil u)

/-- The slot form is given by lifting at every tag. -/
structure Spectator.Spans (J : Spectator L) (f : SlotForm K σ L) : Prop where
  exact : f.Exact
  lane (u : Tag i) : Nonempty (J.LaneAt K σ u (f.eval u.w))

namespace Spectator
variable {K σ} {J : Spectator L}
variable {f : SlotForm K σ L}

@[implicit_reducible] def Spans.atTag (h : J.Spans K σ f) (u) :
    J.LaneAt K σ u (f.eval u.w) := Classical.choice (h.lane u)

variable [R.Rich] [InduceAPI]

theorem LaneAt.mass {u : Tag i} {m} (a : J.LaneAt K σ u m) :
    m.mass = σ.bag.mass + u.t * σ.scale := by
  have h := Track.mass a (L.valid u)
  change m.mass = σ.cost (L.F.eval u.w).vol ((L.rep u).bundle 1).mass at h
  rw [h, L.rank, L.mass, VerticalSlot.cost, one_mul]

theorem Spans.mass (h : J.Spans K σ f) (u : Tag i) :
    (f.toBLex.eval u.w).mass = σ.bag.mass + u.t * σ.scale :=
  (h.atTag u).mass

theorem Spans.mass_eval_zero (h : J.Spans K σ f) :
    (f.toBLex.eval 0).mass = σ.bag.mass := by
  simpa only [Tag.t_zero, zero_mul, add_zero] using! h.mass 0

theorem Spans.rank (h : J.Spans K σ f) (g : L.Ready R) (u : Tag i) :
    (f.toBLex.eval u.w).rank = σ.bag.rank :=
  ((J.veil u).run (g.run u)).link_rank (h.atTag u).lift (h.atTag u).link

variable [CoreAPI] [ReplacementAPI] (split : D.Split R) (g : L.Ready R)
include split g

/-- Price of the lifted pencil image. -/
theorem range_price (u : Tag i) {m}
    (a : J.LaneAt K σ u.step m) :
    (m.bundle ×ᵦ m.bundle).price (((L.F.tensLeft (K.carrier σ)).stepCol u.w i).range) =
      σ.bag.mass + u.t * σ.scale := by
  have h := (a.prod a).price_tied split g.nonneg (g.tied u)
  rw [Site.range, LexMod.stepCol, map_tensProd_range] at h
  exact h

variable [DecorGridAPI] [BagAPI]

/-- Construct the exact lifted family. -/
theorem exists_spans (K : ReSetting R R' S s.tr) (σ : VerticalSlot R) (J : Spectator L) :
    ∃ f, J.Spans K σ f := by
  choose m' h using fun u => (J.veil u).exists_lane K σ (g.run u)
  let m (u : Tag i) : s.B.Form ((L.F.tensLeft (K.carrier σ)).eval u.w) := m' u
  let a u : J.LaneAt K σ u (m u) := Classical.choice (h u)
  obtain ⟨p,ex,eq⟩ := extend_forms (L.exact.tensLeft _) m
    (fun u v s => without_expected_type (a u).integral (a v) split g.nonneg
      (L.valid u) (L.valid v) (L.act u v s))
    (fun u => ((range_price split g u (a u.step)).trans (a u).mass.symm).le)
    σ.bag.mass σ.scale (fun u => (a u).mass)
  exact ⟨p,ex,fun u => by rw [eq u]; exact ⟨a u⟩⟩

end Spectator

/-! ## Renewal and projection -/

namespace Spectator

/-- A renewal common to all the lifted slot families. -/
abbrev Realizing (J : Spectator L) :=
  K.Realizing L.c (L.native 0) (J.veil 0).pose (J.veil 0).link

variable {K σ} {J : Spectator L} {f : SlotForm K σ L}

theorem Spans.renewal (h : J.Spans K σ f) {r} (hr : J.Realizing K r) :
    ∃ e : f.toBLex.eval 0 ≅ᵦ (r.obj σ.x).bag σ.B σ.K σ.w,
      e.fiber = (r.bagLink _ _ _ _ σ.good).fiber.iso := by
  let a := h.atTag 0
  obtain ⟨e,p⟩ := hr.integral σ.good a.lift a.link a.real
  rw [Iso.refl_trans] at p
  exact ⟨e,p⟩

variable [R.Rich] [ReplacementAPI]

theorem exists_realizing (J : Spectator L) (K : ReSetting R R' S s.tr)
    (g : L.Ready R) : ∃ r, J.Realizing K r :=
  K.replacement.renew ((J.veil 0).run (g.run 0)) (J.veil 0).link

variable [BagAPI]

theorem Spans.projection (h : J.Spans K σ f)
    {f₀ : SlotForm K σ.toFull L} (h₀ : J.Spans K σ.toFull f₀)
    (g : L.Ready R) (u : Tag i) :
    ∃ p : f₀.toBLex.eval u.w ⟶ᵦ f.toBLex.eval u.w,
      p.fiber = S.G.map σ.proj.fiber ⊗ₕ (L.F.eval u.w).id ∧
      Function.Surjective p.obj := by
  let a₀ := h₀.atTag u
  let a := h.atTag u
  obtain ⟨p,s,e⟩ := K.replacement.projection ((J.veil u).run (g.run u))
    a₀.lift a.lift a₀.link a.link a₀.real a.real
  erw [Iso.refl_hom, Iso.refl_hom, Hom.comp_id, Hom.id_comp] at e
  exact ⟨p,e,s⟩

end Spectator
end Site
end C08.Ext
end OAI.NumberTheory.BSD

end
