module

import OAI.NumberTheory.BSD.C03.Grid.Cell
import OAI.NumberTheory.BSD.C03.Place.ShiftSlope
import OAI.NumberTheory.BSD.C03.Slope.Crop
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C08.Ext.Boost
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Ultra.CutTens
import OAI.NumberTheory.BSD.Prob.Law.Weak
public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.Widths.Countable
public import OAI.NumberTheory.BSD.C06.Decor.Width
public import OAI.NumberTheory.BSD.C06.Lex.Tensor
public import OAI.NumberTheory.BSD.C08.Ext.FullPad
public import OAI.NumberTheory.BSD.C08.Ext.Lift
public import OAI.NumberTheory.BSD.C08.Ext.Split
public import OAI.NumberTheory.BSD.C08.Replace.Run
public import OAI.NumberTheory.BSD.C08.Scale.API
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.Diag.Subquot

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

section

open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} {D : Deck G} {I : Type} {u : Ultrafilter I}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G}

theorem Split.exists_fullPad [ScaleAPI] [R.Rich] (s : D.Split R)
    (r : BareRate u) (m : I → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ (C : D.A.Bundle) (U : I → C.Cut),
      C.rank = 1 ∧ D.FullPad r (fun _ => C) U m 0 := by
  obtain ⟨e, he, ep⟩ := r.exists_pos
  obtain ⟨C, -, h, p⟩ := R.exists_aux
  choose U c t a using fun i => p (m i) (hm i) (e i) (ep i)
  refine ⟨C, U, h, fun i => s.of_code (c i), by simp [h], ?_, ?_⟩
  · refine he.of_le' (fun i => sub_nonneg.mpr (Cut.len_le_vol _)) ?_
    simpa only [h] using (fun i => (t i).le)
  · simp only [sub_zero]
    exact squeeze_zero (fun _ => Law.absMean_nonneg _) (fun i => (a i).le) he.tendsto

end OAI.NumberTheory.BSD.Deck

namespace OAI.NumberTheory.BSD
open AC

namespace Rot
variable {G : PhaseGroup} {A : AC} [A.Tensor] {I : Type}
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} (R : Rot V G)

def Runnable (u : Ultrafilter I) (c : I → ℝ) (t : ℝ)
    {C X : I → A.Bundle}
    (P : ∀ i, (C i).Pose (X i)) : Prop :=
  ∃ (Y : I → A.Bundle) (Q : ∀ i, (C i).Pose (Y i)),
    R.Run u c t P Q
end Rot

namespace Deck.Screen
variable {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Screen I)
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G}

structure Trial (b : I → ℝ) where
  t : ℝ
  C : I → D.A.Bundle
  X : I → Facet.ver.Param G → D.A.Bundle
  pose (i : I) (z) : (C i).Pose (X i z)
  sync : D.SyncPose s.rate .ver pose
  law : Tendsto (fun i => (X i 1).law.shift (b i)) s.u (𝓝 (Law.dirac t))

/-- A vertical diagram realizing neutral unit-mass lines in every view. -/
structure Pad (m : I → ℝ) where
  obj : s.B.G.Obj
  rep : s.Rep .ver obj
  valid : rep.Valid m
  neutral (z) : (rep.bundle z).Neutral
  vol : obj.vol = 1

variable {s} {b : I → ℝ}

abbrev Trial.Success (T : s.Trial b) (R : Rot V G) {m : I → ℝ} (p : s.Pad m) : Prop :=
  R.Runnable s.u (b + m) T.t
    (fun i => (T.pose i 1).tens (p.rep.pose i 1))

namespace Rep.Valid
variable {X : s.B.G.Obj} {r : s.Rep .ver X}

theorem shift_one (h : r.Valid b) (i) :
    (r.val i 1).form = D.v.shift (b i) (r.base i 1).bundle.form := by
  simp [h.shift rfl]

/-- Actual realization at base rotation versus the pose, with the prescribed shift. -/
def twOneIso (h : r.Valid b) (i) :
    D.v.tw (b i) (r.base i 1).bundle ≅ᵦ r.val i 1 :=
  Bundle.transportFormIso _ _ (.refl _) (by rw [Form.transport_refl,
    D.v.form_tw, h.shift_one])

@[simp] theorem twOneIso_fiber (h : r.Valid b) (i) :
    (h.twOneIso i).fiber = Iso.refl _ := rfl

theorem pose_law (h : r.Valid b) :
    Tendsto (fun i => (r.base i 1).bundle.law.shift (b i)) s.u
      (𝓝 (r.bundle 1).law) := by
  refine (r.link 1).tendsto_law.congr fun i => ?_
  refine (h.twOneIso i).law_eq.symm.trans ?_
  rw [D.v.law_tw, D.v_n, one_mul]

/-- A diagram giving a unit Dirac law at one defines a trial immediately. -/
@[implicit_reducible] def trial (h : r.Valid b) (t : ℝ)
    (law : (r.bundle 1).law = Law.dirac t) : s.Trial b where
  t := t
  C := r.amb
  X i z := (r.base i z).bundle
  pose := r.pose
  sync := r.sync
  law := law ▸ h.pose_law

end Rep.Valid

private theorem neutral_law {A : AC} {B : A.Bundle} (h : B.Neutral)
    (r : B.rank = 1) : B.law = 1 := by
  simpa [Law.amp, r] using Bundle.neutral_iff_law.mp h

theorem Pad.law (p : s.Pad b) (z) : (p.rep.bundle z).law = 1 :=
  neutral_law (p.neutral z) p.vol

private theorem lo_law {A : AC} [A.Tensor] [A.Ambient]
    {C D X Y : A.Bundle} (P : C.Pose X) (Q : D.Pose Y)
    (lo : Q.lo = ⊥) (n : D.Neutral) (r : D.rank = 1) :
    (C ⊗ᵦ D).D.lawOn (P.tens Q).lo = C.D.lawOn P.lo := by
  rw [Bundle.Pose.tens_lo, lo, Cut.cross, Cut.tens_bot, sup_bot_eq]
  have e := (C.tensSubIso D P.good_lo D.good_top).law_eq
  rw [Bundle.law_tens, Bundle.law_sub, Bundle.law_sub, Bundle.law_sub,
      show D.D.lawOn ⊤ = D.law from rfl, neutral_law n r, mul_one] at e
  exact e.symm

private theorem trial_success (split : D.Split R) (T : s.Trial b)
    {m : I → ℝ} (p : s.Pad m)
    (esc : Tendsto (b + m) s.u atTop)
    (rank : ∀ i, (p.rep.amb i).rank = 1)
    (lo : ∀ i z, (p.rep.pose i z).lo = ⊥)
    (put : Tendsto (fun i => ((T.C i).D.lawOn (T.pose i 1).lo).put
      (-(b i + m i) + T.t)) s.u (𝓝 0)) :
    T.Success R p := by
  have h := T.sync.tens p.rep.sync
  obtain ⟨Y,Q,sh⟩ := h.exists_shadow
  refine ⟨Y,Q,esc,fun i => split.code (h.lo.code i 1),
    fun i => split.code (h.hi.code i 1),sh,?_,?_⟩
  · have t := T.law.mul p.valid.pose_law
    rw [p.law, mul_one] at t
    refine t.congr fun i => ?_
    simp only [Law.shift, Bundle.law_tens, Pi.add_apply, Law.dirac_add, mul_mul_mul_comm]
  · refine put.congr fun i => ?_
    rw [lo_law _ _ (lo i 1) (p.rep.sync.base.neutral i) (rank i)]
    rfl

/-- Adjust all trials simultaneously. -/
theorem adjust [ScaleAPI] [R.Rich] (split : D.Split R)
    {α : Type*} [Countable α] (T : α → s.Trial b) :
    ∃ (m : I → ℝ) (p : s.Pad m), (∀ i, 0 ≤ b i + m i) ∧
      ∀ j, (T j).Success R p := by
  obtain ⟨m,pos,nonneg,esc,puts⟩ :=
    C08.exists_boost s.u b (fun j i => ((T j).C i).D.lawOn ((T j).pose i 1).lo)
  obtain ⟨C,U,rk,full⟩ := split.exists_fullPad s.rate m pos
  have hadm : s.tr.G.adm (fun _ => C.fiber) :=
    s.tr.admG ⟨_, Eventually.of_forall fun _ => le_refl _⟩
  obtain ⟨r,v,n,rk',amb,lo⟩ := s.exists_fullPad full (s.tr.G.root hadm)
  let p : s.Pad m := {
    obj := _
    rep := r
    valid := v
    neutral z := by simpa only [mul_zero] using n z
    vol := rk' 1
  }
  have rank (i) : (r.amb i).rank = 1 := by rw [amb]; exact rk
  exact ⟨m,p,nonneg,fun j => trial_success split (T j) p esc rank lo (puts j _)⟩

end Deck.Screen
end OAI.NumberTheory.BSD

end

section

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter Topology

private theorem short_mid_iso {C : Stage} {X Y Y' Z : C.Obj}
    {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Short g) (e : Y ≅ₒ Y') :
    (e.hom ∘ₒ f).Short (g ∘ₒ e.symm.hom) := by
  refine ⟨e.injective.comp h.injective, ?_, h.surjective.comp e.symm.surjective⟩
  rw [Hom.Exact, Hom.range_comp, Hom.ker_comp, h.exact.range, Iso.symm_hom_comap_eq]

namespace OAI.NumberTheory.BSD.C08.Ext
open AC Bundle.Pose

variable {A : AC} {X Y Z C D E : A.Bundle}

def HasShort (X Y Z : A.Bundle) (U : Y.Cut) : Prop :=
  ∃ (f : X ⟶ᵦ Y) (g : Y ⟶ᵦ Z), f.obj.Short g.obj ∧ f.fiber.range = U

/-- Three poses form a short exact sequence via descended maps, with
given cut as the image in the middle. -/
def Mid (P : C.Pose X) (Q : D.Pose Y) (T : E.Pose Z) (U : Y.Cut) : Prop :=
  ∃ (f : X ⟶ᵦ Y) (g : Y ⟶ᵦ Z), ∃ a b,
    f.obj.Short g.obj ∧ f.fiber.range = U ∧ P.Desc Q a f ∧ Q.Desc T b g

theorem HasShort.price {U} (h : HasShort X Y Z U) :
    Y.price U = X.mass := by
  obtain ⟨f, g, h, rfl⟩ := h
  rw [f.price_range (f.isStrict_of_exact h.exact),
    Hom.ker_eq_bot.mpr (f.injective_iff.mpr h.injective), X.price_bot, sub_zero]

theorem HasShort.good {U} (h : HasShort X Y Z U) : Y.Good U := by
  obtain ⟨f, _, _, rfl⟩ := h
  exact f.good_range

namespace Mid

variable {P : C.Pose X} {Q : D.Pose Y} {T : E.Pose Z} {U : Y.Cut}

theorem hasShort (h : Mid P Q T U) : HasShort X Y Z U := by
  obtain ⟨_, _, _, _, a, b, -⟩ := h
  exact ⟨_, _, a, b⟩

theorem sub_quot (Q : D.Pose Y) (c : Y.Good U) :
    Mid (Q.sub U c) Q (Q.quot U c) U :=
  ⟨Y.incl U c, Y.proj U c, _, _, Y.short U c, U.range_incl, Desc.incl .., Desc.proj ..⟩

theorem iso {Y' D' : A.Bundle} {Q' : D'.Pose Y'}
    (h : Mid P Q T U) {e : D ≅ᵦ D'} {d : Y ≅ᵦ Y'} (p : Q.DescIso Q' e d) :
    Mid P Q' T (d.fiber.hom.map U) := by
  obtain ⟨f, g, _, _, a, rfl, l, r⟩ := h
  exact ⟨d.hom ∘ᵦ f, g ∘ᵦ d.symm.hom, _, _, short_mid_iso a d.obj,
    Hom.range_comp d.fiber.hom f.fiber, p.hom.comp l, r.comp p.inv⟩

variable [A.Tensor]

theorem tens {W F : A.Bundle} (h : Mid P Q T U) (L : F.Pose W) :
    Mid (P.tens L) (Q.tens L) (T.tens L) (U ⊗ₛ ⊤) := by
  obtain ⟨f, g, _, _, a, rfl, l, r⟩ := h
  refine ⟨f.tens W.id, g.tens W.id, _, _, a.tens_id W.flat,
    ?_, l.tens (Desc.id L), r.tens (Desc.id L)⟩
  change (f.fiber ⊗ₕ W.fiber.id).range = _
  rw [Hom.range_tens, Hom.range_id]

variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
variable [A.Ambient] [R.Rich] [InduceAPI] [CoreAPI]
variable {x : MObj R} {B : Box} {K : SlotKey G} {w : ℝ}
variable {C' D' E' X' Y' Z' : A.Bundle}
variable {ℓ : x.bag B K w ⊗ᵦ C ≅ᵦ C'} {m : x.bag B K w ⊗ᵦ D ≅ᵦ D'}
variable {n : x.bag B K w ⊗ᵦ E ≅ᵦ E'}
variable {P' : C'.Pose X'} {Q' : D'.Pose Y'} {T' : E'.Pose Z'} {U' : Y'.Cut}

theorem lift (h : Mid P Q T U)
    (p : x.LiftPos B K w ℓ P P')
    (q : x.LiftPos B K w m Q Q')
    (t : x.LiftPos B K w n T T')
    (u : x.LiftCut B K w m Q Q' U U') :
    Mid P' Q' T' U' := by
  obtain ⟨_, _, _, _, a, rfl, l, r⟩ := h
  obtain ⟨f', lf⟩ := p.exists_pair q l
  obtain ⟨g', rg⟩ := q.exists_pair t r
  have s := p.short q t lf rg a
  have e := (p.range q lf).unique u
  obtain ⟨_, _, _, l', _⟩ := lf
  obtain ⟨_, _, _, r', _⟩ := rg
  exact ⟨f', g', _, _, s, e, l', r'⟩

end Mid
end OAI.NumberTheory.BSD.C08.Ext

namespace OAI.NumberTheory.BSD.C08.Ext
open AC

variable {A A' : AC} [A.Tensor] [A'.Tensor] {I : Type} {u : Ultrafilter I}
variable {tr : AC.Transport u (fun _ => A) A'}
variable {X Y Z : I → A.Bundle} {x y z : A'.Bundle}

theorem HasShort.transport {U : ∀ i, (Y i).Cut} (h : ∀ i, HasShort (X i) (Y i) (Z i) (U i))
    (a : tr.Link X x) (b : tr.Link Y y) (c : tr.Link Z z) :
    HasShort x y z (b.fiber.cut U) := by
  choose f g s r using h
  have hf := a.rel_map b f
  have hg := b.rel_map c g
  exact ⟨_, _, hf.short hg s, hf.fiber.range.congr_eq (b.fiber.rel_cut U) r⟩

end OAI.NumberTheory.BSD.C08.Ext

end

section

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C08.Ext
open AC AG Deck Screen

/-- All valid widths in the singleton scope. -/
structure Tag (i : Axis) where
  w : Width
  valid : GoodWidthIn {i} w

namespace Tag
variable {i : Axis}

instance : Countable (Tag i) :=
  Function.Surjective.countable
    (f := fun p : {W // GoodWidthIn {i} W} => (⟨p.val, p.property⟩ : Tag i))
    (fun u => ⟨⟨u.w, u.valid⟩, rfl⟩)

@[implicit_reducible] def step (u : Tag i) : Tag i :=
  ⟨u.w + 2 • i.sq, (IsGrid.all {i}).step u.valid (by simp)⟩

instance : Zero (Tag i) := ⟨⟨0, .zero⟩⟩

def t (u : Tag i) : ℝ := (u.w i i).re

theorem t_zero : t (0 : Tag i) = 0 := rfl

theorem t_step (u : Tag i) : u.step.t = u.t + 2 := by
  simp [t, step, two_smul, FMat.add_apply, one_add_one_eq_two]

end Tag

variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G}
variable (s : D.Screen I)

/-- Generic exact family with representatives at site tags. -/
structure Site (E : Geo) (i : Axis) where
  F : LexMod (widthChart E {i}) s.B.G
  exact : F.Exact
  linear : F.IsLinear s.k.G.toScalars
  c : I → ℝ
  rep (u : Tag i) : s.Rep .ver (F.eval u.w)
  valid (u) : (rep u).Valid c
  law (u) : ((rep u).bundle 1).law = Law.dirac u.t
  map (u v : Tag i) (f) : (rep u).Good (rep v) (F.map (.ofTag u.w) (.ofTag v.w) f)

variable {s} {E : Geo} {i : Axis}
namespace Site
variable (L : Site s E i)

theorem act (u v : Tag i) (f) : (L.rep u).Good (L.rep v) (L.F.act u.w v.w f) :=
  L.map u v _

theorem rank (u : Tag i) : (L.F.eval u.w).vol = 1 := by
  change ((L.rep u).bundle 1).rank = 1
  rw [← Bundle.mass_law, L.law, Law.mass_dirac]

theorem mass (u) : ((L.rep u).bundle 1).mass = u.t := by
  rw [← Bundle.mean_law, L.law, Law.mean_dirac]

abbrev mid (u : Tag i) :=
  (L.rep u.step).prod (L.rep u.step)

abbrev native (u : Tag i) (j : I) := (L.rep u).pose j 1

abbrev range (u : Tag i) := (L.F.stepCol u.w i).range

end Site

/-- Pose sequence runnable at given parameters. -/
structure End (R : Rot V G) (μ : Ultrafilter I) (c : I → ℝ) (t : ℝ) where
  C : I → D.A.Bundle
  X : I → D.A.Bundle
  pose (j) : (C j).Pose (X j)
  run : R.Runnable μ c t pose

/-- Pencil condition for lifting (abstract one-step version):
the middle cut of interest, `U`, has a synchronized presentation,
appearing as the image in strict exact sequences compatible with the
poses and with runnable ends. -/
def Tied (R : Rot V G) (c : I → ℝ) {X : s.B.G.Obj} (r : s.Rep .ver X)
    (U : X.Cut) (t t' : ℝ) : Prop :=
  ∃ (a : End R s.u c t) (b : End R s.u c t') (u : r.Cuts),
    D.SyncPre s.rate .ver r.pose u ∧
    (r.link 1).fiber.relCut (fun j => u j 1) U ∧
    ∀ j, Mid (a.pose j) (r.pose j 1) (b.pose j) (u j 1)

/-- Runs needed to lift a Site. -/
structure Site.Ready (L : Site s E i) (R : Rot V G) : Prop where
  nonneg j : 0 ≤ L.c j
  run (u : Tag i) : R.Runnable s.u L.c u.t (L.native u)
  tied (u : Tag i) : Tied R L.c (L.mid u) (L.range u) u.t u.step.step.t

theorem Tied.iso {c : I → ℝ} {X Y : s.B.G.Obj} {r : s.Rep .ver X} {q : s.Rep .ver Y}
    {U : X.Cut} {t t' : ℝ}
    (h : Tied R c r U t t')
    {f : X ⟶ₒ Y}
    (e : ∀ j, r.amb j ≅ᵦ q.amb j)
    (d : ∀ j z, (r.base j z).bundle ≅ᵦ (q.base j z).bundle)
    (desc : ∀ j z, (r.pose j z).DescIso (q.pose j z) (e j) (d j z))
    (rel : (r.link 1).fiber.relHom (q.link 1).fiber (fun j => (d j 1).fiber.hom) f) :
    Tied R c q (f.map U) t t' := by
  obtain ⟨a,b,u,sync,g,m⟩ := h
  exact ⟨a,b,(fun j z => (d j z).fiber.hom.map (u j z)),
    without_expected_type sync.map_fiber q.sync (fun j => (e j).hom)
      (g := fun j z => (d j z).fiber.hom) (fun j z => (desc j z).hom.fiber),
    without_expected_type rel.map g, fun j => without_expected_type (m j).iso (desc j 1)⟩

section
variable {C : Stage} [C.Tensor]
variable {X Y Z : C.Obj} (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (W : C.Obj)

/-- How pencil images transform under constant tensor factors. -/
theorem map_prodTens_range :
    (prodTens Y Z W).hom.map ((f.prod g).range ⊗ₛ ⊤) =
      ((f ⊗ₕ W.id).prod (g ⊗ₕ W.id)).range := by
  rw [← Hom.range_id, ← Hom.range_tens, ← Hom.range_comp]
  apply congrArg Hom.range
  apply Hom.prod_ext
  · rw [← Hom.assoc, fst_prodTens, ← Hom.tens_comp]; rfl
  · rw [← Hom.assoc, snd_prodTens, ← Hom.tens_comp]; rfl

theorem map_tensProd_range :
    (tensProd W Y Z).hom.map (⊤ ⊗ₛ (f.prod g).range) =
      ((W.id ⊗ₕ f).prod (W.id ⊗ₕ g)).range := by
  rw [← Hom.range_id, ← Hom.range_tens, ← Hom.range_comp]
  apply congrArg Hom.range
  apply Hom.prod_ext
  · rw [← Hom.assoc, fst_tensProd, ← Hom.tens_comp]; rfl
  · rw [← Hom.assoc, snd_tensProd, ← Hom.tens_comp]; rfl

end

end OAI.NumberTheory.BSD.C08.Ext

end

section

/-!
## Preparing a site

Adjust the line diagrams and all pencil ends simultaneously; show the
adjusted site is ready for lifting.
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C08.Ext
open AC AG Deck Screen

private theorem sub_law {A : AC} {X Y : A.Bundle} {f : X.fiber ⟶ₒ Y.fiber}
    (h : X.form.Embeds Y.form f) {a : Y.Good f.range} :
    (Y.sub f.range a).law = X.law := by
  let l := ((X.form_integral ..).mp h.integral).lift
  have ⟨s,g⟩ := l.form_embeds_iff.mp h
  exact (l.subIso a g s rfl).law_eq.symm

private theorem quot_law {A : AC} {X Y : A.Bundle} {f : X.fiber ⟶ₒ Y.fiber}
    (h : X.form.Projects Y.form f) {U : X.Cut} (e : U = f.ker)
    {a : X.Good U} :
    (X.quot U a).law = Y.law := by
  let l := ((X.form_integral ..).mp h.integral).lift
  exact (l.quotIso a (l.form_projects_iff.mp h) e.symm).law_eq

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
variable {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {R : Rot V G}
variable {E : Geo} {i : Axis}
namespace Site
variable (L : Site s E i)

/-- Exact form matching a Site at one. -/
structure Agrees (m : BLex.Form s.B L.F) : Prop where
  exact : m.Exact
  eq (u : Tag i) : m.eval u.w = (L.rep u).form 1

theorem valid_mid (u) : (L.mid u).Valid L.c :=
  (L.valid _).prod (L.valid _)

/-- Pencil witness and laws at its ends. -/
structure Sample (u : Tag i) where
  cuts : (L.mid u).Cuts
  witness : (L.mid u).Witnesses (L.range u) cuts
  left : (witness.sub.bundle 1).law = Law.dirac u.t
  right : (witness.quot.bundle 1).law = Law.dirac u.step.step.t

variable {L}

/-- Each step has a sample by strictness at one and Diagram API. -/
theorem Agrees.sample [s.Rules .ver] [DecorGridAPI]
    {m : BLex.Form s.B L.F} (h : L.Agrees m) (u : Tag i) :
    Nonempty (L.Sample u) := by
  have hi : i ∈ ({i} : Scope) := by simp
  have q := DecorGridAPI.facts L.F
  have e := q.short u.valid hi (L.exact _)
  have col : ((L.rep u).bundle 1).form.Embeds ((L.mid u).bundle 1).form
      (L.F.stepCol u.w i) := by
    change ((L.rep u).form 1).Embeds ((L.mid u).form 1) _
    rw [mid, Rep.prod_form, ← h.eq, ← h.eq]
    exact q.embeds m u.valid hi
  have row : ((L.mid u).bundle 1).form.Projects ((L.rep u.step.step).bundle 1).form
      (L.F.stepRow u.w i) := by
    change ((L.mid u).form 1).Projects ((L.rep u.step.step).form 1) _
    rw [mid, Rep.prod_form, ← h.eq, ← h.eq]
    exact q.projects u.valid hi (h.exact _)
  have g : (L.rep u).Good (L.mid u) (L.F.stepCol u.w i) :=
    (L.act u u.step _).prod (L.act _ _ _)
  obtain ⟨c,w⟩ := (g.embeds_of_one (L.valid u) (L.valid_mid u) col).witness_range
  exact ⟨c,w,(sub_law col (a := w.bundle_good 1)).trans (L.law u),
    (quot_law row e.exact.range (a := w.bundle_good 1)).trans (L.law _)⟩

namespace Sample
variable {u : Tag i}

abbrev lineTrial (L : Site s E i) (u : Tag i) :=
  (L.valid u).trial _ (L.law u)

abbrev leftTrial (a : L.Sample u) :=
  (a.witness.sub_valid (L.valid_mid u)).trial _ a.left

abbrev rightTrial (a : L.Sample u) :=
  (a.witness.quot_valid (L.valid_mid u)).trial _ a.right

end Sample
end Site

namespace Tied

variable {X Y : s.B.G.Obj} {r : s.Rep .ver X}
variable {U : X.Cut} {c : r.Cuts}
variable {ℓ : I → ℝ} {t t' : ℝ}

/-- Before distributing. -/
theorem tens (h : r.Witnesses U c) (q : s.Rep .ver Y)
    (a : R.Runnable s.u ℓ t (fun j => (h.sub.pose j 1).tens (q.pose j 1)))
    (b : R.Runnable s.u ℓ t' (fun j => (h.quot.pose j 1).tens (q.pose j 1))) :
    Tied R ℓ (r.tens q) (U ⊗ₛ ⊤) t t' :=
  ⟨⟨_,_,_,a⟩, ⟨_,_,_,b⟩, (fun j z => c j z ⊗ₛ ⊤),
    without_expected_type h.sync.tens q.sync.pre_top r.sync q.sync,
    without_expected_type (h.rel 1).tens (q.link 1).fiber.rel_top,
    fun j => without_expected_type
      (Mid.sub_quot (r.pose j 1) (h.sync.good j 1)).tens (q.pose j 1)⟩

theorem prodTens {q : s.Rep .ver Y} {V}
    (h : Tied R ℓ ((r.prod r).tens q) V t t') :
    Tied R ℓ ((r.tens q).prod (r.tens q)) ((prodTens X X Y).hom.map V) t t' := by
  let k := (r.link 1).fiber
  let l := (q.link 1).fiber
  exact h.iso _ _ (fun j z => Bundle.Pose.DescIso.prodTens
      (r.pose j z) (r.pose j z) (q.pose j z))
    (without_expected_type ((k.rel_fst k).tens l.rel_id).prod ((k.rel_snd k).tens l.rel_id))

end Tied

namespace Site
variable [DiagramAPI] (L : Site s E i)
variable {m : I → ℝ}

@[implicit_reducible] def addPad (p : s.Pad m) : Site s E i where
  F := L.F.tensRight p.obj
  exact := L.exact.tensRight p.obj
  linear := L.linear.tensRight p.obj
  c := L.c + m
  rep u := (L.rep u).tens p.rep
  valid u := (L.valid u).tens p.valid
  law u := by
    change ((L.rep u).bundle 1 ⊗ᵦ p.rep.bundle 1).law = _
    rw [Bundle.law_tens, p.law, mul_one, L.law]
  map u v f := without_expected_type (L.map u v f).tens (Rep.Good.id p.rep)

variable {L}
theorem Sample.tied {u : Tag i} (a : L.Sample u) (p : s.Pad m)
    (hl : a.leftTrial.Success R p)
    (hr : a.rightTrial.Success R p) :
    Tied R (L.c + m) ((L.addPad p).mid u) ((L.addPad p).range u) u.t u.step.step.t := by
  have h : Tied R (L.c + m) (((L.rep u.step).prod (L.rep u.step)).tens p.rep)
      ((L.F.stepCol u.w i).range ⊗ₛ ⊤) u.t u.step.step.t :=
    Tied.tens a.witness p.rep hl hr
  have g := h.prodTens
  rw [LexMod.stepCol, map_prodTens_range] at g
  exact g

variable [DecorGridAPI] [ScaleAPI] [R.Rich]

theorem Agrees.prepare {f : BLex.Form s.B L.F} (h : L.Agrees f) (split : D.Split R) :
    ∃ (m : I → ℝ) (p : s.Pad m), (L.addPad p).Ready R := by
  let a u := Classical.choice (h.sample u)
  let T : Tag i × Option Bool → s.Trial L.c
    | (u, none) => Sample.lineTrial L u
    | (u, some false) => (a u).leftTrial
    | (u, some true) => (a u).rightTrial
  obtain ⟨m,p,n,k⟩ := adjust split T
  refine ⟨m,p,n,fun u => k (u,none), fun u => ?_⟩
  exact (a u).tied p (k (u,some false)) (k (u,some true))

end Site
end OAI.NumberTheory.BSD.C08.Ext

end
