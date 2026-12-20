module

public import OAI.NumberTheory.BSD.C15.Mixed.Core
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.C15.PK.Sections
public import OAI.NumberTheory.BSD.C15.PK.Spec
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.LogPrime
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.Central.Point.Basic

noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Filter
open Lit Horiz Mixed AC C15.PK

public section

section

variable {X : Case} {S : ArithSys}
variable {P : S.A.Point} {q : Option Nat.Primes}

namespace Mixed.Bank

variable (F : Bank X S)

@[expose]
def actPow (s t : Shape) (f : MarkVal) (r : ℚ) :
    (F.obj s).fiber ⟶ₒ (F.obj t).fiber :=
  F.mul s t (power f r)

@[expose]
def powHom (P : S.A.Point) (s t : Shape) (f : MarkVal) (r : ℚ) :
    P.obj (F.obj s) ⟶ₒ P.obj (F.obj t) :=
  P.rhom _ _ (F.actPow s t f r)

theorem powHom_gen (s t : Shape) (f : MarkVal) (r : ℚ) :
    F.powHom S.A.genPoint s t f r = F.actPow s t f r :=
  Point.gen_rhom ..

/-- Power kernel test associated to a dual cut. It is defined as the
closure of actual annihilation. At valid shapes and appropriate points,
the closure does nothing. -/
@[expose]
def test (P : S.A.Point) (q : Option Nat.Primes) (s : Shape)
    (U : (P.obj (F.obj s)).DCut) : Test (sectionsPK X.E s.z q) :=
  Test.closure _ (fun a f r => U ≤ (F.powHom P (s.dec (r • a)) s f r).dker)

abbrev gen (s : Shape) (U : (F.obj s).DCut) :=
  F.test S.A.genPoint none s U

end Mixed.Bank

namespace C15.PK.Sections.Sec

variable {E : RankCircuits.EC.Geo} {s : Shape} {a : Width} {f : MarkVal}

theorem good (hf : (sectionsPK E s.z q).Sec a f) (hs : s.Valid) :
    GoodWidthIn s.z a :=
  ⟨hs.unif_z.2.goodWidth hf.raw.toRatBlock hf.raw.herm hf.scope.1, hf.scope⟩

theorem step (hf : (sectionsPK E s.z q).Sec a f) (hs : s.Valid) (r : ℚ) :
    (s.dec (r • a)).Step s (r • a) :=
  .dec hs ((hf.good hs).qsmul hs.unif_z.2 r)

end C15.PK.Sections.Sec

section

variable {s t : Shape} {a : Width} {f : MarkVal} {r : ℚ}
variable (F : Bank X S)
variable {U V : (P.obj (F.obj s)).DCut} {U₀ : (F.obj s).DCut}

namespace Mixed.Bank

theorem kill_dec
    (hf : (sectionsPK X.E s.z q).Sec a f) (hr : 0 < r)
    (hk : U ≤ (F.powHom P (s.dec (r • a)) s f r).dker) :
    (F.test P q s U).Kill a f r :=
  Test.contains_closure hf hr hk

theorem kill_of_le (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f) (hr : 0 < r)
    (hk : U ≤ (F.powHom P t s f r).dker) :
    (F.test P q s U).Kill a f r := by
  apply F.kill_dec hf hr
  rwa [h.dec_eq]

theorem kill_gen_of_le (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z none).Sec a f) (hr : 0 < r)
    (hk : U₀ ≤ (F.actPow t s f r).dker) :
    (F.gen s U₀).Kill a f r :=
  F.kill_of_le h hf hr (by rwa [powHom_gen])

theorem kill_bot (hf : (sectionsPK X.E s.z q).Sec a f) (hr : 0 < r) :
    (F.test P q s ⊥).Kill a f r :=
  F.kill_dec hf hr bot_le

end Mixed.Bank

variable {F}

theorem C15.PK.Test.Kill.thin (hk : (F.test P q s U).Kill a f r) (h : V ≤ U) :
    (F.test P q s V).Kill a f r :=
  Test.closure_mono (fun _ _ _ => le_trans h) hk

end

end

/-! ## Realization API -/

namespace C15.PK

class TestAPI : Prop where
  mul_place_regular {X S} (F : Bank X S) (p : Nat.Primes) {s t a f} (h : s.Step t a)
      (hf : OKAt X.E (some p) a f) :
    (S.place p).Regular (F.obj s) (F.obj t) (F.mul s t f)
  mul_regular {X S} (F : Bank X S) {P q s t a f} (hp : PlaceOK S P q) (h : s.Step t a)
      (hf : OKAt X.E q a f) :
    P.Regular (F.obj s) (F.obj t) (F.mul s t f)
  okAt {E J q a f} {r : ℚ} (hf : (sectionsPK E J q).Sec a f) (hr : 0 ≤ r) :
    OKAt E q (r • a) (power f r)
  powHom_zero {X S} (F : Bank X S) (P : S.A.Point) {s} (hs : s.Valid) (f) :
    F.powHom P s s f 0 = (P.obj (F.obj s)).id
  powHom_add {X S} (F : Bank X S) {P q s t u a f} {r r' : ℚ}
      (hp : PlaceOK S P q)
      (h : t.Step s (r • a)) (h' : u.Step t (r' • a))
      (hf : (sectionsPK X.E s.z q).Sec a f)
      (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    F.powHom P u s f (r+r') = F.powHom P t s f r ∘ₒ F.powHom P u t f r'
  powHom_mul {X S} (F : Bank X S) {P q s t u a b f g} {r : ℚ}
      (hp : PlaceOK S P q)
      (h : t.Step s (r • a)) (h' : u.Step t (r • b))
      (hf : (sectionsPK X.E s.z q).Sec a f)
      (hg : (sectionsPK X.E s.z q).Sec b g)
      (hr : 0 ≤ r) :
    F.powHom P u s (f*g) r = F.powHom P t s f r ∘ₒ F.powHom P u t g r
  le_dker {X S} {F : Bank X S} {P q s t U a f r}
      (hk : (F.test P q s U).Kill a f r)
      (hp : PlaceOK S P q)
      (h : t.Step s (r • a)) :
    U ≤ (F.powHom P t s f r).dker
  shorten_mul {X S} {F : Bank X S} {P q s t U a f r b g}
      (hk : (F.test P q s U).Kill a f r)
      (hp : PlaceOK S P q)
      (h : t.Step s b)
      (hg : OKAt X.E q b g) :
    (F.test P q t ((P.rhom _ _ (F.mul t s g)).dmap U)).Kill a f r
  kill_prime [BarePlace.EvalGap] {X S} (F : Bank X S) (p : Nat.Primes)
      {t : ℝ} (ht : 0 < t) {s} (hs : s.Valid) (U) {r : ℚ} (hr : t ≤ r * logp p) :
    (F.test ((S.place p).point t ht) (some p) s U).Kill 0 p.val r
  kill_spot [BarePlace.EvalGap] {X S} (F : Bank X S) {p : Nat.Primes}
      {K : Amb} [NumberField K] (v : Spot K (some p))
      {t : ℝ} (ht : 0 < t) {s} (hs : s.Valid)
      {U : (((S.place p).point t ht).obj (F.obj s)).DCut}
      (hu : U ≤ ((S.place p).wrapRKHom t (F.obj s) (F.obj s) ((S.spot v).sel _)).drange)
      {r : ℚ} (hr : t ≤ r * logp p)
      {x : Kalg} (hx : PKInt (some p) x)
      (hb : ∀ e : ℂ ≃+* RankCircuits.Cp p,
        (∀ y : K, ‖e y‖ = v.abs y) → ‖e x‖ ≤ (p.val : ℝ)⁻¹) :
    (F.test ((S.place p).point t ht) (some p) s U).Kill 0 (algebraMap Kalg MarkVal x) r

namespace Sections.Sec
export BSD.C15.PK.TestAPI (okAt)
end Sections.Sec

namespace Test.Kill
export BSD.C15.PK.TestAPI (le_dker shorten_mul)
end Test.Kill

end C15.PK

namespace Mixed.Bank
export BSD.C15.PK.TestAPI (mul_place_regular mul_regular powHom_zero powHom_add powHom_mul
  kill_prime kill_spot)
end Mixed.Bank

/-! ## Laws for powers and shortening -/

variable [TestAPI]
variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {P : S.A.Point} {q : Option Nat.Primes}
variable {s t u : Shape} {a b : Width} {f g : MarkVal} {r r' : ℚ}

namespace Mixed.Bank

theorem actPow_regular (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hr : 0 ≤ r) :
    P.Regular (F.obj t) (F.obj s) (F.actPow t s f r) :=
  F.mul_regular hp h (hf.okAt hr)

theorem actPow_sync (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hr : 0 ≤ r) :
    P.Sync (F.obj t) (F.obj s) (F.actPow t s f r) (F.powHom P t s f r) :=
  (F.actPow_regular hp h hf hr).sync

theorem actPow_place_regular (p : Nat.Primes)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z (some p)).Sec a f)
    (hr : 0 ≤ r) :
    (S.place p).Regular (F.obj t) (F.obj s) (F.actPow t s f r) :=
  F.mul_place_regular p h (hf.okAt hr)

theorem actPow_zero (hs : s.Valid) (f : MarkVal) :
    F.actPow s s f 0 = (F.obj s).fiber.id := by
  rw [← powHom_gen]
  exact F.powHom_zero _ hs f

theorem actPow_add
    (h : t.Step s (r • a)) (h' : u.Step t (r' • a))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    F.actPow u s f (r+r') = F.actPow t s f r ∘ₒ F.actPow u t f r' := by
  simp only [← powHom_gen]
  exact F.powHom_add (placeOK_gen S) h h' hf hr hr'

theorem actPow_mul
    (h : t.Step s (r • a)) (h' : u.Step t (r • b))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hg : (sectionsPK X.E s.z none).Sec b g)
    (hr : 0 ≤ r) :
    F.actPow u s (f*g) r = F.actPow t s f r ∘ₒ F.actPow u t g r := by
  simp only [← powHom_gen]
  exact F.powHom_mul (placeOK_gen S) h h' hf hg hr

end Mixed.Bank

variable {U : (P.obj (F.obj s)).DCut} {U₀ : (F.obj s).DCut}

namespace C15.PK.Test.Kill

variable {F}

theorem le_dker_gen (hk : (F.gen s U₀).Kill a f r)
    (h : t.Step s (r • a)) :
    U₀ ≤ (F.actPow t s f r).dker := by
  rw [← Bank.powHom_gen]
  exact hk.le_dker (placeOK_gen S) h

theorem shorten (hk : (F.test P q s U).Kill a f r)
    (hp : PlaceOK S P q)
    (h : t.Step s (r' • b))
    (hg : (sectionsPK X.E s.z q).Sec b g)
    (hr' : 0 ≤ r') :
    (F.test P q t ((F.powHom P t s g r').dmap U)).Kill a f r :=
  hk.shorten_mul hp h (hg.okAt hr')

theorem shorten_mul_gen (hk : (F.gen s U₀).Kill a f r)
    (h : t.Step s b)
    {g} (hg : OKAt X.E none b g) :
    (F.gen t ((F.mul t s g).dmap U₀)).Kill a f r := by
  have h' := hk.shorten_mul (placeOK_gen S) h hg
  rw [Point.gen_rhom] at h'
  exact h'

theorem shorten_gen (hk : (F.gen s U₀).Kill a f r)
    (h : t.Step s (r' • b))
    (hg : (sectionsPK X.E s.z none).Sec b g)
    (hr' : 0 ≤ r') :
    (F.gen t ((F.actPow t s g r').dmap U₀)).Kill a f r :=
  hk.shorten_mul_gen h (hg.okAt hr')

end C15.PK.Test.Kill

namespace Mixed.Bank

theorem kill_iff (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hr : 0 < r) :
    (F.test P q s U).Kill a f r ↔ U ≤ (F.powHom P t s f r).dker :=
  ⟨fun hk => hk.le_dker hp h, F.kill_of_le h hf hr⟩

theorem kill_gen_iff
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hr : 0 < r) :
    (F.gen s U₀).Kill a f r ↔ U₀ ≤ (F.actPow t s f r).dker :=
  ⟨fun hk => hk.le_dker_gen h, F.kill_gen_of_le h hf hr⟩

theorem kill_iff_dmap (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hr : 0 < r) :
    (F.test P q s U).Kill a f r ↔ (F.powHom P t s f r).dmap U = ⊥ := by
  rw [F.kill_iff hp h hf hr, Hom.dmap_eq_bot]

theorem kill_gen_iff_dmap
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hr : 0 < r) :
    (F.gen s U₀).Kill a f r ↔ (F.actPow t s f r).dmap U₀ = ⊥ := by
  rw [F.kill_gen_iff h hf hr, Hom.dmap_eq_bot]

theorem kill_mul_iff (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hg : (sectionsPK X.E s.z q).Sec b g)
    (hr : 0 < r) :
    (F.test P q s U).Kill (a+b) (f*g) r ↔
      (F.test P q t ((F.powHom P t s f r).dmap U)).Kill b g r := by
  have hg' : (sectionsPK X.E t.z q).Sec b g := h.same.1.symm ▸ hg
  have j := hg'.step h.left r
  have k : (t.dec (r • b)).Step s (r • (a+b)) := by
    rw [add_comm, smul_add]
    exact j.trans h
  rw [F.kill_iff_dmap hp k (hf.mul hg) hr, F.kill_iff_dmap hp j hg' hr,
    F.powHom_mul hp h j hf hg hr.le, Hom.comp_dmap]

theorem kill_gen_mul_iff
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hg : (sectionsPK X.E s.z none).Sec b g)
    (hr : 0 < r) :
    (F.gen s U₀).Kill (a+b) (f*g) r ↔
      (F.gen t ((F.actPow t s f r).dmap U₀)).Kill b g r := by
  rw [← powHom_gen]
  exact F.kill_mul_iff (placeOK_gen S) h hf hg hr

theorem kill_add_iff (hp : PlaceOK S P q)
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z q).Sec a f)
    (hr : 0 ≤ r) (hr' : 0 < r') :
    (F.test P q s U).Kill a f (r+r') ↔
      (F.test P q t ((F.powHom P t s f r).dmap U)).Kill a f r' := by
  have hf' : (sectionsPK X.E t.z q).Sec a f := h.same.1.symm ▸ hf
  have j := hf'.step h.left r'
  have k : (t.dec (r' • a)).Step s ((r+r') • a) := by
    rw [add_comm, add_smul]
    exact j.trans h
  rw [F.kill_iff_dmap hp k hf (add_pos_of_nonneg_of_pos hr hr'),
    F.kill_iff_dmap hp j hf' hr', F.powHom_add hp h j hf hr hr'.le, Hom.comp_dmap]

theorem kill_gen_add_iff
    (h : t.Step s (r • a))
    (hf : (sectionsPK X.E s.z none).Sec a f)
    (hr : 0 ≤ r) (hr' : 0 < r') :
    (F.gen s U₀).Kill a f (r+r') ↔
      (F.gen t ((F.actPow t s f r).dmap U₀)).Kill a f r' := by
  rw [← powHom_gen]
  exact F.kill_add_iff (placeOK_gen S) h hf hr hr'

end Mixed.Bank

variable {F}
open OrderDual

/-- Specialization of annihilation on generic dual cuts. -/
theorem C15.PK.Test.Kill.dspec
    (hk : (F.gen s U₀).Kill a f r)
    (hp : PlaceOK S P q)
    (hs : s.Valid)
    (hf : (sectionsPK X.E s.z q).Sec a f) :
    (F.test P q s (P.dspec _ U₀)).Kill a f r := by
  apply F.kill_dec hf hk.pos
  have j := hf.step hs r
  have h := (F.actPow_sync hp j hf hk.pos.le).respect
    (U := ⊤) (V := ofDual U₀) (hk.le_dker_gen j)
  rw [Point.spec_top] at h
  exact h

namespace Mixed.Bank
variable (F)

theorem powHom_one (P : S.A.Point) (hs : s.Valid) (r : ℚ) :
    F.powHom P s s 1 r = (P.obj (F.obj s)).id := by
  simpa only [powHom, actPow, Lit.one_power] using F.powHom_zero P hs 1

theorem actPow_one (hs : s.Valid) (r : ℚ) :
    F.actPow s s 1 r = (F.obj s).fiber.id := by
  rw [← powHom_gen]
  exact F.powHom_one _ hs r

theorem not_kill_one (hp : PlaceOK S P q) (hs : s.Valid) (hn : U ≠ ⊥) :
    ¬ (F.test P q s U).Kill 0 1 r := by
  intro hk
  have j : s.Step s (r • (0 : Width)) := by rw [smul_zero]; exact .refl hs
  have h := (Hom.dmap_eq_bot ..).mpr (hk.le_dker hp j)
  rw [F.powHom_one P hs, Hom.id_dmap] at h
  exact hn h

theorem not_kill_one_gen (hs : s.Valid) (hn : U₀ ≠ ⊥) :
    ¬ (F.gen s U₀).Kill 0 1 r :=
  F.not_kill_one (placeOK_gen S) hs hn

end Mixed.Bank

end
end OAI.NumberTheory.BSD
