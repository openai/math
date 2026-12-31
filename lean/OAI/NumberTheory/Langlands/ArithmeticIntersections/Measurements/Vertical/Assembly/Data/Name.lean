module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Names as criteria recognizing representatives
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}


namespace Data

section
variable {d : Data p N L} [Law d] {u v w : d.W} {t : ℝ} {x y : d.Z}

open BaseLaw

open Law

/-! ## The generic worlds

For convenience when realizing representatives simultaneously. A proposition
holds generically over `w` if at any world over `w`, there is a free extension
from which the proposition consistently holds. This forms a filter.

Replay lets us verify this by existence in a *single* free extension of
`w` for suitably stable propositions.
-/

def generic (w : d.W) : Filter d.W where
  sets := {S | ∀ u, w ≤ u → ∃ v, d.Free u v ∧ ∀ z, v ≤ z → z ∈ S}
  univ_sets _ _ := ⟨_, cost_refl, fun _ _ => trivial⟩
  sets_of_superset h k u le := by
    obtain ⟨_, c, e⟩ := h u le
    exact ⟨_, c, fun _ h => k (e _ h)⟩
  inter_sets h k u le := by
    obtain ⟨v, c, e⟩ := h u le
    obtain ⟨_, c', e'⟩ := k v (le.trans c.le)
    exact ⟨_, c.trans_free c', fun _ h => ⟨e _ (c'.le.trans h), e' _ h⟩⟩

lemma generic_le (h : u ≤ v) : generic v ≤ generic u :=
  fun _ H _ hx => H _ (h.trans hx)

lemma free_get {P : d.W → Prop} (h : ∀ᶠ u in generic w, P u) :
    ∃ u, d.Free w u ∧ P u := by
  obtain ⟨_, c, e⟩ := h w le_rfl
  exact ⟨_, c, e _ le_rfl⟩

lemma eventually_le (w : d.W) : ∀ᶠ u in generic w, w ≤ u :=
  fun _ h => ⟨_, cost_refl, fun _ => h.trans⟩

lemma replay_generic {P : d.W → Prop} (h : d.Free w u)
    (hp : ∀ ρ, d.Fixes ρ w → ∀ z, d.renameW ρ u ≤ z → P z) :
    ∀ᶠ v in generic w, P v := by
  intro v le
  obtain ⟨ρ, z, fix, hz, c⟩ := replay h le
  exact ⟨_, c, fun _ h' => hp ρ fix _ (hz.trans h')⟩

lemma Fixes.le {ρ} (h : d.Fixes ρ w) (k : w ≤ u) : w ≤ d.renameW ρ u :=
  (fixes_le h).trans (rename_le ρ k)

lemma Fixes.mono {ρ} (h : d.Fixes ρ u) (k : w ≤ u) : d.Fixes ρ w := fixes_mono k h

lemma Live.rename (hx : d.Live u t x) (ρ) :
    d.Live (d.renameW ρ u) t (d.renameZ ρ x) :=
  rename_live _ hx

lemma Val.rename {b} (hx : d.Val u t x b) (ρ) :
    d.Val (d.renameW ρ u) t (d.renameZ ρ x) b :=
  ⟨hx.1.rename ρ, rename_read ρ hx.1 hx.2⟩

lemma Null.rename (hx : d.Null u t x) (ρ) :
    d.Null (d.renameW ρ u) t (d.renameZ ρ x) :=
  fun b => (hx b).rename _

lemma Null.rename_sub (hx : d.Null u t (x-y)) (ρ) :
    d.Null (d.renameW ρ u) t (d.renameZ ρ x - d.renameZ ρ y) := by
  rw [← map_sub]; exact hx.rename ρ

lemma Live.fixed (hx : d.Live w t x) (h : w ≤ u) {ρ} (fix : d.Fixes ρ w) :
    d.Null (d.renameW ρ u) t (d.renameZ ρ x - x) :=
  (fixes_old fix hx).extend (rename_le _ h)

end

variable {d : Data p N L}
open BaseLaw Law

/-! ## Name axioms -/

/-- A criterion for representatives satisfying the name axioms except
repletion. Such criteria can always be completed to a name (below). -/
structure Proto (w : d.W) (t : ℝ) (R : d.W → d.Z → Prop) : Prop where
  valid {u x} : R u x → w ≤ u ∧ d.Live u t x
  extend {u v x} : R u x → u ≤ v → R v x
  rename {u x ρ} : R u x → d.Fixes ρ w → R (d.renameW ρ u) (d.renameZ ρ x)
  realize : ∃ u, d.Free w u ∧ ∃ x, R u x
  unique {u x y} : R u x → R u y → d.Null u t (x - y)

structure Name (d : Data p N L) (w : d.W) (t : ℝ) : Type 1 where
  Rep : d.W → d.Z → Prop
  proto : Proto w t Rep
  replete {u x v y} : w ≤ u → d.Live u t x → d.Free u v →
    Rep v y → d.Null v t (x-y) → Rep u x

variable {u v w : d.W} {t : ℝ} {x y : d.Z}

namespace Name
variable {X Y : d.Name w t}

lemma realize (X : d.Name w t) : ∃ u, d.Free w u ∧ ∃ x, X.Rep u x := X.proto.realize

lemma Rep.le (hx : X.Rep u x) : w ≤ u := (X.proto.valid hx).1

lemma Rep.live (hx : X.Rep u x) : d.Live u t x := (X.proto.valid hx).2

lemma Rep.extend (hx : X.Rep u x) (h : u ≤ v) : X.Rep v x := X.proto.extend hx h

lemma Rep.rename (hx : X.Rep u x) {ρ} (fix : d.Fixes ρ w) :
    X.Rep (d.renameW ρ u) (d.renameZ ρ x) :=
  X.proto.rename hx fix

lemma Rep.unique (hx : X.Rep u x) (hy : X.Rep u y) : d.Null u t (x - y) :=
  X.proto.unique hx hy

variable [Law d]

lemma Rep.congr (hx : X.Rep u x) (h : d.Null u t (x-y)) : X.Rep u y :=
  X.replete hx.le (by simpa using hx.live.sub h.live) cost_refl hx h.symm

lemma eventually_rep (X : d.Name w t) : ∀ᶠ u in generic w, ∃ x, X.Rep u x := by
  obtain ⟨_, c, x, hx⟩ := X.realize
  exact replay_generic c fun _ fix _ h => ⟨_, (hx.rename fix).extend h⟩

private lemma subset_of_common (c : d.Free w u) (hx : X.Rep u x) (hy : Y.Rep u x)
    (h : X.Rep v y) : Y.Rep v y := by
  obtain ⟨_, _, fix, hz, k⟩ := replay c h.le
  exact Y.replete h.le h.live k ((hy.rename fix).extend hz)
    ((h.extend k.le).unique ((hx.rename fix).extend hz))

lemma eq_of_rep (c : d.Free w u) (hx : X.Rep u x) (hy : Y.Rep u x) : X = Y := by
  have e : X.Rep = Y.Rep := by
    ext
    exact ⟨subset_of_common c hx hy, subset_of_common c hy hx⟩
  cases X; cases Y; cases e; rfl

lemma eq_of_rep_null (c : d.Free w u) (hx : X.Rep u x) (hy : Y.Rep u y)
    (h : d.Null u t (x-y)) : X = Y :=
  eq_of_rep c (hx.congr h) hy

lemma eq_of_rep_eq (c : d.Free w u) (hx : X.Rep u x) (hy : Y.Rep u y)
    (h : x = y) : X = Y :=
  eq_of_rep c hx (h ▸ hy)

/-- Restrict a name to a future world. -/
def res (h : w ≤ u) (X : d.Name w t) : d.Name u t where
  Rep v y := u ≤ v ∧ X.Rep v y
  proto := {
    valid := fun hy => ⟨hy.1, hy.2.live⟩
    extend := fun hy k => ⟨hy.1.trans k, hy.2.extend k⟩
    rename := fun hy f => ⟨f.le hy.1, hy.2.rename (f.mono h)⟩
    realize := by
      obtain ⟨_, c, x, hx⟩ := free_get (X.eventually_rep.filter_mono (generic_le h))
      exact ⟨_, c, x, c.le, hx⟩
    unique := fun hx hy => hx.2.unique hy.2
  }
  replete hv hy c hx n := ⟨hv, X.replete (h.trans hv) hy c hx.2 n⟩

lemma Rep.res (hx : X.Rep v x) {h : w ≤ u} (k : u ≤ v) : (X.res h).Rep v x := ⟨k, hx⟩

lemma res_refl (X : d.Name w t) : X.res le_rfl = X := by
  obtain ⟨_, c, _, hx⟩ := X.realize
  exact eq_of_rep c (hx.res c.le) hx

lemma res_trans (X : d.Name w t) (h : w ≤ u) (k : u ≤ v) :
    (X.res h).res k = X.res (h.trans k) := by
  obtain ⟨_, c, _, hx⟩ := ((X.res h).res k).realize
  exact eq_of_rep c hx ⟨c.le, hx.2.2⟩

end Name

/-! ## Promoting a criterion -/

variable [Law d]
namespace Proto

variable {R : d.W → d.Z → Prop} (pR : Proto w t R)

include pR

def Closed (_pR : Proto w t R) (u : d.W) (x : d.Z) : Prop :=
  w ≤ u ∧ d.Live u t x ∧ ∃ v, d.Free u v ∧ ∃ y, R v y ∧ d.Null v t (x-y)

lemma closed (hx : R u x) : pR.Closed u x :=
  ⟨(pR.valid hx).1, (pR.valid hx).2, _, cost_refl, _, hx, null_sub_self⟩

lemma extend_closed (hx : pR.Closed u x) (h : u ≤ v) : pR.Closed v x := by
  obtain ⟨hu, hx, z, c, y, hy, n⟩ := hx
  obtain ⟨ρ, _, fix, hz, k⟩ := replay c h
  have n' := (hx.fixed c.le fix).symm.trans (n.rename_sub ρ)
  exact ⟨hu.trans h, hx.extend h, _, k, _, pR.extend (pR.rename hy (fix.mono hu)) hz, n'.extend hz⟩

lemma unique_closed (hx : pR.Closed u x) (hy : R u y) : d.Null u t (x-y) := by
  obtain ⟨_, hx, _, c, _, hz, n⟩ := hx
  exact (hx.sub (pR.valid hy).2).null_of_free c (n.trans (pR.unique hz (pR.extend hy c.le)))

/-- Complete a representative criterion to a name. -/
def name : d.Name w t where
  Rep := pR.Closed
  proto := {
    valid := fun hx => ⟨hx.1, hx.2.1⟩
    extend := pR.extend_closed
    rename := by
      rintro u x ρ ⟨hu, hx, _, c, y, hy, n⟩ fix
      exact ⟨fix.le hu, hx.rename ρ, _, rename_cost ρ c, _, pR.rename hy fix, n.rename_sub ρ⟩
    realize := by
      obtain ⟨_, c, x, hx⟩ := pR.realize
      exact ⟨_, c, x, pR.closed hx⟩
    unique := by
      rintro u x y hx ⟨_, hy, _, c, _, hz, n⟩
      exact (hx.2.1.sub hy).null_of_free c
        ((pR.unique_closed (pR.extend_closed hx c.le) hz).trans n.symm)
  }
  replete h hx c hy n := by
    obtain ⟨_, _, _, k, _, hz, n'⟩ := hy
    exact ⟨h, hx, _, c.trans_free k, _, hz, (n.extend k.le).trans n'⟩

lemma rep (hx : R u x) : pR.name.Rep u x := pR.closed hx

end Proto

namespace Live

/-- A live signal gives a name. -/
def name (hx : d.Live w t x) : d.Name w t where
  Rep u y := w ≤ u ∧ d.Null u t (y-x)
  proto := {
    valid := fun h => ⟨h.1, by simpa using h.2.live.add (hx.extend h.1)⟩
    extend := fun h k => ⟨h.1.trans k, h.2.extend k⟩
    rename := fun h f => ⟨f.le h.1, (h.2.rename_sub _).trans (hx.fixed h.1 f)⟩
    realize := ⟨_, cost_refl, x, le_rfl, null_sub_self⟩
    unique := fun h k => h.2.trans k.2.symm
  }
  replete h hy c hz n :=
    ⟨h, (hy.sub (hx.extend h)).null_of_free c (n.trans hz.2)⟩

end Live

namespace Name

/-- Total evaluation function on signals, only significant when live. -/
def val (w : d.W) (t : ℝ) (x : d.Z) : d.Name w t :=
  open Classical in
  if hx : d.Live w t x then hx.name else live_zero.name

lemma rep_val (hx : d.Live w t x) : (val w t x).Rep w x := by
  rw [val, dite_eq_left hx]; exact ⟨le_rfl, null_sub_self⟩

lemma val_eq_iff (hx : d.Live w t x) (hy : d.Live w t y) :
    val w t x = val w t y ↔ d.Null w t (x-y) := by
  refine ⟨fun h => ?_, eq_of_rep_null cost_refl (rep_val hx) (rep_val hy)⟩
  exact (rep_val hx).unique (h ▸ rep_val hy)

lemma Rep.res_eq {X : d.Name w t} (hx : X.Rep u x) :
    X.res hx.le = val u t x :=
  eq_of_rep cost_refl (hx.res le_rfl) (rep_val hx.live)

lemma res_val (hx : d.Live w t x) (h : w ≤ u) :
    (val w t x).res h = val u t x :=
  ((rep_val hx).extend h).res_eq

lemma realize₂ (X Y : d.Name w t) :
    ∃ u, d.Free w u ∧ (∃ x, X.Rep u x) ∧ (∃ y, Y.Rep u y) :=
  free_get (X.eventually_rep.and Y.eventually_rep)

lemma realize₃ (X Y Z : d.Name w t) :
    ∃ u, d.Free w u ∧ (∃ x, X.Rep u x) ∧ (∃ y, Y.Rep u y) ∧ (∃ z, Z.Rep u z) :=
  free_get (X.eventually_rep.and (Y.eventually_rep.and Z.eventually_rep))

end Name

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
