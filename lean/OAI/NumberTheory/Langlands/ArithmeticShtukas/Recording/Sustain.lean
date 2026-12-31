module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Drop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.WireSys.Echo.FlagEcho
import OAI.NumberTheory.Langlands.WireSys.UL.FlagPass
import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Jump propagation at raw flags

From separated hierarchical recovery at Cartesian samples, propagate
along all separated sequences of lags, using a one-disk "Jump" input.
Raw-level metric contact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Filter Pulse

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
variable (r : Recording L D p)
variable {X : B.R.N}

variable [D.Complete]

/-- The jump input for a single run on a line. Suppose we have
measurements within budget at arbitrarily late samples. Then we
have measurements at *all* samples, and residually via the recording,
albeit with budget adjusted by `loss`. -/
def Jump (f : Cyc.Pt p → D.Flag X) (x : (L.prod Bool).Flag X)
    (loss : ℝ → ℝ) : Prop :=
  ∀ e, (∃ᶠ n in atTop, ∃ g, r.Drop n g ∧ dist (g.flag x) (f (lagPt p n)) ≤ e) →
    (∀ n g, r.Drop n g → dist (g.flag x) (f (lagPt p n)) ≤ loss e) ∧
    ∀ᶠ z in residual _, dist (r.duo.flag x z) (f z) ≤ loss e

variable {J : Type} [Finite J] [DecidableEq J] (a : J → T.Z)

variable (f : (J → Cyc.Pt p) → D.Flag X) (x : (L.prod (Option J)).Flag X)

def Recovered : Invariant J ℝ :=
  fun U k e => ∀ᶠ i in U.f, ∀ g, r.Lags a (k i) g →
    dist (g.flag x) (f (lagPt p ∘ k i)) ≤ e

variable [L.CanFold]

section
variable [RankQuotients.{0}] [T.SecantLaws]
variable {I : Type} {U : UFrame I} {k : I → J → ℤ}

omit [DecidableEq J] in
lemma uniform (hk : Lags.Escapes U k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U.f, ∀ g h, r.Lags a (k i) g → r.Lags a (k i) h →
      dist (g.flag x) (h.flag x) < ε := by
  classical
  let P i g h := r.Lags a (k i) g ∧ r.Lags a (k i) h ∧
    ε ≤ dist (g.flag x) (h.flag x)
  have aux i : ∃ g h, r.Lags a (k i) g ∧ r.Lags a (k i) h ∧
      ((∃ g' h', P i g' h') → P i g h) := by
    by_cases hh : ∃ g h, P i g h
    · obtain ⟨g,h,hp⟩ := hh
      exact ⟨g,h,hp.1,hp.2.1,fun _ => hp⟩
    obtain ⟨g,hg⟩ := r.exists_lags a (k i)
    exact ⟨g,g,hg,hg,fun p => (hh p).elim⟩
  choose g h hg hh hp using aux
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const U D).exists_ul
  obtain ⟨e,_,he⟩ := r.lags_UL a hk Q
  let := Q.complete_of_inputs
  have l := Q.tendsto_flag_dist (Q.rep_spec e g (he g hg) x) (Q.rep_spec e h (he h hh) x)
  rw [dist_self] at l
  filter_upwards [l.eventually (gt_mem_nhds hε)] with i hi g' h' hg' hh'
  by_contra! he'
  exact (hp i ⟨g',h',hg',hh',he'⟩).2.2.not_gt hi

omit [DecidableEq J] in
lemma recover (hk : Lags.Escapes U k) {e e' : ℝ} (he : e < e')
    (h : ∀ᶠ i in U.f, ∃ g, r.Lags a (k i) g ∧
      dist (g.flag x) (f (lagPt p ∘ k i)) ≤ e) :
    r.Recovered a f x U k e' := by
  filter_upwards [h, r.uniform a x hk (sub_pos.mpr he)] with i hi hu g hg
  obtain ⟨g',hg',hd⟩ := hi
  refine (dist_triangle ..).trans ((add_le_add (hu g g' hg hg').le hd).trans ?_)
  exact (sub_add_cancel ..).le

end


def run (y : J) (k : J → ℤ) (z : Cyc.Pt p) : J → Cyc.Pt p :=
  Function.update (lagPt p ∘ k) y z

omit [Finite J] in
lemma run_lag (y : J) (k : J → ℤ) (n : ℤ) :
    run y k (lagPt p n) = lagPt p ∘ Function.update k y n := by
  funext j
  by_cases h : j = y
  · simp [h, run]
  · simp [h, run]

def Jumps (loss : ℝ → ℝ) : Prop :=
  ∀ y k g, r.Solo a y k g → r.Jump (f ∘ run y k) (g.flag x) loss

variable {r a f x}
variable {I : Type} {U : UFrame I} {k : I → J → ℤ}
variable {V : UFrame ℤ} (hv : V.f ≤ atTop)
variable {loss : ℝ → ℝ}

include hv in
lemma Jumps.sweep (hj : r.Jumps a f x loss)
    {y : J} {e : ℝ} (he : r.Recovered a f x (U.prod V) (fresh k y) e) :
    ∀ᶠ i in U.f,
      (∃ g, r.Lags a (k i) g ∧ dist (g.flag x) (f (lagPt p ∘ k i)) ≤ loss e) ∧
      (∀ g, r.Solo a y (k i) g →
        (∀ n h, r.Drop n h → dist (h.flag (g.flag x)) (f (run y (k i) (lagPt p n))) ≤ loss e) ∧
        ∀ᶠ z in residual _,
        dist (r.duo.flag (g.flag x) z) (f (run y (k i) z)) ≤ loss e) := by
  have he' : ∀ᶠ i in U.f, ∀ᶠ n in V.f, ∀ g, r.Lags a (fresh k y (i,n)) g →
      dist (g.flag x) (f (lagPt p ∘ fresh k y (i,n))) ≤ e := he
  filter_upwards [he'] with i hi
  have hsrc g (hg : r.Solo a y (k i) g) :
      ∃ᶠ n in atTop, ∃ h, r.Drop n h ∧
        dist (h.flag (g.flag x)) (f (run y (k i) (lagPt p n))) ≤ e := by
    refine Frequently.filter_mono ?_ hv
    apply Eventually.frequently
    filter_upwards [hi] with n hn
    obtain ⟨h,hh⟩ := r.exists_drop n
    refine ⟨h,hh,?_⟩
    rw [run_lag, ← Spec.comp_flag]
    exact hn _ (drop_solo r a hg hh)
  refine ⟨?_, fun g hg => hj y _ _ hg e (hsrc g hg)⟩
  obtain ⟨g,hg⟩ := r.exists_solo a y (k i)
  obtain ⟨h,hh⟩ := r.exists_drop (k i y)
  have hd := (hj y _ _ hg e (hsrc g hg)).1 _ h hh
  have hl := drop_solo r a hg hh
  rw [Function.update_eq_self] at hl
  rw [Function.comp_apply, run_lag, Function.update_eq_self] at hd
  exact ⟨_,hl, by rwa [Spec.comp_flag]⟩

include hv in
theorem Jumps.propagate [RankQuotients.{0}] [T.SecantLaws]
    (hj : r.Jumps a f x loss)
    (loss' : ℝ → ℝ) (hl : ∀ d, loss d < loss' d)
    {js : List J} (hjs : js.Nodup)
    {e : ℝ} (he : Hierarchical (r.Recovered a f x) V js e) :
    Every (r.Recovered a f x) (loss'^[js.length] e) := by
  refine restore _ _ hv _ ?_ hjs he
  intro I U k hk y d hd
  exact r.recover a f x hk (hl d) ((hj.sweep hv hd).mono fun _ h => h.1)

include hv in
theorem Jumps.disk (hj : r.Jumps a f x loss)
    {e : ℝ} (he : Every (r.Recovered a f x) e)
    {y : J} (hk : PartialEscape U k y) :
    ∀ᶠ i in U.f, ∀ g, r.Solo a y (k i) g →
      (∀ n h, r.Drop n h → dist (h.flag (g.flag x)) (f (run y (k i) (lagPt p n))) ≤ loss e) ∧
      ∀ᶠ z in residual _,
      dist (r.duo.flag (g.flag x) z) (f (run y (k i) z)) ≤ loss e :=
  (hj.sweep hv (he _ _ (hk.fresh_escapes _ hv))).mono fun _ h => h.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
