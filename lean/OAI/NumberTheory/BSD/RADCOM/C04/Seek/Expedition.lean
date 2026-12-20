module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Target
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Launch

/-!
# From input sequence to initial decks

Only here enter asymptotics in n (and the `SeekIdx` filter); earlier stages are stated
and proved with explicit bounds for one stage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

/-- Initial choices for a sequence of stages. -/
structure Expedition (E : Curve) (g : ℕ) where
  p : ℕ → Input E g
  R : ℝ
  W : ℝ
  C : ℝ
  depth : ℕ → ℕ
  plan (n : ℕ) : Plan ⟨p n, n, R, W, C, depth n⟩
  ε : SeekIdx g → ℝ

variable {E : Curve} {g : ℕ}

namespace Expedition

variable (e : Expedition E g)

abbrev stage (n : ℕ) : Stage E g :=
  ⟨e.p n, n, e.R, e.W, e.C, e.depth n⟩

abbrev play (i : SeekIdx g) : Play E g :=
  (e.stage i.2).play i.1

abbrev deck (i : SeekIdx g) := (e.plan i.2).deck i.1

structure Ok : Prop where
  W : 1 ≤ e.W
  tends : Tendsto e.depth atTop atTop
  ε_pos (i) : 0 < e.ε i
  ready : ∀ᶠ i in seekFilter g, (e.play i).Ready
  starts : ∀ᶠ i in seekFilter g, (e.play i).Starts (e.plan i.2) (e.ε i / 2)

/-- Main cut in each component, at parameter z. -/
def U (z : ℝ) (i : SeekIdx g) : (e.p i.2).B.L :=
  (e.play i).peak (e.deck i) z

def trial (z : ℝ) := seekTrial e.p (e.U z)

/-- A generator as first tests on n. -/
def gen (f : Target E g) (n : ℕ) : F (e.p n).A.L :=
  canonical (f.val (e.p n).S)

abbrev panel (f : Target E g) (i : SeekIdx g) : (e.play i).Panel :=
  ⟨Finset.univ, e.deck i, f.val (e.p i.2).S⟩

abbrev weight (i : SeekIdx g) := (e.play i).weight Finset.univ

/-- Normalized rank function. -/
def rank (i : SeekIdx g) (z : ℝ) : ℝ :=
  len (e.U z i) / e.weight i

/-- Normalized gap function. -/
def watch (f : Target E g) (u : ℝ) (i : SeekIdx g) (z : ℝ) : ℝ :=
  (e.play i).watch (e.panel f i) z u

private lemma exists_depth (E : Curve) (g : ℕ) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ᶠ n in atTop, d n ≤ torStage g n ∧
        (Module.finrank ℚ (E.packetField (d n)) : ℝ) ≤ n := by
  let ok (n k : ℕ) := Module.finrank ℚ (E.packetField k) ≤ n
  let d (n : ℕ) := Nat.findGreatest (ok n) n
  have ev (k : ℕ) : ∀ᶠ n in atTop, k ≤ n ∧ ok n k :=
    (eventually_ge_atTop k).and (eventually_ge_atTop _)
  refine ⟨d, tendsto_atTop.2 (fun k => (ev k).mono fun n h =>
    Nat.le_findGreatest h.1 h.2), ?_⟩
  refine (ev 0).mono fun n h => ⟨?_, ?_⟩
  · exact (Nat.findGreatest_le _).trans (Nat.le_mul_of_pos_left n (Nat.succ_pos _))
  · exact_mod_cast (show Module.finrank ℚ (E.packetField (d n)) ≤ n from
      Nat.findGreatest_spec h.1 h.2)

lemma reduce [Launch] (p : ℕ → Input E g)
    (R W C : ℝ) (hR : 1 ≤ R) (hW : 1 ≤ W)
    (hp : ∀ᶠ n in hyperfilter ℕ, (p n).Ok R W C (torStage g n))
    (ε : SeekIdx g → ℝ) (hε : ∀ i, 0 < ε i)
    (main : ∀ e : Expedition E g, e.Ok → Found e.p e.W e.ε (e.U 0)) :
    ∃ c, Found p W ε c := by
  classical
  obtain ⟨d, td, hd⟩ := exists_depth E g
  let s (n : ℕ) : Stage E g := ⟨p n, n, R, W, C, d n⟩
  have high := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ n in hyperfilter ℕ, (s n).Basic := by
    apply hp.mp
    refine Eventually.filter_mono Nat.hyperfilter_le_atTop ?_
    filter_upwards [eventually_large g, hd,
      (Real.tendsto_sqrt_atTop.comp high).eventually (eventually_ge_atTop W),
      high.eventually (eventually_ge_atTop R), high.eventually (eventually_ge_atTop |C|)]
      with n large hd' w r c ok
    exact ⟨large, ok, hd'.1, hd'.2, ⟨hW, w⟩, ⟨hR, r⟩, c⟩
  have choosePlan (n : ℕ) :
      ∃ a : Plan (s n), (s n).Basic →
        ∀ j, ((s n).play j).Ready → ((s n).play j).Starts a (ε (j,n) / 2) := by
    by_cases h : (s n).Basic
    · obtain ⟨a, ha⟩ := Launch.prepare (s n) h (fun j => ε (j,n) / 2)
        (fun _ => half_pos (hε _))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.ofNonempty, fun hh => (h hh).elim⟩
  choose plan hplan using choosePlan
  let e : Expedition E g := ⟨p, R, W, C, d, plan, ε⟩
  have rd : ∀ᶠ i in seekFilter g, (e.play i).Ready := by
    apply eventually_findUF.mpr
    refine .of_forall fun j => ?_
    filter_upwards [ev, (eventually_largeJ j).filter_mono Nat.hyperfilter_le_atTop]
      with n hb hj
    exact {hb with toLargeJ := hj}
  refine ⟨e.U 0, main e ⟨hW, td, hε, rd, ?_⟩⟩
  exact rd.mono fun i hi => hplan i.2 hi.toBasic i.1 hi

namespace Ok
variable {e} (h : e.Ok)
include h

lemma wpos : 0 < e.W := zero_lt_one.trans_le h.W

lemma fits {f : Target E g} (hf : f.Allowed e.W) :
    ∀ᶠ i in seekFilter g, f.Fits (e.depth i.2) i.2 :=
  hf.eventually_fits tendsto_snd_findUF (h.tends.comp tendsto_snd_findUF)

omit h in
lemma high : Tendsto (fun i : SeekIdx g => (i.2 : ℝ)) (seekFilter g) atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_snd_findUF

omit h in
lemma win (z : ℝ) :
    ∀ᶠ i in seekFilter g, Window i.2 z := by
  filter_upwards [high.eventually (eventually_ge_atTop (1000 * |z|))]
    with i hi
  unfold Window
  linarith only [hi]

omit h in
lemma nLarge : Tendsto (fun i : SeekIdx g => N i.2) (seekFilter g) atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).comp tendsto_snd_findUF

lemma route [Navigate] {f : Target E g} (hf : f.Allowed e.W) :
    ∀ᶠ i in seekFilter g,
      (∀ t, f.β e.W i.2 t ∈ Set.Icc (1 / (i.2:ℝ)) (2 * i.2)) ∧
      (e.play i).Route (f.β e.W i.2) (e.panel f i) := by
  have bound : ∀ᶠ i in seekFilter g, ∀ t, f.γ e.W t ≤ i.2 :=
    eventually_all.mpr fun t => high.eventually (eventually_ge_atTop _)
  filter_upwards [h.ready, h.starts, h.fits hf, bound] with i hr hs hfit hb
  exact ⟨hf.beta_bounds h.wpos hr.pos hb,
    Navigate.route (e.play i) hr (e.deck i) hs.ok hs.tor f hf hfit hb⟩

lemma sound [Navigate] {f : Target E g} (hf : f.Allowed e.W) :
    ∀ᶠ i in seekFilter g, (e.play i).Sound (e.panel f i) := by
  refine (h.route hf).mono fun i hi => ?_
  generalize e.panel f i = p at hi ⊢
  cases hi.2 with
  | finish good => exact good
  | step good => exact good

end Ok
end Expedition
end OAI.NumberTheory.BSD.RADCOM.Find
