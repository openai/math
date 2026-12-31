module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Choirmaster
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Aria
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer

/-!
# Rehearsal

Putting the cellwise tuple matching relation through transfer. This
supplies `SongAPI` provided we have also an estimate for solving
with a scale constraint.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter
open scoped ENNReal

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {J : Type} {R : Rates K}

variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
variable {U : Raw P b T}
variable {a : Dust (U.F I)} {l : Line U I R}

local notation "bar₀" => P.hbar I b
local notation "sc₀" => hyperScore I K

theorem Folio.joint_mono {P : Packets K} {E : Point} {S : Signed P E}
    (hs : S.OK R.catalog.pulse)
    {d e : Paint K} (hd : P.Null d) (he : P.Null e) (le : d ≤ e)
    {x y a b F} : Folio.joint S x y a b F d ≤ Folio.joint S x y a b F e := by
  have m x b := hs.mono (hd.sub (P.null_mark x b))
    (he.sub (P.null_mark x b)) (sub_le_sub le le_rfl)
  exact sup_le_sup (sup_le_sup (Folio.ker_mono hs hd _ he le) (m ..)) (m ..)

private theorem Line.at_sat (l : Line U I R) (n) {d} (hd : P.Null d) :
    (P.bar b).sat (U.X n) d = U.X n d :=
  (l.signed n).sat (fun j => (l.pos j).le) hd

namespace Concert

variable (c : Concert I K J)

/-- Cell of a concert. -/
def aria (t : HD I K) (n) (i : I n) : Aria K J where
  x := c.x
  y := c.y
  v := pier (c.q n i)
  e := c.o.e n i
  A := reps c.a n i
  B := reps c.b n i
  a := reps c.X n i
  b := reps c.Y n i
  t := reps t n i

/-- Wide rectangular twist to play the arias. -/
structure Opened (P : Packets K) (b : ℕ → ℝ) (R : Rates K) (t : HD I K) : Prop where
  high : (P.hbar I b).High t
  rt : t.2 = 0
  arias : ∀ᶠ n in uf.f, ∀ i, (c.aria t n i).Wide R P b

/-- Integer assignment on the live tuples, at a cell. -/
def notes (z : Zrows (c.cells R)) (t : HD I K) (n i) :
    (c.aria t n i).key R → ℤ :=
  fun m => z n ⟨i,m⟩

/-- The song. -/
def Music (l : Line U I R) (t : HD I K) (X : U.ambient I)
    (z : Zrows (c.cells R)) (Y : U.ambient I) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, (c.aria t _ i).Tune (l.pen _)
    (T.rep X ω i) (c.notes z t _ i) (T.rep Y ω i)

variable {c} {t : HD I K} [Finite J]

variable (P b) in
open scoped Studio.Slices in
theorem Valid.opened (h : c.Valid R) (ok : (P.hbar I b).OK) (d) :
    ∀ᶠ u in (sc₀).late, (d+u).2 = 0 → (P.hbar I b).High (d+u) →
      c.Opened P b R (d+u) := by
  have late (k) : ∀ᶠ u in (sc₀).late, (P.hbar I b).High (d+u) →
      (c.entry k).Spacious P b c.X c.Y (d+u) := by
    obtain ⟨M,t⟩ := (h.entry k).threshold_spacious P b c.X c.Y
    filter_upwards [Entry.late_w P b ok d c.x M, Entry.late_w P b ok d c.y M]
      with _ x y hi
    exact t _ hi x y
  filter_upwards [eventually_all.mpr late, Entry.late_w P b ok d c.x (4*c.a),
    Entry.late_w P b ok d c.y (4*c.b)] with u late x y rt hi
  generalize d+u = t at *
  refine ⟨hi,rt,?_⟩
  have eqt : (rect t.1 : HD I K) = t := Prod.ext rfl rt.symm

  have hail := eventually_all.mpr (show _ from h.hails)
  ultra [eqt,x,y,h.ha,h.hb,Draw.eventually h.coinX, Draw.eventually h.coinY,h.chamber,
    eventually_all.mpr (fun k => (late k hi).room), hail, eventually_all.mpr (fun k => (h.etch k).ok)]
    with n eqt x y a b' X Y ch space hl hc i
  refine ⟨h.xy,eqt i,a i,b' i,X i,Y i,ch i,?_,x i,y i,?_⟩
  · intro k
    obtain ⟨p,r,f⟩ := hl k i
    refine ⟨p,r,fun z hz => ?_⟩
    have e : ((c.aria t n i).e k).P z = _ := (hc k i).2.1 z
    rw [e]
    exact f z hz
  · intro k
    exact ⟨(lt_add_of_pos_left _ one_pos).trans (space k i).1,
      (lt_add_of_pos_left _ one_pos).trans (space k i).2⟩

namespace Opened

variable (h : c.Opened P b R t) (api : Light.GhostAPI R)
variable {X Y Y' : U.ambient I} {z : Zrows (c.cells R)}
include h api

theorem music (l : Line U I R) (hx : X ∈ U.w t) (z) :
    ∃ Y, c.Music l t X z Y := by
  refine lane_solve T (fun n i x y => (c.aria t n i).Tune (l.pen n) x (c.notes z t n i) y)
    ?_ X ?_
  · intro n i r x y g
    refine ⟨Submodule.smul_mem _ r g.1,fun m => ?_⟩
    rw [smul_comm (_ : ℤ), ← smul_sub]
    exact Submodule.smul_mem _ r (g.2 m)
  · filter_upwards [T.eventually h.arias,U.mem_w.mp hx] with _ a x i
    exact (a i).tune (l.signed _) api (x i) _

omit api [Finite J] in
private theorem via_shade (l : Line U I R) :
    U.take (fun n i => U.X n (reps t n i - mark c.x (reps c.X n i)) ⊔
      U.X n (reps t n i - mark c.y (reps c.Y n i))) ≤ c.shade U t := by
  unfold Concert.shade
  rw [l.toOK.sat_w_eq _ _ ((draw t).sub ((draw c.X).mark _)),
      l.toOK.sat_w_eq _ _ ((draw t).sub ((draw c.Y).mark _))]
  unfold Raw.take
  rw [← T.lane_sup]
  refine T.lane_mono ?_
  filter_upwards [(((draw t).high P b).mp h.high)] with n r i
  rw [l.at_sat _ ((r i).1.sub (P.null_mark _ _)), l.at_sat _ ((r i).1.sub (P.null_mark _ _))]

theorem shade (f : c.Music l t X 0 Y) : Y ∈ c.shade U t := by
  unfold Music at f
  apply h.via_shade l
  apply (T.mem_lane _).mpr
  filter_upwards [T.eventually h.arias,f] with ω a f i
  specialize f i
  rw [show c.notes (R := R) 0 t _ i = 0 from rfl] at f
  have g := (a i).shade (l.signed _) api f
  exact g

open scoped Studio.Slices in
theorem pinned (v : c.Valid R) (k : J) w (f : c.Music l t X z Y)
    (g : c.Music l t X (c.pull R k w * z) Y') :
    (c.entry k).Pinned l c.X c.Y (t+(c.entry k).fee) w Y Y' := by
  let d := t + (c.entry k).fee
  have hi : (bar₀).High d := (v.entry k).high_add l.seed.ok h.high
  have le : t ≤ d := le_add_of_nonneg_right (v.entry k).fee_nonneg
  have k' : ∀ᶠ n in uf.f, ∀ i, reps t n i ≤ reps d n i := by
    ultra [le] with n k i
    exact k i
  unfold Music at f g
  filter_upwards [f,g,T.eventually h.arias,T.eventually k',
    T.eventually (((draw t).high P b).mp h.high), T.eventually (((draw d).high P b).mp hi)]
    with ω f g a le r s i j
  refine Folio.joint_mono (l.signed _) (r i).1 (s i).1 (le i) ?_
  refine (a i).incident (l.signed _) api ((g i).sub ((f i).mul (w _ ⟨i,j⟩))) k j ?_
  rintro ⟨m,_⟩ rfl
  exact sub_self _

end Opened
end Concert

/-- The music scale estimate. -/
def Lyric (l : Line U I R) (o : Opacity a) : Prop :=
  ∀ {J : Type} [Finite J] [Nonempty J] (c : Concert I K J), c.Valid R →
    ∀ t, c.Opened P b R t → ∀ X ∈ U.w t, X ∈ o.low topCut →
    ∀ {s z} (_ : 1 ≤ s),
      (∀ g : Selector (c.cells R), QP ((g.eval z).intReal * topCut/s)) →
      ∃ d, Den d ∧ ∃ Y ∈ o.low (d.intReal * s), c.Music l t X ((fun n _ => d.rep n)*z) Y

/-- Hyperinteger action is pointwise. -/
def Opacity.Pointwise (o : Opacity a) : Prop :=
  ∀ z X, ∀ᶠ ω in T.env, ∀ i,
    T.rep (o.hz z X) ω i = z.rep (T.idx ω) • T.rep X ω i

theorem Lyric.rehearsed {o : Opacity a} (f : Lyric l o)
    (pw : o.Pointwise) (api : Light.GhostAPI R) : Rehearsed l o := by
  intro J _ _ c v d
  filter_upwards [v.opened P b l.seed.ok d] with u au rt hi X hx low
  have h := au rt hi
  refine ⟨c.Music l (d+u) X, {
    mem := ?_
    sings := h.music api l hx
    one := ?_
    sub := ?_
    shade := h.shade api
    hz := ?_
    small := f c v _ h X hx low
    pin := fun k z => h.pinned api v k z
  }⟩
  all_goals unfold Concert.Music
  · intro z y s
    apply U.mem_w.mpr
    filter_upwards [s,T.eventually h.arias] with ω s a i
    exact ((a i).w (S := l.pen _)).le (s i).1
  · filter_upwards [U.mem_w.mp hx,T.eventually h.arias] with ω x a i
    exact Aria.tune_one (((a i).w (S := l.pen _)).ge (x i))
  · intro _ _ y y' f g
    filter_upwards [f,g,T.rep_sub y y'] with ω f g e i
    rw [e]; exact (f i).sub (g i)
  · intro q z y f
    filter_upwards [f,pw q y] with ω f e i
    rw [e i]; exact (f i).mul _

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
