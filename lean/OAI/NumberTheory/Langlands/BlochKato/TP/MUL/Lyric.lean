module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Parchment
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Peer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Pocket
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Rehearse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spread
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Daylight
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Algebra
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Songs and remnants in ink

An ink line satisfying the geometric and grid prerequisites meets
our rehearsal requirements by applying the face estimates on each
finite lane.

By the other face estimate, remnants (each tooth reading low at
the finite level) pass all low mirror tests; agreement at each
focused spot is possible simultaneously.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {J : Type}
variable {A : Aura K} {I : ℕ → Type}

/-!
## Applying piecewise estimates

Single-lane calculations for peering through a seam and
generating the tuplewise songs.

* Given low remnants at the teeth, a mask on cells gives
  a nearby patch agreeing as seen from each spot.
* A tuple mask on pieces gives a tune, using labels relative
  to a common denominator; here unsigned inputs to the mask
  are just multiples of a fixed low input.

We pay a preset volume fee, and get a patch/tune low after forcing.
-/

section
open Light
variable {m : ℕ} [NeZero m]
variable {H r r' : ℝ}

theorem parchment (l : A.StageLights R) : Parchment R A m := by
  obtain ⟨_,s⟩ := l.ok
  exact {
    jacket := l.fixture.jacket _
    larger := (s m).larger
    cost := (s m).ball
    room := fun h _ k _ t => (s m).mem h k t
  }

namespace Parchment

variable (p : Parchment R A m)
include p

variable {x y : ℕ} {a b : Lace K} {t : Paint K} {c : Comb K}
variable {X : (scroll A m).A}

theorem patch
    (face : A.dye.Face R) (xy : x ≠ y)
    (ht : Quarto A.P A.b t)
    (wa : Pole.width a.total ≤ boxWidth A.b t.1 x)
    (wb : Pole.width b.total ≤ boxWidth A.b t.1 y)
    (hH : 1 < H) (hr : 1 ≤ r)
    (f : Focused c a b)
    (h : Remnants A m x y c t r X) :
    ∃ Y, Folio.Near (scroll A m) x y c a b t X Y ∧
      A.E.Force (1000 * Raw.vol A.P A.b t / H)
        (fun g => g • Y ∈ A.mist m t ((100*H)^3 * r)) := by
  choose u low k using p.spot h ht hr f
  obtain ⟨v,hv,read,e⟩ := face.rectangle m xy _ _ a.pole_nonneg a.pole_apart
    b.pole_nonneg b.pole_apart _ wa wb hH hr u low
  rw [← boxVol_eq ht.1]
  refine ⟨daub A m v,?_,p.daub_force hv e⟩
  intro i j l spot
  have w := p.daub_cross (read j l)
  rw [(p.stain _).sub hv (p.room ht.high hr (low j l)),
    show rect t.1 = t from Prod.ext rfl ht.1.symm] at w
  rw [← sub_sub_sub_cancel_right _ _ (daub A m (u j l)),Folio.joint,sup_assoc]
  exact sub_mem (Submodule.mem_sup_right w) (Submodule.mem_sup_left (k j l i spot))

theorem melody
    (face : A.dye.Face R) [Finite J]
    {c : Aria K J} (wide : c.Wide R A.P A.b)
    (ht : Quarto A.P A.b c.t)
    (hH : 1 < H) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    {d : ℤ} (low : d • X ∈ A.mist m c.t r)
    {z : c.key R → ℤ} (h : ∀ i, 4 * |(z i : ℝ)| * r ≤ r') :
    ∃ Y, c.Tune (scroll A m) X (fun i => d * z i) Y ∧
      A.E.Force (1000 * Raw.vol A.P A.b c.t / H)
        (fun g => g • Y ∈ A.mist m c.t ((100*H)^3 * r')) := by
  classical
  obtain ⟨u,lu,e⟩ := low
  change daub A m u = _ at e
  have hu := p.room ht.high hr lu
  let v (i : c.chord) := if l : Live R c.v c.e i then z ⟨i,l⟩ • u else 0
  have lv i : v i ∈ A.dye.low m c.t.1 r' := by
    unfold v
    split
    · exact p.low_mul ht hr hr' lu (h _)
    · exact (p.cost ht.high).zero hr'
  have wa : c.A ≤ boxWidth A.b c.t.1 c.x := by
    rw [boxWidth_eq (P := A.P) ht.1]; linarith only [wide.A,wide.wx]
  have wb : c.B ≤ boxWidth A.b c.t.1 c.y := by
    rw [boxWidth_eq (P := A.P) ht.1]; linarith only [wide.B,wide.wy]
  obtain ⟨w,hw,read,f⟩ := face.ghost m wide.xy _ wide.A wide.B
    _ wide.chamber wide.hall _ wa wb hH hr' v lv
  rw [← boxVol_eq ht.1]
  refine ⟨daub A m w,⟨(p.stain _).mem hw,?_⟩,p.daub_force hw f⟩
  rw [← wide.a, ← wide.b'] at read
  rintro ⟨i,l⟩
  have k := read i
  rw [show v i = z ⟨i,l⟩ • u from dite_eq_left l] at k
  have b := p.daub_aria wide k
  rw [(p.stain _).sub hw (zsmul_mem hu _),p.zsmul hu,e] at b
  dsimp only
  rw [mul_comm,mul_smul]
  exact b

end Parchment
end

/-!
## Seeing low vectors

We tie tap opacity to the raw veil (via Grid). Thus we can observe
lowness at high rectangles as smudging: some scaled vector has
representatives in the pigment ball up to QP.

And conversely we may *produce* low vectors satisfying a lane-wise
predicate by solving at each representative and forcing scale
bounds. This is Pocket with the local view of lowness.
-/

section

variable (A I) in
def windowTint : Opacity (A.ink.dust I A.veil) where
  low r := A.ink.sheet I (A.veil r)
  warp_eq _ := rfl
  hz z := A.ink.number I z
  tap_eq z _ _ _ := Lens.map_tap (A.ink.number I z) _ _

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem tint_pointwise : (windowTint A I).Pointwise := by
  intro z X
  filter_upwards [A.T.rep_hz z.cls_rep X] with _ h i
  exact congrFun h i

variable [Grid.Theory]
variable (h : A.StageLights R) (c : A.ink.Clear I)
variable {d : HD I K} (t : A.Tableau d (reps d))
variable {X : A.ink.ambient I} {s : HR}
include h c t

theorem tint_iff (hs : 1 ≤ s) (hx : X ∈ A.ink.w d) :
    X ∈ (windowTint A I).low s ↔ A.T.Smudge (A.cloud (reps d)) s X := by
  have g := h.veilRect s
  have eq := c.inf_sheet g t.high
  rw [(Grid.Gauge.sound c.system g).extends_rect (t.domain c).1 (t.domain c).2] at eq
  have e : X ∈ A.ink.w d ∧ X ∈ (windowTint A I).low s ↔
      X ∈ A.ink.w d ∧ A.T.Smudge (A.cloud (reps d)) s X := by
    change X ∈ A.ink.w d ⊓ A.ink.sheet I (A.veil s) ↔ _
    rw [eq]
    exact h.veil_mem (t.sheet c) hs
  simpa only [hx,true_and] using e

/-- Observing lowliness after the binding. -/
theorem through_tint (hs : 1 ≤ s) (hx : X ∈ A.ink.w d)
    (low : X ∈ (windowTint A I).low s) :
    ∃ z, Den z ∧ ∃ r, BudgetedAt r (z.intReal*s) ∧
      ∀ᶠ ω in A.T.env, ∀ i, z.rep (A.T.idx ω) • A.T.rep X ω i ∈
        A.mist (mg (A.T.idx ω)) (reps d (A.T.idx ω) i) (r (A.T.idx ω)) := by
  obtain ⟨z,hz,l⟩ := (tint_iff h c t hs hx).mp low
  obtain ⟨r,b,p⟩ := (ticket _ _ (hz.raise hs) _).mp l
  refine ⟨z,hz,r,b,?_⟩
  filter_upwards [p,A.T.rep_hz z.cls_rep X] with ω p e
  erw [e] at p
  exact p

private theorem low_tinted (hs : 1 ≤ s) (low : A.T.Low (A.cloud (reps d)) s X) :
    X ∈ A.ink.w d ∧ X ∈ (windowTint A I).low s := by
  have hx : X ∈ A.ink.w d := by
    obtain ⟨_,b,p⟩ := (ticket _ _ hs _).mp low
    apply A.ink.mem_w.mpr
    filter_upwards [p,A.T.eventually b.one,A.T.eventually t.quarto] with _ p one g i
    exact h.mist_mem _ (g i) one (p i)
  exact ⟨hx,(tint_iff h c t hs hx).mpr (Gauge.smudge_of_low low)⟩

/-- Produce a low vector satisfying given relations, by forcing
scale bounds at each cell, with volume fees. -/
theorem tinted
    (rel : ∀ n, I n → A.ink.M n → A.ink.M n → Prop)
    (stab : ∀ n i x y, rel n i x y → ∀ g : A.E.R, rel n i (g • x) (g • y))
    {r} (cost : BudgetedAt r s)
    (X : A.ink.ambient I)
    (patch : ∀ᶠ ω in A.T.env, let n := A.T.idx ω
      ∀ i H, 1 < H → ∃ y, rel n i (A.T.rep X ω i) y ∧
        A.E.Force (1000 * Raw.vol A.P A.b (reps d n i) / H)
          (fun g => g • y ∈ A.mist (mg n) (reps d n i) ((100*H)^3 * r n))) :
    ∃ Y ∈ A.ink.w d, Y ∈ (windowTint A I).low s ∧
      ∀ᶠ ω in A.T.env, ∀ i, rel _ i (A.T.rep X ω i) (A.T.rep Y ω i) := by
  have := c.batch.finite
  obtain ⟨Y,low,j⟩ := pocket A.T (V := A.ink.M)
    (fun n i => A.mist (mg n) (reps d n i))
    (t.quarto.mono fun n k i _ => ((h.mist h.ok.choose_spec (mg n)).ball (k i)).stable)
    rel (Eventually.of_forall fun n i x y k g => stab n i x y k (A.E.of g))
    (fun n i => Raw.vol A.P A.b (reps d n i)) (t.sheet c).qp cost X patch
  obtain ⟨w,b⟩ := low_tinted h c t cost.bottom low
  exact ⟨Y,w,b,j⟩

end

/-! ## Songs and troves -/

variable [Grid.Theory]
variable (h : A.StageLights R) (c : A.ink.Clear I) (face : A.dye.Face R)

include h c face in
theorem lyric (l : Line A.ink I R) : Lyric l (windowTint A I) := by
  intro J _ _ o _ t f X hx low s z hs k
  have hd : A.Tableau t (reps t) := ⟨f.rt,f.high,draw _⟩
  obtain ⟨d,den,r,b,obs⟩ := through_tint h c hd topCut_ge hx low
  obtain ⟨_,cost,le⟩ := b.charges topCut_ge den.one_le hs z k
  let w : Zrows (o.cells R) := (fun n _ => d.rep n)*z
  obtain ⟨Y,-,low,m⟩ := tinted h c hd
    (fun n i x y => (o.aria t n i).Tune (l.pen n) x (o.notes w t n i) y)
    (by
      intro n i x y k g
      refine ⟨Submodule.smul_mem _ g k.1,fun i => ?_⟩
      rw [smul_comm (_ : ℤ),← smul_sub]
      exact Submodule.smul_mem _ g (k.2 i))
    cost X (by
      filter_upwards [obs,A.T.eventually b.one,A.T.eventually cost.one,A.T.eventually le,
        A.T.eventually f.arias,A.T.eventually hd.quarto] with ω u a b le wide g
      intro n i H hH
      rw [show o.notes w t n i = (fun m => d.rep n * o.notes z t n i m) from rfl]
      exact (parchment h).melody face (wide i) (g i) hH a b (u i)
        (z := o.notes z t n i) (fun m => le ⟨i,m⟩))
  exact ⟨d,den,Y,low,m⟩

include h c face in
theorem rehearsed (l : Line A.ink I R) (api : Light.GhostAPI R) :
    Rehearsed l (windowTint A I) :=
  Lyric.rehearsed (lyric h c face l) tint_pointwise api

namespace Entry

variable (A) in
/-- Transfer-wise remnants. -/
def Trove (p : Entry I K) (t : HD I K) (r : ℕ → ℝ) (X : A.ink.ambient I) : Prop :=
  ∀ᶠ ω in A.T.env, let n := A.T.idx ω
    ∀ i, Remnants A (mg n) p.x p.y (p.brush.c n i) (reps t n i) (r n) (A.T.rep X ω i)

variable {p : Entry I K} {t : HD I K} {X : A.ink.ambient I}
variable {r : ℕ → ℝ} {s : HR}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Grid.Theory] in
private theorem widths {x y : ℕ} {a b : Pole K} {d : Paint K}
    (xy : x ≠ y) (ht : Quarto A.P A.b d)
    (hi : (A.P.bar A.b).High (d-mark x a-mark y b)) :
    Pole.width a ≤ boxWidth A.b d.1 x ∧ Pole.width b ≤ boxWidth A.b d.1 y := by
  rw [boxWidth_eq (P := A.P) ht.1,boxWidth_eq (P := A.P) ht.1]
  constructor
  · simpa [Bed.w_sub,xy.symm] using! hi.2 x
  · simpa [Bed.w_sub,xy] using! hi.2 y

include h c face in
theorem Trove.mirrorsLow (l : Line A.ink I R)
    (ht : A.Tableau t (reps t))
    (rem : Trove A p t r X) (cost : BudgetedAt r s) :
    p.MirrorsLow l (windowTint A I) s t X := by
  intro q al f t' le eq space high
  have ht' : A.Tableau t' (reps t') := ⟨eq.trans ht.rect,space.high,draw _⟩
  refine tinted h c ht'
    (fun n i => Folio.Near (l.pen n) p.x p.y (p.brush.c n i)
      (q.a.lace q.u n i) (q.b.lace q.u n i) (reps t' n i))
    ?_ cost X ?_
  · intro n i x y k g i j m spot
    rw [← smul_sub]
    exact Submodule.smul_mem _ g (k i j m spot)
  · unfold Trove at rem
    unfold Clear at f
    have hh := ((((draw t').sub (q.a.draw_pole.mark q.x)).sub
      (q.b.draw_pole.mark q.y)).high A.P A.b).mp high
    have xy : p.x ≠ p.y := by rw [← al.1,← al.2]; exact q.xy
    filter_upwards [rem,A.T.eventually cost.one,A.T.eventually ht.quarto,A.T.eventually ht'.quarto,
      A.T.eventually (((draw t).le (draw t')).mp le),A.T.eventually f,A.T.eventually hh]
      with ω rmem one g g' le f hi
    intro n i H hH
    specialize hi i
    rw [al.1,al.2,← q.a.total_lace q.u,← q.b.total_lace q.u] at hi
    obtain ⟨wa,wb⟩ := widths xy (g' i) hi
    exact (parchment h).patch face xy (g' i) wa wb hH one (f i)
      ((parchment h).remnants_mono (rmem i) (g i) (g' i) (le i) one)

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
