module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Local operations in X/Y (Mf)

We prove `LocalKit`. Dilation by a power of two, with cutoff such that the metrics
agree on that overlap: factor as integer scale on torus followed by multiplication
by a periodic mask; also the adjoint map is bounded the other way.

The coefficient system `Atlas` allows treating all three gauges including H
(zero coefficients).

First we work on the torus; then on the cylinder. Also prove criteria of `SharpKit`.

* Differentiation in Y uses atom stability; in X account for the
  commutator by the half-derivative part. Ditto painting (multiplication
  by a macroscopic cutoff).
* Dilation uses exact intertwining of wave, also for the transfer
  operator; we only need integer dilations because the spots are dyadic.
* Smoothing with weight gain is easy now: stops on a band either kill,
  preserve or have comparable scale.
* The pairing bound selects just one atom on the X side.
* The scaled criteria are useful for wave packets
  concentrated spatially. The focus estimate needs both the field and
  its box: at small k*m move the box onto the test, while at large k*m
  use tests with small L² instead. At large k, transfer derivatives
  with band-preserving primitives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open MeasureTheory _root_.Set Micro Cyl Gauge Ultra Zoom
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "Fld(" E ")" => Hy (V 4 → E)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section

/-! ## Torus calculus -/

variable [Zoom] {a b : Hy Coeff} {u : Fld(E)} {c z : Fld(ℝ)} {w v : Hy (ℝ → ℝ)}
  {k m A D : Hy ℝ} {t : ℝ} {B : Budget}

omit [Zoom] in
lemma test_pd_norm {z : V 4 → ℝ} {u : V 4 → E} (hz : Reg 1 z) (hu : Reg 1 u)
    (i : Fin 4) :
    ‖test (pd i z) u‖ = ‖test z (pd i u)‖ := by
  rw [test_pd hz hu, norm_neg]

/-- Bound against unit testing atoms at one frequency and modulation. -/
def TP (B : Budget) (a : Hy Coeff) (k m : Hy ℝ) (u : Fld(E)) (A : Hy ℝ) :=
  ∀ z : Fld(ℝ), Ev (Atom a 4 k m z) → ‖test z u‖ ≲[B] A

namespace TP

omit [Zoom] in
lemma trans (h : TP B a k m u A) (e : A ≲[B] D) :
    TP B a k m u D := fun _ hz => (h _ hz).trans e

lemma bd (h : TP B a k m u A) (hb : subp ≤ B) (hz : AtomBd a 4 k m z D) :
    ‖test z u‖ ≲[B] D * A := by
  obtain ⟨c,y,p,q,e⟩ := hz.normalize
  apply norm_congr (e.mono fun f => congrArg (fun x => test x u) f)
  simp only [smul_test, norm_smul]
  ugrow [p,h y q,hb]

variable [KernelAPI]

lemma pd (h : TP B a k m u A) (hb : subp ≤ B) (ha : Macro a)
    (hu : TR 1 u) (i : Fin 4) :
    TP B a k m (pd i u) (k*A) := by
  intro z hz
  have atz := AtomBd.ofAtom hz
  have p := (atz.onb (by norm_num)).tr.lower (show 1 ≤ (∞ : ℕ∞ω) by decide)
  have g := h.bd hb (atz.pd (by norm_num) ha i)
  have e := (p.and hu).mono fun r => test_pd_norm r.1 r.2 i
  ugrow [g,e]

lemma raise (hb : subp ≤ B) (ha : Macro a) (hk : Ev (4 < k)) (hu : TR 1 u)
    (h : ∀ i : Fin 4, TP B a k m (SmoothBranching.pd i u) A) :
    TP B a k m u (A/k) := by
  intro z hz
  obtain ⟨v,e,g⟩ := (AtomBd.ofAtom hz).primitive (by norm_num) ha hk
  have vr : Ev (∀ i, Reg 1 (v i)) :=
    Filter.eventually_all.mpr fun i => ((g i).onb (by norm_num)).tr.lower (by decide)
  have eq : Ev (k • test z u = ∑ i, test (SmoothBranching.pd i (v i)) u) := by
    filter_upwards [hu, vr, e] with _ a b p
    rw [← smul_test, p, sum_test a.c (fun i _ => (b i).cpd i)]
  have s : ‖k • test z u‖ ≲[B] A := by
    apply norm_congr eq
    apply norm_sum
    intro i _
    have t := (h i).bd hb (g i)
    have j := (vr.and hu).mono fun r => test_pd_norm (r.1 i) r.2 i
    ugrow [t,j]
  simp only [norm_smul] at s
  ugrow [s,hk]

end TP

omit [Zoom] in
lemma y_of_tp (hu : TR 0 u)
    (h : ∀ k m : Hy ℝ, Ev (1 ≤ k) → TP B a k m u (A / w k)) :
    u ≲g[B, Yt a w] A :=
  yt_iff.mpr ⟨hu.p, hu.c, fun k m z hz => by ugrow [h k m (hz.mono Atom.k1) z hz]⟩

lemma y_tp (h : u ≲g[B, Yt a w] A) (hw : Moderate w) (k m : Hy ℝ) :
    TP B a k m u (A / w k) := by
  intro z hz
  ugrow [h.ytTest hz, hw.pos (hz.mono Atom.k1)]

abbrev dropW (w : ℝ → ℝ) (k : ℝ) := w k / k

lemma Moderate.drop (h : Moderate w) : Moderate (dropW w) := h.div Moderate.id

variable [KernelAPI]

lemma yt_pd (hb : subp ≤ B) (ha : Macro a) (hw : Moderate w)
    (h : u ≲g[B, Yt a w] A) (hu : TR 1 u) (i : Fin 4) :
    pd i u ≲g[B, Yt a (dropW w)] A :=
  y_of_tp (hu.pd i le_rfl) fun k m _ =>
    ((y_tp h hw k m).pd hb ha hu i).trans (by unfold dropW; ugrow [])

lemma ht_raise (hb : subp ≤ B) (hw : Moderate w)
    (hu : TR 1 u) (h : u ≲g[B, Ht t w] A)
    (hd : ∀ i : Fin 4, pd i u ≲g[B, Ht t w] A) :
    u ≲g[B, Ht (t+1) w] A := by
  apply y_of_tp (a:=0) (w:=ramp (t+1+1/2) w) hu.base
  intro k m hk
  have g := hw.ramp (t+1/2)
  by_cases e : Ev (4 < k)
  · exact (TP.raise hb Macro.zero e hu
      (fun i => y_tp (hd i) g k m)).trans (by unfold ramp; ugrow [hk])
  · exact (y_tp h g k m).trans (by unfold ramp; ugrow [hk, e])

lemma HCost.drop_pd (h : HCost t w u A) (hw : Moderate w)
    (hu : TR 1 u) (i : Fin 4) :
    HCost t (dropW w) (pd i u) A := by
  apply (yt_pd le_rfl Macro.zero (hw.ramp (t+1/2)) h hu i).ytMono
  intro k _
  change _ * (_ / _) ≲[subp] (_ * _) / _
  ugrow []

omit [KernelAPI] [Zoom] in
lemma tr_of_y (h : u ≲g[B, Yt a w] A) : TR 0 u :=
  TR.mk0 (yt_iff.mp h).1 (yt_iff.mp h).2.1

namespace HCost

lemma paint (h : HCost t w u A) (hw : Moderate w) (hc : MacField c) :
    HCost t w (c • u) A :=
  h.y0.paint Macro.zero (hw.ramp _) hc .refl

omit [KernelAPI] in
lemma toY (h : HCost (1/2) w u A) :
    YCost a w u A :=
  (h.htWeaken (fun _ hk => by ugrow [hk])).htToYt

lemma pdY (h : HCost (1/2) w u A) (hw : Moderate w)
    (hu : TR 1 u) (i : Fin 4) :
    YCost a w (pd i u) A :=
  ((h.drop_pd hw hu i).htWeaken (fun _ hk => by unfold dropW; ugrow [hk])).htToYt

lemma dirsY (h : HCost (1/2) w u A) (hw : Moderate w)
    (hu : TR 2 u) (p : WTerm) :
    YCost a (dropW w) (pds p.dirs u) A := by
  have g := h.drop_pd hw (hu.lower (by decide)) p.2.1
  unfold WTerm.dirs
  split
  · exact g.pdY hw.drop (hu.pd _ le_rfl) p.1
  · exact g.toY

end HCost

lemma XCost.paint (h : XCost a w u A) (ha : Macro a) (hb : Macro b) (hw : Moderate w)
    (hc : MacField c) (hab : Agree a b c) :
    XCost b w (c • u) A := by
  refine mk ((hc.tr 2).smul h.tr) (h.h.paint hw hc) ?_
  exact cut_wave yt_ok (fun _ _ d p => YCost.paint p hb hw d .refl)
    hb.toMacField hc hab.symm h.tr h.h.toY
    (h.h.pdY hw (h.tr.lower (by decide))) (h.y.paint ha hw hc hab)

lemma XCost.pd (h : XCost a w u A) (ha : Macro a) (hw : Moderate w)
    (hu : TR 3 u) (i : Fin 4) :
    XCost a (dropW w) (pd i u) A := by
  refine mk (hu.pd i le_rfl) (h.h.drop_pd hw (hu.lower (by decide)) i) ?_
  have r : TR 1 (wave a u) := ((ha.tr 2).and hu).mono fun g => Reg.wave g.1 g.2
  suffices g : _ by
    apply GBound.congr g
    filter_upwards [ha.cd 2, hu.d] with _ p q
    exact (wave_pd p q i).symm
  exact yt_ok.sub (yt_pd le_rfl ha hw h.y r i)
    (yt_ok.sum fun t _ => (h.h.dirsY hw h.tr t).paint ha hw.drop ((ha.coef t).pd i) .refl)

variable [FiniteDimensional ℝ E]

lemma HCost.x (h : HCost 1 w u A) (ha : Macro a) (hw : Moderate w) (hu : TR 2 u) :
    XCost a w u A :=
  XCost.synth ha hw hu fun _ d =>
    (XB.crude ha (dyad_onb (dy_one d) u) (h.piece hw (dy_one d))).trans
      (by ugrow [dy_one d])

lemma YCost.h (h : YCost a w u A) (ha : Macro a) (hw : Moderate w) :
    HCost (-1) w u A := by
  apply HCost.mk hw h.tr
  intro k d
  have hk := dy_one d
  apply (dyad_ann hk).l2_test h.tr
  intro z hz sz
  obtain ⟨_,hc,p⟩ := hz.band
  exact (h.wide ha hw hc (crude_atom ha.toMacField hk hc p sz)).trans
    (by ugrow [hk])

/-! ## Dilation -/

section

variable (n : ℕ) [NeZero n]

omit [KernelAPI] [Zoom] in
lemma width_up : 1 ≤ (n:ℝ)*4 := by
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    (by norm_num)

lemma YCost.up (h : YCost a w u A) (ha : Macro a) (hw : Moderate w) :
    YCost (Up n a) w (Up n u) A := by
  apply mk (h.tr.up n)
  intro k m z hz
  have b := AtomBd.ofAtom hz
  have p := (b.onb (by norm_num)).base
  exact norm_congr ((p.and h.tr).mono fun q => test_Up n q.1 q.2)
    ((h.wide ha hw (width_up n) (b.down n ha.toMacField)).trans (by ugrow []))

lemma YCost.down (h : YCost (Up n a) w u A) (ha : Macro a) (hw : Moderate w) :
    YCost a w (Down n u) A := by
  apply mk (h.tr.down n)
  intro k m z hz
  have b := AtomBd.ofAtom hz
  have p := (b.onb (by norm_num)).base
  exact norm_congr ((p.and h.tr).mono fun q => test_Down n q.1 q.2)
    ((h.wide (ha.up n) hw (width_up n) (b.up n ha.toMacField)).trans (by ugrow []))

lemma XCost.up (h : XCost a w u A) (ha : Macro a) (hw : Moderate w) :
    XCost (Up n a) w (Up n u) A := by
  refine mk (h.tr.up n) (h.h.y0.up n Macro.zero (hw.ramp _)) ?_
  exact ((yt_ok.smul (.refl ((n:ℝ)^2)) (h.y.up n ha hw)).trans (by ugrow [])).congr
    (((ha.tr 1).and h.tr).mono fun q => (wave_Up n q.1 q.2).symm)

lemma XCost.down (h : XCost (Up n a) w u A) (ha : Macro a) (hw : Moderate w) :
    XCost a w (Down n u) A := by
  refine mk (h.tr.down n) (h.h.y0.down n (a:=0) Macro.zero (hw.ramp _)) ?_
  exact ((yt_ok.smul (.refl ((n:ℝ)^2)⁻¹) (h.y.down n ha hw)).trans (by ugrow [])).congr
    (((ha.tr 1).and h.tr).mono fun q => (wave_Down n q.1 q.2).symm)

end

/-! ## Frequency stops -/

/-- Low (false) or complementary high (true). -/
def stop (high : Bool) (L : ℝ) (u : V 4 → E) :=
  match high with
  | false => low L u
  | true => u - low L u

def side (high : Bool) (L k : ℝ) :=
  match high with
  | false => k ≤ L
  | true => L ≤ k

/-- Weight comparison on the frequencies retained. -/
def StepOK (B : Budget) (high : Bool) (L : Hy ℝ) (w v : Hy (ℝ → ℝ)) (D : Hy ℝ) :=
  ∀ k : Hy ℝ, Ev (1 ≤ k) → Ev (side high L k) → v k ≲[B] D * w k

variable {high : Bool} {L : Hy ℝ}

omit [KernelAPI] [Zoom] in
lemma TR.stop {n : ℕ∞ω} (hu : TR n u) (hn : n ≤ ∞)
    (high : Bool) (hl : Ev (1 ≤ L)) :
    TR n (stop high L u) := by
  have b := ((low_scaled hl).reg u).lower hn
  cases high
  · exact b
  · exact hu.sub b

omit [KernelAPI] [Zoom] in
lemma OnBand.stop (hu : OnBand k u) (high : Bool) (hl : Ev (1 ≤ L)) :
    OnBand k (stop high L u) := by
  obtain ⟨_,hC,b⟩ := hu.band
  have p := (low_scaled hl).keep b
  cases high
  · exact onb hu.one hC p
  · exact onb hu.one hC ((b.and p).mono fun g => g.1.sub g.2)

omit [KernelAPI] in
lemma StepOK.sub (h : StepOK B high L w v D) :
    ∃ C : Hy ℝ, C ≲[B] D ∧ StepOK subp high L w v C := by
  obtain ⟨c,p,_,g⟩ := GRel.uniform (R:=B.Bound) (fun k => 1 ≤ k ∧ side high L k)
    v (fun k => D*w k) (fun k m => h k (m.mono And.left) (m.mono And.right))
  refine ⟨c*D, by ugrow [p], fun k hk s => ?_⟩
  have e : Ev (|v k| ≤ c * |D*w k|) := by
    filter_upwards [g,hk,s] with _ f a b using f k ⟨a,b⟩
  ugrow [e]

lemma StepOK.active (h : StepOK subp high L w v D) (hw : Moderate w) (hv : Moderate v)
    (hl : Ev (1 ≤ L)) (hu : OnBand k u) :
    v k ≲[subp] D * w k ∨ Ev (stop high L u = 0) := by
  have hk := hu.one
  by_cases e : k ≐ L
  · have b := h L hl (by cases high <;> exact .of_forall le_rfl)
    left
    ugrow [b, hw.comp hk hl e, hv.comp hk hl e]
  rcases show k ≺ L ∨ L ≺ k by ugrow [e] with p|p
  · cases high
    · exact .inl (h k hk (by simp only [side]; ugrow [p,hk,hl]))
    · exact .inr ((low_keeps hl hu p).mono fun g => sub_eq_zero.mpr g.symm)
  · cases high
    · exact .inr (low_zero hl hu p)
    · exact .inl (h k hk (by simp only [side]; ugrow [p,hk,hl]))

omit [Zoom] in
lemma stop_dyad (high : Bool) (hl : Ev (1 ≤ L)) (hk : Ev (1 ≤ k)) (u : Fld(E)) :
    Ev (dyad k (stop high L u) = stop high L (dyad k u)) := by
  filter_upwards [(low_scaled hl).fin, (dyad_ann hk).fin] with _ p q
  have g : dyad k (low L u) = low L (dyad k u) := q.commute p _
  cases high
  · exact g
  · simp only [stop, map_sub, g]

omit [Zoom] [KernelAPI] [FiniteDimensional ℝ E] in
lemma sub_test {z y : V 4 → ℝ} {u : V 4 → E}
    (hz : Continuous z) (hy : Continuous y) (hu : Continuous u) :
    test (z-y) u = test z u - test y u := by
  simp only [test_def, Pi.sub_apply, sub_smul]
  exact integral_sub (tor_int (hz.smul hu)) (tor_int (hy.smul hu))

omit [Zoom] [KernelAPI] in
lemma test_stop (high : Bool) (hl : Ev (1 ≤ L)) (hz : TR 0 z) (hu : TR 0 u) :
    Ev (test z (stop high L u) = test (stop high L z) u) := by
  filter_upwards [hz,hu,(low_scaled hl).fin] with _ p q g
  have b : test z (low L u) = test (low L z) u := g.adj (low_sa L) p q
  cases high
  · exact b
  · simp only [stop]
    rw [test_sub p.c q.c, sub_test p.c _ q.c, b]
    · exact (g.reg _).c
    · exact (g.reg _).c

/-- A stop always costs one in Y. -/
lemma YCost.low_op (h : YCost a w u A) (ha : Macro a) (hw : Moderate w) (hl : Ev (1 ≤ L)) :
    YCost a w (low L u) A := by
  have g := low_scaled hl
  apply mk (g.reg _).base
  intro k m z hz
  have atz := AtomBd.ofAtom hz
  have p := atz.onb (by norm_num)
  apply norm_congr (g.adj (.of_forall (low_sa L)) p.base h.tr)
  by_cases e : L ≺ k
  · have eq : Ev (test (low L z) u = 0) := by
      filter_upwards [low_zero hl p e] with _ b
      rw [b, test_def]; simp
    exact norm_congr eq (by simp only [norm_zero]; ugrow [])
  exact (h.tests hw (atz.scale_op (by norm_num) ha g (by ugrow [e]))).trans (by ugrow [])

lemma YCost.step (h : YCost a w u A) (ha : Macro a) (hw : Moderate w) (hv : Moderate v)
    (hl : Ev (1 ≤ L)) (s : StepOK subp high L w v D) :
    YCost a v (stop high L u) (D*A) := by
  have l := h.low_op ha hw hl
  have t : YCost a w (stop high L u) A := by
    cases high
    · exact l
    · exact yt_ok.sub h l
  apply mk t.tr
  intro k m z hz
  have p := (AtomBd.ofAtom hz).onb (by norm_num)
  rcases s.active hw hv hl p with e|e
  · exact (t.unit hw hz).trans (by ugrow [e,hv.pos p.one])
  · have eq : Ev (test z (stop high L u) = 0) := by
      filter_upwards [test_stop high hl p.base h.tr,e] with _ a b
      rw [a,b,test_def]; simp
    exact norm_congr eq (by simp only [norm_zero]; ugrow [])

lemma XB.step (h : XB a k u (A / w k)) (ha : Macro a) (hw : Moderate w) (hv : Moderate v)
    (hl : Ev (1 ≤ L)) (s : StepOK subp high L w v D) :
    XB a k (stop high L u) (D*A / v k) := by
  apply XCost.xb1 _ (h.onb.stop high hl)
  rcases s.active hw hv hl h.onb with e|e
  swap
  · exact (xt_ok.zero).congr (e.mono Eq.symm)
  have lo : XCost a 1 (low L u) (A / w k) := by
    by_cases p : L ≺ k
    · exact (xt_ok.zero).congr ((low_zero hl h.onb p).mono Eq.symm)
    exact (h.scale_op ha (low_scaled hl) (.of_forall (low_sa L)) (by ugrow [p])).one ha
  have p : A / w k ≲[subp] D*A / v k := by ugrow [e,hv.pos h.onb.one]
  cases high
  · exact lo.trans p
  · exact (xt_ok.sub (h.one ha) lo).trans p

lemma XCost.step (h : XCost a w u A) (ha : Macro a) (hw : Moderate w) (hv : Moderate v)
    (hl : Ev (1 ≤ L)) (s : StepOK subp high L w v D) :
    XCost a v (stop high L u) (D*A) := by
  apply synth ha hv (h.tr.stop (by decide) high hl)
  intro k dk
  have hk := dy_one dk
  apply XCost.xb1 _ (dyad_onb hk _)
  exact (((h.piece ha hw hk).step ha hw hv hl s).one ha).congr
    ((stop_dyad high hl hk u).mono Eq.symm)

/-! ## Unified for the cylinder application -/

inductive Mode where
  | src   -- Y
  | sol -- X

def TG (M : Mode) (a : Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  match M with
  | .src => Yt a w
  | .sol => Xt a w

abbrev TC (B : Budget) (M : Mode) (a : Hy Coeff) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (A : Hy ℝ) :=
  u ≲g[B, TG M a w] A

variable {M : Mode}

section
omit [Zoom] [KernelAPI] [FiniteDimensional ℝ E]

lemma tg_valid {a : Coeff} {w : ℝ → ℝ} : (TG (E:=E) M a w).Valid := by
  cases M
  · exact yt_valid
  · exact xt_valid

lemma tg_ok : EvValid (TG (E:=E) M a w) := .of_forall tg_valid

lemma TC.base (h : TC B M a w u A) : TR 0 u := by
  cases M with
  | src => exact tr_of_y h
  | sol =>
    have p := (xt_iff.mp h).1
    exact tr_of_y (a:=0) (w:=ramp _ w) p

end

def Mode.pdNeed : Mode → ℕ∞ω
  | .src => 1
  | .sol => 3

namespace TC

omit [FiniteDimensional ℝ E] in
lemma pd (h : TC B M a w u A) (hb : subp ≤ B) (ha : Macro a) (hw : Moderate w)
    (hc : Ev (ContDiff ℝ M.pdNeed u)) (i : Fin 4) :
    TC B M a (dropW w) (pd i u) A := by
  have tr := TR.mk h.base.p hc
  cases M with
  | src => exact yt_pd hb ha hw h tr i
  | sol => exact h.via_same hb fun _ p => XCost.pd p ha hw tr i

omit [FiniteDimensional ℝ E] in
lemma paint (h : TC B M a w u A) (hb : subp ≤ B) (ha : Macro a) (hb' : Macro b)
    (hw : Moderate w) (hc : MacField c) (hab : Agree a b c) :
    TC B M b w (c • u) A := by
  apply h.via_same hb
  cases M with
  | src => exact fun _ p => YCost.paint p ha hw hc hab
  | sol => exact fun _ p => XCost.paint p ha hb' hw hc hab

lemma step (h : TC B M a w u A) (hb : subp ≤ B) (ha : Macro a)
    (hw : Moderate w) (hv : Moderate v) (hl : Ev (1 ≤ L)) (s : StepOK B high L w v D) :
    TC B M a v (stop high L u) (D*A) := by
  obtain ⟨C,p,t⟩ := s.sub
  have g : TC B M a v (stop high L u) (C*A) := by
    apply h.via hb
    cases M with
    | src => exact fun _ q => (YCost.step q ha hw hv hl t).trans (by ugrow [])
    | sol => exact fun _ q => (XCost.step q ha hw hv hl t).trans (by ugrow [])
  exact g.trans (by ugrow [p])

lemma up (n : ℕ) [NeZero n] (h : TC B M a w u A) (hb : subp ≤ B)
    (ha : Macro a) (hw : Moderate w) :
    TC B M (Up n a) w (Up n u) A := by
  apply h.via_same hb
  cases M with
  | src => exact fun _ p => YCost.up n p ha hw
  | sol => exact fun _ p => XCost.up n p ha hw

lemma down (n : ℕ) [NeZero n] (h : TC B M (Up n a) w u A) (hb : subp ≤ B)
    (ha : Macro a) (hw : Moderate w) :
    TC B M a w (Down n u) A := by
  apply h.via_same hb
  cases M with
  | src => exact fun _ p => YCost.down n p ha hw
  | sol => exact fun _ p => XCost.down n p ha hw

variable [FiniteDimensional ℝ F]

omit [Zoom] [KernelAPI] in
lemma clm (h : TC B M a w u A) (L : E →L[ℝ] F) :
    TC B M a w (L ∘ u) A := by
  cases M with
  | src => exact GBound.ytClm h L
  | sol => exact GBound.xtClm h L

omit [Zoom] [KernelAPI] in
lemma apply_sum (L : V 4 → E →L[ℝ] F) (u : V 4 → E) :
    (fun x => L x (u x)) =
      ∑ i : Dim (E →L[ℝ] F), (coord i ∘ L) • (dir i 1 ∘ u) := by
  funext x
  conv_lhs => rw [← reassemble (L x), sum_apply]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = coord i (L x) • dir i 1 (u x)
  rw [← smul_apply, ← map_smul]
  simp

lemma mac (h : TC B M a w u A) (hb : subp ≤ B)
    (ha : Macro a) (hw : Moderate w) {L : Fld(E →L[ℝ] F)} (hL : MacField L) :
    TC B M a w (fun x => L x (u x)) A := by
  exact (tg_ok.sum (fun _ _ => (h.clm _).paint hb ha ha hw (hL.clm _) .refl)).congr
    (.of_forall (apply_sum L u).symm)

end TC

/-! ## Pairing -/

namespace Pair

variable {f : Fld(F)}

section
omit [Zoom] [KernelAPI]

omit [FiniteDimensional ℝ E] in
lemma spot_pair (L : E →L[ℝ] F →L[ℝ] G) (u : V 4 → E) (f : V 4 → F) (j : ℤ) :
    cInt (spotSq (n:=4) j • (fun x => L (u x) (f x))) =
      ∫ x, L (spot j u x) (spot j f x) ∂tvol := by
  have hp := (tPer_spot j u).map₂ (tPer_spot j f) (fun x y => L x y)
  rw [pair_spotSq,cInt_pair_putSpot, ← hp.integral_ball 0]
  symm
  trans ∫ y in Metric.ball (0 : V 4) (1/2), L (spotIn y • u (dy j y)) (spot j f y)
  · apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have e := look_eq j spotIn u (mem_ball_zero_iff.mp hx)
    exact congrArg (fun y => L y (spot j f x)) e
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : spotIn x = 0 := by_contra fun hn =>
      hx (mem_ball_zero_iff.mpr ((mask_spotIn.short hn).trans_lt (by norm_num)))
    simp [this]

omit [FiniteDimensional ℝ E] in
lemma sum_cost {p : Hy ℕ} {m : Hy (ℤ → ℝ)}
    (h : ∀ j : Hy ℤ, m j ≲[B] A) :
    ∑ j ∈ Finset.Ico (0 : ℤ) p, m j ≲[B] p*A := by
  obtain ⟨C,q,_,g⟩ := GRel.uniform (R:=B.Bound) (fun _ => True) m (fun _ => A)
    (fun j _ => h j)
  have t : Ev (|∑ j ∈ Finset.Ico (0 : ℤ) p, m j| ≤ p*(C*|A|)) := by
    filter_upwards [g] with _ t
    exact (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum (fun j _ => t j trivial)).trans_eq (by simp))
  ugrow [q,t]

lemma scalarize [FiniteDimensional ℝ F] (L : E →L[ℝ] F →L[ℝ] ℝ)
    (hu : TR 0 u) (hf : TR 0 f) (h : ∀ T : E →L[ℝ] ℝ, ‖test (T ∘ u) f‖ ≲[B] A) :
    ‖∫ x, L (u x) (f x) ∂tvol‖ ≲[B] A := by
  let K := fun i : Dim E => L (dir i 1)
  have eq : Ev ((∫ x, L (u x) (f x) ∂tvol) = ∑ i : Dim E, K i (test (coord i ∘ u) f)) := by
    filter_upwards [hu.c, hf.c] with _ p q
    trans ∫ x, (∑ i : Dim E, coord i (u x) • K i (f x)) ∂tvol
    · apply integral_congr_ae; filter_upwards with x
      conv_lhs => rw [← reassemble (u x), map_sum, sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold K; rw [← smul_apply, ← map_smul, ← map_smul]
      simp
    · rw [integral_finsetSum]
      · exact Finset.sum_congr rfl (fun i _ => by
          rw [← test_clm ((coord i).continuous.comp p) q, test_def]; rfl)
      · exact fun i _ => tor_int (((coord i).continuous.comp p).smul ((K i).continuous.comp q))
  exact norm_congr eq (norm_sum (fun i _ => (norm_clm_small (K i) _).trans (h _)))

end

variable [Depth] [Early] [Slow]

omit [KernelAPI] in
lemma fee (hb : subp ≤ B) (hd : DualWeight B w v) (hk : Ev (1 ≤ k)) :
    logFee k ^ 3 ≲[B] w k * v k := by
  obtain ⟨e,he,g⟩ := hd
  have p := logFee_tau hk (div_pos he (show (0 : ℝ) < 3 by norm_num))
  refine Budget.Bound.trans ?_ (g k hk)
  unfold tw tau at *
  ugrow [p,hb,hk,r_pos]

lemma dual (hb : subp ≤ B) (hd : DualWeight B w v)
    (ha : Macro a) (hw : Moderate w) (hv : Moderate v)
    (hz : TR 0 z)
    (h : ∀ k : Hy ℝ, Ev (Dyadic k) → XB a k (dyad k z) (A / w k))
    (g : YCost a v f D) :
    ‖test z f‖ ≲[B] A*D := by
  have adm := g.tr.c.mono Admits.left
  obtain ⟨k,dk,p,_⟩ := hz.select_near adm (.of_forall le_rfl) zero_lt_one
  have hk := dy_one dk
  obtain ⟨m,y,hy,q⟩ := ((h k dk).one ha).select ha hk (dyad_ann hk).width
    ((dyad_ann hk).band z) (adm.mono Admits.weak)
  ugrow [p,q,g.wide_unit ha hv (by norm_num) hy,fee hb hd hk,hb,hw.pos hk,hv.pos hk]

variable [FiniteDimensional ℝ F]
variable (L : E →L[ℝ] F →L[ℝ] ℝ)

lemma xy (hb : subp ≤ B) (hd : DualWeight B w v)
    (ha : Macro a) (hw : Moderate w) (hv : Moderate v)
    (h : u ≲g[B, Xt a w] A) (g : f ≲g[B, Yt a v] D) :
    ‖∫ x, L (u x) (f x) ∂tvol‖ ≲[B] A*D := by
  obtain ⟨_,c,h⟩ := h.spend subp
  obtain ⟨_,d,g⟩ := g.spend subp
  apply scalarize L (XCost.tr h).base (YCost.tr g)
  intro T
  have t := h.xtClm T
  exact (dual hb hd ha hw hv (XCost.tr t).base
    (fun _ dk => XCost.piece t ha hw (dy_one dk)) g).trans (by ugrow [c,d])

lemma hh (hb : subp ≤ B) (hd : DualWeight B w v)
    (hw : Moderate w) (hv : Moderate v)
    (h : u ≲g[B, Ht t w] A) (g : f ≲g[B, Ht (-t) v] D) :
    ‖∫ x, L (u x) (f x) ∂tvol‖ ≲[B] A*D := by
  have hd' : DualWeight B (ramp (t-1/2) w) (ramp (-t+1/2) v) := by
    obtain ⟨e,p,q⟩ := hd
    refine ⟨e,p,fun k hk => (q k hk).trans ?_⟩
    unfold ramp
    ugrow [hk]
  obtain ⟨c,p,h⟩ := h.spend subp
  obtain ⟨d,q,g⟩ := g.spend subp
  apply scalarize L (HCost.tr h) (HCost.tr g)
  intro T
  have b : HCost t w (T ∘ u) (c*A) := h.htClm T
  refine (dual (A:=c*A) hb hd' Macro.zero (hw.ramp _) (hv.ramp _) b.tr ?_ g).trans
    (by ugrow [p,q])
  intro k dk
  have hk := dy_one dk
  refine ⟨dyad_onb hk _,(b.piece hw hk).trans ?_,?_⟩
  · unfold ramp; ugrow [hk]
  · intro _ _ _ _ _
    simp only [zero_wave, test_zero, norm_zero]
    ugrow []

omit [Zoom] [KernelAPI] [Depth] [Early] [Slow] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] in
lemma to_cyl (p : Hy ℕ) (h : ∀ j : Hy ℤ,
    ‖∫ x, L (spot j u x) (spot j f x) ∂tvol‖ ≲[B] A*D) :
    pInt p (fun x => L (u x) (f x)) ≲[B] p*A*D := by
  simp only [pInt_def, spot_pair]
  rw [show (fun [UIdx] => (p : ℝ)*A*D) = (fun [UIdx] => (p : ℝ)*(A*D)) by
    funext; rw [mul_assoc]]
  apply sum_cost
  intro j
  ugrow [h j]

end Pair

lemma pairKit [Depth] [Early] [Slow] (hb : subp ≤ B) : PairKit B E where
  xy hg hw hv := by
    intro _ _ _ _ _ _ _ _ h g hd L p
    exact Pair.to_cyl L p fun j => Pair.xy L hb hd (hg.macroInv j) hw hv (h.xSpot j) (g.ySpot j)
  hh hw hv := by
    intro _ _ _ _ _ _ _ _ h g hd L p
    exact Pair.to_cyl L p fun j => Pair.hh L hb hd hw hv (h.hSpot j) (g.hSpot j)

/-! ## Scaled criteria -/

section
open scoped Ultra.Auction
omit [FiniteDimensional ℝ E]

lemma TP.highK (hb : subp ≤ B) (ha : Macro a) (hk : Ev (4 < k))
    {n : ℕ} (hu : TR n u)
    (h : ∀ l : List (Fin 4), l.length = n → TP B a k m (pds l u) A) :
    TP B a k m u (A/k^n) := by
  induction n generalizing u with
  | zero => simpa using h [] rfl
  | succ n ih =>
    have g (i : Fin 4) : TP B a k m (SmoothBranching.pd i u) (A/k^n) := by
      refine ih (hu.pd _ (by simp)) (fun l e => ?_)
      simpa only [pds_append] using! h (l ++ [i]) (by simp [e])
    exact (TP.raise hb ha hk (hu.lower (by simp)) g).trans (by simp only [pow_succ]; ugrow [])

omit [KernelAPI] in
lemma TP.l2 (hb : subp ≤ B) (h : u ≲g[B,L2 tvol] A) :
    TP B a k m u (A/√(k*m)) :=
  fun _ hz =>
    (test_bound ((AtomBd.ofAtom hz).size.mono hb) h).trans (by ugrow [])

variable [Early] [Depth] [Slow] {n : ℕ}

omit [KernelAPI] [Slow] in
lemma tw_small (hk : Ev (1 ≤ k)) (p : r*k ≲ 1) (x : ℝ) :
    tw r x k ≐ 1 := by
  unfold tw tau
  aprice [p,hk,r_pos]

lemma TP.scaled (hb : subp ≤ B) (ha : Macro a) (hk : Ev (1 ≤ k)) (hu : TR n u)
    (h : ∀ l : List (Fin 4), l.length ≤ n → TP B a k m (pds l u) (A/r^l.length)) :
    TP B a k m u (A / tw r n k) := by
  by_cases e : r*k ≲ 1
  · simpa using (h [] (by simp)).trans (D:= A / tw r n k) (by
      simp; ugrow [tw_small hk e (n:ℝ)])
  · have p : Ev (4 < k) := by ugrow [hk,r_pos,r_lt,e]
    have g := TP.highK (A:=A/r^n) hb ha p hu
      (fun l he => (h l he.le).trans (by rw [he]))
    refine g.trans ?_
    have q : tw r n k ≐ r^n * k^n := by
      unfold tw tau
      aprice [hk,e,r_pos]
    ugrow [q,hk,r_pos]

/-- Criterion in terms of derivatives; used with absolute integral envelopes. -/
lemma yt_scaled (hb : subp ≤ B) (ha : Macro a) (hu : TR n u)
    (h : ∀ k m : Hy ℝ, ∀ l : List (Fin 4), l.length ≤ n →
      TP B a k m (pds l u) (A/r^l.length)) :
    u ≲g[B, Yt a (tw r n)] A :=
  y_of_tp hu.base fun _ _ hk => TP.scaled hb ha hk hu (h _ _)

def ScaledL2 (B : Budget) (n : ℕ) (u : Fld(E)) (A : Hy ℝ) :=
  ∀ l : List (Fin 4), l.length ≤ n → pds l u ≲g[B, L2 tvol] A/r^l.length

omit [KernelAPI] [Early] [Slow] in
lemma ScaledL2.size (h : ScaledL2 B n u A) :
    u ≲g[B, L2 tvol] A := by simpa using h [] (by simp)

lemma ScaledL2.test (h : ScaledL2 B n u A)
    (hb : subp ≤ B) (ha : Macro a) (hu : TR n u)
    (hz : Ev (Atom a 4 k m z)) :
    ‖Spaces.test z u‖ ≲[B] A / √(k*m) / tw r n k :=
  TP.scaled hb ha (hz.mono Atom.k1) hu
    (fun l hl => (TP.l2 hb (h l hl)).trans (by ugrow [])) z hz

lemma ScaledL2.half (h : ScaledL2 B (n+1) u A)
    (hb : subp ≤ B) (hu : TR (n+1 : ℕ) u) :
    u ≲g[B, Ht (1/2) (tw r n)] A / √r := by
  apply y_of_tp (a:=0) (w:=ramp (1/2+1/2) (tw r n)) hu.base
  intro k m hk z hz
  have eq : tw r ↑(n+1 : ℕ) k ≐ tw r n k * (1+r*k) := by
    unfold tw tau
    simp only [Real.rpow_natCast, pow_succ]
    ugrow []
  apply (h.test hb Macro.zero hu hz).trans
  unfold ramp
  ugrow [eq,hk,r_pos,hz.mono Atom.m1]

lemma xt_focus (hb : subp ≤ B) (ha : Macro a) (hu : TR (n+2 : ℕ) u)
    (h : ScaledL2 B (n+1) u A) {f : Fld(E)} (hf : TR n f)
    (g : ScaledL2 B n f (A/r)) (p : wave a u + f ≲g[B,Yt a (tw r n)] A / √r) :
    u ≲g[B, Xt a (tw r n)] A / √r := by
  have u2 := hu.lower (show 2 ≤ (↑(n+2 : ℕ) : ℕ∞ω) by simp)
  have wu : TR n (wave a u) := by
    filter_upwards [ha.tr (n+1),hu] with _ p q
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at p q
    exact Reg.wave p q
  refine xt_iff.mpr ⟨h.half hb (hu.lower (by exact_mod_cast Nat.le_succ _)),
    u2.d, y_of_tp wu.base ?_⟩
  intro k m hk z hz
  have hm := hz.mono Atom.m1
  by_cases e : r*(k*m) ≲ 1
  · have p := AtomBd.ofAtom hz
    apply norm_congr (ha.test_wave_ev (p.onb (by norm_num)).two u2)
    exact (test_bound (p.waveSize.mono hb) h.size).trans (by
      ugrow [hk,hm,r_pos,e,tw_small hk (by ugrow [e,hm]) ↑n])
  · have q := y_tp p (Moderate.tw (r_pos.mono le_of_lt) _) k m z hz
    have t := g.test hb ha hf hz
    have v : Ev (‖test z (wave a u)‖ ≤ ‖test z (wave a u + f)‖ + ‖test z f‖) := by
      filter_upwards [hz,wu.c,hf.c] with _ z' a' b'
      rw [test_add z'.band.smooth.continuous a' b']
      simpa using norm_sub_le (test z (wave a u)+test z f) (test z f)
    ugrow [v,q,t,e,hk,hm,r_pos]

end

end

open _root_.Filter Topology

section

/-! ## Local dilations -/

lemma wrap_reg {η : V 4 → ℝ} (hη : Mask η) : Reg 0 (wrapFun η) :=
  ⟨tPer_wrapFun _, (hη.short.contDiff_wrap hη.smooth).of_le bot_le⟩

lemma cut_up (n : ℕ) {u : V 4 → E} (hu : TPer u) (η : V 4 → ℝ) :
    cutScale n η u = wrapFun η • Up n u := by
  ext x
  rw [cutScale_apply]
  exact congrArg (η (wrap x) • ·) (tPer_wrap (per_Up n hu) x)

variable {η θ : V 4 → ℝ} {d : ℝ}

lemma cut_down [DilationAPI] [FiniteDimensional ℝ E] (h : Portal d η)
    (n : ℕ) [NeZero n] (hn : d⁻¹ = n)
    {u : V 4 → E} (hu : Reg 0 u) :
    cutScale d η u = (d^4)⁻¹ • Down n (wrapFun (revMask d η) • u) := by
  have hv := (wrap_reg h.rev.mask).smul hu
  refine test_ext ⟨tPer_cutScale _ _ _,h.mask.contDiff_cutScale bot_le d hu.d⟩
    ((hv.down n).scale _) ?_
  intro z hz
  rw [test_smul, test_Down n hz hv, test_slide,
    ← cut_up n hz.p, ← hn, test_def, test_def]
  exact h.dilatePair (ContinuousLinearMap.lsmul ℝ ℝ).flip hu.p hz.p hu.c hz.c

def Matches (d : ℝ) (η : V 4 → ℝ) (a b : Hy Coeff) :=
  Ev (∀ x, η x ≠ 0 → a (d • x) = b x)

variable {a b : Hy Coeff}

lemma Matches.rev (h : Matches d η a b) (hd : d ≠ 0) :
    Matches d⁻¹ (revMask d η) b a := by
  exact Ev.mono h fun p x hx => by rw [← p _ hx, smul_inv_smul₀ hd]

lemma Matches.agree (n : ℕ) (h : Matches n η a b)
    (ha : Ev (TPer a)) (hb : Ev (TPer b)) :
    Agree (Up n a) b (wrapFun η) := by
  filter_upwards [h, ha, hb] with i h s t x hx
  rw [← tPer_wrap (per_Up n s), ← tPer_wrap t]
  exact h _ hx

lemma pow_nat_alt (t : ℤ) :
    ∃ n : ℕ, n ≠ 0 ∧ ((2:ℝ)^t = n ∨ ((2:ℝ)^t)⁻¹ = n) := by
  cases t with
  | ofNat n => exact ⟨2^n, by positivity, .inl (by simp)⟩
  | negSucc n => exact ⟨2^(n+1), by positivity, .inr (by simp)⟩

variable [Zoom] {B : Budget} {M : Mode} {u : Fld(E)}
  {w v : Hy (ℝ → ℝ)} {A D : Hy ℝ}

lemma wrapped (h : Mask η) : MacField (wrapFun η) := .wrapped h.short h.smooth

lemma TC.cut [KernelAPI] [DilationAPI] [FiniteDimensional ℝ E]
    (h : TC B M a w u A) (hb : subp ≤ B)
    (ha : Macro a) (hb' : Macro b) (hw : Moderate w)
    (hp : Portal d η) (hd : ∃ t : ℤ, d = 2^t) (g : Matches d η a b) :
    TC B M b w (cutScale d η u) A := by
  obtain ⟨t,e⟩ := hd
  have p := pow_nat_alt t
  rw [← e] at p
  obtain ⟨n,hn,p⟩ := p
  have : NeZero n := ⟨hn⟩
  rcases p with rfl|e'
  · exact ((h.up n hb ha hw).paint hb (ha.up n) hb' hw (wrapped hp.mask)
      (g.agree n ha.per hb'.per)).congr (h.base.p.mono fun l => (cut_up n l η).symm)
  · have q := g.rev hp.pos.ne'
    rw [e'] at q
    have f := (h.paint hb ha (hb'.up n) hw (wrapped hp.rev.mask)
      (q.agree n hb'.per ha.per).symm).down n hb hb' hw
    have k : (d^4)⁻¹ ≲[B] 1 := by ugrow []
    exact ((tg_ok.smul k f).trans (by ugrow [])).congr (h.base.mono fun l => (cut_down hp n e' l).symm)

/-! ## Atlases -/

structure Atlas (τ : Hy (ℤ → Coeff)) where
  mac : ∀ i : Hy ℤ, Macro (τ i)
  compatible : Ev (∀ (i j : ℤ) (x : V 4), x ∈ ringSet → dy (-j) x ∈ ringSet →
    τ (j+i) (dy (-j) x) = τ i x)

lemma Atlas.zero : Atlas 0 := ⟨fun _ => Macro.zero, .of_forall (fun _ _ _ _ _ => rfl)⟩

lemma GoodMetric.atlas [Early] {g : Hy Coeff} (h : GoodMetric g) : Atlas (torInv g) := by
  refine ⟨h.macroInv, .of_forall ?_⟩
  intro _ i j x hx hy
  rw [torInv_eq _ _ hy, torInv_eq _ _ hx, recenter_apply, recenter_apply, ← dy_add,
    show j+i+-j = i by omega]

abbrev Board (M : Mode) (τ : ℤ → Coeff) (w : ℝ → ℝ) : Gauge (V 4 → E) :=
  cyl fun j => TG M (τ j) w

variable {τ : Hy (ℤ → Coeff)}

abbrev Charge (B : Budget) (M : Mode) (τ : Hy (ℤ → Coeff)) (w : Hy (ℝ → ℝ)) (u : Fld(E)) (A : Hy ℝ) :=
  u ≲g[B, Board M τ w] A

omit [Zoom] in
lemma charge_iff : Charge B M τ w u A ↔ Ev (u 0 = 0) ∧
    ∀ j : Hy ℤ, TC B M (τ j) w (spot j u) A :=
  cyl_iff (.of_forall (fun _ => tg_valid))

omit [Zoom] in
lemma TestMask.ring (h : TestMask η) {x} (hx : η x ≠ 0) : x ∈ ringSet :=
  interior_subset (h.supp (subset_tsupport _ hx))

variable {U : Hy (ℤ → V 4 → E)}

omit [Zoom] in
lemma patch_only (h : Mask η) (j : ℤ) (v : V 4 → E) :
    patchSum η (Pi.single j v) = patch j η v := by
  rw [patchSum_of_support_subset h.annular (t:={j}), Finset.sum_singleton, Pi.single_eq_same]
  exact fun i p => Finset.mem_singleton.mpr (by
    by_contra ne
    exact p (by rw [Pi.single_eq_of_ne ne]))

namespace Atlas

variable [KernelAPI] [DilationAPI] [FiniteDimensional ℝ E]
  (ha : Atlas τ) (hb : subp ≤ B) (hw : Moderate w)
include ha hb hw

lemma transfer (hη : TestMask η) (hθ : TestMask θ) (i : Hy ℤ) (j : ℤ)
    (h : TC B M (τ (j+i)) w u A) :
    TC B M (τ i) w (look 0 η (patch j θ u)) A := by
  simp only [look_patch, zero_sub]
  refine h.cut hb (ha.mac _) (ha.mac _) hw
    (portal_mul (by positivity) hη.toMask hθ.toMask) ⟨-j,rfl⟩ ?_
  exact ha.compatible.mono fun p x hx => p i j x (hη.ring (left_ne_zero_of_mul hx))
    (hθ.ring (right_ne_zero_of_mul hx))

lemma transfer_all (hη : TestMask η) (hθ : TestMask θ)
    (h : ∀ j : Hy ℤ, TC B M (τ j) w (U j) A) (i : Hy ℤ) :
    TC B M (τ i) w (look i η (patchSum θ U)) A := by
  obtain ⟨t,e⟩ := lookPatch_overlap (E:=E) hη.annular hθ.annular
  simp only [e]
  exact tg_ok.sum (fun j _ => ha.transfer hb hw hη hθ i j (h _))

lemma view (h : Charge B M τ w u A) (hη : TestMask η) (i : Hy ℤ) :
    TC B M (τ i) w (look i η u) A := by
  obtain ⟨e,p⟩ := charge_iff.mp h
  exact (ha.transfer_all hb hw hη .spot_out p i).congr
    (e.mono fun f => congrArg _ (putSpots_spot f))

lemma synth (hη : TestMask η)
    (h : ∀ j : Hy ℤ, TC B M (τ j) w (U j) A) :
    Charge B M τ w (patchSum η U) A :=
  charge_iff.mpr ⟨.of_forall (patchSum_at_zero hη.annular _),
    ha.transfer_all hb hw .spot_in hη h⟩

lemma bridge : Bridge (E:=E) B (Board M τ w) (fun j => TG M (τ j) w) := by
  refine ⟨fun hη _ _ h => ha.view hb hw h hη, ?_, fun hη => ha.synth hb hw hη⟩
  intro η hη j u A h
  simp only [← patch_only hη.toMask]
  apply ha.synth hb hw hη
  intro i
  by_cases e : Ev (i = j)
  · obtain ⟨s,h,hs⟩ := h
    refine ⟨s, ?_,hs⟩
    filter_upwards [e,h] with _ e h
    rw [e, Pi.single_eq_same]
    exact h
  · exact tg_ok.zero.congr ((ev_not.mpr e).mono fun ne => by rw [Pi.single_eq_of_ne ne])

end Atlas

/-! ## Differential operators -/

omit [Zoom] in
lemma TC.drop (h : TC B M a w u A) : TC B M a (dropW w) u A := by
  have e (k : Hy ℝ) (hk : Ev (1 ≤ k)) : dropW w k ≲[B] w k := by
    unfold dropW; ugrow [hk]
  cases M
  · exact GBound.ytMono h e
  · exact GBound.xtMono h e

omit [Zoom] in
lemma look_apply_clm (j : ℤ) (e : ∀ᶠ x in 𝓝ˢ (tsupport η), θ x = 1)
    (L : V 4 → E →L[ℝ] F) (u : V 4 → E) :
    look j η (fun x => L x (u x)) = (fun x => look j θ L x (look j η u x)) := by
  ext x; rw [look_apply, look_apply, look_apply]
  by_cases h : η (wrap x) = 0
  · rw [h, zero_smul, zero_smul, map_zero]
  · have a : θ (wrap x) = 1 := subset_of_mem_nhdsSet e (subset_tsupport _ h)
    rw [a, one_smul, map_smul]

variable [KernelAPI] [FiniteDimensional ℝ E]

namespace Atlas

variable (ha : Atlas τ) (hb : subp ≤ B) (hw : Moderate w)
include ha hb hw

lemma apply_mac [FiniteDimensional ℝ F] (h : Charge B M τ w u A)
    {L : Fld(E →L[ℝ] F)} (hL : Mac L) :
    Charge B M τ w (fun x => L x (u x)) A := by
  obtain ⟨e,p⟩ := charge_iff.mp h
  refine charge_iff.mpr ⟨e.mono fun g => by rw [g,map_zero], fun j => ?_⟩
  obtain ⟨θ,hθ,f⟩ := TestMask.spot_in.enlarge
  exact ((p j).mac hb (ha.mac j) hw (hL.lookField hθ.toMask j)).congr
    (.of_forall (look_apply_clm j f L u).symm)

lemma diff [DilationAPI] (h : Charge B M τ w u A)
    (hc : Ev (IsCd M.pdNeed u)) (i : Fin 4) :
    Charge B M τ (dropW w) (rpd i u) A := by
  have lo : 1 ≤ M.pdNeed := by cases M <;> decide
  have hi : M.pdNeed ≤ ∞ := by cases M <;> decide
  refine charge_iff.mpr ⟨.of_forall (rpd_at_zero _ _), fun j => ?_⟩
  have g := TestMask.spot_in.mul_rad
  have q := (ha.view hb hw h g j).pd hb (ha.mac _) hw
    (hc.mono fun c => contDiff_look g.toMask hi _ c) i
  exact (tg_ok.sub q (ha.view hb hw h (g.pd i) j).drop).congr
    (hc.mono fun c => (look_rpd i mask_spotIn (c.of_le lo) j).symm)

end Atlas

omit [Zoom] [KernelAPI] in
lemma TestMask.div_rad (h : TestMask η) : TestMask (η / rad) := by
  rw [div_eq_mul_inv]
  exact h.mul_off fun x hx => (contDiffAt_rad hx).inv (rad_eq_zero.not.mpr hx)

section

variable [DilationAPI] (hb : subp ≤ B) (hw : Moderate w) {s : ℝ}
include hb hw

lemma bridge_h : Bridge (E:=E) B (H s w) (fun _ => Ht s w) :=
  Atlas.zero.bridge (M:=.src) hb (hw.ramp (s+1/2))

lemma raise_h (h : u ≲g[B, H s w] A) (hc : Ev (IsCd 1 u))
    (hd : ∀ i : Fin 4, rpd i u ≲g[B, H s w] A) :
    u ≲g[B, H (s+1) w] A := by
  obtain ⟨z,p⟩ := h_iff.mp h
  refine h_iff.mpr ⟨z,fun j => ht_raise hb hw ?_ (p j) ?_⟩
  · exact hc.mono fun g => ⟨tPer_spot _ _, g.contDiff_spot (by decide) _⟩
  · intro i
    have br := bridge_h (E:=E) (s:=s) hb hw
    exact (ht_ok.add (br.look (TestMask.spot_in.pd i) h j)
      (br.look TestMask.spot_in.div_rad (hd i) j)).congr
      (hc.mono fun g => (pd_look i mask_spotIn g j).symm)

lemma diff_h (h : u ≲g[B, H s w] A) (hc : Ev (IsCd 1 u)) (i : Fin 4) :
    rpd i u ≲g[B, H (s-1) w] A := by
  have q := Atlas.zero.diff (M:=.src) hb (hw.ramp (s+1/2)) h hc i
  obtain ⟨z,p⟩ := charge_iff.mp q
  refine h_iff.mpr ⟨z,fun j => GBound.ytMono (p j) fun k hk => ?_⟩
  unfold dropW ramp
  ugrow [hk]

end

/-! ## Smoothing -/

omit [KernelAPI] [Zoom] in
lemma low_smooth {L : ℝ} (hl : 1 ≤ L) (u : V 4 → E) :
    IsCd ∞ (cylLow L u) := by
  rw [cylLow_apply]
  apply isCd_putSpots le_rfl
  intro j
  rw [← mult_low]
  exact ((low_fin (lt_of_lt_of_le zero_lt_one hl)).reg _).d

variable [DilationAPI] (hb : subp ≤ B)
include hb

lemma Atlas.smooth (ha : Atlas τ) (hw : Moderate w) (hv : Moderate v) :
    SmoothPair (E:=E) B w v (Board M τ w) (Board M τ v) := by
  constructor
  · intro u A C L h hl g
    simp only [cylLow_apply]
    exact ha.synth hb hv .spot_out fun j =>
      ((charge_iff.mp h).2 j).step (high:=false) hb (ha.mac _) hw hv hl g
  · intro u A C L h hl g
    obtain ⟨e,p⟩ := charge_iff.mp h
    have q := ha.synth (U:=fun j => stop true L (spot j u)) hb hv .spot_out fun j =>
      (p j).step (high:=true) hb (ha.mac _) hw hv hl (fun k _ => g k)
    exact q.congr (e.mono fun f => (sub_cylLow L f).symm)

lemma smooth_h {s : ℝ} (hw : Moderate w) (hv : Moderate v) :
    SmoothPair (E:=E) B w v (H s w) (H s v) := by
  have p := Atlas.smooth (E:=E) (M:=.src) hb .zero (hw.ramp (s+1/2)) (hv.ramp (s+1/2))
  constructor
  · intro u A C L h hl g
    refine p.low h hl fun k hk kl => ?_
    unfold ramp; ugrow [g k hk kl]
  · intro u A C L h hl g
    refine p.high h hl fun k kl => ?_
    unfold ramp; ugrow [g k kl]

/-! ## Assembly -/

omit [DilationAPI] in
lemma ht_xt (ha : Macro a) (hw : Moderate w)
    (h : u ≲g[B, Ht 1 w] A) (hc : Ev (ContDiff ℝ 2 u)) :
    u ≲g[B, Xt a w] A :=
  h.via_same hb fun _ g => HCost.x g ha hw (.mk (tr_of_y h).p hc)

lemma localKit [Early] [Depth] : LocalKit B E where
  y_bridge hg hw := hg.atlas.bridge (M:=.src) hb hw
  x_bridge hg hw := hg.atlas.bridge (M:=.sol) hb hw
  h_bridge hw := bridge_h hb hw
  yt_mul ha hw _ _ h := TC.mac (M:=.src) h hb ha hw
  xt_mul ha hw _ _ h := TC.mac (M:=.sol) h hb ha hw
  y_mul hg hw _ _ h := hg.atlas.apply_mac (M:=.src) hb hw h
  x_mul hg hw _ _ h := hg.atlas.apply_mac (M:=.sol) hb hw h
  h_mul {s} _ hw _ _ h := Atlas.zero.apply_mac (M:=.src) hb (hw.ramp (s+1/2)) h
  yt_pd ha hw _ _ h := TC.pd (M:=.src) h hb ha hw
  xt_pd ha hw _ _ h := TC.pd (M:=.sol) h hb ha hw
  y_rpd hg hw := hg.atlas.diff (M:=.src) hb hw
  x_rpd hg hw := hg.atlas.diff (M:=.sol) hb hw
  h_rpd hw _ _ h := diff_h hb hw h
  y_smooth hg := hg.atlas.smooth (M:=.src) hb
  x_smooth hg := hg.atlas.smooth (M:=.sol) hb
  h_smooth := smooth_h hb
  h_raise hw _ _ h := raise_h hb hw h
  yt_ht ha hw _ _ h := h.via_same hb fun _ g => YCost.h g ha hw
  y_h hg hw _ _ h := h_iff.mpr ⟨(y_iff.mp h).1,
    fun j => (h.ySpot j).via_same hb fun _ g => YCost.h g (hg.macroInv j) hw⟩
  ht_xt ha hw _ _ h := ht_xt hb ha hw h
  h_x hg hw _ _ h hc := x_iff.mpr ⟨(h_iff.mp h).1, fun j =>
    ht_xt hb (hg.macroInv j) hw (h.hSpot j) (hc.mono fun c => c.contDiff_spot (by decide) j)⟩

end

/-! ## Scaled jet conveniences -/

def scope (δ : ℝ) (x : V 4) (u : V 4 → E) (y : V 4) := u (x + δ • y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma scope_center (δ : ℝ) (x : V 4) (u : V 4 → E) : scope δ x u 0 = u x := by
  rw [scope, smul_zero, add_zero]

lemma pd_scope (i : Fin 4) (δ : ℝ) (x : V 4) (u : V 4 → E) :
    pd i (scope δ x u) = δ • scope δ x (pd i u) := by
  funext y
  unfold scope
  rw [pd, fderiv_comp_smul (f := fun p => u (x+p)), fderiv_comp_add_left]
  rfl

lemma pds_scope (l) (δ : ℝ) (x : V 4) (u : V 4 → E) :
    pds l (scope δ x u) = δ^l.length • scope δ x (pds l u) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    funext y
    rw [pds_cons, ih, pd_const_smul, pd_scope, Pi.smul_apply, smul_smul]
    rw [pds_cons, List.length_cons, pow_succ, Pi.smul_apply]

def Focal (B : Budget) (n : ℕ) (δ : Hy ℝ) (u : Fld(E)) (x : Hy (V 4)) (A : Hy ℝ) :=
  JetAt B n A (scope δ x u) 0

variable {B : Budget} {n : ℕ} {A D : Hy ℝ}

lemma scope_cd {δ : ℝ} {u : V 4 → E} {x} (h : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (scope δ x u) 0 :=
  ContDiffAt.comp (f := fun y => x + δ • y) _ (by simpa) (by fun_prop)

namespace Focal

variable {δ : Hy ℝ} {u : Fld(E)} {x : Hy (V 4)}

lemma jet (h : Focal B n δ u x A) : JetAt B n A (scope δ x u) 0 := h

lemma raw (h : Ev (ContDiffAt ℝ n u x)) : Focal B n δ u x (zoomJet δ n u x) :=
  ⟨h.mono scope_cd, .rfl⟩

lemma of_jet (h : JetAt B n A u x) (hd : δ ≲[B] 1) : Focal B n δ u x A := by
  refine JetAt.comp_left (f := fun y => δ • y) (g := fun y => u (x+y)) ?_ ?_ (.const _)
  · simpa only [mul_one] using (JetAt.id (by simp; ugrow [])).const_smul hd
  · apply JetAt.comp_add_left
    simpa

lemma zoom_cost (h : Focal B n δ u x A) : zoomJet δ n u x ≲[B] A := h.jet.bound

lemma scaled_pds (h : Focal B n δ u x A) (l) (hl : List.length l ≤ n) :
    δ^l.length * ‖pds l u x‖ ≲[B] A := by
  have g := (JetAt.pds (k:=0) l (h.jet.of_le (.of_forall (by simp [hl])))).val
  simp only [pds_scope, Pi.smul_apply, scope_center, norm_smul, Real.norm_eq_abs] at g
  ugrow [g]

end Focal

lemma zoomJet_nn (δ : ℝ) (n : ℕ) (u : V 4 → E) (x : V 4) : 0 ≤ zoomJet δ n u x :=
  jnorm_nonneg ..

lemma zoomJet_alt {δ : ℝ} (hd : δ ≠ 0) (u : V 4 → E) :
    zoomJet δ n u = jnorm n (fun y => u (δ • y)) ∘ (fun x => δ⁻¹ • x) := by
  funext x
  simpa [zoomJet, smul_add, smul_inv_smul₀ hd] using
    jnorm_comp_add_left n (fun y => u (δ • y)) (δ⁻¹ • x) 0

lemma zoomJet_cont {δ : ℝ} (hd : δ ≠ 0) {u : V 4 → E} {x} (h : ContDiffAt ℝ n u x) :
    ContinuousAt (zoomJet δ n u) x := by
  have g : ContDiffAt ℝ n (fun y => u (δ • y)) (δ⁻¹ • x) :=
    ContDiffAt.comp (f := fun y => δ • y) _ (by rwa [smul_inv_smul₀ hd]) (by fun_prop)
  rw [zoomJet_alt hd]
  exact ContinuousAt.comp (f := fun x => δ⁻¹ • x) g.continuousAt_jnorm (by fun_prop)

/-! ## Sharp local criteria

An absolute pairing condition (`Pays`) and a more familiar scaled L²
version (`x_focus`). Transfer scaled jets through a cutoff in one frame.
-/

variable {η θ : V 4 → ℝ}

def OffReg (n : ℕ) (u : V 4 → E) :=
  ∀ x, x ≠ 0 → ContDiffAt ℝ n u x

def framed (η : V 4 → ℝ) (u : V 4 → E) :=
  wrapFun (η • u)

namespace OffReg

variable {u : V 4 → E}

lemma mono (h : OffReg n u) {m : ℕ} (hle : m ≤ n) : OffReg m u :=
  fun x hx => (h x hx).of_le (by exact_mod_cast hle)

lemma dir (h : OffReg (n+1) u) (i : Fin 4) : OffReg n (pd i u) :=
  fun x hx => (h x hx).pd _ (by simp)

lemma box {a : Coeff} (ha : OffReg n a) (hu : OffReg (n+2) u) :
    OffReg n (traceBox a u) := by
  intro x hx
  apply ContDiffAt.sum
  exact fun i _ => ContDiffAt.sum (fun j _ =>
    ((entry i j).contDiff.contDiffAt.comp _ (ha x hx)).smul (((hu.dir j).dir i) x hx))

lemma zoom {δ : ℝ} (hd : δ ≠ 0) (h : OffReg n u) :
    ContinuousOn (zoomJet δ n u) ringSet :=
  fun _ hx => (zoomJet_cont hd (h _ (ring_ne hx))).continuousWithinAt

lemma reg (h : OffReg n u) (hη : TestMask η) : Reg n (framed η u) :=
  ⟨tPer_wrapFun _, (hη.short.smul_left _).contDiff_wrap
    ((hη.annular.smul_left u).smooth_off fun x hx =>
      (hη.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).smul (h x hx))⟩

lemma pd_frame (h : OffReg 1 u) (hη : TestMask η) (i : Fin 4) :
    pd i (framed η u) = framed (pd i η) u + framed η (pd i u) := by
  rw [framed, (hη.short.smul_left _).pd_wrap]
  funext x
  change pd i (η • u) (wrap x) = pd i η (wrap x) • u (wrap x) + η (wrap x) • pd i u (wrap x)
  by_cases hx : wrap x = 0
  · rw [hx, (hη.annular.smul_left u).ev_zero.pd_eq, pd_zero,
      (hη.pd i).at_zero, hη.at_zero, zero_smul, zero_smul, add_zero]
  · exact pd_smul (hη.smooth.differentiable (by decide) _) ((h _ hx).differentiableAt (by decide))

end OffReg

lemma look_frame (j : ℤ) (η : V 4 → ℝ) (u : V 4 → E) :
    look j η u = framed η (recenter j u) :=
  funext fun x => (look_apply j η u x).trans (by rw [← recenter_apply j u]; rfl)

lemma spot_frame (j : ℤ) (u : V 4 → E) : spot j u = framed spotIn (recenter j u) :=
  look_frame j spotIn u

lemma framed_pds (hη : TestMask η) (u : V 4 → E) (l) {x} (hx : ‖x‖ ≤ 1/2) :
    pds l (framed η u) x = pds l (η • u) x := by
  apply Filter.EventuallyEq.pds_eq
  exact (continuous_norm.continuousAt.eventually
    (gt_mem_nhds (lt_of_le_of_lt hx (by norm_num : (1:ℝ)/2 < 3/4)))).mono
      (fun _ hy => (hη.short.smul_left u).wrap_eq hy)

lemma framed_out (hη : TestMask η) (u : V 4 → E) (l) {x} (hx : ‖x‖ ≤ 1/2) (hs : x ∉ ringSet) :
    pds l (framed η u) x = 0 := by
  have ne : x ∉ tsupport η := fun h => hs (interior_subset (hη.supp h))
  have e : η • u =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ne] with _ eq
    rw [Pi.smul_apply', eq, Pi.zero_apply, zero_smul]; rfl
  rw [framed_pds hη u l hx,e.pds_eq,pds_zero]

lemma int_ring {u : V 4 → E} (h : TPer u)
    (g : ∀ x, ‖x‖ ≤ 1/2 → x ∉ ringSet → u x = 0) :
    (∫ x, u x ∂tvol) = ∫ x, u x ∂ringVol := by
  rw [← h.integral_closedBall 0]
  have s : ringSet ⊆ Metric.closedBall 0 (1/2 : ℝ) :=
    fun _ hx => mem_closedBall_zero_iff.mpr ((ring_norm hx).trans (by norm_num))
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall
    s (fun x hx => g x (mem_closedBall_zero_iff.mp hx.1) hx.2)

lemma ring_small {x} (hx : x ∈ ringSet) : ‖x‖ ≤ 1/2 :=
  (ring_norm hx).trans (by norm_num)

lemma ae_ring : Ev (∀ᵐ x ∂ringVol, x ∈ ringSet) :=
  .of_forall (ae_restrict_mem ring_compact.measurableSet)

variable {u : Fld(E)}

lemma frame_point {δ : Hy ℝ} (hs : δ ≲[B] 1) (hη : TestMask η) (hc : Ev (OffReg n u))
    (l) (hl : List.length l ≤ n) (x : Hy (V 4)) (hx : Ev (x ∈ ringSet)) :
    δ^l.length * ‖pds l (framed η u) x‖ ≲[B] zoomJet δ n u x := by
  have a : Focal B n δ η x 1 :=
    .of_jet (.of_compact ring_compact
      (fun _ _ => hη.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hx) hs
  have c : Focal B n δ u x _ := .raw ((hc.and hx).mono fun g => g.1 _ (ring_ne g.2))
  have j : Focal B n δ (η • u) x (zoomJet δ n u x) := by
    simpa only [one_mul] using! a.jet.smul c.jet (.const _)
  have e : Ev (‖pds l (framed η u) x‖ = ‖pds l (η • u) x‖) :=
    hx.mono fun g => congrArg _ (framed_pds hη u l (ring_small g))
  ugrow [e,j.scaled_pds l hl]

variable [Zoom] [Depth] [Early] [Slow] {a b : Hy Coeff}

lemma frame_l2 (hη : TestMask η) (hc : Ev (OffReg n u))
    (h : zoomJet r n u ≲g[B,L2 ringVol] A) :
    ScaledL2 B n (framed η u) A := by
  intro l hl
  apply GBound.lof_integral_sq
  · filter_upwards [hc] with _ g
    have q := ((g.reg hη).pds (m:=0) l (by rw [zero_add]; exact_mod_cast hl)).c
    exact tor_int (q.norm.pow 2)
  have p : pds l (framed η u) ≲g[B,L2 ringVol] A / r^l.length := by
    refine (h.lscaleOn (s:=(r^l.length)⁻¹) _ ae_ring ?_).trans (by ugrow [])
    intro x hx
    simp only [Real.norm_eq_abs]
    ugrow [(show Ev (0 < r^l.length) from r_pos.mono fun g => pow_pos g _),
      frame_point (B:=B) (δ:=r) (by ugrow [r_pos,r_lt]) hη hc l hl x hx]
  have eq (f : V 4 → E) :
      (∫ x, ‖pds l (framed η f) x‖^2 ∂tvol) =
      ∫ x, ‖pds l (framed η f) x‖^2 ∂ringVol :=
    int_ring ((per_pds (tPer_wrapFun (η • f)) l).map (fun v => ‖v‖ ^ 2)) fun x hx hs => by
      simp [framed_out hη f l hx hs]
  simp only [eq]
  exact p.lintegral_sq

variable [KernelAPI] (hb : subp ≤ B)

include hb in
lemma Pays.frame_y (h : Pays B n a u A) (ha : Macro a) (hc : Ev (OffReg n u))
    (hη : TestMask η) :
    framed η u ≲g[B,Yt a (tw r n)] A := by
  apply yt_scaled hb ha (hc.mono fun g => g.reg hη)
  intro k m l hl z hz
  have p : (fun x => |z x| * zoomJet r n u x) ≲g[B,L1 ringVol] A := by
    apply GBound.lof_integral
    · filter_upwards [hc,hz,r_pos] with _ g q t
      exact ((q.band.smooth.continuous.abs.continuousOn.mul
        (g.zoom t.ne')).norm).integrableOn_compact ring_compact
    · simp only [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (zoomJet_nn _ _ _ _)]
      exact h hz
  apply norm_congr (y:=∫ x, z x • pds l (framed η u) x ∂ringVol)
  · filter_upwards [hz] with _ q
    rw [test_def]
    exact int_ring
      (fun x j => congrArg₂ (· • ·) (q.band.per x j)
        (per_pds (tPer_wrapFun (η • u)) l x j))
      (fun x hx hs => by rw [framed_out hη u l hx hs,smul_zero])
  refine ((p.lscaleOn (s:=(r^l.length)⁻¹) _ ae_ring ?_).trans (by ugrow [])).lintegral
  intro x hx
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [(show Ev (0 < r^l.length) from r_pos.mono fun g => pow_pos g _),
      frame_point (B:=B) (δ:=r) (by ugrow [r_pos,r_lt]) hη hc l hl x hx]

omit [Zoom] [Depth] [Early] [Slow] [KernelAPI] in
lemma wave_frame {u : V 4 → E} (hu : OffReg 2 u) (hη : TestMask η)
    {a b : Coeff} (ha : TPer a) (hab : EqOn a b ringSet) :
    wave a (framed η u) + framed η (traceBox b u) =
    - ∑ i, ∑ j,
      ((entry i j ∘ pd i a) • pd j (framed η u) +
      (entry i j ∘ a) • (pd i (framed (pd j η) u) + pd j (framed (pd i η) u) -
        framed (pd j (pd i η)) u)) := by
  have h := hu.mono (show 1 ≤ 2 by decide)
  funext x
  have trace : framed η (traceBox b u) x =
      ∑ i, ∑ j, a x i j • framed η (pd i (pd j u)) x := by
    simp only [framed,wrapFun, Pi.smul_apply',traceBox, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : η (wrap x) = 0
    · rw [e, zero_smul, zero_smul, smul_zero]
    · rw [← hab (hη.ring e), tPer_wrap ha]
      exact smul_comm ..
  have dd (i j) : pd i (pd j (framed η u)) x =
      ((pd i (framed (pd j η) u) + pd j (framed (pd i η) u) -
      framed (pd j (pd i η)) u) x) + framed η (pd i (pd j u)) x := by
    rw [h.pd_frame hη,
      pd_add ((h.reg (hη.pd _)).d.differentiable (by decide) x)
        (((hu.dir j).reg hη).d.differentiable (by decide) x)]
    rw [(hu.dir j).pd_frame hη,h.pd_frame (hη.pd i) j]
    simp only [Pi.sub_apply,Pi.add_apply]
    abel
  rw [Pi.add_apply, wave_def,trace,Pi.neg_apply]
  simp only [Finset.sum_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dd, smul_add, ← add_assoc, neg_add, add_assoc, neg_add_cancel, add_zero]
  rfl

omit [Depth] [Early] [Slow] in
include hb in
lemma wave_frame_err (hc : Ev (OffReg 2 u)) (hη : TestMask η)
    (ha : Macro a) (hab : Ev (EqOn a b ringSet)) {w : Hy (ℝ → ℝ)} (hw : Moderate w)
    (h : ∀ ⦃θ⦄, TestMask θ → framed θ u ≲g[B,Ht (1/2) w] A) :
    wave a (framed η u) + framed η (traceBox b u) ≲g[B,Yt a w] A := by
  have d {θ} (hθ : TestMask θ) (i : Fin 4) : pd i (framed θ u) ≲g[B,Yt a w] A :=
    (h hθ).via_same hb fun _ g => HCost.pdY g hw
      (hc.mono fun c => ((c.mono (show 1 ≤ 2 by decide)).reg hθ)) i
  have e {θ} (hθ : TestMask θ) : framed θ u ≲g[B,Yt a w] A :=
    (h hθ).via_same hb fun _ g => HCost.toY g
  have op {z : Fld(ℝ)} {v : Fld(E)} (hz : MacField z) (hv : v ≲g[B,Yt a w] A) :
      z • v ≲g[B,Yt a w] A :=
    TC.paint (M:=.src) hv hb ha ha hw hz .refl
  suffices g : _ by
    apply GBound.congr g
    filter_upwards [hc,ha.per,hab] with _ c p q
    exact (wave_frame c hη p q).symm
  exact yt_ok.neg (yt_ok.sum fun i _ => yt_ok.sum fun j _ =>
    yt_ok.add (op ((ha.pd i).clm _) (d hη j)) (op (ha.clm _) (yt_ok.sub
      (yt_ok.add (d (hη.pd j) i) (d (hη.pd i) j)) (e ((hη.pd i).pd j)))))

include hb

lemma Pays.frame_h (h : Pays B n 0 u A) (hc : Ev (OffReg n u)) (hη : TestMask η) :
    framed η u ≲g[B,Ht (-(1/2)) (tw r n)] A := by
  unfold Ht
  simp only [neg_add_cancel, Real.rpow_zero, one_mul]
  exact h.frame_y hb Macro.zero hc hη

lemma frame_crit (hc : Ev (OffReg (n+2) u)) (hη : TestMask η)
    (ha : Macro a) (hab : Ev (EqOn a b ringSet)) (hb' : Ev (OffReg n b))
    (h : Pays B n 0 u A) (hd : ∀ i : Fin 4, Pays B n 0 (pd i u) A)
    (hbox : Pays B n a (traceBox b u) A) :
    framed η u ≲g[B,Xt a (tw r n)] A := by
  have c1 : Ev (OffReg 1 u) := hc.mono fun g => g.mono (by omega)
  have c2 : Ev (OffReg 2 u) := hc.mono fun g => g.mono (by omega)
  have w := Moderate.tw (r_pos.mono le_of_lt) (n:ℝ)
  have half {θ} (e : TestMask θ) : framed θ u ≲g[B,Ht (1/2) (tw r n)] A := by
    rw [show (1:ℝ)/2 = -(1/2)+1 by norm_num]
    have cn : Ev (OffReg n u) := hc.mono fun g => g.mono (by omega)
    refine ht_raise hb w (c1.mono fun g => g.reg e) (h.frame_h hb cn e) (fun i => ?_)
    exact (ht_ok.add (h.frame_h hb cn (e.pd i)) ((hd i).frame_h hb
      (hc.mono fun g => (g.mono (Nat.le_succ _)).dir _) e)).congr
      (c1.mono fun g => (g.pd_frame e i).symm)
  refine xt_iff.mpr ⟨half hη, c2.mono (fun g => (g.reg hη).d), ?_⟩
  simpa only [add_sub_cancel_right] using yt_ok.sub (wave_frame_err hb c2 hη ha hab w @half)
    (hbox.frame_y hb ha ((hb'.and hc).mono fun g => g.1.box g.2) hη)

lemma frame_focus (hc : Ev (OffReg (n+2) u)) (hη : TestMask η)
    (ha : Macro a) (hab : Ev (EqOn a b ringSet)) (hb' : Ev (OffReg n b))
    (h : zoomJet r (n+1) u ≲g[B,L2 ringVol] A)
    (hbox : zoomJet r n (traceBox b u) ≲g[B,L2 ringVol] A/r) :
    framed η u ≲g[B,Xt a (tw r n)] A / √r := by
  have c1 : Ev (OffReg (n+1) u) := hc.mono fun g => g.mono (by omega)
  have c2 : Ev (OffReg 2 u) := hc.mono fun g => g.mono (by omega)
  have c := (hb'.and hc).mono fun g => g.1.box g.2
  refine xt_focus hb ha (hc.mono fun g => g.reg hη) (frame_l2 hη c1 h)
    (c.mono fun g => g.reg hη) (frame_l2 hη c hbox) ?_
  apply wave_frame_err hb c2 hη ha hab (Moderate.tw (r_pos.mono le_of_lt) _)
  intro θ e
  exact (frame_l2 e c1 h).half hb (c1.mono fun g => g.reg e)

omit hb [Depth] [Early] [Slow] [KernelAPI] in
lemma GoodMetric.invOff {g : Hy Coeff} (h : GoodMetric g) (j : Hy ℤ) :
    Ev (OffReg n (recenter j g)⁻¹) := by
  have k := h.recentered j
  exact (k.sliced.and (k.mac.isCd n)).mono fun p _ hx =>
    (contDiffAt_matrix_inv (p.1 _ hx).det_ne).comp _ (p.2.contDiffAt hx)

omit hb [Zoom] [Depth] [Early] [Slow] [KernelAPI] in
lemma centerReg (hc : Ev (IsCd n u)) (j : Hy ℤ) :
    Ev (OffReg n (recenter j u)) :=
  hc.mono fun g _ hx => (g.recenter j).contDiffAt hx

lemma y_criterion {g : Hy Coeff} (hg : GoodMetric g)
    (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd n u)) {P : Hy ℝ}
    (h : ∀ j : Hy ℤ, Pays B n (torInv g j) (recenter j u) P) :
    u ≲g[B, Y g (tw r n)] P := by
  refine y_iff.mpr ⟨hc.mono fun g => g.at_zero,fun j => ?_⟩
  simp only [spot_frame]
  exact (h j).frame_y hb (hg.macroInv j) (centerReg hc j) .spot_in

lemma h_criterion (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd n u)) {P : Hy ℝ}
    (h : ∀ j : Hy ℤ, Pays B n 0 (recenter j u) P) :
    u ≲g[B, H (-(1/2)) (tw r n)] P := by
  refine h_iff.mpr ⟨hc.mono fun g => g.at_zero,fun j => ?_⟩
  simp only [spot_frame]
  exact (h j).frame_h hb (centerReg hc j) .spot_in

lemma x_criterion {g : Hy Coeff} (hg : GoodMetric g)
    (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd (n+2 : ℕ) u)) {P : Hy ℝ}
    (h : ∀ j : Hy ℤ, Pays B n 0 (recenter j u) P)
    (hd : ∀ (j : Hy ℤ) (i : Fin 4), Pays B n 0 (pd i (recenter j u)) P)
    (ht : ∀ j : Hy ℤ, Pays B n (torInv g j)
      (traceBox (recenter j g)⁻¹ (recenter j u)) P) :
    u ≲g[B, X g (tw r n)] P := by
  refine x_iff.mpr ⟨hc.mono fun g => g.at_zero,fun j => ?_⟩
  simp only [spot_frame]
  exact frame_crit (b:=(recenter j g)⁻¹) hb (centerReg hc j) .spot_in (hg.macroInv j)
    (.of_forall (fun hx => torInv_eq _ _ hx)) (hg.invOff j) (h j) (hd j) (ht j)

lemma x_focus {g : Hy Coeff} (hg : GoodMetric g)
    (n : ℕ) {u : Fld(E)} (hc : Ev (IsCd (n+2 : ℕ) u)) {P : Hy ℝ}
    (h : ∀ j : Hy ℤ, zoomJet r (n+1) (recenter j u) ≲g[B, L2 ringVol] P)
    (ht : ∀ j : Hy ℤ,
      zoomJet r n (traceBox (recenter j g)⁻¹ (recenter j u)) ≲g[B, L2 ringVol] P/r) :
    u ≲g[B, X g (tw r n)] P / √r := by
  refine x_iff.mpr ⟨hc.mono fun g => g.at_zero,fun j => ?_⟩
  simp only [spot_frame]
  exact frame_focus (b:=(recenter j g)⁻¹) hb (centerReg hc j) .spot_in (hg.macroInv j)
    (.of_forall (fun hx => torInv_eq _ _ hx)) (hg.invOff j) (h j) (ht j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
