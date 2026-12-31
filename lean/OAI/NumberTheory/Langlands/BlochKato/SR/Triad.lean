module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Gres
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tril

/-!
# Reading on an open terrace

A covariance chart (passive or fired) at kiln points. Its scores
over moderate probes are a dockable reward up to the choice of origin.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Screen

lemma socket_split (T : Screen B S) (i) {a b c : T.R} (j : Join a b c) :
    T.socket i j.right 0 =
      Port.right.pull (T.pack i j).symm.toEquiv := by
  apply Port.ext
  · funext x; exact zero_add _
  funext x v
  let e := (T.pack i j).symm.toEquiv
  change x+(0,peg j.right v) = e.symm ((e x).1, (e x).2+v)
  rw [←e.apply_eq_iff_eq,e.apply_symm_apply]
  refine Prod.ext (Prod.ext (add_zero _) (funext fun k => ?_)) (funext fun k => ?_)
  · change x.2 (j.left k) + peg j.right v (j.left k) = _
    rw [peg_off,add_zero]; rfl
    rintro ⟨r,h⟩
    cases j.equiv.injective h
  · change x.2 (j.right k) + peg j.right v (j.right k) = _
    rw [peg_on]; rfl

end Screen

namespace Kiln
open Probability.Langlands.Cov

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    {b c : T.R} (p : Kiln T U G)

def Terrace (e : b.ι ↪ c.ι) (d : p.TraceOf b)
    (y : Point b.ι → G.X c) : Prop :=
  ∃ j : Reward (p.reg c) b.ι,
    Dockable p.X (speed n) p.circuit b.stack j (p.socket e d) ∧
    ∀ t, Moderate U.f p.X t → ∃ k, ∀ P, j t P * speed n = p.score t (y P) + k

lemma Lit.terrace {p : Kiln T U G} (h : p.Lit)
    (e : b.ι ↪ c.ι) (d) (y) {x}
    (m : p.toLantern.Mould b.stack x (p.socket e d))
    (l : ∀ P, (p.forest.frame _).Close U (y P) (x · P)) :
    p.Terrace e d y := by
  refine ⟨_,m.dock,fun t ht => ⟨p.toLantern.snap x t 1 * speed n - p.score t (y 1),
    fun P => ?_⟩⟩
  have w := tendsto_nhds_unique (m.sees ht 1 P)
    (h.watch.reads_close (h.timber.metric _) ht.bdd (l 1) (l P))
  unfold score; linarith

lemma Lit.terrace_ins [Hearing] {p : Kiln T U G} (h : p.Lit) (j : Join a b c) (x) :
    p.Terrace (b := b) j.right 0 (G.ins j x) := by
  refine h.terrace j.right 0 _ ?_ (h.timber.ins j x)
  rw [show p.socket j.right 0 = _ from funext (fun _ => T.socket_split _ j)]
  exact h.gate b.stack _ _

/-- Main terrace with space for auxiliary terraces. -/
structure OpenAir (j : Join a b c) (x : G.X a) (d : p.TraceOf b)
    (y : Point b.ι → G.X c) : Prop extends p.Lit where
  chill (P) :
    Tendsto (fun s => dist (y (scale s P)) (G.ins j x (scale s P))) atTop (𝓝 0)
  wing (u : T.R) :
    let k := Join.plain c u
    ∃ z, p.Terrace (j.group k).right (p.extra u d) z ∧
      ∀ P Q, z (P.prod Q) = G.ins k (y P) Q

lemma tie_zero (j : Join a b c) : p.tie j 0 0 = 0 := by
  funext i x k
  obtain ⟨k|k,rfl⟩ := j.equiv.surjective k
  · change p.cut (p.tie j 0 0) j.left i x k = _
    rw [tie_left]; rfl
  · change p.cut (p.tie j 0 0) j.right i x k = _
    rw [tie_right]; rfl

lemma Lit.ins [Hearing] {p : Kiln T U G} (h : p.Lit)
    (j : Join a b c) (x) : p.OpenAir j x 0 (G.ins j x) where
  toLit := h
  chill P := by simp
  wing u := by
    unfold extra; rw [tie_zero]
    exact ⟨_,h.terrace_ins (j.group (.plain _ u)) x,
      fun _ _ => (h.timber.law.assoc (j.assoc_group _) ..).symm⟩

private lemma start_group (a b : T.R) :
    ((Join.start a).group (.plain _ b)).right = .refl _ := by
  ext (i|i) <;> rfl

end Kiln

namespace Sky.Scorched

variable [Hearing] {Y : Sky T} {o} {q : Briar Y.g a} {d : Y.Textile o a}
    (h : Y.Scorched o q d) {f} (w : Y.stage.FaceSpot f)
include h

lemma terrace (x) :
    (Y.roof o w).Terrace (.refl _) (d _ w) (q.inflate x) :=
  (h.roof _ _).terrace _ _ _ (h.mould w x) (fun _ => by simp [Scape.Close,Kiln.wheel])

lemma openAir (x) :
    (Y.roof o w).OpenAir (.start _) x (d _ w) (q.inflate x) where
  toLit := h.roof _ _
  chill P := by simp only [h.patch.scale]; exact h.patch.chills x P
  wing u := by
    dsimp only
    rw [Kiln.start_group a u]
    have k := h.tack (.plain _ u)
    exact ⟨_,k.terrace _ _,Kiln.prod_inflate h.patch u k.patch _⟩

end Sky.Scorched

/-! ## Perched rewards and limits -/

namespace Kiln
open Probability.Langlands.Cov

variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    {b c u v : T.R} (p : Kiln T U G)
    {F : Type}

/-- Reward from a peg. -/
abbrev pay (e : F ↪ a.ι) (d : p.Trace F) (s) :=
  p.score (p.fire e d s)

lemma pay_o (e : F ↪ a.ι) (d s) : p.pay e d s (G.o _) = 0 := by
  unfold pay score Watch.J
  simp
  exact tendsto_const_nhds.limUnder_eq

namespace Valid
variable [Fintype F] {p} (h : p.Valid) {s : ℝ} (hs : 0 ≤ s)
include h hs

lemma pay_left (j : Join a b c) (e : F ↪ a.ι) (d x P) :
    p.pay (e.trans j.left) d s (G.ins j x P) = p.pay e d s x := by
  have r := h.fire_ins j e d hs x (G.o _) P 1
  dsimp only at r
  rw [h.timber.law.ins_o] at r
  change p.pay _ _ _ _ - p.pay _ _ _ _ = p.pay _ _ _ _ - p.pay _ _ _ _ at r
  simpa only [pay_o,sub_zero] using r

lemma pay_ungroup_left (g : Join b c u) (j : Join a u v)
    (e : F ↪ b.ι) (d x P Q) :
    p.pay ((e.trans g.left).trans j.right) d s (G.ins j x (g.block P Q)) =
      p.pay (e.trans (Join.plain a b).right) d s (G.ins (.plain _ _) x P) := by
  rw [←h.timber.law.assoc (g.assoc_ungroup j)]
  rw [show (e.trans g.left).trans j.right =
      (e.trans (Join.plain a b).right).trans (g.ungroup j).left from
    Function.Embedding.ext fun _ => ((g.assoc_ungroup j).two _).symm]
  exact h.pay_left hs ..

lemma pay_ungroup_right (g : Join b c u) (j : Join a u v)
    (e : F ↪ c.ι) (d x P Q) :
    p.pay ((e.trans g.right).trans j.right) d s (G.ins j x (g.block P Q)) =
      p.pay (e.trans (Join.plain a c).right) d s (G.ins (.plain _ _) x Q) := by
  rw [←g.swapped_block]
  exact h.pay_ungroup_left hs g.swap ..

lemma pay_strip (j : Join a b c) (k : Join c u v) (e : F ↪ u.ι)
    (d x P Q) :
    p.pay (e.trans k.right) d s (G.ins k (G.ins j x P) Q) =
      p.pay (e.trans (Join.plain a u).right) d s (G.ins (.plain _ _) x Q) := by
  rw [h.timber.law.assoc (j.assoc_group k)]
  rw [show e.trans k.right =
      (e.trans (Join.plain b u).right).trans (j.group k).right from
    Function.Embedding.ext fun _ => (j.assoc_group k).three _]
  exact h.pay_ungroup_right hs ..

end Valid

lemma OpenAir.wind {p : Kiln T U G} {j : Join a b c} {x d y}
    (h : p.OpenAir j x d y)
    (k : Join c u v) [Fintype F] (e : F ↪ u.ι) (w) {s} (hs : 0 ≤ s) (P Q) :
    Tendsto (fun r => p.pay (e.trans k.right) w s (G.ins k (y (scale r P)) Q)) atTop
      (𝓝 (p.pay (e.trans (Join.plain a u).right) w s (G.ins (.plain _ _) x Q))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have z := (h.chill P).mul_const √(s^2 * grain n F)
  rw [zero_mul] at z
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) z
  · rw [Real.dist_eq, ←h.valid.pay_strip hs j k e w x (scale r P)]
    exact (h.valid.lip (h.valid.fire _ _ hs) _ _).trans_eq
      (congrArg (· * _) (h.timber.law.ins_dist ..))

end Kiln
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# On a terrace, compare a main reading with two auxiliaries

A triad cancels the hidden reading modulo fired port.
Dock the wing (terrace with auxiliaries) and invoke the
three-way comparison. Even when fired, the auxiliary
measurements are taken on passive terraces, by chilling
in the main direction alone.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix Probability.Langlands.Cov
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

abbrev Screen.fins (T : Screen B S) (o : Bool) :=
  (T.spotlight o 1).sum (T.spotlight (!o) 1)

namespace Kiln
variable {I : Type} {U : UFrame I} {G : Grove (Blocks n T.top)}
    {b c : T.R} (p : Kiln T U G)

variable {F H : Type}

abbrev glint (e : F ↪ a.ι) (d r : p.Trace F) : Glint (p.socket e d) where
  read i := (p.socket e r i).read
  law i := (p.socket e r i).read_shift

lemma glint_part (e : F ↪ a.ι) (d r) (v : H ↪ F) (s) :
    (p.glint e d r).part v s =
      p.fire (v.trans e) (p.cut r v) s := rfl

/-- Auxiliary readings in a fresh pair of stake racks. -/
abbrev Aux := p.Trace (Entries n)

structure Triad (o : Bool) (d r : p.TraceOf b) (L R : p.Aux)
    (M N : Matrix b.ι (Entries n) ℂ) : Prop where
  wiring : ∃ A B,
    p.circuit (T.spotlight o 1).stack b.stack A M ∧
    p.circuit (T.spotlight (!o) 1).stack b.stack B N ∧
    ∀ᶠ i in U.f, ∀ x, r i x - d i x = A i *ᵥ L i x + B i *ᵥ R i x

abbrev finPeg (j : Join a b c) (o : Bool) :=
  (j.group (.plain c (T.fins o))).right

abbrev knot (o : Bool) (r : p.TraceOf b) (L R : p.Aux) :
    p.TraceOf (b.sum (T.fins o)) :=
  fun i x => Sum.elim (r i x) (Sum.elim (L i x) (R i x))

lemma claws_zero {o : Bool} (d r : p.TraceOf b) (L R : p.Aux) (i x)
    (A B : Matrix b.ι (Entries n) (p.Letter i))
    (h : r i x - d i x = A *ᵥ L i x + B *ᵥ R i x) :
    claws A B *ᵥ p.knot o r L R i x = claws A B *ᵥ p.extra (T.fins o) d i x := by
  have l : p.extra (T.fins o) d i x ∘ Sum.inl = d i x :=
    congrFun (congrFun (p.tie_left (.plain b (T.fins o)) d 0) i) x
  have w : p.extra (T.fins o) d i x ∘ Sum.inr = 0 :=
    congrFun (congrFun (p.tie_right (.plain b (T.fins o)) d 0) i) x
  unfold claws
  rw [fromCols_mulVec,fromCols_mulVec,fromCols_mulVec,l,w,mulVec_zero,
    one_mulVec,one_mulVec,neg_mulVec,neg_mulVec]
  change r i x + (-(A *ᵥ L i x) + -(B *ᵥ R i x)) = _
  rw [←neg_add,←h]; abel

abbrev sheet (j : Join a b c) (o) (d r : p.TraceOf b) (L R : p.Aux) :=
  p.glint (finPeg j o) (p.extra (T.fins o) d) (p.knot o r L R)

lemma Triad.feed {p : Kiln T U G} {o : Bool} {d r : p.TraceOf b} {L R M N}
    (h : p.Triad o d r L R M N) (j : Join a b c) :
    let g := p.sheet j o d r L R
    let k := p.socket (finPeg j o) (p.extra (T.fins o) d)
    ∃ D, p.circuit (b.sum (T.fins o)).stack b.stack D (claws M N) ∧
      ∀ᶠ i in U.f, ∀ x y, g.read i x = g.read i y →
        D i *ᵥ (k i).read x = D i *ᵥ (k i).read y := by
  intro g k
  obtain ⟨A,B,al,br,dis⟩ := h.wiring
  refine ⟨fun i => claws (A i) (B i),
    p.circuit.cols (p.circuit.id _) (p.circuit.cols (p.circuit.neg al) (p.circuit.neg br)),?_⟩
  filter_upwards [dis] with i di
  have e x : claws (A i) (B i) *ᵥ g.read i x = claws (A i) (B i) *ᵥ (k i).read x := by
    change _ *ᵥ (p.knot o r L R i x.1 + x.2 ∘ finPeg j o) =
      _ *ᵥ (p.extra (T.fins o) d i x.1 + _)
    rw [mulVec_add,mulVec_add,p.claws_zero d _ _ _ _ _ _ _ (di x.1)]
  intro x y eq; rw [←e,←e,eq]

variable (j : Join a b c) (o : Bool) (d r : p.TraceOf b) (L R : p.Aux) (s : ℝ)

lemma sheet_main :
    (p.sheet j o d r L R).part Sum.inl s =
      p.fire (j.right.trans (Join.plain c (T.fins o)).left) r s := by
  let k := Join.plain c (T.fins o)
  have e : (Join.plain b (T.fins o)).left.trans (finPeg j o) = j.right.trans k.left :=
    Function.Embedding.ext fun _ => ((j.assoc_group k).two _).symm
  rw [←e]; rfl

abbrev fan (T : Screen B S) (o) :=
  Join.plain (T.spotlight o 1) (T.spotlight (!o) 1)

lemma sheet_fins :
    let g := p.sheet j o d r L R
    let e := (Join.plain c (T.fins o)).right
    g.part Prong.left s = p.fire ((fan T o).left.trans e) L s ∧
      g.part Prong.right s = p.fire ((fan T o).right.trans e) R s := by
  let k := Join.plain c (T.fins o)
  have e : (Join.plain b (T.fins o)).right.trans (finPeg j o) = k.right :=
    Function.Embedding.ext fun _ => ((j.assoc_group k).three _).symm
  rw [←e]; exact ⟨rfl,rfl⟩

/-- Metering curve on a main sheet. -/
abbrev arc (j : Join a b c) (r : p.TraceOf b)
    (y : Point b.ι → G.X c) (P) (s t) :=
  p.pay j.right r s (y (scale t P))

abbrev sideArc (x : G.X a) (o) (L : p.Aux) (s t) :=
  let j := Join.plain a (T.spotlight o 1)
  p.pay j.right L s (G.split j x t)

variable {p}

lemma Valid.finPay (h : p.Valid) (hs : 0 ≤ s) (x : G.X a) (u v) :
    let j := Join.plain a (T.fins o)
    let z := G.ins j x ((scale u 1).prod (scale v 1))
    p.pay ((fan T o).left.trans j.right) L s z = p.sideArc x o L s u ∧
    p.pay ((fan T o).right.trans j.right) R s z = p.sideArc x (!o) R s v := by
  rw [scale_one,scale_one]
  exact ⟨h.pay_ungroup_left hs (fan T o) (Join.plain a _) (.refl _) L x _ _,
    h.pay_ungroup_right hs (fan T o) (Join.plain a _) (.refl _) R x _ _⟩

variable {j d}

lemma OpenAir.perch {x y} (h : p.OpenAir j x d y) (P) :
    let k := p.socket (finPeg j o) (p.extra (T.fins o) d)
    ∃ t,
      Dockable p.X (speed n) p.circuit (b.sum (T.fins o)).stack t k ∧
      Perchings (speed n) t (p.sheet j o d r L R) P (p.arc j r y P)
        (p.sideArc x o L) (p.sideArc x (!o) R) := by
  obtain ⟨z,⟨t,dock,bill⟩,place⟩ := h.wing (T.fins o)
  let g := p.sheet j o d r L R
  refine ⟨t,dock,?_,?_⟩
  · intro s hs
    obtain ⟨k,a⟩ := bill _ (g.partial_mod h.rate Sum.inl_injective hs.le)
    unfold g at a
    refine ⟨k,fun _ _ _ => ?_⟩
    rw [a,sheet_main,perched,place]
    exact congrArg (· + k) (h.valid.pay_left hs.le ..)
  intro s hs
  obtain ⟨k,l⟩ := bill _ (g.partial_mod h.rate (e := Prong.left)
    (Sum.inr_injective.comp Sum.inl_injective) hs.le)
  obtain ⟨k',l'⟩ := bill _ (g.partial_mod h.rate (e := Prong.right)
    (Sum.inr_injective.comp Sum.inr_injective) hs.le)
  unfold g at l l'
  refine ⟨k,k',fun u v => ?_⟩
  have w := h.valid.finPay o L R s hs.le x u v
  rw [←w.left,←w.right]
  constructor
  · refine ((h.wind (Join.plain c _) _ _ hs.le P _).add_const k).congr (fun t => ?_)
    rw [l,(sheet_fins ..).1,perched,place]
  · refine ((h.wind (Join.plain c _) _ _ hs.le P _).add_const k').congr (fun t => ?_)
    rw [l',(sheet_fins ..).2,perched,place]

variable {o r L R}

lemma OpenAir.sample [Compression] {x y} (h : p.OpenAir j x d y)
    {M N} (w : p.Triad o d r L R M N)
    {F : Frame b.ι} {t u C} (l : ‖whisk F (u-t) M‖ ≤ C) (m : ‖whisk F (u-t) N‖ ≤ C) :
    Sampled t u C (G.mass b) 1
      (p.arc j r y (F • 1)) (p.sideArc x o L) (p.sideArc x (!o) R) := by
  obtain ⟨z,dock,perch⟩ := h.perch o r L R (F • 1)
  obtain ⟨D,wire,kill⟩ := w.feed j
  have e := (p.sheet j o d r L R).samples h.rate dock wire kill l m perch
  rw [←h.valid.gran,grain]
  simpa only [show ∀ c : ℝ, c * speed n = speed n * c from fun _ => mul_comm _ _,
    show speed n * Fintype.card (Entries n) = 1 from T.entries_grain] using e

end Kiln
end OAI.NumberTheory.Langlands.BlochKato.SR
