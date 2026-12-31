module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Exact interior period and linear decay

This takes Outer from the estimates in Core to a sufficiently regular exact
periodic solution on work 20. First let the Picard-chain length go
to infinity for each representative with the required estimates,
using compactness (with regularity loss) through the closed working boundary by extension.
This includes taking limits through the feedback terms, at fixed
channel data. We end up with a true solution by uniqueness on the
resulting backwards-infinite Picard chains at a fixed lower level.
Then we diagonalize to solutions with all-orders estimates that can
be compared by the same uniqueness criterion, giving periodicity.

For the constraint we exploit the slightly stronger high-order
a priori estimate on past prefixes. It gives uniform bounds on
solutions with uniformly bounded residual that satisfy mild regularity
conditions on each prefix. Zero residual gives zero solution. Finally
we work still higher to get linearized solution decay by taking a
limit of translations and obtaining a zero solution in this way.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

noncomputable section

open scoped Accelerate
open ER Set Filter Topology

/-! ### Limits at fixed parameters

Compactness arguments in this file are applied at *single*
representatives. To avoid scope conflicts, the index along the
fixed ultrafilter is then an explicit variable, not an instance.
-/

variable {D : Set (X 4)} {k l : ℕ∞}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev lim := Filter.map (@Cur.n) curU

theorem lim_top : lim ≤ atTop := follows_n

/-- Convergence on a fixed domain, tested by jet convergence along
all converging sequences (ultralimits). This section does Pass algebra
for the expressions in the Picard problem. Packaging by Pass, rather
than assuming just jet convergence at a single point under
consideration, lets us handle nonlocal terms (`pass_rep`). -/
structure Pass (D : Set (X 4)) (k : ℕ∞) (f : ℕ → Field E) (g : Field E) : Prop where
  jet {x : ℋ (X 4)} {y} : Ev (x ∈ D) → y ∈ D → Cv x y →
    CvJet k (f Cur.n) x g y

variable {u : ℕ → Field E} {v : Field E}

theorem Pass.one (h : Pass D k u v) {x} (hx : x ∈ D) :
    CvJet k (u Cur.n) x v x := h.jet (Ev.all hx) hx cv_const

theorem Pass.cvt (h : Pass D k u v) {x} (hx : x ∈ D) :
    Tendsto (fun i => u i x) lim (𝓝 (v x)) := tendsto_map'_iff.mpr (h.one hx).val

theorem Pass.reg (h : Pass D k u v) : COn k v D :=
  fun _ hx => (h.one hx).reg

theorem Pass.lower (h : Pass D k u v) (le : l ≤ k) : Pass D l u v :=
  ⟨fun a b c => (h.jet a b c).lower le⟩

theorem fixed (hv : COn k v D) : Pass D k (fun _ => v) v :=
  ⟨fun _ b c => CvJet.fixed (hv _ b) c⟩

theorem Pass.add (h : Pass D k u v) {w : ℕ → Field E} {z} (j : Pass D k w z) :
    Pass D k (fun i => u i+w i) (v+z) :=
  ⟨fun a b c => (h.jet a b c).add (j.jet a b c)⟩

theorem Pass.sub (h : Pass D k u v) {w : ℕ → Field E} {z} (j : Pass D k w z) :
    Pass D k (fun i => u i-w i) (v-z) :=
  ⟨fun a b c => (h.jet a b c).sub (j.jet a b c)⟩

theorem Pass.prod (h : Pass D k u v) {w : ℕ → Field F} {z} (j : Pass D k w z) :
    Pass D k (fun i x => (u i x, w i x)) (fun x => (v x, z x)) :=
  ⟨fun a b c => (h.jet a b c).prodMk (j.jet a b c)⟩

theorem Pass.map (h : Pass D k u v) (L : E →L[ℝ] F) :
    Pass D k (fun i x => L (u i x)) (fun x => L (v x)) :=
  ⟨fun a b c => (h.jet a b c).map cv_const⟩

theorem Pass.use (h : Pass D k u v) {w : ℕ → Field (E →L[ℝ] F)} {z}
    (j : Pass D k w z) :
    Pass D k (fun i x => w i x (u i x)) (fun x => z x (v x)) :=
  ⟨fun a b c => (j.jet a b c).eval (h.jet a b c)⟩

theorem Pass.smooth (h : Pass D k u v) {g : E → F}
    (hg : ∀ x ∈ D, CAt k g (v x)) :
    Pass D k (fun i => g ∘ u i) (g ∘ v) :=
  ⟨fun a b c => (h.jet a b c).smooth (hg _ b)⟩

theorem Pass.low (h : Pass D k u v) (le : l+1 ≤ k) :
    Pass D l (fun i => low (u i)) (low v) :=
  ⟨fun a b c => ((h.jet a b c).lower ((le_self_add ..).trans le)).prodMk
    (CvJet.pi (fun j => (h.jet a b c).pd j le))⟩

theorem Pass.high (h : Pass D 2 u v) :
    Pass D 0 (fun i => high (u i)) (high v) :=
  ⟨fun a b c => CvJet.pi (fun j => CvJet.pi (fun i =>
    ((h.jet a b c).pd i (l := 1) le_rfl).pd j.succ (by decide)))⟩

theorem Pass.tt (h : Pass D 2 u v) :
    Pass D 0 (fun i => tt (u i)) (tt v) :=
  ⟨fun a b c => ((h.jet a b c).pd 0 (l := 1) le_rfl).pd 0 (by decide)⟩

theorem principal_pass [FiniteDimensional ℝ E]
    {A : ℕ → Field Wave.WP} {a} (ha : Pass D 0 A a) (h : Pass D 2 u v) :
    Pass D 0 (fun i => principal (A i) (u i)) (principal a v) := by
  simp only [principal_eq]
  exact h.high.use (ha.map (topL E))

theorem pass_rep {ι : Type} [Fintype ι] {P t d j W} {cs : List (Channel ι E)}
    {u : ℕ → Field (ι → ℝ)} {v}
    (rep : RepeatOn j W d t P cs) (sub : repeatSet P W ⊆ D) (p : Pass D k u v) :
    Pass D j (fun i => responseRep t P cs (u i)) (responseRep t P cs v) :=
  ⟨fun _ _ c => rep.cvJet (fun _ h _ m => p.jet (h.mono fun i => sub i) (sub m)) c⟩

section

variable [Epoch] [Cur] [law_ok : Laws]

/-- Enough geometry of fixed background to pass the varying
arguments through the linear operators; will also use for
`Scene.recurs`, passing the Picard recurrence. -/
structure Scene (D : Set (X 4)) (g : TenF) : Prop where
  patch : readPatch ⊆ D
  spot : ∀ x ∈ D, Spot 0 g x

variable {g : TenF} (s : Scene D g)
include s law_ok

theorem Scene.ia {u : ℕ → TenF} {v} (p : Pass D k u v) :
    Pass D ⊤ (fun i => law.ia (u i)) (law.ia v) := by
  obtain ⟨_, _, seam⟩ := law_ok.seamed
  exact pass_rep seam.aux (law_ok.subset.trans s.patch) p

theorem Scene.ic {u : ℕ → Field (X 4)} {v} (p : Pass D k u v) :
    Pass D ⊤ (fun i => law.ic (u i)) (law.ic v) := by
  obtain ⟨_, _, seam⟩ := law_ok.seamed
  exact pass_rep seam.constraint (law_ok.subset.trans s.patch) p

open JetEst ER.Inp

variable {e : Job}

theorem Scene.aux {u : ℕ → e.Field} {v} (p : Pass D 2 u v) :
    Pass D 0 (fun i => auxRead e (u i)) (auxRead e v) :=
  (s.ia (p.map (send e))).low le_top

omit law_ok in
theorem Scene.fixed [FiniteDimensional ℝ E] {f : Inp ℝ → E} (hf : VReg f) :
    Pass D 0 (fun _ => f ∘ inn g) (f ∘ inn g) :=
  Outer.fixed fun x h => (s.spot x h).comp hf

theorem Scene.link {u : ℕ → e.Field} {v} (p : Pass D 2 u v) :
    Pass D 0 (fun i => linked e g (u i)) (linked e g v) :=
  ((p.low (by decide)).prod (s.aux p)).use (s.fixed (link_vreg e))

theorem Scene.operator {u : ℕ → e.Field} {v} (p : Pass D 2 u v) :
    Pass D 0 (fun i => op e g (u i)) (op e g v) := by
  have sig := (s.aux p).prod ((s.ic (s.link p)).low le_top (l := 0))
  have tail : Pass D 0 (fun i => tail e g (u i)) (tail e g v) :=
    sig.use (s.fixed (receive_vreg e))
  have A : Pass D 0 (fun _ => coefAt e g) (coefAt e g) :=
    Outer.fixed fun x h => (s.spot x h).coef e
  unfold op wave
  simp only [accel_eq]
  have a := principal_pass (A.map (.fst ..)) p
  have c := (p.low (l := 0) (by decide)).use (A.map (lowerL _))
  exact (p.tt.sub (a.add c)).add tail

variable {w : ℕ → TenF} {z : TenF}

omit law_ok in
theorem Scene.bump' (p : Pass D 2 w z) (t : ∀ x ∈ D, Temp (g+z) x) :
    Pass D 0 (fun i => bump g (w i)) (bump g z) := by
  have hg : COn 0 g D := fun x h => CAt.pi_iff.mpr fun i =>
    CAt.pi_iff.mp (s.spot x h).reg (.g i)
  have a := Outer.fixed hg
  exact ((a.add (p.lower (by decide))).smooth (fun _ h => (wp_cAt (t _ h)).lower le_top)).sub
    (a.smooth (fun _ h => (wp_cAt (s.spot _ h).temp).lower le_top))

theorem Scene.rem (p : Pass D 2 w z) (t : ∀ x ∈ D, Temp (g+z) x) :
    Pass D 0 (fun i => remainderF g (w i)) (remainderF g z) := by
  have j0 := Outer.fixed fun x h => (s.spot x h).reg
  have pr : Pass D 0 (fun i => probe (w i)) (probe z) :=
    ((p.low (by decide)).prod (s.aux (e := .red) p)).map linkL
  have ok {x} (h : x ∈ D) {j : Inp ℝ} (hj : j.g = z x) : (inn g x+j).Good := by
    apply good_of_temporal
    change Temporal (unpack (g x + j.g))
    rw [hj]
    exact t x h
  have cc : Pass D 0 (fun i => changeC g (w i)) (changeC g z) :=
    ((j0.add pr).smooth (fun x h => (vreg_localC.cAt (ok h (probe_g _))).lower le_top)).sub
      (s.fixed vreg_localC)
  have ch : Pass D 0 (fun i => changeJet g (w i)) (changeJet g z) :=
    pr.add (((s.ic cc).lower le_top).map injectIC)
  have linear := pr.add (((s.ic (s.link (e := .red) p)).lower le_top).map injectIC)
  exact (((j0.add ch).smooth (fun x h =>
    (vreg_localF.cAt (ok h (changeJet_g _ _))).lower le_top)).sub
    (s.fixed vreg_localF)).sub (linear.use (s.fixed vreg_localF.fderiv))

theorem Scene.recurs {w' : ℕ → TenF} {z'} (p : Pass D 2 w z) (p' : Pass D 2 w' z')
    (t : ∀ x ∈ D, Temp (g+z) x) {x} (hx : x ∈ D)
    (h : ∀ᶠ i in atTop, RecAt g (w i) (w' i) x) : RecAt g z z' x := by
  have step := (s.operator (e := .red) p').sub (principal_pass (s.bump' p t) p')
  simp only [RecAt, pert_eq] at h ⊢
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds.add (step.cvt hx)).add ((s.rem p t).cvt hx))
    tendsto_const_nhds (h.filter_mono lim_top)

end

/-! ### Compactness on the closed working region -/

variable {n m : ℕ} {a c : ℝ}

/-- "Cool" on D: a regularity plus a pointwise derivative bound,
as in `Small`. -/
def Cool (D : Set (X 4)) (n : ℕ) (a : ℝ) (v : Field E) :=
  COn n v D ∧ Bound n a D v

theorem Cool.reg (h : Cool D n a v) : COn n v D := h.1

theorem Cool.bound (h : Cool D n a v) : Bound n a D v := h.2

theorem Cool.lower (h : Cool D n a v) (le : m ≤ n) : Cool D m a v :=
  ⟨fun x i => (h.reg x i).lower (by exact_mod_cast le),
   fun w hw => h.bound w (hw.trans le)⟩

theorem Cool.raise (h : Cool D n a v) (le : a ≤ c) : Cool D n c v :=
  ⟨h.reg, fun w hw x hx => (h.bound w hw x hx).trans le⟩

theorem Cool.value (h : Cool D n a v) {x} (hx : x ∈ D) : ‖v x‖ ≤ a :=
  h.bound [] (Nat.zero_le _) x hx

theorem Pass.cool (p : Pass D n u v) (h : ∀ i, Cool D n a (u i)) :
    Cool D n a v :=
  ⟨p.reg, fun w hw x hx => le_of_tendsto
    ((p.one hx).cv w (by exact_mod_cast hw)).norm
    (Eventually.of_forall fun _ => (h _).bound w hw x hx)⟩

theorem cool_sym (G : Gauge) {D : ℋ (Set (X 4))} {u : ℋ (Field E)}
    {c : ℋ ℝ} (h : Ev (Cool D n c u)) {x : ℋ (X 4)} (hx : Ev (x ∈ D)) :
    G.Sym n u x (fun _ => 1) c := by
  refine ⟨(fun m le => (h.and hx).mono fun p => (p.1.reg _ p.2).lower le), ?_⟩
  intro w hw _
  apply Gauge.Dom.of_le
  evt [h, hx] with p q
  simpa [List.map_const'] using (p.bound w (by exact_mod_cast hw) _ q).trans (le_abs_self _)

theorem sym_cool (K : Scale) {D : ℋ (Set (X 4))} {u : ℋ (Field E)}
    {c : ℋ ℝ}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ D) → K.g.Sym n u x (fun _ => 1) c) :
    Ev (Cool D n (K.val * |c|) u) := by
  have r : Ev (COn n u D) :=
    Ev.forall_imp.mpr fun x hx => (h x hx).uc n le_rfl
  have b : Ev (Bound n (K.val * |c|) D u) := by
    refine Ev.forall_words fun w hw => Ev.forall_imp.mpr fun x hx => ?_
    simpa [List.map_const'] using (h x hx).bound w (by exact_mod_cast hw) (by trivial) 1 zero_lt_one
  exact (r.and b).mono fun p => ⟨p.1, p.2⟩

theorem pass_global [FiniteDimensional ℝ E] (h : ∀ i, Cool univ (n+1) a (u i)) :
    ∃ v, Pass univ n u v := by
  obtain ⟨v, r⟩ := exists_cvJet (k := (n : ℕ∞)) (f := u Cur.n) isOpen_univ (by
    intro y _ x _
    rw [← Nat.cast_add_one]
    exact (cool_sym ordinary (Ev.all (h Cur.n)) (Ev.all (mem_univ _))).mono (Gauge.Dom.const a))
  exact ⟨v, ⟨fun _ _ => r _ (mem_univ _) _⟩⟩

/-- Compactness of fields on D (fixed representative)
with uniform bounds, at level n (one lower than bounds). -/
def CompactPass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (X 4)) (n : ℕ) :=
  ∀ {u : ℕ → Field E} {a}, (∀ i, Cool D (n+1) a (u i)) → ∃ v, Pass D n u v

theorem valid_agree [CompleteSpace E] {H : Harbor 4} (ok : H.Valid)
    (h : COn k v H.D) (w : List (Fin 4)) (le : w.length ≤ k)
    {x} (m : x ∈ H.D) :
    pds w (H.extend v) x = pds w v x :=
  ok.extend_pds (fun _ i => h _ i.1) m w le

theorem pass_transfer [CompleteSpace E] {H : Harbor 4} (ok : H.Valid)
    (h : ∀ i, COn k (u i) H.D) (p : Pass univ k (fun i => H.extend (u i)) v) :
    Pass H.D k u v := by
  constructor
  intro x y m _ cv
  have j := p.jet (Ev.all (mem_univ _)) (mem_univ _) cv
  exact ⟨fun i l => m.mono fun hx => (h _ _ hx).lower l,
    j.reg, fun w le => (j.cv w le).congr_ev (m.mono fun hx => valid_agree ok (h _) w le hx)⟩

/-- Fixed n, vary representatives. Extract compactness through
boundary by extending (uniform extension bound, at each successful
representative, via Harbor). -/
theorem safe_compact [FiniteDimensional ℝ E] {H : ℋ (Harbor 4)} {K : Scale}
    (safe : K.Safe H) (n : ℕ) : Ev (CompactPass E H.D n) := by
  have bound : Ev (∀ (u : Field E) a, Cool H.D (n+1) a u →
      Cool univ (n+1) (K.val*|a|) (H.extend u)) :=
    Ev.forall_iff.mpr fun u => Ev.forall_imp.mpr fun a c =>
      sym_cool K (fun _ _ => safe.extend_sym (K.const_mag (by norm_num : (1 : ℝ) ≠ 0)).2
        (fun _ i => cool_sym _ c (i.mono fun m => m.1)))
  evt [safe.1, bound] with ok b
  intro u a h
  obtain ⟨v, p⟩ := pass_global (fun i => b _ _ (h i))
  exact ⟨v, pass_transfer ok (fun i => ((h i).lower (Nat.le_succ n)).reg) p⟩

/- Any limit representative with the same restriction will work;
we will arrange canonical extension of the full metric. -/

theorem valid_ext [CompleteSpace E] {H : Harbor 4} (ok : H.Valid) {v' : Field E}
    (ev : EqOn v v' H.D) : H.extend v = H.extend v' :=
  funext fun _ => ok.extend_congr (fun _ h => ev h.1)

theorem valid_pds [CompleteSpace E] {H : Harbor 4} (ok : H.Valid) {v' : Field E}
    (hv : COn k v H.D) (hv' : COn k v' H.D) (ev : EqOn v v' H.D)
    (w : List (Fin 4)) (le : w.length ≤ k) : EqOn (pds w v) (pds w v') H.D := by
  intro x hx
  rw [← valid_agree ok hv _ le hx, ← valid_agree ok hv' _ le hx, valid_ext ok ev]

theorem Pass.limit [CompleteSpace E] {H : Harbor 4} (ok : H.Valid) {v' : Field E}
    (p : Pass H.D k u v) (hv' : COn k v' H.D) (ev : EqOn v v' H.D) :
    Pass H.D k u v' := by
  constructor
  intro x y m n c
  have j := p.jet m n c
  refine ⟨j.uc, hv' _ n, fun w le => ?_⟩
  rw [← valid_pds ok p.reg hv' ev w le n]
  exact j.cv w le

/-- Refinement for increments to g: can take a Pass limit v with
full field g+v canonically extended off D. Then equalities of such
increments on D will give global equalities. -/
theorem compact_inc [CompleteSpace E] {H : Harbor 4} (ok : H.Valid)
    (cp : CompactPass E H.D n) {g : Field E} (reg : COn n g H.D)
    (h : ∀ i, Cool H.D (n+1) a (u i)) :
    ∃ v, Pass H.D n u v ∧ Cool H.D n a v ∧ H.extend (g+v) = g+v := by
  obtain ⟨v, p⟩ := cp h
  let t := H.extend (g+v) - g
  have e : EqOn v t H.D := by
    intro x hx
    rw [show t x = H.extend (g+v) x - g x from rfl, ok.extend_eq _ hx,
      Pi.add_apply, add_sub_cancel_left]
  have pt : Pass H.D n u t := p.limit ok (fun x m =>
    (ok.extend_cAt (fun _ i => ((reg _ i.1).add (p.reg _ i.1)))).sub (reg x m)) e
  exact ⟨t, pt, pt.cool (fun i => (h i).lower (Nat.le_succ n)),
    (valid_ext ok (show EqOn (g+v) (g+t) H.D from fun _ m => congrArg (_ + ·) (e m))).symm.trans
      (add_sub_cancel _ _).symm⟩

/-! ### Picard limit -/

section
variable [Epoch] [Cur] {G : TenF}

@[expose] public def Solves (g : TenF) := EqOn (law.F g) 0 (work 20)

def Canonical (g : TenF) := (workH 20).extend g = g

/-- Search space for an exact solution near G at level n. -/
def Space (G : TenF) (n : ℕ) (a : ℝ) :=
  {g : TenF | Canonical g ∧ Solves g ∧ Cool (work 20) n a (g-G)}

theorem Ancient.lower {v} (h : Ancient G n a v) (le : m ≤ n) :
    Ancient G m a v :=
  ⟨fun j => Cool.lower (h.1 j) le, h.2⟩

theorem Ancient.tail {v} (h : Ancient G n a v) : Ancient G n a (fun j => v (j+1)) :=
  ⟨fun j => h.1 (j+1), fun j => h.2 (j+1)⟩

/-- Within one representative: finite chains, back-indexed
(`u i j` is link j of chain of extent i). Limit at each j gives a
backwards-infinite chain; uniqueness implies equality to the tail,
so Picard recurrence on the nose gives exact equation. -/
theorem ancient_solution [Laws] (ok : (workH 20).Valid) (many : 2 ≤ n) (high : m ≤ n)
    (s : Scene (work 20) G) (reg : COn n G (work 20))
    (safe : ∀ v, Cool (work 20) n a v → Seat (work 20) G v)
    (cp : CompactPass (Ten ℝ) (work 20) n)
    (finite : FiniteChains G (n+1) a) (unique : UniqueChains G m a) :
    (Space G n a).Nonempty := by
  choose u h recurs using finite
  have ex (j) : ∃ v, Pass (work 20) n (fun i => u i j) v ∧ Cool (work 20) n a v ∧
      Canonical (G+v) :=
    compact_inc ok cp reg (fun i => h i j)
  choose v p cool can using ex
  have anc : Ancient G n a v := by
    refine ⟨cool, fun j x hx => ?_⟩
    have le : (2 : ℕ∞) ≤ n := by exact_mod_cast many
    refine s.recurs ((p _).lower le) ((p _).lower le) (safe _ (cool _)).temp_add hx ?_
    obtain ⟨d, hd⟩ := exists_nat_gt (-x 0)
    filter_upwards [eventually_gt_atTop j, eventually_ge_atTop d] with i lt ge
    exact recurs i j lt x hx (neg_le.mp (hd.le.trans (by exact_mod_cast ge)))
  have shift := unique _ _ (anc.lower high) (anc.tail.lower high) 0
  have eq : v 0 = v 1 :=
    add_left_cancel ((can 0).symm.trans ((valid_ext ok
      (show EqOn (G+v 0) (G+v 1) (work 20) from
        fun _ m => congrArg (_ + ·) (shift m))).trans (can 1)))
  refine ⟨G+v 1, can _, fun x hx => ?_, by simpa using cool 1⟩
  have d := anc.2 0 x hx
  rw [eq] at d
  rw [(safe _ (cool _)).exact_step hx]
  exact d
end

theorem low_cool {D : ℋ (Set (X 4))} {u : ℋ (Field E)} {q : ℝ}
    (h : (View.of K D).Low n q u) :
    Ev (Cool D n (K.val^(q+1)) u) := by
  have c := sym_cool K (n := n) (D := D) (c := 1 * K.val ^ q) (fun _ m => h _ m)
  evt [c]
  simpa only [one_mul, abs_of_pos (Real.rpow_pos_of_pos K.pos _),
    Real.rpow_add K.pos, Real.rpow_one, mul_comm K.val] using c

theorem tiny_le {a : ℋ ℝ} (s : K.Negl a) (q : ℝ) :
    Ev (a ≤ K.val ^ q) :=
  (s (q-1) q (sub_lt_self _ zero_lt_one)).mono (fun h => (le_abs_self _).trans h)

theorem null_cool {D : ℋ (Set (X 4))} {u : ℋ (Field E)}
    (h : (View.of K D).Null u) (n : ℕ) (q : ℝ) :
    Ev (Cool D n (K.val^q) u) := by
  simpa only [sub_add_cancel] using low_cool (h n (q-1))

theorem tiny_radius {P : ℋ (ℝ → Prop)}
    (h : ∀ q : ℝ, Ev (P (K.val^q))) :
    ∃ a : ℋ ℝ, K.Negl a ∧ Ev (P a) := by
  obtain ⟨q, low, p⟩ := Spillover.extract atBot (fun q : ℝ => P (K.val^q))
    (Eventually.of_forall h).frequently
  refine ⟨K.val^q, fun _ c _ => ?_, p⟩
  evt [low.ev (eventually_le_atBot c)] with l
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le l

theorem high_cool {D : ℋ (Set (X 4))} {u : ℋ (Field E)}
    {N : ℋ ℕ} (high : Follows N atTop)
    (h : Ev (Cool D N (K.val^(-(N : ℝ))) u)) :
    (View.of K D).Null u := by
  intro n q x hx
  change K.g.Sym _ _ _ _ (1 * K.val ^ q)
  simp only [one_mul]
  refine cool_sym K.g ?_ (D := D) hx
  have big : Follows (fun [Cur] => (N : ℝ)) atTop := tendsto_natCast_atTop_atTop.comp high
  evt [h, high.ev (eventually_ge_atTop n), big.ev (eventually_ge_atTop (-q))] with c ge l
  exact (c.lower ge).raise (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mp l))

section

variable [Epoch] [Desk] [Ladder] {G g : ℋ TenF}

theorem Near.safe (s : Near 20 G) {a : ℋ ℝ} (tiny : K.Negl a) (n : ℕ) (le : 2 ≤ n) :
    Ev (∀ v, Cool (work 20) n a v → Seat (work 20) G v) := by
  refine Ev.forall_imp.mpr fun v c => ?_
  have t : Ev (∀ x ∈ work 20, Temp (G+v) x) := by
    refine Ev.forall_imp.mpr fun x m => ?_
    obtain ⟨g0, cv, ht⟩ := s.cv x m
    have nv : Cv (v x) 0 := by
      refine Scale.Bd.cv_of_neg (K := K) (b := -1) (Scale.Bd.of_le ?_) (by norm_num)
      evt [c, tiny_le tiny (-1), m] with h lt m
      exact (h.value m).trans lt
    have sum : Cv ((G+v) x) g0 := by simpa using cv.add nv
    exact sum.ev (temporal_eventually ht)
  evt [c, t, width20.tube, width20.read, s.reg 2, s.temp] with c t tube read reg temp
  exact ⟨tube, read, reg, (c.lower le).reg, temp, t⟩

theorem Near.scene (s : Near 20 G) :
    Ev (Scene (work 20) G) := by
  evt [width20.read, s.spot 0] with p q
  exact ⟨p, q⟩

omit [Ladder] in
theorem safe20 : K.Safe (workH 20) := Desk.rims.work_safe width20.level

/-- Exact solution with all-orders estimates of negligible error. -/
structure ExactOn (G g : ℋ TenF) : Prop where
  equation : Ev (Solves g)
  null : (workV 20).Null (g-G)

/-- Diagonalize solutions with arbitrarily high levels. -/
theorem Core.exact_on (b : Core G) : ∃ g : ℋ TenF, ExactOn G g ∧ Ev (Canonical g) := by
  have near := (entry b.toOuterInput).inner
  obtain ⟨m, un⟩ := b.unique
  let target : ℋ (ℕ → Prop) := fun n => (Space G n (K.val ^ (-(n : ℝ)))).Nonempty
  have success : ∀ᶠ n in atTop, Ev (target n) := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop m] with n le high
    obtain ⟨a, tiny, _, finite⟩ := b.chains (n+1)
    evt [laws, safe20.1, near.scene, near.reg n, near.safe tiny n le,
      safe_compact (E := Ten ℝ) safe20 n, finite, un a tiny, tiny_le tiny (-(n : ℝ))]
      with hs ok s reg safe cp f u bound
    obtain ⟨g, c, sol, estimate⟩ := ancient_solution ok le high s reg safe cp f u
    exact ⟨g, c, sol, estimate.raise bound⟩
  obtain ⟨n, high, found⟩ := Spillover.extract atTop target success.frequently
  obtain ⟨g, d⟩ := Ev.exists_iff.mp found
  exact ⟨g, ⟨d.mono (fun p => p.2.1), high_cool high (d.mono fun p => p.2.2)⟩,
    d.mono fun p => p.1⟩

/-- Uniqueness by a constant-chain argument; `tiny_radius` picks
a common negligible radius for two errors. -/
theorem Core.same (b : Core G) (s : ExactOn G g) {g' : ℋ TenF} (s' : ExactOn G g') :
    Ev (EqOn g g' (work 20)) := by
  have near := (entry b.toOuterInput).inner
  obtain ⟨m, un⟩ := b.unique
  let n := max 2 m
  obtain ⟨a, tiny, p⟩ := tiny_radius (P := fun a =>
      Cool (work 20) n a (g-G) ∧ Cool (work 20) n a (g'-G))
    (fun q => (null_cool s.null n q).and (null_cool s'.null n q))
  evt [laws, s.equation, s'.equation, p, near.safe tiny n (le_max_left ..), un a tiny]
    with hs e f both safe uniq
  have chain (z) (sol : Solves z) (c : Cool (work 20) n a (z-G)) :
      Ancient G m a (fun _ => z-G) := by
    refine Ancient.lower ⟨fun _ => c, fun _ x hx => ?_⟩ (le_max_right ..)
    rw [RecAt, ← (safe _ c).exact_step hx, add_sub_cancel]
    exact sol hx
  have shift := uniq _ _ (chain g e both.1) (chain g' f both.2) 0
  exact fun x m => sub_left_injective (show g x-G x = g' x-G x from shift m)

theorem Core.periodic (b : Core G) (s : ExactOn G g) (can : Ev (Canonical g)) :
    Ev (Cyl.Periodic g T) := by
  let t : ℋ ℝ := (1 : ℤ)*T
  have step : ExactOn G (shift t g) := by
    refine ⟨?_, View.Null.trans (g := shift t G) ((width20.batch 1).null s.null)
      ((b.repeats 1).restrict width25.big)⟩
    evt [s.equation, width20.echo, laws] with eq echo hs
    intro x m
    rw [← batch_F]
    exact eq ((echo 1 x).mpr m)
  evt [safe20.1, b.same step s, width20.echo, can] with ok same echo canonical
  have move := ok.extend_translate (echo 1) g
  have ident := valid_ext ok same
  have p : Cyl.Periodic ((workH 20).extend g) t :=
    fun x => (move x).trans (congrFun ident x)
  unfold Canonical at canonical
  simpa only [canonical, t, Int.cast_one, one_mul] using p

end

/-! ### Exact kernels and decay -/

theorem valid_zero [CompleteSpace E] {H : Harbor 4} (ok : H.Valid)
    (hv : COn k v H.D) (z : EqOn v 0 H.D)
    (w : List (Fin 4)) (le : w.length ≤ k) :
    EqOn (pds w v) 0 H.D := by
  exact fun _ m => (valid_pds ok hv (fun _ _ => contDiffAt_const) z w le m).trans (pds_zero _)

theorem bound_mono {U : Set (X 4)} (h : Bound n a D v) (s : U ⊆ D) :
    Bound n a U v := fun w hw _ m => h w hw _ (s m)

section
variable [Epoch] [Cur] {g : TenF} {e : Job} {h : e.Field}

theorem uniform (ex : ExactBound n g) (reg : COn (n+10 : ℕ) h (work 20))
    (preBound : ∀ t, ∃ M, Bound (n+10) M (pre t) h)
    (na : 0 ≤ a) (res : Bound (n+4) a (work 20) (op e g h)) :
    ∃ C, Cool (work 20) n (C*a) h := by
  obtain ⟨C, _, ap⟩ := ex
  exact ⟨C, reg.lower (by exact_mod_cast Nat.le_add_right ..), fun w hw x m =>
    ap e (x 0) h reg (preBound _) a na (bound_mono res (fun _ i => i.1)) w hw x ⟨m, le_rfl⟩⟩

theorem exact_kernel [Laws] (ok : (workH 20).Valid)
    (spot : ∀ x ∈ work 20, Spot (n+4 : ℕ) g x)
    (ex : ExactBound n g) (c : Cool (work 20) (n+10) a h)
    (ker : EqOn (op e g h) 0 (work 20)) :
    EqOn h 0 (work 20) := by
  have eq := valid_zero ok (k := (n+4 : ℕ)) (fun x m =>
      (spot x m).op ((c.reg x m).lower (by exact_mod_cast (show n+4+2 ≤ n+10 by omega))))
    ker
  obtain ⟨C, lim⟩ := uniform ex c.reg
    (fun _ => ⟨_, bound_mono c.bound fun _ i => i.1⟩) le_rfl
    (fun w hw x m => by rw [eq w (by exact_mod_cast hw) m]; exact norm_zero.le)
  rw [mul_zero] at lim
  exact fun _ m => norm_le_zero_iff.mp (lim.value m)

theorem low_zero [CompleteSpace E] {v : Field E}
    (ok : (workH 20).Valid) (reg : COn 1 v (work 20))
    (z : EqOn v 0 (work 20)) : EqOn (low v) 0 (work 20) :=
  fun _ m => Prod.ext (z m) (funext fun i => valid_zero ok reg z [i] le_rfl m)

end

/-- Exact solution satisfies the constraint: constraint propagation
comes from Bianchi machinery upstream; here use that globally
bounded homogeneous solutions vanish (`exact_kernel`). -/
theorem Near.no_constraint [Epoch] [Desk] [Ladder] {g : ℋ TenF} (s : Near 20 g)
    (sol : Ev (Solves g)) (ex : Ev (ExactBound n g)) :
    Ev (EqOn (law.C g) 0 (work 20)) := by
  evt [laws, safe20.1, ex, s.spot (n+4), s.propagation, s.temp, sol,
    low_cool ((s.cost_C.trade (n+10)).low),
    low_cool (((s.stress_band s.cost_F.bd).trade 1).low)]
    with hs ok ex' spot prop temp eq cool stress
  apply exact_kernel (e := .c) ok spot ex' cool
  have zero := low_zero ok stress.reg (fun x m => by
    rw [substance (temp x m), eq m, Pi.zero_apply, map_zero])
  intro x m
  rw [prop x m, zero m, Pi.zero_apply, map_zero, neg_zero]
  rfl

theorem bound_pre {U : Set (X 4)} (t : ℝ)
    (cp : IsCompact (D ∩ {x | x 0 ∈ Icc 1 t})) (s : U ⊆ D)
    (reg : COn n v D)
    (early : ∀ x, x 0 < 1 → v x = 0)
    (late : ∀ x ∈ U, t < x 0 → ∀ w : List (Fin 4), w.length ≤ n → pds w v x = 0) :
    ∃ c, 0 ≤ c ∧ Bound n c U v := by
  let W := {w : List (Fin 4) | w.length ≤ n}
  have : Finite W := List.finite_length_le _ _
  choose b bd using fun w : W => cp.exists_bound_of_continuousOn (f := pds w v)
    (fun x hx => ((reg x hx.1).pds (l := 0) w
      (by rw [zero_add]; exact_mod_cast w.property)).continuousAt.continuousWithinAt)
  obtain ⟨c, hi⟩ := Finite.exists_le b
  refine ⟨max 0 c, le_max_left .., fun w hw x m => ?_⟩
  rcases lt_or_ge (x 0) 1 with l | l
  · have z : v =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds l)).mono early
    rw [pds_congr _ z, show pds w (0 : Field E) x = 0 from pds_zero _, norm_zero]
    exact le_max_left ..
  rcases lt_or_ge t (x 0) with r | r
  · rw [late x m r w hw, norm_zero]
    exact le_max_left ..
  exact ((bd ⟨w, hw⟩ x ⟨s m, l, r⟩).trans (hi _)).trans (le_max_right ..)

theorem keep_cat (t : ℝ) {x} (hv : CAt k v x) : CAt k (keep t v) x :=
  ContDiffAt.smul (CAt.lower (fade_cd t).contDiffAt le_top) hv

theorem late_pds [CompleteSpace E] {H : Harbor 4} (ok : H.Valid)
    (hv : COn n v H.D) (t : ℝ)
    (z : ∀ x ∈ H.D, t < x 0 → v x = 0)
    (x) (m : x ∈ H.D) (l : t+1 < x 0) (w : List (Fin 4)) (le : w.length ≤ n) :
    pds w v x = 0 := by
  rw [← pds_congr _ (keep_eq v l)]
  refine valid_zero ok (fun x m => keep_cat t (hv x m)) ?_ w (by exact_mod_cast le) m
  intro y i
  rw [keep, Pi.zero_apply]
  rcases lt_or_ge t (y 0) with a | a
  · rw [z y i a, smul_zero]
  · rw [fade_zero a, zero_smul]

section
variable [Epoch] [Cur]

/-- Forward regular homogeneous linear solutions decay, in the
sense that at each point their period-translates tend to zero. -/
@[expose] public def observed (g : TenF) (n : ℕ) :=
  ∀ h : TenF, COn n h (work 20 ∩ {x | 0 ≤ x 0}) →
    (∀ x ∈ work 20, 0 ≤ x 0 → law.linF g h x = 0) →
    ∀ x ∈ work 20, Tendsto (fun k : ℕ => shift (k*T) h x) atTop (𝓝 0)

/-- Package of facts for linear decay at one representative,
including exact a priori estimates at two levels. -/
structure Frame (n : ℕ) (g : TenF) : Prop where
  patch : readPatch ⊆ work 20
  ok : (workH 20).Valid
  cp (t : ℝ) : IsCompact (work 20 ∩ {x | x 0 ∈ Icc 1 t})
  compact : CompactPass (Ten ℝ) (work 20) (n+10)
  spots : ∀ x ∈ work 20, Spot (n+15 : ℕ) g x
  high : ExactBound (n+11) g
  low : ExactBound n g
  periodic : Cyl.Periodic g T
  echo (i : ℤ) : ∀ x, x + X.cons (i*T) 0 ∈ work 20 ↔ x ∈ work 20

variable [Laws] {g : TenF}

omit [Laws] in
theorem Frame.spot (f : Frame n g) (le : k ≤ (n+15 : ℕ)) :
    ∀ x ∈ work 20, Spot k g x :=
  fun x m => ⟨(f.spots x m).temp, (f.spots x m).reg.lower le⟩

omit [Laws] in
theorem Frame.scene (f : Frame n g) : Scene (work 20) g :=
  ⟨f.patch, f.spot zero_le⟩

theorem Frame.lin (s : Frame n g) {x} (m : x ∈ work 20) {h : TenF} (r : CAt 2 h x) :
    law.linF g h x = op .red g h x :=
  target_eq (e := .red) (s.spots _ m).temp (fun _ i => (s.spots _ (s.patch i)).temp) r

/-- Cut off from early times. Residual now bounded (supported
on finite times); get global bound at a lower level by prefix
estimates. Equation still homogeneous late. -/
theorem Frame.bdd (f : Frame n g) {h : TenF}
    (r : COn (n+21 : ℕ) h (work 20 ∩ {x | 0 ≤ x 0}))
    (ker : ∀ x ∈ work 20, 0 ≤ x 0 → law.linF g h x = 0) :
    (∃ c, Cool (work 20) (n+11) c (keep 1 h)) ∧
      (∀ x ∈ work 20, 2+2*Δ < x 0 → op .red g (keep 1 h) x = 0) := by
  have reg : COn (n+21 : ℕ) (keep 1 h) (work 20) := by
    intro x m
    rcases lt_or_ge (x 0) 1 with l | l
    · exact CAt.congr contDiffAt_const (keep_zero h l)
    · exact keep_cat 1 (r x ⟨m, zero_le_one.trans l⟩)
  have z (x) (m : x ∈ work 20) (l : 2+2*Δ < x 0) : op .red g (keep 1 h) x = 0 := by
    have hx : 0 ≤ x 0 := by linarith only [l, Δ_pos]
    have hx' := (r x ⟨m, hx⟩).lower (show (2 : ℕ∞) ≤ _ by exact_mod_cast (by omega : 2 ≤ n+21))
    rw [op_keep_eq (e := .red) (x := x) (t := 1) g h (by linarith only [l]),
      ← f.lin m hx', ker x m hx]
  have rhs : COn (n+15 : ℕ) (op .red g (keep 1 h)) (work 20) :=
    fun x m => (f.spots x m).op ((reg x m).lower (by exact_mod_cast (by omega : n+15+2 ≤ n+21)))
  obtain ⟨c, pos, res⟩ := bound_pre _ (f.cp _) Subset.rfl rhs
    (fun _ l => op_keep_zero _ _ l) (late_pds f.ok rhs _ z)
  obtain ⟨_, c⟩ := uniform (e := .red) f.high reg (fun t => by
    obtain ⟨_, _, bd⟩ := bound_pre (U := pre t) t (f.cp t) (fun _ i => i.1) reg
      (fun _ l => (keep_zero h l).self_of_nhds)
      (fun _ i l => absurd i.2 (not_le.mpr l))
    exact ⟨_, bd⟩) pos res
  exact ⟨⟨_, c⟩, z⟩

theorem Frame.translation (f : Frame n g) (k : ℕ) {v : TenF} {x}
    (r : COn 2 v (work 20)) (m : x ∈ work 20) :
    op .red g (shift (k*T) v) x = shift (k*T) (op .red g v) x := by
  have m' : x + X.cons (k*T) 0 ∈ work 20 := by simpa using (f.echo k x).mpr m
  have b := batch_lin k g v
  have geq : shift (k*T) g = g := funext (f.periodic.nat_mul k)
  rw [Int.cast_natCast, geq] at b
  rw [← f.lin m ((shift_cAt_iff ..).mpr (r _ m')), ← b, shift, f.lin m' (r _ m')]
  rfl

/-- Translate any globally bounded high-order perturbation solving the
homogeneous equation late. Each translation-limit is in the kernel. -/
theorem Frame.shift_decay (f : Frame n g) {v : TenF}
    (c : Cool (work 20) (n+11) a v) (t : ℝ)
    (ker : ∀ x ∈ work 20, t < x 0 → op .red g v x = 0)
    {x} (m : x ∈ work 20) :
    Tendsto (fun k : ℕ => shift (k*T) v x) atTop (𝓝 0) := by
  by_contra fail
  obtain ⟨S, s, bad⟩ := not_tendsto_iff_exists_frequently_notMem.mp fail
  choose j le out using frequently_atTop.mp bad
  let τ := fun i => (j i : ℝ)*T
  let u := fun i => shift (τ i) v
  have top : Tendsto τ atTop atTop := (tendsto_natCast_atTop_atTop.comp
    (show Tendsto j atTop atTop from tendsto_atTop_mono le tendsto_id)).atTop_mul_const T_pos
  have mem (i y) (m : y ∈ work 20) : y + X.cons (τ i) 0 ∈ work 20 := by
    simpa using (f.echo (j i) y).mpr m
  have cool (i) : Cool (work 20) (n+11) a (u i) := by
    refine ⟨fun y m => (shift_cAt_iff ..).mpr (c.reg _ (mem i y m)), fun w le y m => ?_⟩
    rw [show u i = shift (τ i) v from rfl, pds_shift]
    exact c.bound w le _ (mem i _ m)
  obtain ⟨w, p⟩ := f.compact cool
  have opw := f.scene.operator (e := .red) (p.lower (by exact_mod_cast (by omega : 2 ≤ n+10)))
  have kerw : EqOn (op .red g w) 0 (work 20) := by
    intro y m
    apply tendsto_nhds_unique_of_eventuallyEq (opw.cvt m) tendsto_const_nhds
    have late := top.eventually (eventually_gt_atTop (t-y 0))
    filter_upwards [late.filter_mono lim_top] with i hi
    dsimp only [u]
    rw [f.translation _ (c.reg.lower (by exact_mod_cast (by omega : 2 ≤ n+11))) m]
    exact ker _ (mem i y m) (by rw [tick_time]; linarith only [hi])
  have zero := exact_kernel f.ok (f.spot (by exact_mod_cast (by omega : n+4 ≤ n+15)))
    f.low (p.cool (fun i => (cool i).lower (by omega))) kerw m
  obtain ⟨i, h⟩ := ((p.cvt m).eventually (show S ∈ 𝓝 (w x) by rwa [zero])).exists
  exact out i h

theorem Frame.observed (f : Frame n g) : observed g (n+21) := by
  intro h r ker x m
  obtain ⟨⟨_, cool⟩, late⟩ := f.bdd r ker
  refine (f.shift_decay cool _ late m).congr' ?_
  have top : Tendsto (fun i : ℕ => i*T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const T_pos
  filter_upwards [top.eventually (eventually_gt_atTop (1+1-x 0))] with i hi
  exact (keep_eq (t := 1) (x := x + X.cons (i*T) 0) h (by
    rw [tick_time]; exact (sub_lt_iff_lt_add'.mp hi))).self_of_nhds

end

variable [Epoch]

/-- Exact periodic reduced solution, with control, constraint and
linear decay. See `Outer.Result` for the resulting pad data. -/
public structure Sealed (g : ℋ TenF) : Prop where
  near : Near 20 g
  equation : Ev (Solves g)
  periodic : Ev (Cyl.Periodic g T)
  band : (workV 20).Band 0 1 (-0.9*b) (g-gStar)
  constraint : Ev (EqOn (law.C g) 0 (work 20))
  decay : ∃ n : ℕ, 100*J ≤ n ∧ Ev (observed g n)

theorem work_compact [Desk] :
    Ev (∀ t, IsCompact (work 20 ∩ {x | x 0 ∈ Icc 1 t})) := by
  obtain ⟨_, _, p⟩ := width20.props
  evt [width20.tube, p] with tube prop
  intro t
  exact (Cyl.slab_compact (I := Icc 1 t) isCompact_Icc).of_isClosed_subset
    (prop.closed.inter (isClosed_Icc.preimage (continuous_apply 0)))
    (fun _ i => Cyl.slab_mem.mpr ⟨tube i.1, i.2⟩)

public theorem sealed [Desk] [Ladder] {G : ℋ TenF} (core : Core G) : ∃ g : ℋ TenF, Sealed g := by
  obtain ⟨g, s, can⟩ := core.exact_on
  have near := (entry core.toOuterInput).inner.change s.null
  have period := core.periodic s can
  obtain ⟨m, lin⟩ := core.linear s.null
  refine ⟨g, near, s.equation, period, ?_, near.no_constraint s.equation (lin _ le_rfl), ?_⟩
  · exact (s.null.band.add (core.band.restrict width25.big)).congr
      (Ev.all (funext fun _ => sub_add_sub_cancel ..))
  let n := max m (100*J)
  refine ⟨n+21, by unfold n; omega, ?_⟩
  have le : m ≤ n := le_max_left ..
  evt [laws, width20.read, safe20.1, work_compact,
    safe_compact (E := Ten ℝ) safe20 (n+10), near.spot (n+15),
    lin (n+11) (by omega), lin n le, period, width20.echo]
    with hs patch ok cp compact spots high low per echo
  exact Frame.observed ⟨patch, ok, cp, compact, spots, high, low, per, echo⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
