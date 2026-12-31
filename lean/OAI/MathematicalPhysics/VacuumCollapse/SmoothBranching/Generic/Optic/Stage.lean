module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic.Tracing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cluster

/-!
# Tests at incidences

Suppose a number of rays hit a given event, in different
directions. The event and an optional hyperplane are prescribed
with `w` parameters (possibly also depending on the metric).
The rays in question are lone working rays, not marked, on
leaves with traced labels or central leaves.

Each ray can claim a certain fee according to multiplicity of
projection, and more for coincidence with the hyperplane. Then,
generically, **the sum of fees is bounded by w**, provided the
prescription is quiet for each of the rays.

We use the optical tests, one row per ray, with auxiliary variables
for points on the sheets. When probing a putative linear relation on
all the rows, we can activate one ray private from all the others of
the relation, using the echo order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Hb hiding Phase Program
open Code Bichar Geometry Cal Stab Kick _root_.Filter Topology _root_.Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open Leaf Cluster Optic.Shape
open scoped Hall Battery

section

/-! ## What to ask per ray -/

scoped instance : Countable Flag :=
  Function.Injective.countable (f := fun f : Flag => (f.face, f.axis, f.curl, f.m))
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

/-- Position, metric at event, plane. -/
abbrev Point := V 3 × Mat 4 4 × V 4

def Claim := Face ⊕ (Flag × Option ℚ)
instance : Countable Claim := by unfold Claim; infer_instance

namespace Claim

def dim : Claim → ℕ
  | .inl _ => 2
  | .inr _ => 1

def strip (f : Flag) (seed : Option ℚ) : Shape :=
  ⟨f.m+1, if seed.isSome then f.m else 0, false⟩

def shape : Claim → Shape
  | .inl _ => large
  | .inr (f,seed) => strip f seed

abbrev Params (c : Claim) := V c.dim

def pick : (c : Claim) → Point × c.Params → U
  | .inl _, (_,v) => (v (0 : Fin 2), v (1 : Fin 2))
  | .inr (f,_), (p,v) => (f.x p.1, v (0 : Fin 1))

def blind (f : Face) (s : V 3) (v : V 2) : large.Row :=
  let c := (front f).coord s
  jet (c.1 - (v 0 * c.2 0 + v 1 * c.2 1)) (-c.2 0, -c.2 1) 0 0 0

def val (f : Flag) (s : V 3) (v : ℝ) : ℕ → ℝ
  | 0 => ((front f.face).coord s).1 - v * f.y s + f.c * f.y s ^ 2 / 2
  | 1 => -f.y s
  | _ + 2 => 0

def bonus (f : Flag) (q : ℚ) (p : Point) (v : ℝ) (i : ℕ) :=
  iteratedFDeriv ℝ i (fun w => f.solve q (p.2.1, p.2.2, f.y p.1, w)) v (fun _ => 1)

def mixed (f : Flag) (q : Option ℚ) (p : Point) (v : ℝ) : (strip f q).Row :=
  Sum.elim (fun i => val f p.1 v i)
    (Sum.elim (fun i => bonus f (q.getD 0) p v i) (fun _ => 0))

def goal : (c : Claim) → Point × c.Params → c.shape.Row
  | .inl f, (p,v) => blind f p.1 v
  | .inr (f,q), (p,v) => mixed f q p (v (0 : Fin 1))

open scoped _root_.ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : E → V 3} {e : E} {k : ℕ∞ω}

lemma coord (f : Face) (h : ContDiffAt ℝ k s e) :
    ContDiffAt ℝ k (fun x => (front f).coord (s x)) e :=
  (Cut.affine_coord _ _).contDiffAt.comp e h

lemma y (f : Flag) (h : ContDiffAt ℝ k s e) : ContDiffAt ℝ k (fun x => f.y (s x)) e :=
  contDiffAt_pi.mp (coord f.face h).snd f.axis.rev

lemma cd_blind (f : Face) {v : E → V 2} (h : ContDiffAt ℝ k s e) (g : ContDiffAt ℝ k v e) :
    ContDiffAt ℝ k (fun x => blind f (s x) (v x)) e := by
  have c := coord f h
  have d := contDiffAt_pi.mp c.snd
  have v := contDiffAt_pi.mp g
  exact cd_jet (c.fst.sub (((v 0).mul (d 0)).add ((v 1).mul (d 1))))
    ((d 0).neg.prodMk (d 1).neg) contDiffAt_const contDiffAt_const contDiffAt_const

lemma cd_val (f : Flag) {v : E → ℝ} (h : ContDiffAt ℝ k s e) (g : ContDiffAt ℝ k v e) (i) :
    ContDiffAt ℝ k (fun x => val f (s x) (v x) i) e := by
  have m := y f h
  rcases i with _|(_|_)
  · exact ((coord f.face h).fst.sub (g.mul m)).add
      ((contDiffAt_const.mul (m.pow 2)).div_const 2)
  · exact m.neg
  · exact contDiffAt_const
end

lemma cd_pick (c : Claim) : ContDiff ℝ 3 c.pick := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have k := contDiffAt_pi.mp (contDiffAt_snd (𝕜 := ℝ) (n := 3) (p := x))
  rcases c with f|⟨f,q⟩
  · exact (k (0 : Fin 2)).prodMk (k (1 : Fin 2))
  · exact (contDiffAt_pi.mp (coord f.face contDiffAt_fst.fst).snd f.axis).prodMk
      (k (0 : Fin 1))

lemma cd_mixed {f : Flag} (hm : f.m ≤ 4) {q : Option ℚ} {p : Point} {v : ℝ}
    (h : ∀ r, q = some r →
      ContDiffAt ℝ 8 (f.solve r) (p.2.1, p.2.2, f.y p.1, v)) :
    ContDiffAt ℝ 3 (Function.uncurry (mixed f q)) (p,v) := by
  apply contDiffAt_pi.mpr
  rintro (i|(i|i))
  · exact cd_val f contDiffAt_fst.fst contDiffAt_snd _
  · cases q with
    | none => exact Fin.elim0 i
    | some r =>
      refine cd_iterated_param (n := 8) (f := fun z : Point × ℝ =>
        fun w => f.solve r (z.1.2.1, z.1.2.2, f.y z.1.1, w)) (i := i) ?_
          contDiffAt_snd ?_ (fun _ => 1)
      · exact (h r rfl).comp ((p,v),v) (f := fun z =>
          (z.1.1.2.1, z.1.1.2.2, f.y z.1.1.1, z.2))
          (contDiffAt_fst.fst.snd.fst.prodMk (contDiffAt_fst.fst.snd.snd.prodMk
            ((y f contDiffAt_fst.fst.fst).prodMk contDiffAt_snd)))
      · have : i.val < f.m := i.isLt
        norm_cast; omega
  · exact Fin.elim0 i

end Claim

variable [Battery] {u : Arena}

namespace Place

variable (a : Place u)

/-- Prescribed stage, augmented with the metric. -/
def point (t : ℝ) (s : V 3) (n : V 4) : Point := (s, a.g (tx t s), n)

/-- Ordinary flight hitting the stage. -/
structure On (b : End) (x : Generic.Shot) (t : ℝ) (s : V 3) : Prop extends a.Lone b x where
  fighter : a.Fighter b x
  time : x.time = t
  pos : (a.d.dir b x).1 = s

structure Earn (b : End) (x : Generic.Shot) (P : Point) (k : ℕ)
    (c : Claim) (v : c.Params) (p : Patch) : Prop where
  fits : c.shape.Fits
  dim : k + c.dim ≤ Module.finrank ℝ c.shape.Row
  image : a.Image b x p
  pick : c.pick (P,v) = a.root b x p
  table : c.shape.table (p.leaf (a.book b x.node)) (a.root b x p) = c.goal (P,v)
  cd : ContDiffAt ℝ 3 c.goal (P,v)

def Fee (b : End) (x : Generic.Shot) (t : ℝ) (s : V 3) (n : V 4) (k : ℕ) :=
  ∃ c v p, a.Earn b x (a.point t s n) k c v p

variable {a} {b : End} {x : Generic.Shot} {t : ℝ} {s : V 3} {n : V 4}

lemma On.event (h : a.On b x t s) : a.d.event b x = tx t s := by
  rw [Generic.Scene.event, h.time, h.pos]

lemma On.agree (h : a.On b x t s) : a.i (tx t s) = a.g (tx t s) := by
  rw [← h.event]
  exact a.agree h.key

lemma On.quiet (h : a.On b x t s) :
    ∀ᶠ v in a.silence b x, u.panel.metric v (tx t s) = a.g (tx t s) := by
  rw [← h.event]
  exact h.fighter.quiet.mono fun _ e => e.self_of_nhds

lemma Image.dx {p} (h : a.Image b x p) :
    fderiv ℝ (p.leaf (a.book b x.node)) (a.root b x p) ex =
      (p.mode.normal (p.cut.chart (a.d.dir b x))).1 := by
  rw [h.gradient]; simp [ex]

lemma Image.dy {p} (h : a.Image b x p) :
    fderiv ℝ (p.leaf (a.book b x.node)) (a.root b x p) ey =
      (p.mode.normal (p.cut.chart (a.d.dir b x))).2 := by
  rw [h.gradient]; simp [ey]

lemma On.blind (h : a.On b x t s) (w : (a.book b x.node).Blind x.a) :
    a.Fee b x t s n 4 := by
  obtain ⟨f, g⟩ := h.dual w
  rw [← h.pos]
  let v := ((front f).chart (a.d.dir b x)).2
  refine ⟨.inl f, v, _, large_fits, by rw [finrank]; exact le_rfl, g, rfl, ?_,
    Claim.cd_blind f contDiffAt_fst.fst contDiffAt_snd⟩
  have e := g.opens.dual rfl w
  rw [Patch.hess, g.root] at e
  change large.table _ _ = _
  rw [table_large, g.value, g.dx, g.dy, e]
  rfl

def flag (f : Flag) (x : Generic.Shot) := f.patch (central x) x.a

open Claim in
private lemma earn_flag (h : a.On b x t s) {f : Flag} (q : Option ℚ)
    (r : f.Rules (flag f x) (a.book b x.node))
    (more : ∀ l, q = some l →
      let B := a.book b x.node
      let p := flag f x
      let v := (p.root B).2
      ContDiffAt ℝ 8 (f.solve l) (a.g (tx t s), n, f.y s, v) ∧
      ∀ k : ℕ, k < f.m →
        iteratedFDeriv ℝ (k+1) (p.leaf B) (p.root B) (Fin.snoc (fun _ => ey) ex) =
          bonus f l (a.point t s n) v k) :
    a.Fee b x t s n (if q.isSome then 2 * f.m else f.m) := by
  obtain rfl := h.pos
  let B := a.book b x.node
  let p := flag f x
  let v := (a.root b x p).2
  have g : a.Image b x p := ⟨h.toFlight, rfl, rfl, r.fits⟩
  have hi := r.upper
  dsimp only at more
  rw [g.root] at more
  refine ⟨.inr (f,q), fun _ => v, _, ?_, ?_, g, rfl, ?_, ?_⟩
  · change (strip f q).Fits
    unfold Fits strip; split <;> simp <;> omega
  · rw [finrank]
    change _ + 1 ≤ f.m + 1 + (if q.isSome then f.m else 0) + 0
    split <;> omega
  · change (strip f q).table (p.leaf B) _ = mixed f q _ v
    funext i
    rcases i with i|(i|i)
    · rcases i with ⟨_|(_|k),hk⟩
      · rw [table_val]; exact g.value
      · rw [table_y]; exact g.dy
      · rw [← g.root]
        exact r.order (k+1) (by omega) (Nat.lt_of_succ_lt_succ hk)
    · cases q
      · exact Fin.elim0 i
      · exact (more _ rfl).2 i i.isLt
    · exact Fin.elim0 i
  · change ContDiffAt ℝ 3 (fun z : Point × V 1 => mixed f q z.1 (z.2 0)) _
    exact (cd_mixed hi (p := a.point t _ n) (v := v) (q := q) (fun _ e => (more _ e).1)).comp
      (_,fun _ => v) (f := fun z : Point × V 1 => (z.1,z.2 0))
      (contDiffAt_fst.prodMk (contDiffAt_pi.mp contDiffAt_snd 0))

lemma On.flag_fee (h : a.On b x t s) {f : Flag}
    (r : f.Rules (flag f x) (a.book b x.node)) :
    a.Fee b x t s n f.m :=
  earn_flag h none r (by simp)

lemma On.bonus (h : a.On b x t s) {f : Flag}
    (r : f.Rules (flag f x) (a.book b x.node))
    (g : f.Glints (flag f x) (a.book b x.node) (a.i (tx t s)) n s) :
    a.Fee b x t s n (2 * f.m) := by
  rw [h.agree] at g
  obtain ⟨q,w⟩ := g.2
  apply earn_flag h (some q) r
  rintro l e
  cases e
  exact w

lemma On.basic (h : a.On b x t s) : a.Fee b x t s n 1 := by
  by_cases w : (a.book b x.node).Blind x.a
  · obtain ⟨c,v,p,g⟩ := h.blind (n := n) w
    exact ⟨c,v,p, {g with dim := le_trans (by omega) g.dim}⟩
  · obtain ⟨f,i,j,g⟩ := h.mixed w
    exact h.flag_fee (f := ⟨f,i,j,1⟩) ⟨le_rfl, by change 1 ≤ 4; decide, fun _ => rfl,
      g.fits, fun _ k l => False.elim (k.not_gt l)⟩

/-! ## Allowance for an event -/

variable (a)

/-- Different ray directions; at most one on the stable side. -/
structure Separate {ι : Type} (b : ι → End) (x : ι → Generic.Shot) : Prop where
  inj : Function.Injective (fun j => a.d.dir (b j) (x j))
  one : ∀ i j, b i = .stable → b j = .stable → i = j

def Limit (Q : End → Prop) (t : ℝ) (s : V 3) (n : V 4) (w : ℕ) :=
  ∀ ⦃m⦄ (b : Fin m → End) (x : Fin m → Generic.Shot),
    a.Separate b x → (∀ i, Q (b i)) → (∀ i, a.On (b i) (x i) t s) →
    ∀ k : Fin m → ℕ, (∀ i, a.Fee (b i) (x i) t s n (k i)) →
      ∑ i, k i ≤ w

namespace Limit

variable {a} {Q : End → Prop} {w : ℕ}

lemma single (l : a.Limit Q t s n w) (h : a.On b x t s) (q : Q b) {k}
    (f : a.Fee b x t s n k) : k ≤ w := by
  simpa using l (m := 1) (fun _ => b) (fun _ => x)
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ _ _ _ => Subsingleton.elim ..⟩
    (fun _ => q) (fun _ => h) (fun _ => k) (fun _ => f)

lemma zero (l : a.Limit Q t s n 0) (h : a.On b x t s) (q : Q b) : False :=
  Nat.not_succ_le_zero _ (l.single h q h.basic)

lemma not_both {y} (l : a.Limit (fun _ => True) t s n 1)
    (h : a.On .unstable x t s) (k : a.On .stable y t s) : False := by
  have ne : a.d.dir .unstable x ≠ a.d.dir .stable y := by
    intro e
    have f : a.pin .unstable x = a.pin .stable y :=
      Prod.ext (h.time.trans k.time.symm) e
    exact h.only (f.symm ▸ k.tail)
  let b := ![End.unstable, End.stable]
  let z := ![x,y]
  have o : ∀ j, a.On (b j) (z j) t s := by intro j; fin_cases j; exact h; exact k
  have d : a.Separate b z := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [b,z,ne,Ne.symm ne]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [b]
  simpa using l b z d (fun _ => trivial) o (fun _ => 1) (fun i => (o i).basic)

end Limit

end Place

/-! ## Activating the last ray -/

section

variable {ι : Type} [Fintype ι]

lemma Place.Tested.multi {a : Place u} {s : ι → Shape}
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {T : u.panel.Space × A → (i : ι) → (s i).Row}
    (test : a.Tested T) (hs : ∀ i, (s i).Fits)
    {y : A} (cd : ContDiffAt ℝ 3 T (a.e,y)) (zero : T (a.e,y) = 0)
    {b : ι → End} {x : ι → Generic.Shot} (sep : a.Separate b x)
    {t z} (on : ∀ i, a.On (b i) (x i) t z)
    {p : ι → Patch} {σ : ι → Stamp} (pr : ∀ i, a.Print (b i) (x i) (p i) (σ i))
    (signal : ∀ i j, ∀ᶠ v in a.silence (b i) (x i),
      let read e := (σ j).row u (s j) e (a.seed (b j) (x j) (p j))
      T (v,y) j = read v - read a.e) :
    ∑ i, Module.finrank ℝ (s i).Row ≤ Module.finrank ℝ A := by
  classical
  rw [← Module.finrank_pi_fintype ℝ (M := fun i => (s i).Row)]
  refine test y cd zero fun L weak => ?_
  let q (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun j => (s j).Row) i)
  have sum v : L v = ∑ i, q i (v i) := by
    calc
      _ = L (∑ i, Pi.single i (v i)) := by rw [Finset.univ_sum_single]
      _ = _ := by rw [map_sum]; rfl
  suffices ∀ i, q i = 0 from DFunLike.ext _ _ fun v => by simp [sum v, this]
  by_contra! bad
  obtain ⟨k,hk⟩ := bad
  let I := Finset.univ.filter fun i => q i ≠ 0
  have ne : I.Nonempty := ⟨k, by simpa [I] using hk⟩
  obtain ⟨i, hi, last⟩ := a.last ne b x (fun j _ => (on j).toLone) (fun j _ => (on j).fighter)
    (fun j _ => (on j).time) (fun _ _ _ _ => sep.one _ _) (fun _ _ _ _ e => sep.inj e)
  have quiet (j) : ∀ᶠ v in a.silence (b i) (x i), j ≠ i → q j (T (v,y) j) = 0 := by
    by_cases e : q j = 0
    · simp [e]
    by_cases d : j = i
    · simp [d]
    filter_upwards [signal i j, (pr j).quiet_row _ (last j (by simpa [I]) (Ne.symm d))]
      with v s h _
    dsimp only at s
    rw [s,h,sub_self,map_zero]
  apply (Finset.mem_filter.mp hi).2
  refine weak (on i).fighter (pr i) (hs i) (q i)
    (-q i ((σ i).row u (s i) a.e (a.seed (b i) (x i) (p i)))) ?_
  filter_upwards [signal i i, eventually_all.mpr quiet] with v sig zeros
  dsimp only at sig
  rw [sum, Finset.sum_eq_single i (fun j _ => zeros j) (by simp), sig, map_sub, sub_eq_add_neg]

end

/-! ## The tests -/

variable {A : Type}

def charges (F : u.panel.Space × A → ℝ × Point)
    {m} (c : Fin m → Claim) (σ : Fin m → Stamp) (L : Fin m → Label)
    (z : u.panel.Space × A × ((i : Fin m) → (c i).Params))
    (i : Fin m) : (c i).shape.Row :=
  let d := F (z.1,z.2.1)
  let v := (d.2,z.2.2 i)
  (σ i).row u (c i).shape z.1 (d.1, (L i).value u z.1, (c i).pick v) - (c i).goal v

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

private lemma pay (F : u.panel.Space × A → ℝ × Point) :
    ∀ᶠ a in typical u, ∀ y Q t s n,
      F (a.e,y) = (t,a.point t s n) →
      ContDiffAt ℝ 3 F (a.e,y) →
      (∀ b x, Q b → a.On b x t s → ∀ᶠ v in a.silence b x, F (v,y) = (t,a.point t s n)) →
      a.Limit Q t s n (Module.finrank ℝ A) := by
  filter_upwards [sharp, eventually_countable_forall.mpr fun m =>
    eventually_countable_forall.mpr fun c =>
      eventually_countable_forall.mpr fun σ =>
        eventually_countable_forall.mpr fun L =>
          tested (charges F (m := m) c σ L)]
    with a h tests y Q t s n e cd quiet m b x sep q on k fees
  choose c v p earns using fees
  choose σ pr using fun i => (earns i).image.stamp
  choose L name using fun i => h.launch (on i).issued
  apply Nat.le_of_add_le_add_right (b := ∑ i, (c i).dim)
  rw [← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => (earns i).dim) ?_
  let D := (i : Fin m) → (c i).Params
  have dim : Module.finrank ℝ D = ∑ i, (c i).dim := by
    rw [Module.finrank_pi_fintype]
    simp [Claim.Params]
  rw [← dim, ← Module.finrank_prod]
  have seed (i) :
      (t, a.mark (b i) (x i), (c i).pick (a.point t s n,v i)) =
        a.seed (b i) (x i) (p i) :=
    Prod.ext (on i).time.symm (Prod.ext rfl (earns i).pick)
  refine (tests m c σ L).multi (y := (y,v)) (fun i => (earns i).fits) ?_ ?_ sep on pr ?_
  · apply contDiffAt_pi.mpr
    intro i
    let z : u.panel.Space × A × D := (a.e,y,v)
    let d (z : u.panel.Space × A × D) := F (z.1,z.2.1)
    let w z := ((d z).2,z.2.2 i)
    have dc : ContDiffAt ℝ 3 d z :=
      cd.comp z (f := fun z => (z.1,z.2.1)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
    have wc : ContDiffAt ℝ 3 w z :=
      dc.snd.prodMk (contDiffAt_pi.mp contDiffAt_snd.snd i)
    let r z := (z.1, (d z).1, (L i).value u z.1, (c i).pick (w z))
    have rz : r z = (a.e,a.seed (b i) (x i) (p i)) := by
      dsimp only [r,w,d,z]
      rw [e,(name i).eq, seed]
    have wz : w z = (a.point t s n,v i) := Prod.ext (congrArg Prod.snd e) rfl
    have rc : ContDiffAt ℝ 3 r z :=
      contDiffAt_fst.prodMk (dc.fst.prodMk (((name i).cd_prod (y,v)).prodMk
        ((c i).cd_pick.contDiffAt.comp z wc)))
    have rr := (pr i).cd_row (earns i).fits
    have gg := (earns i).cd
    rw [← rz] at rr
    rw [← wz] at gg
    exact (rr.comp z rc).sub (gg.comp z wc)
  · funext i
    dsimp only [charges, Pi.zero_apply]
    rw [e, (name i).eq, seed, (pr i).base_row, (earns i).table, sub_self]
  · intro i j
    filter_upwards [quiet _ _ (q i) (on i), (name j).quiet (on i).toLone] with e h k
    dsimp only [charges]
    rw [h, k, seed, (pr j).base_row, (earns j).table]

/-! ## Stage principle -/

/-- Event (time, position) and optional hyperplane. -/
abbrev Spot := ℝ × V 3 × V 4

def Place.Prudent (a : Place u) (F : u.panel.Space × A → Spot) :=
  ∀ y Q {t s n},
    F (a.e,y) = (t,s,n) →
    ContDiffAt ℝ 3 F (a.e,y) →
    (∀ b x, Q b → a.On b x t s → ∀ᶠ v in a.silence b x, F (v,y) = (t,s,n)) →
    a.Limit Q t s n (Module.finrank ℝ A)

omit [Battery] in
lemma cd_metric : ContDiff ℝ 3 (fun z : u.panel.Space × V 4 => u.panel.metric z.1 z.2) :=
  u.panel.metric_cd.of_le (by
    have := Place.high (u := u)
    norm_cast; omega)

/-- Generic incidence test. -/
theorem prudent (F : u.panel.Space × A → Spot) :
    ∀ᶠ a in typical u, a.Prudent F := by
  let G (z : u.panel.Space × A) :=
    ((F z).1, (F z).2.1, u.panel.metric z.1 (tx (F z).1 (F z).2.1), (F z).2.2)
  filter_upwards [pay G] with a h y Q t s n e cd q
  refine h y Q t s n ?_ ?_ ?_
  · dsimp only [G]
    rw [e]; rfl
  · exact cd.fst.prodMk (cd.snd.fst.prodMk
      (((cd_metric (u := u)).contDiffAt.comp (a.e,y)
        (f := fun z : u.panel.Space × A => (z.1, tx (F z).1 (F z).2.1))
        (contDiffAt_fst.prodMk (cd.fst.tx cd.snd.fst))).prodMk cd.snd.snd))
  · intro b x k on
    filter_upwards [q b x k on, on.quiet] with v ev g
    dsimp only [G]
    rw [ev,g]; rfl

end

/-! ## Aiming the test at a target direction

Three parameters to locate a target. Two more for the plane, normalized
in one coordinate and constrained to pass through the target covector.
-/

def plane (j : Fin 4) (i : Fin 3) (k : V 4) (w : V 2) : V 4 :=
  let v := i.insertNth (α := fun _ => ℝ) 1 w
  j.insertNth (- (j.removeNth k ⬝ᵥ v) / k j) v

lemma plane_exists {k n : V 4} (hk : k ≠ 0) (h : k ⬝ᵥ n = 0) (hn : ∃ i, n i = 1) :
    ∃ j i w, plane j i k w = n ∧ k j ≠ 0 := by
  obtain ⟨l, hl⟩ := hn
  have exists_j : ∃ j, l ≠ j ∧ k j ≠ 0 := by
    by_contra! c
    rw [dotProduct, Finset.sum_eq_single l, hl, mul_one] at h
    · exact hk (funext (fun j => if e : l = j then e ▸ h else c j e))
    · intro j _ ne; rw [c j (Ne.symm ne), zero_mul]
    · simp
  obtain ⟨j, ne, kj⟩ := exists_j
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ne
  refine ⟨j, i, i.removeNth (j.removeNth n), ?_, kj⟩
  rw [dotProduct, Fin.sum_univ_succAbove _ j] at h
  have e : - (j.removeNth k ⬝ᵥ j.removeNth n) / k j = n j := by
    rw [div_eq_iff kj, mul_comm]; exact (eq_neg_of_add_eq_zero_left h).symm
  change (j.removeNth n) i = 1 at hl
  simp [plane, ← hl, e]

open scoped _root_.ContDiff

lemma cd_insertNth {d} (i : Fin (d+1)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {x : E} {a : E → ℝ} {w : E → V d}
    (ha : ContDiffAt ℝ m a x) (hw : ContDiffAt ℝ m w x) :
    ContDiffAt ℝ m (fun y => i.insertNth (α := fun _ => ℝ) (a y) (w y)) x := by
  apply contDiffAt_pi.mpr
  refine Fin.succAboveCases i ?_ fun j => ?_
  · simpa
  · simpa using contDiffAt_pi.mp hw j

lemma cd_plane (j : Fin 4) (i : Fin 3) {k} (hk : k j ≠ (0 : ℝ)) (w) :
    ContDiffAt ℝ 3 (Function.uncurry (plane j i)) (k,w) := by
  have h := cd_insertNth i (m := 3) (x := (k,w)) (contDiffAt_const (c := 1)) contDiffAt_snd
  have e : ContDiffAt ℝ 3 (fun z => j.removeNth z.1) (k,w) :=
    contDiffAt_pi.mpr fun l => contDiffAt_pi.mp contDiffAt_fst (j.succAbove l)
  exact cd_insertNth j (((e.dotProduct h).neg.div (contDiffAt_pi.mp contDiffAt_fst j) hk)) h

variable [Battery] {u : Arena}

namespace Place

variable (a : Place u)

/-- Unit direction in the scene. -/
structure Here (t : ℝ) (q : Phase) : Prop where
  gap : a.H.gap (tx t q.1) ≤ 0
  unit : rad q.2 = 1

/-- Constraints at a target. -/
structure Ward (t : ℝ) (q : Phase) : Prop where
  plain : a.Limit (· = .unstable) t q.1 0 3
  plane (n) : (∃ i, n i = 1) → cov a.i t q ⬝ᵥ n = 0 →
    a.Limit (· = .unstable) t q.1 n 5

variable {a} {t : ℝ} {q : Phase}

lemma Here.key (h : a.Here t q) : tx t q.1 ∈ keyhole := a.court.key h.gap

lemma Here.slice (h : a.Here t q) : Sliced (a.i (tx t q.1)) := by
  rw [a.agree h.key]; exact a.screen.sliced _ h.key

lemma Here.cd (h : a.Here t q) : ContDiffAt ℝ 3 a.i (tx t q.1) :=
  ((cd_metric (u := u)).contDiffAt.comp _ (f := fun z => (a.e,z))
    (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq (a.germ h.key)

lemma Here.ne (h : a.Here t q) : q.2 ≠ 0 :=
  rad_pos_iff.mp (by rw [h.unit]; exact zero_lt_one)

lemma Here.cov_ne (h : a.Here t q) : cov a.i t q ≠ 0 := by
  intro e
  apply h.ne
  simpa [cov] using congrArg sp e

lemma Flight.here {b x} (h : a.Flight b x) :
    a.Here x.time (a.d.dir b x) :=
  ⟨h.gap, h.unit⟩

end Place

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Principle for a fixed aim recipe. -/
def Place.Aiming (a : Place u) (F : u.panel.Space × A → ℝ × Phase) :=
  ∀ y t q, a.Here t q →
    F (a.e,y) = (t,q) →
    ContDiffAt ℝ 3 F (a.e,y) →
    (∀ x, a.On .unstable x t q.1 →
      ∀ᶠ v in a.silence .unstable x, F (v,y) = (t,q)) →
    a.Ward t q

theorem aiming [FiniteDimensional ℝ A] (F : u.panel.Space × A → ℝ × Phase)
    (dim : Module.finrank ℝ A = 3) : ∀ᶠ a in typical u, a.Aiming F := by
  let k z := wav (u.panel.metric z.1 (tx (F z).1 (F z).2.1)) (F z).2.2
  let G j i (z : u.panel.Space × A × V 2) :=
    let w := (z.1,z.2.1)
    ((F w).1, (F w).2.1, plane j i (k w) z.2.2)
  filter_upwards [prudent (u := u) (fun z => ((F z).1, (F z).2.1, 0)),
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun i =>
      prudent (u := u) (G j i)] with a h g y t q here e cd hush
  constructor
  · rw [Place.Prudent, dim] at h
    refine h y _ (by rw [e]) (cd.fst.prodMk (cd.snd.fst.prodMk contDiffAt_const)) ?_
    rintro _ x rfl on
    filter_upwards [hush x on] with v hv
    rw [hv]
  intro n hn cn
  have ag : u.panel.metric a.e (tx t q.1) = a.i (tx t q.1) := (a.agree here.key).symm
  have ke : k (a.e,y) = cov a.i t q := by unfold k; rw [e, ag]; rfl
  rw [← ke] at cn
  obtain ⟨j,i,w,pe,kj⟩ := plane_exists (ke.symm ▸ here.cov_ne : k _ ≠ 0) cn hn
  rw [← show Module.finrank ℝ (A × V 2) = 5 by simp [dim]]
  refine g j i (y,w) _ ?_ ?_ ?_
  · dsimp only [G]
    rw [e,pe]
  · let m z := (u.panel.metric z.1 (tx (F z).1 (F z).2.1), (F z).2.2)
    have me : m (a.e,y) = (a.i (tx t q.1), q.2) := by unfold m; rw [e, ag]
    have ck : ContDiffAt ℝ 3 k (a.e,y) := by
      have c := cd_wav (n := 3) here.slice here.ne
      rw [← me] at c
      exact c.comp _ (f := m)
        (((cd_metric (u := u)).contDiffAt.comp _
          (contDiffAt_fst.prodMk (cd.fst.tx cd.snd.fst))).prodMk cd.snd.snd)
    let pr (z : u.panel.Space × A × V 2) := (z.1,z.2.1)
    have cp : ContDiffAt ℝ 3 pr (a.e,y,w) := contDiffAt_fst.prodMk contDiffAt_snd.fst
    have cf := cd.comp (a.e,y,w) (f := pr) cp
    exact cf.fst.prodMk (cf.snd.fst.prodMk ((cd_plane j i kj w).comp (a.e,y,w)
      (f := fun z => (k (pr z),z.2.2))
      ((ck.comp (a.e,y,w) (f := pr) cp).prodMk contDiffAt_snd.snd)))
  · rintro _ x rfl on
    filter_upwards [hush x on, on.quiet] with v hv qv
    have kv : k (v,y) = k (a.e,y) := by unfold k; rw [e,hv,qv]
    dsimp only [G]
    rw [hv,kv,pe]

end

/-! ## Aiming from a traced leaf -/

section
omit [Battery]

/-- Fill axis i and its opposite. -/
def both (i : Fin 2) (x y : ℝ) : V 2 := fun j => if j = i then x else y

def decode : Mode → U × ℝ × U → Hb.Phase
  | .graph, ((x,y),z,(σ,p)) => ((z, both 0 x y), both 0 σ p)
  | .dual, ((σ,p),h,(r,s)) =>
      ((h - (σ*r+p*s), both 0 (-r) (-s)), both 0 σ p)
  | .mixed i b, ((x,v),h,(σ,s)) =>
      ((h - v*s - curl b * s^2 / 2, both i x (-s)), both i σ (v + curl b * s))

lemma both_eq (i : Fin 2) (w : V 2) : both i (w i) (w i.rev) = w := by
  funext j; fin_cases i <;> fin_cases j <;> rfl

lemma decode_eq (m : Mode) (r) : decode m (m.uv r, m.height r, m.normal r) = r := by
  rcases r with ⟨⟨z,x⟩,p⟩
  have b (w) : both 0 (w 0) (w 1) = w := both_eq 0 w
  cases m <;> simp [decode, Mode.uv, Mode.height, Mode.normal, both_eq, b] <;> ring

@[local fun_prop]
lemma both_cd (i : Fin 2) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {x y : E → ℝ} (hx : ContDiff ℝ m x) (hy : ContDiff ℝ m y) :
    ContDiff ℝ m (fun z => both i (x z) (y z)) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · simpa [both,h] using hx
  · simpa [both,h] using hy

lemma decode_cd (m : Mode) {k : ℕ∞ω} : ContDiff ℝ k (decode m) := by
  cases m <;> unfold decode <;> fun_prop

def see (f : Face) (m : Mode) (z : U × ℝ × Grad) :=
  normed ((front f).ofChart (decode m (z.1,z.2.1,z.2.2 ex,z.2.2 ey)))

lemma see_cd (f : Face) (m : Mode) : ContDiff ℝ 3 (see f m) := by
  have c : ContDiff ℝ 3 (normed ∘ (front f).ofChart) := by
    apply contDiff_iff_contDiffAt.mpr
    exact fun z => (cd_normed ((front_global f).there _).valid.ne).comp z
      (front_cd_ofChart f).contDiffAt
  exact c.comp ((decode_cd m).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((contDiff_snd.snd.clm_apply contDiff_const).prodMk
        (contDiff_snd.snd.clm_apply contDiff_const)))))

end

lemma Place.Print.see {a : Place u} {b x p σ} (h : a.Print b x p σ) :
    Optic.see p.face p.mode (a.root b x p, σ.first u a.e (a.seed b x p)) =
      a.d.dir b x := by
  rw [h.base_first, Optic.see, h.value, h.dx, h.dy, root]
  rw [Prod.mk.eta, decode_eq, h.valid.ofChart, normed_rescale (inv_pos.mpr h.valid.pos),
    normed_eq h.unit]

/-- Ward at leaf targets; assuming lone as occurs with nonempty input. -/
def Place.Shield (a : Place u) :=
  ∀ y, a.Lone .stable y → a.Ward y.time (a.d.dir .stable y)

theorem shield : ∀ᶠ a in typical u, a.Shield := by
  let F (f : Face) (m : Mode) (σ : Stamp) (L : Label) (z : u.panel.Space × ℝ × U) :=
    (z.2.1, see f m (z.2.2, σ.first u z.1 (z.2.1,L.value u z.1,z.2.2)))
  filter_upwards [sharp,
    eventually_countable_forall.mpr fun f => eventually_countable_forall.mpr fun m =>
      eventually_countable_forall.mpr fun σ => eventually_countable_forall.mpr fun L =>
        aiming (u := u) (F f m σ L) (by simp)]
    with a sharp test y h
  obtain ⟨p, hi⟩ := h.image
  obtain ⟨σ, pr⟩ := hi.stamp
  obtain ⟨L, name⟩ := sharp.launch h.issued
  let w := (y.time, a.root .stable y p)
  refine test p.face p.mode σ L w _ _ h.here ?_ ?_ ?_
  · dsimp only [F]
    rw [name.eq]
    exact Prod.ext rfl pr.see
  · let g (z : u.panel.Space × ℝ × U) := (z.1,z.2.1,L.value u z.1,z.2.2)
    have e : g (a.e,w) = (a.e,a.seed .stable y p) := by unfold g; rw [name.eq]; rfl
    have c := pr.cd_first
    rw [← e] at c
    have d := c.comp (a.e,w) (f := g)
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
        ((name.cd_prod w).prodMk contDiffAt_snd.snd)))
    exact contDiffAt_snd.fst.prodMk ((see_cd _ _).contDiffAt.comp _
      (contDiffAt_snd.snd.prodMk d))
  · intro x on
    have guard := a.guards (on.no_echo h.tail)
    filter_upwards [pr.quiet_first guard, name.quiet on.toLone] with v q eq
    dsimp only [F]
    rw [eq]
    exact Prod.ext rfl ((congrArg (fun k => see p.face p.mode (w.2,k)) q).trans pr.see)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optic
