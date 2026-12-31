module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Fabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# The compact profile booth

Spacetime profile variables and tests for the choke transmissions
(F.D8, elasticity in the axial reduction). Use active variables
(vertical on clock cover, transverse, longitudinal) plus passive
(time, slow angle), independently of axial charge used. Support wax is
the spot around the party's node; active profiles must be compact in
this sense. Use day widths throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Elastic Place

abbrev Booth [Zoom] := XT

variable [Request] [Design] [Forecast] [Zoom]

namespace Place.Book
variable (b : Book) (w : ℝ)

def loomWidths : Elastic.Widths where
  x := b.dayX w
  b := b.dayX w + b.clock
  spot := b.py w
  pulse := b.pp w + b.clock

def passive : Tests TV where
  walk := (Tests.boxK (fun _ => b.dayT w)).walk
  tie x y := b.DeckT (x 1 - y 1) (x 0 - y 0)
  const := (Tests.boxK (fun _ => b.dayT w)).const
  self x := by
    simp only [DeckT, sub_self, zero_mul]
    exact .zero

def checks : Tests Booth :=
  ((b.loomWidths w).X (fun _ : Unit => 0)).tests.prod (b.passive w)

end Place.Book

namespace Place.Atlas
variable {b : Book} (a : Atlas b) (c : a.Cell) (n : Node b.page)

def middle : KV 3 := ![0, a.x c n, a.s c n]

def Wax (w : ℝ) (z : Booth) : Prop :=
  ((b.loomWidths w).X (fun _ : Unit => a.middle c n)).fits () z.1

def booth (j : Job b.page) (ξ : K) (p : KV 4) (v : K) : Booth :=
  let q := a.unroll c j ξ p
  (![Engine.Aurora.vert a q, q 2, q 3], ![a.time c j ξ p, v])

def qs (z : Booth) (U : K) : KV 4 :=
  ![U, z.1 0 + a.lamp.τ^3*U, z.1 1, z.1 2]

structure Ready {A R : Type} [Zero A] [Reps A R] [Arcs A] (w : ℝ)
    (f : Booth → A) : Prop where
  lift : Lifts f
  arc {z} : (b.checks w).walk z → Arc fun t => f (z t)
  tie {z z'} : (b.checks w).tie z z' → f z = f z'
  supp {z} : f z ≠ 0 → a.Wax c n w z

theorem wax_iff (w : ℝ) (z : Booth) :
    a.Wax c n w z ↔
      Price (b.pp w + b.clock) (z.1 0) ∧
      Price (b.py w) (z.1 1 - a.x c n) ∧
      Price (b.py w) (z.1 2 - a.s c n) := by
  change (∀ i : Fin 3, Price _ (z.1 i - _)) ↔ _
  rw [← sub_zero (z.1 0)]
  exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h, k, m⟩ i => by fin_cases i; exact h; exact k; exact m⟩

namespace Ready
variable {a c n} {w : ℝ}

section

variable {A R : Type} [Zero A] [Reps A R] [Arcs A] {f : Booth → A}

theorem out (h : a.Ready c n w f) {z} (hz : ¬ a.Wax c n w z) : f z = 0 :=
  not_ne_iff.mp fun ne => hz (h.supp ne)

theorem zero : a.Ready c n w (0 : Booth → A) where
  lift := .const 0
  arc _ := .const 0
  tie _ := rfl
  supp h := (h rfl).elim

variable {ι κ : Type} {f : Booth → ι → A}

theorem apply (h : a.Ready c n w f) (i : ι) : a.Ready c n w (fun z => f z i) where
  lift := h.lift.apply i
  arc z := (h.arc z).apply i
  tie e := congrFun (h.tie e) i
  supp he := h.supp (fun hz => he (congrFun hz i))

theorem pi (h : ∀ i, a.Ready c n w (fun z => f z i)) : a.Ready c n w f where
  lift := .pi fun i => (h i).lift
  arc z i := (h i).arc z
  tie e := funext fun i => (h i).tie e
  supp he := by
    by_contra hn
    exact he (funext fun i => (h i).out hn)

variable {m : Booth → Matrix ι κ A}

theorem entry (h : a.Ready c n w m) (i j) : a.Ready c n w (fun z => m z i j) :=
  apply (apply (f := m) h i) j

theorem matrix (h : ∀ i j, a.Ready c n w (fun z => m z i j)) : a.Ready c n w m :=
  pi (f := m) fun i => pi (h i)

end

variable {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f g : Booth → A}

theorem add (h : a.Ready c n w f) (k : a.Ready c n w g) : a.Ready c n w (f + g) where
  lift := h.lift.add k.lift
  arc z := (h.arc z).add (k.arc z)
  tie e := congrArg₂ (· + ·) (h.tie e) (k.tie e)
  supp he := by
    by_contra hn
    apply he
    rw [Pi.add_apply, h.out hn, k.out hn, add_zero]

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem linear (h : a.Ready c n w f) (L : A →ₗ[K] B) :
    a.Ready c n w (fun z => L (f z)) where
  lift := h.lift.linear L
  arc z := (h.arc z).linear L
  tie e := congrArg L (h.tie e)
  supp he := h.supp (fun hz => he ((congrArg L hz).trans (map_zero L)))

end

theorem neg (h : a.Ready c n w f) : a.Ready c n w (-f) :=
  h.linear (-LinearMap.id)

theorem sub (h : a.Ready c n w f) (k : a.Ready c n w g) : a.Ready c n w (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem sum {ι : Type} (I : Finset ι) {f : ι → Booth → A}
    (h : ∀ i ∈ I, a.Ready c n w (f i)) : a.Ready c n w (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul {S : Type} [Monoid S] [DistribMulAction S A] [SMulCommClass S K A]
    (h : a.Ready c n w f) (x : S) : a.Ready c n w (x • f) :=
  h.linear ({ toFun := (x • ·)
              map_add' := smul_add x
              map_smul' := smul_comm x } : A →ₗ[K] A)

theorem closed (h : ∀ r, ∃ g, a.Ready c n w g ∧ Price r (f - g)) :
    a.Ready c n w f where
  lift := .limit fun r =>
    let ⟨_,hg,p⟩ := h r
    ⟨_, hg.lift, fun z _ => (p.apply z).sub_symm⟩
  arc z := arc_of_approx fun _ _ r =>
    let ⟨_,hg,p⟩ := h r
    ⟨_, hg.arc z, fun _ _ => p.apply _⟩
  tie {z z'} e := sub_eq_zero.mp <| zero_of_price fun r => by
    obtain ⟨g,hg,p⟩ := h r
    have q : Price r ((f z - g z) - (f z' - g z')) := (p.apply z).sub (p.apply z')
    rwa [hg.tie e, sub_sub_sub_cancel_right] at q
  supp {z} he := by
    by_contra hn
    exact he <| zero_of_price fun r => by
      obtain ⟨g,hg,p⟩ := h r
      simpa only [Pi.sub_apply, hg.out hn, sub_zero] using p.apply z

theorem firm (a : Atlas b) (c : a.Cell) (n) (w) :
    Firm (X := Booth → A) (a.Ready c n w) :=
  ⟨zero, add, neg, closed⟩

end Ready

/-! ## Booth vs. Penrose coordinates -/

open Engine.Aurora

def bench (q : KV 4) (t v : K) : Booth :=
  (![vert a q, q 2, q 3], ![t, v])

theorem booth_eq_bench (j : Job b.page) (ξ p v) :
    a.booth c j ξ p v =
      a.bench (a.unroll c j ξ p) (a.time c j ξ p) v := rfl

theorem vert_qs (z : Booth) (U : K) : vert a (a.qs z U) = z.1 0 :=
  add_sub_cancel_right ..

theorem bench_qs (z : Booth) (U : K) :
    a.bench (a.qs z U) (z.2 0) (z.2 1) = z := by
  rw [bench, vert_qs]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

theorem qs_bench (q : KV 4) (t v : K) :
    a.qs (a.bench q t v) (q 0) = q := by
  funext i
  fin_cases i
  · rfl
  · exact sub_add_cancel ..
  · rfl
  · rfl

theorem wax_bench (q : KV 4) (t v : K) (w : ℝ) :
    a.Wax c n w (a.bench q t v) ↔
      Price (b.pp w + b.clock) (vert a q) ∧
      a.OnNode c q (b.py w) n := wax_iff ..

variable {a c n} {z : Booth} {w : ℝ}

theorem Wax.onNode_qs (h : a.Wax c n w z) (U : K) :
    a.OnNode c (a.qs z U) (b.py w) n := ((wax_iff ..).mp h).2

theorem Wax.qs_patch (h : a.Wax c n w z) (hv : a.Venue)
    (hc : a.works c n.job) (hw : 0 ≤ b.py w) (U : K) :
    a.qs z U ∈ Glass.patch := by
  have hp := (hv.turf hc).center (n := n) rfl
  obtain ⟨h₂,h₃⟩ := h.onNode_qs U
  constructor
  · rw [← sub_add_cancel (a.qs z U 2) (a.x c n)]
    exact (h₂.mono hw).add (hp.apply 2)
  · rw [← sub_add_cancel (a.qs z U 3) (a.s c n)]
    exact (h₃.mono hw).add (hp.apply 3)

end Place.Atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
