module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealBooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# The choke profile petal

In F.D8 and D9 we construct compact profiles in parallel at all
eligible sessions at a node, satisfying liftability jointly in the
parameters. We sometimes use internal subsets (`Basket`) as mask.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc G.Head Place
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

structure Basket (g : Roll b.page K) (n : Node b.page)
    (U : Set (Session a)) : Prop where
  lift : Lifts U
  eligible {s} : s ∈ U → s.Eligible g n

structure Petal {A R : Type} [Zero A] [Reps A R] [Arcs A]
    (n : Node b.page) (U : Set (Session a))
    (f : Session a → Booth → A) : Prop where
  lift : Lifts (Function.uncurry f)
  ready (s) : a.Ready s.cell n (n.date.val + 0.2) (f s)
  mask {s} : s ∉ U → f s = 0

namespace Petal
variable {n : Node b.page} {U V : Set (Session a)}

section
variable {A R : Type} [Zero A] [Reps A R] [Arcs A] {f : Session a → Booth → A}

theorem mono (h : Petal n U f) (e : U ⊆ V) : Petal n V f :=
  ⟨h.lift, h.ready, fun hn => h.mask (fun hm => hn (e hm))⟩

theorem zero : Petal n U (0 : Session a → Booth → A) :=
  ⟨.const 0, fun _ => .zero, fun _ => rfl⟩

variable {ι κ : Type} {f : Session a → Booth → ι → A}

theorem apply (h : Petal n U f) (i : ι) : Petal n U (fun s z => f s z i) :=
  ⟨h.lift.apply i, fun s => (h.ready s).apply i,
    fun hn => funext fun z => congrFun (congrFun (h.mask hn) z) i⟩

theorem pi (h : ∀ i, Petal n U (fun s z => f s z i)) : Petal n U f :=
  ⟨.pi fun i => (h i).lift, fun s => .pi fun i => (h i).ready s,
    fun hn => funext fun z => funext fun i => congrFun ((h i).mask hn) z⟩

variable {m : Session a → Booth → Matrix ι κ A}

theorem entry (h : Petal n U m) (i j) : Petal n U (fun s z => m s z i j) :=
  apply (apply (f := m) h i) j

theorem matrix (h : ∀ i j, Petal n U (fun s z => m s z i j)) : Petal n U m :=
  pi (f := m) fun i => pi (h i)

end

variable {A R : Type} [Reps A R] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f g : Session a → Booth → A}

theorem add (h : Petal n U f) (k : Petal n U g) : Petal n U (f + g) where
  lift := h.lift.add k.lift
  ready s := (h.ready s).add (k.ready s)
  mask hn := by rw [Pi.add_apply, h.mask hn, k.mask hn, add_zero]

section
variable {B S : Type} [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem linear (h : Petal n U f) (L : A →ₗ[K] B) :
    Petal n U (fun s z => L (f s z)) where
  lift := h.lift.linear L
  ready s := (h.ready s).linear L
  mask hn := funext fun z => (congrArg L (congrFun (h.mask hn) z)).trans (map_zero L)

end

theorem neg (h : Petal n U f) : Petal n U (-f) :=
  h.linear (-LinearMap.id)

theorem sub (h : Petal n U f) (k : Petal n U g) : Petal n U (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem sum {ι : Type} (I : Finset ι) {f : ι → Session a → Booth → A}
    (h : ∀ i ∈ I, Petal n U (f i)) : Petal n U (∑ i ∈ I, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul {S : Type} [Monoid S] [DistribMulAction S A] [SMulCommClass S K A]
    (h : Petal n U f) (x : S) : Petal n U (x • f) :=
  h.linear ({ toFun := (x • ·)
              map_add' := smul_add x
              map_smul' := smul_comm x } : A →ₗ[K] A)

theorem closed (h : ∀ r, ∃ g, Petal n U g ∧ Price r (f - g)) :
    Petal n U f where
  lift := .limit fun r =>
    let ⟨_,hg,p⟩ := h r
    ⟨_, hg.lift, fun z _ => ((p.apply z.1).apply z.2).sub_symm⟩
  ready s := .closed fun r =>
    let ⟨_,hg,p⟩ := h r
    ⟨_, hg.ready s, p.apply s⟩
  mask {s} hn := zero_of_price fun r => by
    obtain ⟨g,hg,p⟩ := h r
    simpa only [Pi.sub_apply, hg.mask hn, sub_zero] using p.apply s

theorem firm (n : Node b.page) (U : Set (Session a)) :
    Elastic.Firm (X := Session a → Booth → A) (Petal n U) :=
  ⟨zero, add, neg, closed⟩

end Petal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
