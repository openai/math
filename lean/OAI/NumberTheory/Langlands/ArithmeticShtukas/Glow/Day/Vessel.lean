module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Fuse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# The spare vessel

Use a single paid-axis raft to hand a testing increment from tester to seed.
This file selects it and the associated seed arrows. These include raw
arrows as the raft varies on the cube. At this stage no coherence is needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Wall PIT Peak Supply Emission Filter Shuttle Cube

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  (d : Day S x) (p q : Pass x)

abbrev hedge := (d.kiosk p).hedge

abbrev ed := (d.active p).edict

abbrev berth := (d.ed p).cut
  (fun i => p.rolesTest i ∩ q.rolesSeed i)
  (fun i => p.regionTest i ⊓ q.regionSeed i)

variable {d p q}

omit [Serre.Available] in
lemma Ready.scenery (h : d.Ready p) : p.years.scenery.Valid d.U := by
  obtain ⟨-,_,_,k⟩ := h
  exact k.age.choose_spec.scenery

lemma Ready.hinged (h : d.Ready p) : Hinged (d.hedge p) (d.kiosk p).viewer where
  openGuard := rfl
  bank := h.scenery.regionSeed
  rich := by
    obtain ⟨-,_,_,k⟩ := h
    exact .of_forall fun i => (k.age.choose_spec.lamp i).rich


section
omit [Serre.Available]

lemma Ready.window (h : d.Ready p) :
    d.dep.Window (d.ed p).toWharf := by
  obtain ⟨-,_,_,k⟩ := h
  exact k.window

lemma Ready.basic (h : d.Ready p) : (d.ed p).Basic :=
  ⟨h.window.wharf,h.window.toPosted.ledger.heading⟩

structure Twin (d : Day S x) (p q : Pass x) : Prop where
  lhs : d.Ready p
  rhs : d.Ready q
  spare : p.Spare q d.U

lemma Twin.fork (k : d.Twin p q) :
    (d.ed p).Fork (d.berth p q).roles (d.berth p q).region
      (d.ed q).roles (d.ed q).region := by
  filter_upwards [k.spare.1,k.rhs.scenery.roles_disjoint,k.rhs.scenery.region_disjoint]
    with i h a b
  exact ⟨Set.inter_subset_left,h.2.1,a.mono_left Set.inter_subset_right,
    inf_le_left,h.2.2.2.1,b.mono_left inf_le_right⟩

lemma Twin.basic (k : d.Twin p q) : (d.berth p q).Basic where
  heading := k.lhs.basic.heading
  stock := k.lhs.basic.stock
  guard := k.lhs.basic.guard
  bank := k.spare.1.mono fun _ h => h.2.2.2.2
  roles := k.spare.2
  exterior_bank := by
    filter_upwards [k.lhs.basic.exterior_bank] with i b
    exact b.mono (compl_le_compl inf_le_left)
  exterior_roles := k.lhs.basic.exterior_roles.enlarge
    (.of_forall fun _ => compl_le_compl Set.inter_subset_left)


variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}

theorem Twin.raft [Forge.WheelLaw] (k : d.Twin p q)
    (l : d.Q.ledger.live w a) (big : d.dep.orchard.dim ≤ n) :
    Nonempty (Raft (d.berth p q) (n+1) w a) := by
  obtain ⟨f,rfl,_,s,b⟩ := k.lhs.window.toPosted.torch (w := (d.berth p q).toWharf)
    l k.lhs.window.ci rfl big
  obtain ⟨-,_,_,r⟩ := k.lhs
  obtain ⟨z,t,-⟩ := Forge.fresh_box k.basic Usage.empty s
    (b.backs r.age.choose_spec.decks.growing)
  have lic := Forge.WheelLaw.spoke k.basic t (.of_forall fun _ => le_refl _)
  refine raft_of_rail rfl ?_ lic.toLicit ?_
  · have s := k.lhs.window.toPosted.ledger.live_supports l
    intro n c hc
    rw [Pi.smul_apply,s c hc,smul_zero]
  · exact Entry.ext (one_smul ..) (funext fun _ => one_smul ..) (one_smul ..)
end

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}

abbrev Air (d : Day S x) (p : Pass x) (x y : d.Seed p) :=
  (d.hedge p).Arrow x.grain y.grain

structure Vessel (d : Day S x) (p q : Pass x) (n : ℕ) (w : Col → ℚ) (a : d.Q.Yaw)
    extends Raft (d.berth p q) n w a where
  nonneg : 0 ≤ w
  twin : d.Twin p q
  trim : d.Seed p → d.Seed p
  apart s y : Apart (trim y).grain (g s)
  cast y : y ≅ trim y
  replace {y z} (f : d.Air p y z) : d.Air p (trim y) (trim z)
  comm {y z} (f : d.Air p y z) :
    catchEdge y z f ≫ (cast z).hom =
      (cast y).hom ≫ catchEdge (trim y) (trim z) (replace f)

private theorem clear (k : d.Twin p q) (u : Raft (d.berth p q) n w a) (y : d.Seed p) (s) :
    ∀ᶠ i in d.U.f, Disjoint (y.grain.w i) ((u.g s).w i) := by
  filter_upwards [k.lhs.scenery.roles_disjoint, y.grown.usage.roles,
    (u.grown s).usage.roles] with i e b c
  exact Finset.disjoint_left.mpr fun _ x z => Set.disjoint_left.mp e (b _ x) (c _ z).1

theorem Twin.vessel [Forge.WheelLaw] (k : d.Twin p q)
    (l : d.Q.ledger.live w a) (big : d.dep.orchard.dim ≤ n) :
    Nonempty (d.Vessel p q (n+1) w a) := by
  obtain ⟨u⟩ := k.raft l big
  choose t z b g using fun y => Trim.seeds u.g y (clear k u y)
  let i y := (z y).some
  have lift (y z) (f : d.Air p y z) :
      ∃ h : d.Air p (t y) (t z), catchEdge y z f ≫ (i z).hom =
        (i y).hom ≫ catchEdge (t y) (t z) h := by
    have le : (t y).Forward (t z) := by
      filter_upwards [g y,g z,f.legal.width] with _ x y w using
        x.trans_le (w.trans_eq y.symm)
    obtain ⟨h,e⟩ := k.lhs.hinged.onto le
      ((i y).inv ≫ catchEdge y z f ≫ (i z).hom)
    exact ⟨h,by rw [e, Iso.hom_inv_id_assoc]⟩
  choose h e using lift
  exact ⟨⟨u, k.lhs.window.toPosted.ledger.live_nonneg l,k,t,fun s y => b y s,i,h _ _,e _ _⟩⟩

namespace Vessel

variable (v : d.Vessel p q n w a) {s t : Vtx n}

def ride (s : Vtx n) (y : d.Seed p) : d.Seed q :=
  ⟨(v.trim y).grain * v.g s, by
    apply (v.apart s y).grown
    · have h := (v.trim y).grown
      exact ⟨h.usage.enlarge (.of_forall fun _ => le_rfl) (Finset.Subset.refl _)
        (v.twin.spare.1.mono fun _ k => k.1),h.width,h.bound⟩
    · have h := v.grown s
      exact ⟨h.usage.enlarge (.of_forall fun _ => le_rfl) (Finset.Subset.refl _)
        (.of_forall fun _ => Set.inter_subset_right),h.width,h.bound⟩⟩

def across (s) {y z} (f : d.Air p y z) :
    d.Air q (v.ride s y) (v.ride s z) :=
  ⟨(v.apart s y).first (v.apart s z) (v.replace f).shoot, by
    apply Apart.legal_first rfl
    have h := (v.replace f).legal
    exact ⟨h.width, by
      filter_upwards [h.supports,v.twin.spare.1] with i a b
      exact a.mono b.2.2.1, h.accepts⟩⟩

def chute (l : s ≤ t) : Shoot d.M (v.g s) (v.g t) :=
  fun i => (v.mx l i ()).at () ()

lemma chute_mx (l : s ≤ t) : (v.chute l).mx = v.mx l := rfl

def along (l : s ≤ t) (y : d.Seed p) : d.Air q (v.ride s y) (v.ride t y) :=
  ⟨(v.apart s y).second (v.apart t y) (v.chute l), by
    have h : level s ≤ level t := by
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i e
        rw [ite_eq_left ((l i) e)]
      · exact Nat.zero_le _
    apply Apart.legal_second rfl
    refine ⟨.of_forall fun i => ?_, ?_, .of_forall fun _ => trivial⟩
    · rw [v.year, v.year]
      exact nsmul_le_nsmul_left v.nonneg h
    · filter_upwards [Loom.uses (v.runs.go l)] with i b
      exact (b () () ()).mono inf_le_right⟩

end Vessel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
