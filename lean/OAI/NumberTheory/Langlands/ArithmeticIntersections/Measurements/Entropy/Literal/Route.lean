module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Product

/-!
# K grafting: routes, posts, copying claims

Here and in the remaining files of this block, the grafting proof of
`measurements:K:splitbudget`, Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-!
## Routes for records and claims
-/

section

structure Route (C L D M : Type) where
  slot : C → D
  peek : M → L
  lift : Dial D

variable {C L D M E N : Type}

namespace Route

variable (r : Route C L D M) (s : Route D M E N)

def pass : Rod V C L → Rod V D M :=
  Rod.send r.slot r.peek r.lift

def route : Quiver V C L →+ Quiver V D M :=
  Multiset.mapAddMonoidHom r.pass

lemma singleton (a : Rod V C L) : r.route {a} = {r.pass a} :=
  Multiset.map_singleton _ _

lemma finsum {I : Type} [Finite I] (q : I → Quiver V C L) :
    r.route (∑ᶠ i, q i) = ∑ᶠ i, r.route (q i) :=
  map_finsum _ (Set.toFinite _)

lemma mono : Monotone (r.route (V := V)) :=
  fun _ _ le => Multiset.map_le_map le

lemma reads {q : Quiver V C L} {x y} (hq : q.Reads x) (h : x.pull r.peek ≤ y) :
    (r.route q).Reads y := by
  intro _ hm
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
  exact (Code.pull_mono (hq a ha) r.peek).trans h

lemma holds {q : Quiver V C L} {p} (le : r.route q ≤ p) (a : Rod V C L) (ha : a ∈ q)
    (hx : a.x = 0) : p.Holds (Dial.wire r.slot a.y + r.lift) (a.code.pull r.peek) := by
  intro _ _ e
  refine e (r.pass a) (Multiset.mem_of_le le (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)) ?_ rfl
  change Dial.wire _ _ = 0; rw [hx]; rfl

lemma cost (q : Quiver V C L) : (r.route q).cost = q.cost :=
  Quiver.cost_send _ _ _ _

lemma board [Finite L] [Finite M] (q : Quiver V C L) (σ) :
    (r.route q).board σ = ((q.board (σ ∘ r.slot)).pull r.peek).vert (r.lift σ) :=
  Quiver.board_send _ _ _ _ _

lemma inc [Finite L] [Finite M] {q : Quiver V C L} {p}
    (le : r.route q ≤ p) (σ) :
    ((q.board (σ ∘ r.slot)).pull r.peek).vert (r.lift σ) ≤ p.board σ := by
  rw [← r.board]
  exact Quiver.board_mono _ _ le σ

def via : Route C L E N :=
  ⟨s.slot ∘ r.slot, r.peek ∘ s.peek, Dial.wire s.slot r.lift + s.lift⟩

lemma pass_pass (a : Rod V C L) :
    s.pass (r.pass a) = (r.via s).pass a :=
  Rod.send_comp ..

lemma route_route (q : Quiver V C L) :
    s.route (r.route q) = (r.via s).route q :=
  Quiver.send_comp ..

end Route

variable {I : Type} [Finite I]

omit [Observer lens] [VerticalSystem] in
lemma part_fin {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    [CanonicallyOrderedAdd A] (f : I → A) (i : I) :
    f i ≤ ∑ᶠ j, f j := by
  rw [finsum_split _ i]
  exact le_self_add

lemma reads_fin (q : I → Quiver V C L) (x : Code L)
    (h : ∀ i, (q i).Reads x) :
    (∑ᶠ i, q i).Reads x := by
  intro r hr
  obtain ⟨i, hi⟩ := Quiver.mem_finsum.mp hr
  exact h i r hi

lemma reads_both {p q : Quiver V C L} {x}
    (h : p.Reads x) (k : q.Reads x) :
    (p + q).Reads x :=
  fun r hr => (Multiset.mem_add.mp hr).elim (h r) (k r)

namespace Step

variable {u : I → Bundle V} (s : Step u)

def leg (i) : Route (u i).file.A.C (u i).file.L s.frame.C s.L :=
  ⟨s.slot i, s.pr i, s.offset i⟩

def edge : Route s.tail.C s.L s.frame.C s.L :=
  ⟨s.extra, id, 0⟩

lemma outputs_route : s.outputs = s.edge.route s.added := rfl

lemma cargo : s.incoming = ∑ᶠ i, (s.leg i).route (u i).file.q := rfl

lemma ports_eq : s.ports = ∑ᶠ i, (s.leg i).route {(u i).port} :=
  finsum_congr (fun i => ((s.leg i).singleton (u i).port).symm)

lemma strict_leg (i) (a b) (e : (u i).file.A.lt a b) :
    s.frame.lt ((s.leg i).slot a) ((s.leg i).slot b) :=
  Frame.Parallel.earlier i e

lemma leg_le (i) : (s.leg i).route (u i).file.q ≤ s.file.q :=
  (s.pass_le i).trans s.incoming_le

end Step

section
variable {A : Type*} [AddCommMonoid A]
omit [Observer lens] [VerticalSystem]

lemma fin_both (f g : I → A) : (∑ᶠ i, (f i + g i)) = (∑ᶠ i, f i) + ∑ᶠ i, g i :=
  finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

lemma fin_split {J : Type} [Finite J] (f : I ⊕ J → A) :
    ∑ᶠ i, f i = (∑ᶠ i, f (.inl i)) + ∑ᶠ j, f (.inr j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

lemma fin_rep (n : ℕ) (x : ℝ) : (∑ᶠ _i : Fin n, x) = n * x := by
  simp [finsum_eq_sum_of_fintype]

lemma fin_mono [PartialOrder A] [IsOrderedAddMonoid A] {f g : I → A}
    (h : ∀ i, f i ≤ g i) : (∑ᶠ i, f i) ≤ ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => h i

end

end

/-!
## Forwarding and behind-witnesses
-/

section

open Filter

namespace Posts

variable {C L J D : Type} [Finite J]

/-- A row of postings. -/
def row (y : J → Dial C) (f : J → Code L) : Quiver V C L :=
  ∑ᶠ j, ({Rod.post (y j) (f j)} : Quiver V C L)

variable (y : J → Dial C) (f : J → Code L)

lemma cost : (row (V := V) y f).cost = 0 := by
  simp [row, Quiver.cost_finsum]

lemma contains (j) : {Rod.post (y j) (f j)} ≤ row (V := V) y f :=
  part_fin (fun j => ({Rod.post (y j) (f j)} : Quiver V C L)) j

lemma reads (x : Code L) (le : ∀ j, f j ≤ x) :
    (row (V := V) y f).Reads x := by
  unfold row
  refine reads_fin _ _ fun j _ hr => ?_
  rw [Multiset.mem_singleton.mp hr]
  exact le j

lemma sent (g : C → D) :
    (Route.mk g id 0).route (row (V := V) y f) = row (fun j => Dial.wire g (y j)) f := by
  rw [row, Route.finsum, row]
  refine finsum_congr fun j => ?_
  rw [Route.singleton]
  show ({Rod.post (Dial.wire g (y j) + 0) (f j)} : Quiver V _ _) = _
  rw [add_zero]

end Posts

/-- Strictly forward. -/
def Ahead {C : Type} (ρ : C → ℕ) (o : Pole) (y z : Dial C) : Prop :=
  Tendsto (fun σ => (y (σ ∘ ρ) - z (σ ∘ ρ)) * o.sign) through atTop

lemma Posts.back {F : File V} {rigid} {J : Type} [Finite J]
    {mid top : J → Dial F.A.C} {f : J → Code F.L} {w : Quiver V F.A.C F.L}
    (le : row mid f ≤ w)
    (j : J) (o) (ht : ∀ ρ, Ahead ρ o (top j) (mid j)) :
    F.Back rigid w (Rod.post (top j) (f j)) o := by
  have holds : w.Holds (mid j) (f j) :=
    fun _ _ test => test _ (Multiset.singleton_le.mp ((contains mid f j).trans le)) rfl rfl
  exact ⟨fun ρ _ => ⟨_, holds, ht ρ⟩, fun _ => ⟨_, fun ρ _ => ⟨holds, ht ρ⟩⟩⟩

namespace Ahead

omit [VerticalSystem]

variable {C D : Type}

lemma wire (g : C → D) (ρ : D → ℕ) (o : Pole) (y z : Dial C)
    (h : Ahead (ρ ∘ g) o y z) : Ahead ρ o (Dial.wire g y) (Dial.wire g z) := h

lemma tick (ρ : C → ℕ) (o : Pole) (c : C) (y z : Dial C)
    (e : y = z + o.sign • Dial.tick c) : Ahead ρ o y z := by
  subst y
  unfold Ahead
  simp only [LinearMap.add_apply, add_sub_cancel_left, LinearMap.smul_apply,
    smul_eq_mul, mul_right_comm _ _ o.sign, Pole.sign_mul_sign, one_mul]
  exact Scale.tendsto_coord (ρ c)

lemma add_left {ρ : C → ℕ} {o} {y z : Dial C} (h : Ahead ρ o y z) (u) :
    Ahead ρ o (u + y) (u + z) := by
  unfold Ahead
  simp only [LinearMap.add_apply, add_sub_add_left_eq_sub]
  exact h

/-- A fresh-scale position strictly forward of all given positions.
Proof chooses a coefficientwise bound, and adds the last tick. -/
lemma common [Finite C] {K : Type} [Finite K] (y : K → Dial C)
    (g : C → D) (last : D) (o : Pole) :
    ∃ z, ∀ (ρ : D → ℕ) k, Ahead ρ o z (Dial.wire g (y k)) := by
  let := Fintype.ofFinite C
  obtain ⟨m, hm⟩ := Finite.exists_le (fun k c => y k (fun i => if c = i then 1 else 0) * o.sign)
  let bound := ∑ c, m c • Dial.tick c
  have base k (a : C → ℝ) (ha : ∀ c, 0 ≤ a c) : y k a * o.sign ≤ bound a := by
    rw [show y k a = _ from congrArg (y k) (pi_eq_sum_univ a), map_sum, Finset.sum_mul]
    unfold bound
    rw [LinearMap.sum_apply]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc, LinearMap.smul_apply, smul_eq_mul, mul_comm (m c)]
    exact mul_le_mul_of_nonneg_left (hm k c) (ha c)
  refine ⟨o.sign • (Dial.wire g bound + Dial.tick last), fun ρ k => ?_⟩
  have nn : ∀ᶠ σ in through, ∀ c, 0 ≤ σ (ρ (g c)) :=
    eventually_all.mpr fun c => (Scale.tendsto_coord _).eventually (eventually_ge_atTop 0)
  refine tendsto_atTop_mono' _ ?_ (Scale.tendsto_coord (ρ last))
  filter_upwards [nn] with σ h
  rw [LinearMap.smul_apply, smul_eq_mul, sub_mul, mul_right_comm, Pole.sign_mul_sign, one_mul,
    LinearMap.add_apply, le_sub_iff_add_le']
  exact add_le_add (base k _ h) le_rfl

end Ahead

end

/-!
## Copying claims (used both in replay and in grafting)
-/

open Filter

private theorem copy_back {F F' : File V}
    {g : F.A.C → F'.A.C} {f : F'.L → F.L} {d : Dial F'.A.C}
    {w : Quiver V F.A.C F.L} {w' : Quiver V F'.A.C F'.L}
    (strict : ∀ i j, F.A.lt i j → F'.A.lt (g i) (g j))
    (holds : ∀ r ∈ w, r.x = 0 → w'.Holds (Dial.wire g r.y + d) (r.code.pull f))
    {rigid r o} (hb : F.Back rigid w r o) :
    F'.Back rigid w' (r.send g f d) o := by
  have hr (ρ) (hρ : F'.A.Realizes ρ) : F.A.Realizes (ρ ∘ g) :=
    fun i j e => hρ _ _ (strict i j e)
  have hw y (hy : w.Holds y r.code) :
      w'.Holds (Dial.wire g y + d) (r.send g f d).code := by
    intro x z eqs
    apply hy (f x) (f z)
    rintro s hs hs0 rfl
    exact holds s hs hs0 x z eqs
  constructor
  · intro ρ hρ
    obtain ⟨y, hy, t⟩ := hb.1 _ (hr _ hρ)
    refine ⟨_, hw y hy, ?_⟩
    simpa only [Rod.send, LinearMap.add_apply, Dial.wire_apply, add_sub_add_right_eq_sub,
      Function.comp_assoc] using t
  · intro h
    obtain ⟨y, hy⟩ := hb.2 h
    refine ⟨Dial.wire g y + d, fun ρ hρ => ?_⟩
    obtain ⟨held, t⟩ := hy _ (hr _ hρ)
    refine ⟨hw y held, ?_⟩
    simpa only [Rod.send, LinearMap.add_apply, Dial.wire_apply, add_sub_add_right_eq_sub,
      Function.comp_assoc] using t

private lemma Law.Batch.rod_mem {l : Law special} {F : File V} (b : l.Batch F)
    (i : b.G) (j : (b.rule i).J) : ((b.offer i).pts j).rod ∈ b.rods := by
  exact Quiver.mem_finsum.mpr ⟨i, Quiver.mem_finsum.mpr ⟨j, Multiset.mem_singleton_self _⟩⟩

variable {l : Law special}

lemma Bundle.shadow_send (a b : Bundle V)
    (g : a.file.A.C → b.file.A.C) (f : b.file.L → a.file.L) (d : Dial b.file.A.C)
    (strict : ∀ i j, a.file.A.lt i j → b.file.A.lt (g i) (g j))
    (inc : ∀ σ, ((a.file.q.board (σ ∘ g)).pull f).vert (d σ) ≤ b.file.q.board σ)
    (code : a.port.code.pull f ≤ b.port.code)
    (late : ∀ σ τ, (∀ j, (∀ i, b.file.A.lt (g i) j) → σ j = τ j) →
      (b.port.y - (a.port.send g f d).y) σ = (b.port.y - (a.port.send g f d).y) τ) :
    a.Shadow b f := by
  refine ⟨code, g, -(b.port.y - (a.port.send g f d).y), strict,
    (fun _ _ eq => congrArg Neg.neg (late _ _ eq)), ?_⟩
  intro σ
  rw [centered, centered, ← Pad.vert_pull, Pad.vert_vert]
  apply le_trans _ (Pad.vert_mono (inc σ) _)
  rw [Pad.vert_vert]
  exact le_of_eq (congrArg _ (by simp [Rod.send]; abel))

/-- Simultaneously copy claims to a new state, provided
the label tuple projects surjectively to old labels, the whole
state data persist, and ready responses persist for the claims.
Also transports witness conditions along corresponding records. -/
theorem Law.Batch.copy {F F' : File V} (b : l.Batch F)
    (g : F.A.C → F'.A.C) (f : F'.L → F.L) (d : Dial F'.A.C)
    (strict : ∀ i j, F.A.lt i j → F'.A.lt (g i) (g j))
    (surj : Function.Surjective f)
    (inc : ∀ σ, ((F.q.board (σ ∘ g)).pull f).vert (d σ) ≤ F'.q.board σ)
    (resp : ∀ r ∈ b.rods, ∀ o e, F.Response r o e → F'.Response (r.send g f d) o e) :
    ∃ b' : l.Batch F',
      b'.rods = b.rods.send g f d ∧ b'.reward = b.reward ∧
      ∀ w (w' : Quiver V F'.A.C F'.L), b.Behind w →
        (∀ r ∈ w, r.x = 0 → w'.Holds (Dial.wire g r.y + d) (r.code.pull f)) →
        b'.Behind w' := by
  let sent i j := ((b.offer i).pts j).rod.send g f d
  have resp' i j : F'.Response (sent i j) ((b.rule i).pole j) ((b.rule i).entropy j) :=
    resp _ (b.rod_mem i j) _ _ ((b.offer i).response j)
  let pts i j : F'.Point := ⟨sent i j, (resp' i j).mem, (resp' i j).axial⟩
  have sh i j : ((b.offer i).pts j).bundle.Shadow (pts i j).bundle f := by
    refine Bundle.shadow_send ((b.offer i).pts j).bundle (pts i j).bundle
      g f d strict inc le_rfl ?_
    intro σ τ _
    change ((sent i j).y - (sent i j).y) σ = ((sent i j).y - (sent i j).y) τ
    rw [sub_self]
    rfl
  let copied i : Offer F' (b.rule i) := {
    pts := pts i
    response := resp' i
    atSite := Dial.wire g (b.offer i).atSite + d
    placed := fun j => congrArg (fun y => Dial.wire g y + d) ((b.offer i).placed j)
    accepts := fun j =>
      (b.rule i).stable ((b.offer i).accepts j) f surj (sh i j) rfl
  }
  let b' : l.Batch F' := ⟨b.G, b.rule, b.mem, copied⟩
  refine ⟨b', ?_, rfl, ?_⟩
  · rw [Batch.rods, Batch.rods, Quiver.send_finsum]
    refine finsum_congr fun i => ?_
    rw [File.rods, File.rods, Quiver.send_finsum]
    rfl
  · intro w w' behind holds i j
    exact copy_back strict holds (behind i j)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
