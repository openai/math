module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shallows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Clearing

/-!
# Transport on the edge completion

An integral construction. Given a valid transport job `j` and fee
`P`, we make a matrix `M` at cost `P`. It is characterized by a
rule using the disk's clearing matrix on *any* event:

* suppose the frequencies are fixed on the event;
  over the roof profile, take a cleared matrix T representing
  (x^r) times the transport.
* then on this event, (x^r) M = (shift P) T.

Here x^r denotes z to a rational power, on the paying axis.
This operator is always injective.

Existence is additive in the event idempotent. Thus by
finite subdivision, we work on an event where T exists for
a sufficiently small r. Thus x^r divides shift P on the event;
multiplying T by this quotient works. To check the rule on
*other* events, just use cross multiplication of the two
cleared matrices over the intersection. In particular we need
no Laurent operators on the space.

Uniqueness, shift compatibility, unary-linearities and naturality
under restrictions all follow from this rule and finite subdivision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
open P3 Patch Space P2 Disk Common.Hodge SharedCat _root_.MeasureTheory MeasureTheory Function
open scoped SharedCat.Cut

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {p : Nat.Primes} {n : ℕ} {Y Z : Space C T}
variable {edge : Cut Seam → Cut T} {phys : NNReal →+o Cut T} {E E' : Cut Seam}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Restriction of tables -/

namespace Table

section

variable {e e' : Seam} {hc : e.Compact} {s t : Set (PhasePair p)}
variable {j : Job p ι} {F G : ℝ}

abbrev factor (g : Table j hc s F) : (e.roof hc s).R :=
  (e.roof hc s).x (AInf.zPow p g.r)

def restrict (g : Table j hc s F) (hc' : e'.Compact) (le : e' ≤ e) (sub : t ⊆ s) :
    Table j hc' t F where
  ix := g.ix
  iy := g.iy
  r := g.r
  x z m := g.x z (sub m)
  y z m := g.y z (sub m)
  cost z m := g.cost z (sub m)
  mat := g.mat.map ((e.roof hc s).res _ (e'.roof_mono hc' hc le sub))
  clear := by simpa using g.clear.res (e'.roof_mono hc' hc le sub)

lemma cross (g : Table j hc s F) (h : Table j hc s G) (m : s.Nonempty) (i k) :
    h.factor * g.mat i k = g.factor * h.mat i k := by
  obtain ⟨z,zm⟩ := m
  have ex := (h.x z zm).symm.trans (g.x z zm)
  have ey := (h.y z zm).symm.trans (g.y z zm)
  have b := h.clear
  rw [ex,ey] at b
  exact congrArg (· i k) (g.clear.cross b)

end
end Table

namespace Shallows

variable (S : Shallows p n Y edge phys E) {j : Job p ι}
variable {s t : Set (PhasePair p)} {F G : ℝ}

lemma paint_cross_same (ms : MeasurableSet s) (g : Table j S.compact s F)
    (h : Table j S.compact s G) (i k) :
    S.xPow h.r * S.act ms (g.mat i k) = S.xPow g.r * S.act ms (h.mat i k) := by
  rcases Set.eq_empty_or_nonempty s with rfl|m
  · rw [← S.proj_mul_act ms (g.mat i k), ← S.proj_mul_act ms (h.mat i k),
      Events.empty, zero_mul, zero_mul,mul_zero,mul_zero]
  rw [← S.act_xPow_mul, ← S.act_xPow_mul]
  exact congrArg (S.act ms) (g.cross h m i k)

lemma paint_restrict (ms : MeasurableSet s) (mt : MeasurableSet t)
    (le : t ⊆ s) (g : Table j S.compact s F) (i k) :
    S.act mt ((g.restrict S.compact le_rfl le).mat i k) =
      S.ops.proj t * S.act ms (g.mat i k) :=
  S.act_res ms mt le _

lemma paint_cross (ms : MeasurableSet s) (mt : MeasurableSet t)
    (g : Table j S.compact s F) (h : Table j S.compact t G) (i k) :
    S.xPow h.r * (S.ops.proj t * S.act ms (g.mat i k)) =
      S.xPow g.r * (S.ops.proj s * S.act mt (h.mat i k)) := by
  have e := S.paint_cross_same (ms.inter mt)
    (g.restrict _ le_rfl Set.inter_subset_left) (h.restrict _ le_rfl Set.inter_subset_right) i k
  rw [S.paint_restrict ms, S.paint_restrict mt, S.ops.proj.inter ms mt, mul_assoc,
    mul_assoc, S.proj_mul_act, (S.ops.proj.commute s t).left_comm, S.proj_mul_act] at e
  exact e

variable {P Q : Cut T}

/-- Defining rule for one matrix entry. -/
def Rule (j : Job p ι) (P : Cut T) (i k : ι) (a : Map Y Y) : Prop :=
  ∀ ⦃s F⦄ (m : MeasurableSet s) (g : Table j S.compact s F),
    S.xPow g.r * (S.ops.proj s * a) = Y.shift P * S.act m (g.mat i k)

lemma payment_xPow {b : NNReal} (le : phys b ≤ P) (m : MeasurableSet s)
    (g : Table j S.compact s b) :
    ∃ a : Map Y Y, a.Degree P ∧ S.xPow g.r * a = Y.shift P * S.ops.proj s :=
  S.payment m le g.cost

lemma exists_rule (r : S.Ready j P) (i k) :
    ∃ a : Map Y Y, a.Degree P ∧ S.Rule j P i k a := by
  let L (e : Map Y Y) :=
    ∃ a : Map Y Y, a.Degree P ∧
    ∀ ⦃t G⦄ (m : MeasurableSet t) (h : Table j S.compact t G),
      S.xPow h.r * (S.ops.proj t * a) =
        Y.shift P * (e * S.act m (h.mat i k))
  suffices H : L (S.ops.proj Set.univ) by
    obtain ⟨a,d,H⟩ := H
    refine ⟨a,d,fun _ _ m h => ?_⟩
    rw [H m h, Events.univ, one_mul]
  refine event_glue S.ops.proj .univ L ?_ ?_ ?_
  · exact ⟨0,Map.degree_zero _,by simp⟩
  · rintro e e' ⟨a,d,h⟩ ⟨a',d',h'⟩
    exact ⟨a+a',d.add d', fun _ _ m g => by
      rw [mul_add,mul_add,h m g,h' m g,add_mul,mul_add]⟩
  obtain ⟨b,c,le⟩ := r.budget
  filter_upwards [tiles_table S.compact r.valid c Set.univ, tiles_basic Set.univ]
  rintro s ⟨g⟩ ⟨ms,-⟩
  obtain ⟨a,d,e⟩ := S.payment_xPow le ms g
  refine ⟨a * S.act ms (g.mat i k), ?_, ?_⟩
  · simpa using d.mul (S.ops.act_degree (S.eligible ms) (g.mat i k))
  intro t G mt h
  apply S.xPow_cancel g.r
  rw [(S.commute_xPow ..).left_comm, ← (S.proj_commute_xPow ..).left_comm,
    ← mul_assoc (S.xPow g.r), e,mul_assoc (Y.shift P),S.proj_mul_act,
    ← (Y.shift_commute ..).left_comm, ← (Y.shift_commute ..).left_comm,
    S.paint_cross ms mt, (Y.shift_commute ..).left_comm]

/-- Detection principle including a cost-sized table. -/
lemma xPow_ext (r : S.Ready j P) {a b : Map Y Y}
    (h : ∀ (f : NNReal), phys f ≤ P → ∀ {s} (_ : MeasurableSet s)
      (g : Table j S.compact s f),
      S.xPow g.r * (S.ops.proj s * a) = S.xPow g.r * (S.ops.proj s * b)) :
    a = b := by
  obtain ⟨f,c,le⟩ := r.budget
  refine eq_of_event_eq S.ops.proj ?_
  filter_upwards [tiles_table S.compact r.valid c Set.univ, tiles_basic Set.univ]
  rintro s ⟨g⟩ ⟨m,-⟩
  exact S.xPow_cancel _ (h f le m g)

variable {S}

/-- Uniqueness by the defining rule. -/
lemma Rule.unique (r : S.Ready j P) {i k} {a b}
    (ha : S.Rule j P i k a) (hb : S.Rule j P i k b) :
    a = b := by
  refine S.xPow_ext r (fun _ _ _ m g => ?_)
  rw [ha m g,hb m g]

variable (S)

/-- Matrix of transport. Its properties assume the readiness condition. -/
def M (j : Job p ι) (P : Cut T) : Matrix ι ι (Map Y Y) :=
  .of fun i k => Classical.epsilon fun a : Map Y Y =>
    a.Degree P ∧ S.Rule j P i k a

variable {S}
namespace Ready

variable (r : S.Ready j P)
include r

lemma spec (i k) :
    (S.M j P i k).Degree P ∧ S.Rule j P i k (S.M j P i k) :=
  Classical.epsilon_spec (S.exists_rule r i k)

lemma degree (i k) :
    (S.M j P i k).Degree P :=
  (r.spec i k).1

lemma rule (m : MeasurableSet s) (g : Table j S.compact s F) (i k) :
    S.xPow g.r * (S.ops.proj s * S.M j P i k) = Y.shift P * S.act m (g.mat i k) :=
  (r.spec ..).2 m g

lemma shift (Q : Cut T) (i k) :
    Y.shift Q * S.M j P i k = S.M j (P+Q) i k := by
  have r' := r.mono (le_self_add (a := P) (b := Q))
  refine S.xPow_ext r (fun _ _ _ m g => ?_)
  rw [← (Y.shift_commute ..).left_comm, ← (Y.shift_commute ..).left_comm,
    r.rule m g, r'.rule m g, ← mul_assoc, ← shift_add, add_comm]

end Ready

lemma Respects.M {S' : Shallows p n Z edge phys E'} {f : Map Y Z}
    (h : S.Respects S' f) (r : S.Ready j P) (i k) (v) :
    f (S.M j P i k v) = S'.M j P i k (f v) := by
  have event (u v : Z)
      (eq : ∀ᶠ t in tiles Set.univ, S'.ops.proj t u = S'.ops.proj t v) : u = v := by
    have t := event_glue S'.ops.proj .univ (fun x => x u = x v) rfl
      (fun _ _ a b => congrArg₂ (·+·) a b) eq
    simpa using t
  obtain ⟨b,c,le⟩ := r.budget
  apply event
  filter_upwards [tiles_table S.compact r.valid c Set.univ, tiles_basic Set.univ]
  rintro s ⟨g⟩ ⟨m,-⟩
  apply S'.xPow_injective g.r
  rw [← h.proj, ← h.xPow,
    ← Map.mul_apply (S.ops.proj _),← Map.mul_apply,
    r.rule m g, Map.mul_apply, f.map_shift, h.roof]
  exact Map.congr_fun ((h.ready r).rule m (g.restrict _ h.le Set.Subset.rfl) i k).symm _

namespace Ready

variable (r : S.Ready j P)
include r

lemma commutes (i k) {a : Map Y Y}
    (p : ∀ s, Commute (S.ops.proj s) a)
    (c : ∀ {h s} (m : Eligible edge Y h s) b, Commute (S.ops.act m b) a) :
    Commute a (S.M j P i k) := by
  have h : S.Respects S a :=
    { le := le_rfl
      proj := fun s v => Map.congr_fun (p s).symm v
      act := fun m _ b v => Map.congr_fun (c m b).symm v }
  exact Map.ext (h.M r i k)

lemma proj (i k s) : Commute (S.ops.proj s) (S.M j P i k) :=
  r.commutes _ _ (fun _ => S.ops.proj.commute _ _) (fun m b => (S.ops.commute_proj_act m s b).symm)

lemma x (i k a) : Commute (S.x.act a) (S.M j P i k) :=
  r.commutes _ _ (fun _ => S.ops.commute_proj_x _ _) (fun m b => S.ops.commute_act_x m b _)

lemma y (i k a) : Commute (S.y.act a) (S.M j P i k) :=
  r.commutes _ _ (fun _ => S.ops.commute_proj_y _ _) (fun m b => S.ops.commute_act_y m b _)

end Ready

/-! ## Payment residue on a tile

`Share` witnesses how much of the payment is left after covering
the tile table's cost. It commutes with profile scalars.
-/

variable (S)

/-- A share is the unique quotient in the payment condition, for
the clearing exponent used in this table. -/
def Share (P : Cut T) (g : Table j S.compact s F) (b : Map Y Y) : Prop :=
  S.xPow g.r * b = Y.shift P * S.ops.proj s

lemma tiles_share (r : S.Ready j P) (s : Set (PhasePair p)) :
    ∀ᶠ t in tiles s, ∃ (f : ℝ) (g : Table j S.compact t f) (b : Map Y Y), S.Share P g b := by
  obtain ⟨f,c,le⟩ := r.budget
  filter_upwards [tiles_table S.compact r.valid c s, tiles_basic s]
  rintro t ⟨g⟩ ⟨m,-⟩
  obtain ⟨b,_,h⟩ := S.payment_xPow le m g
  exact ⟨_,g,b,h⟩

variable {S}

namespace Share

variable {g : Table j S.compact s F} {b : Map Y Y}
variable (h : S.Share P g b)
include h

lemma eq : S.xPow g.r * b = Y.shift P * S.ops.proj s := h

lemma commutes {a : Map Y Y} (xp : Commute a (S.xPow g.r)) (p : Commute a (S.ops.proj s)) :
    Commute b a := by
  apply S.xPow_cancel g.r
  rw [← mul_assoc, h.eq, mul_assoc, ← xp.left_comm, h.eq, ← p,
    (Y.shift_commute P a).left_comm]

lemma commute_xPow (r) : Commute b (S.xPow r) :=
  h.commutes (S.commute_xPow ..) (S.proj_commute_xPow ..).symm

lemma commute_act (m : MeasurableSet t) (a) : Commute b (S.act m a) :=
  h.commutes (S.xPow_commute_act ..).symm (S.ops.commute_proj_act _ s a).symm

lemma factor (m : MeasurableSet s) :
    b * S.act m g.factor = S.ops.proj s * Y.shift P := by
  rw [Table.factor, S.act_xPow, ← mul_assoc,(h.commute_xPow _).eq,h.eq,
    mul_assoc, Events.mul_self, (Y.shift_commute ..).eq]

omit h in
lemma mul_of_eq (m : MeasurableSet s) {x} {u v : Map Y Y}
    (p : S.ops.proj s * u = b * S.act m x)
    {y} (q : S.ops.proj s * v = S.act m y) :
    S.ops.proj s * (u*v) = b * S.act m (x*y) := by
  rw [← mul_assoc,p,map_mul,mul_assoc,← q,← mul_assoc (S.act m x),S.act_mul_proj]

lemma shift_mul (m : MeasurableSet s) {a} {u}
    (q : S.ops.proj s * u = S.act m a) :
    S.ops.proj s * (Y.shift P * u) = b * S.act m (g.factor * a) :=
  mul_of_eq m (h.factor m).symm q

lemma M (r : S.Ready j P) (m : MeasurableSet s) (i k) :
    S.ops.proj s * S.M j P i k = b * S.act m (g.mat i k) := by
  apply S.xPow_cancel g.r
  rw [r.rule m g, ← mul_assoc _ b,h.eq,mul_assoc,S.proj_mul_act]

end Share

end Shallows

/-! ## Formula for a pair of columns -/

open scoped _root_.Matrix

variable {j : Job p ι} {s : Set (PhasePair p)} {F : ℝ} {P : Cut T}

/-- Discrepancy between two columns via a table. -/
def Table.drift {e : Seam} {hc : e.Compact}
    (g : Table j hc s F) (u v : ι → AInf p) (i : ι) : (e.roof hc s).R :=
  let x := (e.roof hc s).x ∘ u
  let y := (e.roof hc s).y ∘ v
  (g.mat *ᵥ (j.o.src x y)) i - g.factor * (j.o.dest x y) i

namespace Shallows

variable (S : Shallows p n Y edge phys E)

/-- Discrepancy between two columns. -/
def drift (j : Job p ι) (P : Cut T) (u v : ι → PhInt p n) (i : ι) : Map Y Y :=
  let x := S.x.act ∘ u
  let y := S.y.act ∘ v
  (S.M j P *ᵥ (j.o.src x y)) i - Y.shift P * (j.o.dest x y) i

variable {S}

private lemma drift_core {g : Table j S.compact s F} {b}
    (h : S.Share P g b)
    (r : S.Ready j P) (m : MeasurableSet s)
    {x y : ι → Map Y Y} {x' y' : ι → (E.val.roof S.compact s).R}
    (hx : ∀ i, S.ops.proj s * x i = S.act m (x' i))
    (hy : ∀ i, S.ops.proj s * y i = S.act m (y' i))
    (i : ι) :
    S.ops.proj s * ((S.M j P *ᵥ x) i - Y.shift P * y i) =
      b * S.act m ((g.mat *ᵥ x') i - g.factor * y' i) := by
  rw [mul_sub,map_sub,mul_sub,h.shift_mul m (hy i), sub_left_inj]
  simp only [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    Share.mul_of_eq m (h.M r m i k) (hx k)

/-- On an event, compute the discrepancy using a table. -/
lemma Share.drift {g : Table j S.compact s F} {b}
    (h : S.Share P g b)
    (r : S.Ready j P) (m : MeasurableSet s)
    {ux uy : ι → PhInt p n} {vx vy : ι → AInf p}
    (x : ∀ i z, z ∈ s → ux i z.1 = WInt.map p n (vx i))
    (y : ∀ i z, z ∈ s → uy i z.2 = WInt.map p n (vy i))
    (i) :
    S.ops.proj s * S.drift j P ux uy i =
      b * S.act m (g.drift vx vy i) := by
  unfold Shallows.drift Table.drift
  dsimp only
  refine drift_core h r m ?_ ?_ i
  · intro k
    cases j.o
    · exact (S.act_y_eq m (y k)).symm
    · exact (S.act_x_eq m (x k)).symm
  · intro k
    cases j.o
    · exact (S.act_x_eq m (x k)).symm
    · exact (S.act_y_eq m (y k)).symm

end Shallows
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
