module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Feed
public import OAI.NumberTheory.Langlands.EN.Geo.Embed

/-!
# Raw blocks and their fees

`Pit`: campaign calculus, driving raw blocks via pressure.
Here, a bag exposes a finite block with abelian group structure.
It carries hidden ports as well. We measure fees on the entire
bag, padded coordinates included. Visible shear operations are
the only gates needing evaluation recursively.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open EN Lab

/-- Finite wire bundle. -/
structure Bus where
  ports : Type
  [finite : Finite ports]
  [group : AddCommGroup ports]

attribute [instance] Bus.finite Bus.group
instance : CoeSort Bus Type := ⟨Bus.ports⟩

-- Avoid expensive default synthesis.
instance (priority := high) (A : Bus) : Nonempty A := ⟨0⟩

abbrev wire (W : Type) [Finite W] [AddCommGroup W] : Bus := ⟨W⟩

/-- A bag in phase space Y. -/
structure Bag (Y : Geo finiteKit) (A : Bus) where
  tail : Bus
  node : Node Y (A × tail)

variable {Y X : Geo finiteKit} {A B C : Bus}

/-- The price of performing a gate. -/
abbrev cost {a : Type} [Finite a] [Nonempty a]
    (d : Fog Y) (x : Node Y a) (g : Equiv.Perm a) :=
  d.gap x (sendBy g x)


section Pair
variable {a b : Type} [Finite a] [Nonempty a] [Finite b] [Nonempty b]

lemma embed_pair (e : Y.Embed X) (x : Node Y a) (y : Node Y b) :
    e (tandem x y) = tandem (e x) (e y) := e.map_tens ..

lemma dist_pair_l (x z : Node Y a) (y : Node Y b) :
    dist (tandem x y) (tandem z y) = dist x z := dist_tens_tens_right ..

lemma dist_pair_r (x : Node Y a) (y z : Node Y b) :
    dist (tandem x y) (tandem x z) = dist y z := dist_tens_tens_left ..

end Pair

section Cost

variable (d : Fog Y) {a c : Type} [Finite a] [Nonempty a] [Finite c] [Nonempty c]
  (x : Node Y a) (g h : Equiv.Perm a)

lemma cost_nn : 0 ≤ cost d x g := d.nonneg ..

lemma cost_clear : cost d x g ≤ cost (clearFog Y) x g := d.le ..

lemma cost_shakes : cost d x g = d.shakes x g := d.symm ..

lemma cost_nil : cost d x (.refl _) = 0 := by rw [cost,send_refl,Fog.self]

lemma cost_symm : cost d x g.symm = cost d x g := by
  rw [cost_shakes,cost_shakes]; exact d.trip_comm ..

lemma cost_trans :
    cost d x (g.trans h) ≤ cost d x g + cost d x h := by
  rw [cost_shakes,cost_shakes,cost_shakes]; exact d.trip_trans ..

lemma cost_conj (f : Equiv.Perm a) (e : ∀ i, h (f i) = f (g i)) :
    cost d x g ≤ cost d x h + 2 * cost d x f := by
  have l : g = (f.trans h).trans f.symm :=
    Equiv.ext fun i => by simp [e]
  rw [l]
  refine (cost_trans ..).trans ?_
  rw [cost_symm]
  linarith [cost_trans d x f h]

lemma cost_pay (y : Node Y a) :
    cost d x g ≤ cost d y g + 2 * dist x y := by
  have a := d.triangle x y (sendBy g x)
  have b := d.triangle y (sendBy g y) (sendBy g x)
  have c : d.gap (sendBy g y) (sendBy g x) = d.gap x y :=
    (d.iso _ _ _).trans (d.symm ..)
  unfold cost
  linarith [d.le x y]

lemma cost_pad (z : Node Y c) :
    cost d (tandem x z) (g.prodCongr (.refl _)) = cost d x g := by
  rw [cost_shakes,cost_shakes]
  exact d.trip_pad ..

lemma cost_pad_left (z : Node Y c) :
    cost d (tandem z x) ((Equiv.refl _).prodCongr g) = cost d x g := by
  rw [cost_shakes,cost_shakes]
  exact d.trip_pad2 ..

lemma cost_sq (z : Node Y c) (f : Equiv.Perm c) (e : a ≃ c) (hz : sendBy e x = z)
    (sq : ∀ i, f (e i) = e (g i)) :
    cost d z f = cost d x g := by
  rw [← hz,cost_shakes,cost_shakes]
  exact d.trip_sq _ _ _ _ _ _ sq

lemma cost_emb (e : Y.Embed X) :
    cost (clearFog X) (e x) g = cost (clearFog Y) x g := by
  rw [cost,sendBy,←e.map_push]; exact e.dist_eq ..

end Cost

namespace Bag

variable (x : Bag Y A) (y : Bag Y B) (z : Bag Y C)
    (d : Fog Y)

abbrev slots : Bus := wire (A × x.tail)

def bare (A : Bus) (x : Node Y A) : Bag Y A :=
  ⟨wire Unit,tandem x 0⟩

def embed (e : Y.Embed X) : Bag X A := ⟨x.tail,e x.node⟩

/-- Lift exposed permutation. -/
abbrev lift (g : Equiv.Perm A) : Equiv.Perm x.slots := g.prodCongr (.refl _)

def Even := sendBy (x.lift (Equiv.neg _)) x.node = x.node

abbrev plug (f : A →+ B) : x.slots →+ y.slots :=
  (AddMonoidHom.inl ..).comp (f.comp (AddMonoidHom.fst ..))

def shear (f : A →+ B) := lowerWire (x.plug y f)

variable (f f' : A →+ B)

lemma shear_apply (u) :
    x.shear y f u = (u.1, (u.2.1 + f u.1.1,u.2.2)) := by
  change (_,(_,_ + 0)) = _
  rw [add_zero]
  rfl

lemma shear_add : x.shear y (f+f') = (x.shear y f).trans (x.shear y f') := by
  refine Equiv.ext fun i => ?_
  simp [shear_apply x y,add_assoc]

lemma shear_neg : x.shear y (-f) = (x.shear y f).symm := by
  refine Equiv.ext fun i => (Equiv.eq_symm_apply _).mpr ?_
  simp [shear_apply x y]

lemma shear_zero : x.shear y 0 = .refl _ := by
  refine Equiv.ext fun i => ?_
  simp [shear_apply x y]

abbrev give := cost d (tandem x.node y.node) (x.shear y f)

lemma give_feed :
    x.give y d f = d.feed x.node y.node (x.plug y f) := cost_shakes ..

lemma give_add : x.give y d (f+f') ≤ x.give y d f + x.give y d f' := by
  rw [give,shear_add]
  exact cost_trans ..

lemma give_neg : x.give y d (-f) = x.give y d f := by
  rw [give,shear_neg]
  exact cost_symm ..

lemma give_zero : x.give y d 0 = 0 := by
  rw [give,shear_zero,cost_nil]

lemma give_chain (g : B →+ C) :
    x.give z d (g.comp f) ≤ 2 * (x.give y d f + y.give z d g) := by
  rw [give_feed,give_feed,give_feed]
  exact d.through x.node y.node z.node (x.plug y f) (y.plug z g) (map_add _)

lemma give_emb (e : Y.Embed X) :
    (x.embed e).give (y.embed e) (clearFog X) f = x.give y (clearFog Y) f := by
  simpa only [embed_pair] using! (cost_emb (tandem x.node y.node) (x.shear y f) e)

/-- Adjoin a hidden pad. -/
abbrev pack (A C : Bus) (u : Node Y A) (v : Node Y C) : Bag Y A :=
  ⟨C,tandem u v⟩

lemma give_pack_l (u : Node Y A) (v : Node Y C) :
    (pack A C u v).give y d f = d.feed u y.node (fun a => (f a,0)) := by
  rw [give_feed]
  exact d.feed_fst u y.node v (fun a => (f a,0))

lemma give_pack_r (u : Node Y B) (v : Node Y C) :
    x.give (pack B C u v) d f = d.feed x.node u (fun a => f a.1) := by
  rw [give_feed]
  exact d.feed_left x.node u v (fun a => f a.1)

lemma give_pack {D : Bus} (u : Node Y A) (v : Node Y C) (a : Node Y B) (b : Node Y D) :
    (pack A C u v).give (pack B D a b) d f = d.feed u a f := by
  rw [give_pack_l]
  exact d.feed_left u a b f

lemma give_bare (u : Node Y A) (v : Node Y B) :
    (bare A u).give (bare B v) d f = d.feed u v f :=
  give_pack (C := wire Unit) (D := wire Unit) d f u 0 v 0

lemma pay_bare_l (u v : Node Y A) :
    (bare A u).give y d f ≤ (bare A v).give y d f + 2 * dist u v := by
  refine (cost_pay d (tandem (bare A u).node y.node) ((bare A u).shear y f)
      (tandem (bare A v).node y.node)).trans ?_
  erw [dist_pair_l,dist_pair_l]
  exact le_rfl

lemma pay_bare_r (u v : Node Y B) :
    x.give (bare B u) d f ≤ x.give (bare B v) d f + 2 * dist u v := by
  refine (cost_pay d (tandem x.node (bare B u).node) (x.shear (bare B u) f)
      (tandem x.node (bare B v).node)).trans ?_
  erw [dist_pair_r,dist_pair_l]
  exact le_rfl

lemma embed_pack (e : Y.Embed X) (u : Node Y A) (v : Node Y C) :
    (pack A C u v).embed e = pack A C (e u) (e v) := by
  simp [pack,embed,embed_pair]

lemma embed_bare (e : Y.Embed X) (u : Node Y A) :
    (bare A u).embed e = bare A (e u) := by
  simp [bare,embed,embed_pair]
end Bag

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
