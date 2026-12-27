module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort

/-!
# Growth and blend relations for urns

Specializations of `Scan.GrowPort` and `Scan.StackPort`. Say urns
grow or blend if there exists a fitting integral transaction.

We also have the relation of blending at specified panels, and
likewise growth at panels. Here we use **seat rigs** and require
lifting of the sensed isomorphism between them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short

variable {R : Realization} [R.World] {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}

section grow
variable {c : Budget β} {B : β → AxBlock ℝ J}
variable {r : β → α} {le : (b.comp r).LinLe c} {e : I ↪ J}
    {h : ∀ i, (A (r i)).Sub e (B i)}
    {u : Urn R b A w} {t : Urn R c B (fun i => (w (r i)).reaxis e)}

def Grows (u : Urn R b A w) (r : β → α) (le : (b.comp r).LinLe c) (e : I ↪ J)
    (h : ∀ i, (A (r i)).Sub e (B i))
    (t : Urn R c B (fun i => (w (r i)).reaxis e)) : Prop :=
  ∃ f, (growPort R r le e h w).Fits (le := le.le) u.scan t.scan f

lemma Grows.lIso (g : u.Grows r le e h t) {x y} (hy : growTw R r le e x = y) :
    ((u.scan.rig x).push (growSquare r le.le _)).LIso (t.scan.rig y)
      ((growPort R r le e h w).land x y hy) :=
  let ⟨_,hg⟩ := g
  hg.lIso_land hy

variable {P : Panel b I} {Q : Panel c J}

def GrowsAt (u : Urn R b A w) (r : β → α) (le : (b.comp r).LinLe c) (e : I ↪ J)
    (h : ∀ i, (A (r i)).Sub e (B i))
    (t : Urn R c B (fun i => (w (r i)).reaxis e))
    (hp : P.Safe) (hq : Q.Safe) : Prop :=
  ∀ d x y (hy : growTw R r le e x = y),
    ((u.rig hp x).push (growSquare r le.le _)).LIso (t.rig hq y)
      (((growPort R r le e h w).panel P Q d).land x y hy)

lemma Grows.panel (g : u.Grows r le e h t) (hp : P.Safe) (hq : Q.Safe)
    (ha : (growTw R r le e).Arranges P.cuts Q.cuts) :
    u.GrowsAt r le e h t hp hq :=
  let ⟨_,hg⟩ := g
  fun _ _ _ hy => (hg.panel P Q (u.reg hp) (t.reg hq) ha).lIso_land hy

end grow

section blend
variable {B : α → AxBlock ℝ J} {C : α → AxBlock ℝ K} {v : α → Wrd J}
variable {e : I ↪ K} {f : J ↪ K}
    {h : ∀ i, (A i).Sub e (C i)} {k : ∀ i, (B i).Sub f (C i)}
    {hd : ∀ i, Disjoint (A i).s (B i).s}
    {u : Urn R b A w} {t : Urn R b B v}
    {z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f)}

def Blends (u : Urn R b A w) (t : Urn R b B v) (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s)
    (z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f)) : Prop :=
  ∃ j, (stackPort R b e f h k hd w v).Fits u.scan t.scan z.scan j

lemma Blends.lIso (g : u.Blends t e f h k hd z) {x y j}
    (hj : joinTw R b e f x y = j) :
    ((u.scan.rig x).tensor (tensorSquare _) (t.scan.rig y)).LIso (z.scan.rig j)
      ((stackPort R b e f h k hd w v).land x y j hj) :=
  let ⟨_,hg⟩ := g
  hg.lIso_land hj

variable {P : Panel b I} {Q : Panel b J} {U : Panel b K}

def BlendsAt (u : Urn R b A w) (t : Urn R b B v) (e : I ↪ K) (f : J ↪ K)
    (h : ∀ i, (A i).Sub e (C i)) (k : ∀ i, (B i).Sub f (C i))
    (hd : ∀ i, Disjoint (A i).s (B i).s)
    (z : Urn R b C (fun i => (w i).reaxis e * (v i).reaxis f))
    (hp : P.Safe) (hq : Q.Safe) (hu : U.Safe) : Prop :=
  ∀ d x y j (hj : joinTw R b e f x y = j),
    ((u.rig hp x).tensor (tensorSquare _) (t.rig hq y)).LIso (z.rig hu j)
      (((stackPort R b e f h k hd w v).panel P Q U d).land x y j hj)

lemma Blends.panel (g : u.Blends t e f h k hd z) (hp : P.Safe) (hq : Q.Safe) (hu : U.Safe)
    (ha : (joinTw R b e f).Arranges P.cuts Q.cuts U.cuts) :
    u.BlendsAt t e f h k hd z hp hq hu :=
  let ⟨_,hg⟩ := g
  fun _ _ _ _ hj => (hg.panel P Q U (u.reg hp) (t.reg hq) (z.reg hu) ha).lIso_land hj

end blend

variable (R)

omit [R.World] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

private lemma extend_iarch (e : I ↪ K) (x : I) {a : α → ℝ} (s : Cut (Ctrl a ℝ)) :
    (iarch x s).val.extend e = (iarch (e x) s).val := by
  change (iheft _ _).extend _ = iheft _ _
  simp only [iheft, iunary_eq, Twist.extend_unary]

lemma arranges_beacon {c : Budget β} (r : β → α) (le : (b.comp r).LinLe c)
    (e : I ↪ K) (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (growTw R r le e).Arranges (Panel.beacon x s).cuts
      (Panel.beacon (e x) (s.onIndex r le.lin)).cuts := by
  have eq : (growTw R r le e).cut (iarch x s) = iarch (e x) (s.onIndex r le.lin) :=
    Subtype.ext (extend_iarch e x (s.onIndex r le.lin))
  intro d; simp [Panel.beacon, eq]

lemma arranges_beacon_left (b : Budget α) (e : I ↪ K) (f : J ↪ K)
    (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (joinTw R b e f).Arranges (Panel.beacon x s).cuts []
      (Panel.beacon (e x) s).cuts := by
  have eq : ((joinTw R b e f).right 0).cut (iarch x s) = iarch (e x) s :=
    Subtype.ext (extend_iarch ..)
  intro d; simp [Panel.beacon, eq]

lemma arranges_beacon_right (b : Budget α) (e : I ↪ K) (f : J ↪ K)
    (x : J) (s : Cut (Ctrl b.u ℝ)) :
    (joinTw R b e f).Arranges [] (Panel.beacon x s).cuts
      (Panel.beacon (f x) s).cuts := by
  have eq : ((joinTw R b e f).left 0).cut (iarch x s) = iarch (f x) s :=
    Subtype.ext (extend_iarch ..)
  intro d; simp [Panel.beacon, eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
