module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.TossPeel

/-!
# Cascade recovery for arbitrarily many leaves

Given the lite return lemma (two leaves, three axes), we recover
a fully critical star from its detecting band.

Fix a desired leaf i. Sweep through all the *other* leaves j:
carry the band forward by the round trip through j. This erases
the contribution of j modulo the rectangle, and preserves the
other leaf contributions up to a split change (modulo rectangle).
Afterwards we can decode i alone modulo rectangle. Apply the
inverse changes, in reverse order.

Here we recover all leaf contributions. The process uses only
one- and two-leaf operators, so all steps are controlled by
the sparse estimates. The number of steps is polynomial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

namespace Studio

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {s : I → Set ℝ}
variable {X Y : I → Raw C.R.A}

lemma Cheap.glue {f : ∀ i, X i ⟶ Y i} (p : I → Prop)
    (l : Cheap C (u ∘ Subtype.val) (s ∘ Subtype.val) (fun i : Subtype p => f i))
    (r : Cheap C (u ∘ Subtype.val) (s ∘ Subtype.val) (fun i : {i // ¬p i} => f i)) :
    Cheap C u s f := by
  refine ⟨fun i => ?_,.glue p l.tame r.tame⟩
  by_cases h : p i
  · exact l.over ⟨i,h⟩
  · exact r.over ⟨i,h⟩


structure Piece (C : Context) where
  {x y : Raw C.R.A}
  f : x ⟶ y

/-- Sets of pieces at bounded cost. -/
def Bargain (C : Context) (u : I → ℝ) (s : I → Set ℝ) (P : I → Set (Piece C)) : Prop :=
  ∀ ⦃J : Type⦄ (r : J → I) (x : J → Piece C), (∀ j, x j ∈ P (r j)) →
    Cheap C (u ∘ r) (s ∘ r) (fun j => (x j).f)

lemma Bargain.range {D : I → Type} {z : ∀ i, D i → Piece C}
    (h : ∀ ⦃J : Type⦄ (r : J → I) (x : ∀ j, D (r j)),
      Cheap C (u ∘ r) (s ∘ r) (fun j => (z _ (x j)).f)) :
    Bargain C u s (fun i => Set.range (z i)) := by
  intro J r x hx
  choose f e using hx
  obtain rfl := funext e
  exact h r f

lemma Bargain.union {P Q} (l : Bargain C u s P) (r : Bargain C u s Q) :
    Bargain C u s (fun i => P i ∪ Q i) :=
  fun _ t x hx => Cheap.glue (fun j => x j ∈ P (t j))
    (l (t ∘ Subtype.val) (x ∘ Subtype.val) Subtype.property)
    (r (t ∘ Subtype.val) (x ∘ Subtype.val) fun j => (hx j).resolve_left j.property)

inductive Rope (P : Set (Piece C)) :
    ℕ → {x y : Raw C.R.A} → (x ⟶ y) → Prop
| unit {x y} {f : x ⟶ y} : Piece.mk f ∈ P → Rope P 0 f
| cons {n x y z} {f : x ⟶ y} {g : y ⟶ z} : Piece.mk f ∈ P → Rope P n g →
    Rope P (n+1) (f ≫ g)

section

variable {P : Set (Piece C)} {n : ℕ} {x y z : Raw C.R.A} {f : x ⟶ y}

lemma Rope.snoc (h : Rope P n f) {g : y ⟶ z} (hg : Piece.mk g ∈ P) :
    Rope P (n+1) (f ≫ g) := by
  induction h with
  | unit hf => exact .cons hf (.unit hg)
  | cons hf _ ih => rw [Category.assoc]; exact .cons hf (ih hg)

private lemma Rope.wrap (h : Rope P n f) :
    ∃ (X : Fin (n+2) → Raw C.R.A) (g : ∀ j, X (src j) ⟶ X (tgt j)),
      (∀ j, Piece.mk (g j) ∈ P) ∧ Piece.mk (chain g) = Piece.mk f := by
  induction h with
  | @unit x y f hf =>
    refine ⟨consV x (fun _ => y), consV f (fun i => Fin.elim0 i),fun j => ?_,?_⟩
    · cases j using casesV
      · exact hf
      · exact Fin.elim0 ‹_›
    rw [chain_cons,chain_nil,Category.comp_id]
    rfl
  | @cons n x y z f _ hf _ ih =>
    obtain ⟨X,g,hg,e⟩ := ih
    cases e
    refine ⟨consV x X, consV f g, fun j => ?_, ?_⟩
    · cases j using casesV
      · exact hf
      · exact hg _
    rw [chain_cons]
    rfl

end


private lemma encoded {x y : I → Piece C} (e : ∀ i, x i = y i)
    (h : C.tame.GoodMap u (fun i => (x i).f)) :
    C.tame.GoodMap u (fun i => (y i).f) :=
  funext e ▸ h

lemma Bargain.walk {P} (h : Bargain C u s P) {f : ∀ i, X i ⟶ Y i}
    {n : I → ℕ} (c : Poly u (fun i => n i))
    (w : ∀ i, Rope (P i) (n i) (f i)) :
    Cheap C u s f := by
  constructor
  · intro i
    have l (x : Piece C) (hx : x ∈ P i) := (h (fun _ => i) (fun _ => x) (fun _ => hx)).over ()
    suffices ∀ {n x y} {g : x ⟶ y}, Rope (P i) n g → g.over (C.inBlock (s i)) from this (w i)
    intro n x y g h
    induction h with
    | unit hf => exact l _ hf
    | cons hf _ ih => exact (l _ hf).comp ih
  choose A g hg e using fun i => (w i).wrap
  exact encoded e (TameSys.GoodMap.chain_pos (X:=A) (by simp; exact c.add (.const ..))
    (fun _ => Nat.succ_pos _) (h (J:=Σ i, Fin (n i + 1)) Sigma.fst (fun z => .mk (g z.1 z.2)) (fun _ => hg _ _)).tame)


lemma Cheap.sum {J : I → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → (X i ⟶ Y i)} (c : Moderate u (fun i => Fintype.card (J i)))
    (h : Cheap C (u ∘ Sigma.fst) (s ∘ Sigma.fst) (fun j : Sigma J => f j.1 j.2)) :
    Cheap C u s (fun i => ∑ j, f i j) := by
  classical
  refine ⟨fun i => ?_, TameSys.GoodMap.sum c h.tame⟩
  induction (Finset.univ : Finset (J i)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a _ ha ih => rw [Finset.sum_insert ha]; exact (h.over ⟨i,a⟩).add ih

end Studio

namespace Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context}

section One

variable {X : Ribbon}

abbrev Mark (X : Ribbon) := { i // i ∈ X.leaves }
abbrev nil (X : Ribbon) := X.keep ∅
abbrev one (i : Mark X) := X.keep {i.val}
abbrev two (i j : Mark X) := X.keep {j.val,i.val}


@[instance_reducible]
def next (s : Stop) (c : Height) : Stop :=
  ⟨s.v,s.a+c,s.b+c⟩

/-- Signal emitted by an activation. -/
def AddOn.showAt {Y : Ribbon} (p : AddOn C Y X) (s : Stop) (h : High C X s.b) :
    E C Y s.b ⟶ B C X s.clip :=
  p.act h ≫ s.read h

section Step

variable {Y Z U V : Ribbon} {s : Stop} {c : Height}

structure Send (s : Stop) (c : Height) (f : Y.wide C ⟶ Z.wide C) : Prop where
  fit : f.Fits (.shift c)

namespace Send

variable {f : Y.wide C ⟶ Z.wide C} (d : Send s c f)

include d

lemma allows : f.Allows s.b (next s c).b :=
  d.fit.allows (by simp [next])

lemma begins : (f.localMap s.v).Allows s.clip.k (next s c).clip.k :=
  (d.fit _).allows (by simp [next])

lemma ends : (f.localMap s.v).Allows s.clip.l (next s c).clip.l :=
  (d.fit _).allows (by simp [next])

def app : B C Y s.clip ⟶ B C Z (next s c).clip :=
  (f.localMap s.v).app d.begins d.ends


def flash (p : AddOn C Y X) (q : AddOn C Z X) :
    B C X s.clip ⟶ B C X (next s c).clip :=
  eqToHom (p.clip _).symm ≫ d.app ≫ eqToHom (q.clip _)

lemma emit (p : AddOn C Y X) (q : AddOn C Z X) (ha : High C X s.b)
    (hb : High C X (next s c).b) :
    p.showAt s ha ≫ d.flash p q =
      f.onE (p.high ha) (q.high hb) d.allows ≫ q.showAt (next s c) hb := by
  rw [AddOn.showAt,p.emit,flash, Category.assoc,eqToHom_trans_assoc,eqToHom_refl,
    Category.id_comp,AddOn.showAt,q.emit,← Category.assoc,app]
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (Wide.Hom.read_app' ..)

variable {g : U.wide C ⟶ V.wide C} (e : Send s c g)
  (p : AddOn C Y U) (q : AddOn C Z V)
  (comm : f ≫ res C Z V = res C Y U ≫ g)

include comm

lemma app_comm :
    d.app ≫ eqToHom (q.clip _) = eqToHom (p.clip _) ≫ e.app := by
  rw [show eqToHom (q.clip _) = _ from ((q.beam _).app _ _).symm,
    show eqToHom (p.clip _) = _ from ((p.beam _).app _ _).symm,
    app,app, Wide.Band.Hom.app_app, Wide.Band.Hom.app_app]
  have h := congrArg (fun t => Wide.Hom.localMap t s.v) comm
  exact Wide.Band.Hom.congr_app h _ _


lemma flash_eq (r : AddOn C U X) (t : AddOn C V X) :
    d.flash (p.trans r) (q.trans t) = e.flash r t := by
  rw [flash, ← eqToHom_trans_assoc (r.clip _).symm (p.clip _).symm,
    ← eqToHom_trans (q.clip _) (t.clip _), ← Category.assoc d.app,
    d.app_comm e p q comm,Category.assoc (eqToHom (p.clip _)),
    eqToHom_trans_assoc (p.clip _).symm,eqToHom_refl,Category.id_comp]
  rfl

end Send

lemma AddOn.show_trans (p : AddOn C Z Y) (q : AddOn C Y X) (h : High C X s.b) :
    p.act (q.high h) ≫ q.showAt s h = (p.trans q).showAt s h := by
  rw [showAt,← Category.assoc,p.act_comp]; rfl

end Step

namespace Gem
variable (x : Gem C X)

include x

lemma base : AddOn C (nil X) X := x.to ∅
lemma leaf (i : Mark X) : AddOn C (one i) X := x.to _
lemma single (i : Mark X) : Drop C (one i) (nil X) i.val :=
  x.drop_keep i.property (by simp) (Set.notMem_empty _)

lemma pair (i j : Mark X) (h : i ≠ j) : Drop C (two i j) (one i) j.val :=
  x.drop_keep j.property rfl (fun e => h (Subtype.ext (Set.mem_singleton_iff.mp e).symm))

lemma pairj (i j : Mark X) : AddOn C (one j) (two i j) := x.mono (by simp)

end Gem

lemma one_leaf (i : Mark X) : (one i).leaves = {i.val} := by
  ext k
  have h := i.property
  by_cases hk : k = i.val
  · subst k; simpa [one] using (X.mem_leaves.mp h)
  simp [one,hk]

structure Halo (C : Context) (X : Ribbon) (u : Stop) : Prop extends Gem C X where
  long : Eligible (X.wide C) u .long

/-- After sweeping some leaves. -/
structure Phase (C : Context) (X : Ribbon) (u : Stop) where
  ok : Halo C X u
  paid : Finset ℝ
  sub : paid ⊆ X.leaves
  s : Stop
  eq : s = next u (∑ j ∈ paid, coin X j)

variable {u : Stop}


@[instance_reducible]
def Halo.start (h : Halo C X u) : Phase C X u :=
  ⟨h,∅, Finset.empty_subset _,u,by simp [next]⟩

namespace Phase
variable (p : Phase C X u)

lemma high : High C X p.s.b := by
  rw [p.eq]
  exact p.ok.long.high.mono (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    coin_nonneg _ _))

lemma here (i : Mark X) : High C (one i) p.s.b := (p.ok.leaf i).high p.high


lemma bump : p.s.Bump := by
  rw [p.eq]
  have h := p.ok.long.bump
  exact ⟨add_le_add h.le le_rfl, fun hw => congrArg₂ (· + ·) (h.away hw) rfl⟩

lemma cost (i : Mark X) (h : i.val ∉ p.paid) :
    (one i).buffer + Wide.deg (∑ j ∈ p.paid, coin X j) ≤ X.buffer := by
  let f : Height →+ ℝ := ⟨⟨Wide.deg, by simp⟩, Wide.deg_add⟩
  change _ + f _ ≤ _
  rw [map_sum,buffer,one_leaf,Finset.sum_singleton]
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => coin_le X j)) ?_
  change (X.star.spoke _).cash _ _ + _ ≤ _
  simpa only [Finset.sum_insert h] using! (show ∑ j ∈ insert i.val p.paid,
    (X.star.spoke j).cash X.scale (X.width j) ≤ X.buffer from
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset i.property p.sub)
      (fun _ _ _ => Spoke.cash_nonneg ..))

lemma long (i : Mark X) (h : i.val ∉ p.paid) :
    Eligible ((one i).wide C) p.s .long := by
  refine ⟨p.bump,p.here i,?_⟩
  rw [p.eq]
  have l : Wide.deg u.a ≤ X.floor C := p.ok.long.start
  change Wide.deg (u.a + _) ≤ -((one i).margin C + _) - X.width X.star.root
  rw [Wide.deg_add, show (one i).margin C = _ from X.margin_keep ..]
  unfold floor at l
  linarith [p.cost i h]


abbrev Field := B C X p.s.clip

abbrev Part (i : Mark X) := E C (one i) p.s.b

abbrev Base := E C (nil X) p.s.b

def basal : p.Base ⟶ p.Field := p.ok.base.showAt _ p.high
def emit (i : Mark X) : p.Part i ⟶ p.Field := (p.ok.leaf i).showAt _ p.high
def root (i : Mark X) : p.Base ⟶ p.Part i := (p.ok.single i).add.act (p.here i)

lemma root_emit (i) : p.root i ≫ p.emit i = p.basal :=
  (p.ok.single i).add.show_trans _ _

variable (j : Mark X) (h : j.val ∉ p.paid)

@[instance_reducible]
def step (h : j.val ∉ p.paid) : Phase C X u where
  ok := p.ok
  paid := insert j.val p.paid
  sub := Finset.insert_subset j.property p.sub
  s := next p.s (coin X j)
  eq := by rw [p.eq, Finset.sum_insert h,add_comm]; simp [next,add_assoc]

lemma sends : Send p.s (coin X j) (toss C (one j) (nil X) j) :=
  ⟨(p.ok.single j).tossFits⟩

def flash : p.Field ⟶ (p.step j h).Field :=
  (p.sends j).flash (p.ok.leaf j) p.ok.base

lemma lost : ∃ z, p.emit j ≫ p.flash j h = z ≫ (p.step j h).basal :=
  ⟨_,(p.sends j).emit _ _ p.high (p.step j h).high⟩


variable (i : Mark X) (n : i ≠ j)

lemma shot (n : i ≠ j) : PairShot C (two i j) (one i) (nil X) i j p.s.b (p.step j h).s.b :=
  ⟨⟨p.ok.pair i j n, (p.ok.to _).high p.high,rfl⟩,p.ok.single i,one_leaf i⟩

def reverse (n : i ≠ j) : (p.step j h).Part i ⟶ p.Part i :=
  (p.shot j h i n).reverse

lemma flash_emit :
    p.emit i ≫ p.flash j h = (p.shot j h i n).run ≫ (p.step j h).emit i := by
  have r := p.shot j h i n
  have e : Send p.s (coin X j) (toss C (two i j) (one i) j) := ⟨r.tossFits⟩
  have a : AddOn C (two i j) X := p.ok.to _
  have b := p.ok.leaf i
  have w := (p.sends j).flash_eq e (p.ok.pairj i j) (p.ok.single i).add
    (r.toss_comm (p.ok.single j) (p.ok.pairj i j) (p.ok.single i).add) a b
  unfold emit flash
  rw [w,← r.add.show_trans a,Category.assoc,e.emit a b p.high (p.step j h).high,
    ← Category.assoc,AddOn.act,Wide.Hom.onE_onE]
  rfl


/-- Data for sweep recovery. -/
structure Reads (g : p.Field ⟶ p.Part i) : Prop where
  diag : ∃ z, p.emit i ≫ g - 𝟙 _ = z ≫ p.root i
  off : ∀ k : Mark X, k.val ∉ p.paid → k ≠ i → p.emit k ≫ g = 0

open Limits

lemma sweep (L : Lite C)
    {g} (r : (p.step j h).Reads i g) :
    p.Reads i (p.flash j h ≫ g ≫ p.reverse j h i n) := by
  have c := (p.shot j h i n).reclaim L
  have e : (p.step j h).root i ≫ p.reverse j h i n = 0 := c.1
  have f : (p.step j h).emit i ≫ g ≫ p.reverse j h i n = p.reverse j h i n := by
    obtain ⟨z,hz⟩ := r.diag
    rw [← Category.assoc, sub_eq_iff_eq_add.mp hz, Preadditive.add_comp,Category.assoc,
      e,comp_zero,zero_add,Category.id_comp]
  constructor
  · rw [← Category.assoc,p.flash_emit j h i n,Category.assoc,f]
    exact c.2
  · intro k hk ki
    rw [← Category.assoc]
    by_cases kj : k = j
    · obtain ⟨z,hz⟩ := p.lost j h
      rw [kj,hz,Category.assoc, ← (p.step j h).root_emit i, Category.assoc,f,e,comp_zero]
    · have nh : k.val ∉ (p.step j h).paid :=
        Finset.mem_insert.not.mpr (not_or.mpr ⟨fun a => kj (Subtype.ext a),hk⟩)
      rw [p.flash_emit j h k kj,Category.assoc,
        ← Category.assoc _ g,r.off k nh ki,zero_comp,comp_zero]


def decode (hi : i.val ∉ p.paid) : p.Field ⟶ p.Part i :=
  (p.ok.leaf i).take (p.long i hi)

variable (C X u) in
structure Note where
  p : Phase C X u
  j : Mark X
  h : j.val ∉ p.paid

structure Couple (C : Context) (X : Ribbon) (u : Stop) extends Note C X u where
  i : Mark X
  n : i ≠ j

def pieces (C : Context) (X : Ribbon) (u : Stop) : Set (Piece C) :=
  Set.range (fun c : Note C X u => Piece.mk (c.p.decode c.j c.h)) ∪
    (Set.range (fun c : Note C X u => Piece.mk (c.p.flash c.j c.h)) ∪
     Set.range (fun c : Couple C X u => Piece.mk (c.p.reverse c.j c.h c.i c.n)))

noncomputable def left : Finset ℝ := (X.leaves \ p.paid).erase i.val

lemma available (k : Mark X) :
    k.val ∈ p.left i ↔ k ≠ i ∧ k.val ∉ p.paid := by
  simp [left]

lemma erase :
    (p.step j h).left i = (p.left i).erase j.val := by
  ext k
  simp only [left,step,Finset.mem_erase,Finset.mem_sdiff, Finset.mem_insert]
  tauto


lemma rewind (hi : i.val ∉ p.paid) (L : Lite C) :
    ∃ g, p.Reads i g ∧ Rope (pieces C X u) ((p.left i).card * 2) g := by
  induction e : (p.left i).card generalizing p with
  | zero =>
    refine ⟨p.decode i hi,⟨⟨0,?_⟩,?_⟩,.unit (.inl ⟨⟨p,i,hi⟩,rfl⟩)⟩
    · rw [emit,AddOn.showAt,decode,Category.assoc,AddOn.retract,zero_comp,sub_self]
    · intro k hk ki
      have := Finset.card_pos.mpr ⟨_, (p.available i k).mpr ⟨ki,hk⟩⟩
      omega
  | succ n ih =>
    have : ∃ k : Mark X, k ≠ i ∧ k.val ∉ p.paid := by
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < (p.left i).card)
      exact ⟨⟨k, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk).2).1⟩,
        (p.available ..).mp hk⟩
    obtain ⟨k,ki,hk⟩ := this
    obtain ⟨g,r,w⟩ := ih (p.step k hk) (by simp [step,hi,Ne.symm ki]) (by
      rw [erase,Finset.card_erase_of_mem ((p.available ..).mpr ⟨ki,hk⟩),e]
      omega)
    rw [Nat.succ_mul]
    exact ⟨_, p.sweep k hk i (Ne.symm ki) L r,
      .cons (.inr (.inl ⟨⟨p,k,hk⟩,rfl⟩)) (w.snoc (.inr (.inr ⟨⟨⟨p,k,hk⟩,i,ki.symm⟩,rfl⟩)))⟩

end Phase
end One

variable {I : Type} {u : I → ℝ} {s : I → Set ℝ}
variable {X : I → Ribbon}

lemma mark_card (x : Ctrl C u X) :
    Poly u (fun k => Fintype.card (Mark (X k))) := by
  simpa [Mark] using x.leaves_card

lemma sparse_one (i : ∀ k, Mark (X k)) : Sparse (fun k => one (i k)) :=
  sparse_iff.mpr ⟨1,fun k => by simp [one_leaf]⟩

private lemma empty (x : Ribbon) : (nil x).leaves = ∅ := by
  ext; simp [nil]

lemma sparse_nil : Sparse (fun k => nil (X k)) :=
  sparse_iff.mpr ⟨0, fun k => by simp [empty]⟩


private lemma hsum (w : ℝ → Height) (s : Finset ℝ) :
    Wide.height Place.sizeR (∑ j ∈ s, w j) ≤ ∑ j ∈ s, Wide.height Place.sizeR (w j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (Wide.height_triangle _ _ _ (fun _ => abs_add_le ..)).trans (add_le_add le_rfl ih)

namespace Kit

variable (x : Kit C u s X)

include x

lemma coins {t : I → Finset ℝ} (h : ∀ k, t k ⊆ (X k).leaves) :
    Thin u (fun k => ∑ j ∈ t k, coin (X k) j) :=
  let m := fringe_sum (f:=fun k j => Wide.height Place.sizeR (coin (X k) j)) x.leaves_card.expLin
    ((x.reindex (fun i : Fringe X => i.1.1)).coinCtrl (fun i => i.2))
  m.of_le' fun k => (abs_of_nonneg (Wide.height_nonneg ..)).le.trans
    ((hsum ..).trans (Finset.sum_le_sum_of_subset_of_nonneg (h k)
      (fun _ _ _ => Wide.height_nonneg ..)))

variable {b : I → Stop} (mb : Stop.Small u b) (p : ∀ k, Phase C (X k) (b k))

include mb

lemma shift : Stop.Small u (fun k => (p k).s) :=
  let c := (x.coins (fun k => (p k).sub)).smallPole
  (funext fun k => (p k).eq).symm ▸ (show Stop.Small u (fun k =>
    next (b k) (∑ j ∈ (p k).paid, coin (X k) j)) from ⟨mb.v,mb.a.add c,mb.b.add c⟩)


variable (j : ∀ k, Mark (X k)) (h : ∀ k, (j k).val ∉ (p k).paid)

lemma decode : Cheap C u s (fun k => (p k).decode (j k) (h k)) :=
  x.takes (sparse_one _) _ (x.shift mb p) _

lemma flashes : Cheap C u s (fun k => (p k).flash (j k) (h k)) :=
  let r k := (p k).ok.single (j k)
  let y := x.smaller (fun k => (p k).ok.leaf (j k))
  let z := y.strays r
  let ms := (x.shift mb p).clip
  let mt := (x.shift mb (fun k => (p k).step (j k) (h k))).clip
  (cheapEq (x.idB ms) _).comp
    (((y.tosses (sparse_one _) r).app ms.v ms.k ms.l mt.k mt.l _ _).comp
      (cheapEq (z.idB mt) _))

lemma reverses (L : Lite C)
    (i : ∀ k, Mark (X k)) (n : ∀ k, i k ≠ j k) :
    Cheap C u s (fun k => (p k).reverse (j k) (h k) (i k) (n k)) :=
  Kit.reverse _ L (x.smaller (fun k => (p k).ok.to _)) (x.shift mb p).b


lemma bargain (L : Lite C) :
    Bargain C u s (fun k => Phase.pieces C (X k) (b k)) :=
  .union
    (.range (fun _ r c => (x.reindex r).decode (mb.comp r) _ _ (fun k => (c k).h)))
    (.union
      (.range (fun _ r c => (x.reindex r).flashes (mb.comp r) _ _ (fun k => (c k).h)))
      (.range (fun _ r c => (x.reindex r).reverses (mb.comp r) _ _ (fun k => (c k).h)
        L _ (fun k => (c k).n))))

end Kit


namespace Halo

variable {X : Ribbon} {b : Stop} (h : Halo C X b)

lemma debt (i : Mark X) : i.val ∉ h.start.paid := Finset.notMem_empty _

/-- Instructions for recovering the leaf part i modulo rectangle. -/
def part (L : Lite C) (i : Mark X) : B C X b.clip ⟶ E C (one i) b.b :=
  (h.start.rewind i (h.debt i) L).choose

lemma reads (L : Lite C) (i) : h.start.Reads i (h.part L i) :=
  (h.start.rewind i (h.debt i) L).choose_spec.1

end Halo

lemma Kit.parts (x : Kit C u s X) {b} (mb : Stop.Small u b)
    (p : ∀ k, Halo C (X k) (b k)) (L : Lite C)
    (i : ∀ k, Mark (X k)) :
    Cheap C u s (fun k => (p k).part L (i k)) := by
  refine (x.bargain mb L).walk ?_ (fun k =>
    ((p k).start.rewind _ ((p k).debt (i k)) L).choose_spec.2)
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  refine (x.leaves_card.of_le' (fun k => ?_)).mul (.const ..)
  rw [Nat.abs_cast]
  exact_mod_cast Finset.card_le_card ((Finset.erase_subset ..).trans Finset.sdiff_subset)

end Cascade
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
