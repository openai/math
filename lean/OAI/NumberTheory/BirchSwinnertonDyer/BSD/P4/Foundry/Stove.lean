module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.TimeTree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal

/-!
# Seed bookkeeping

To run the one-letter insertion machine (`Factor.Job`), we need
a unary seed supply and spare pools. The *stove* hypothesis below says we
have all seeds on a countable palette of systems of pools,
at allotted costs. We can then insert one letter in the transition
between orchard stages.

For exactness, introduce actors: letters with a square-zero operator.
We will have suitable additional seed supplies for certain actors,
which we can use for compatible insertion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
open P2 Log BSD.Bound Short Factor _root_.CategoryTheory CategoryTheory

structure Actor where
  a : Letter
  d : a.coeff ⟶ a.coeff
  sq : d ≫ d = 0

variable {R : Realization} [R.World] {P : Pantry} {M N : ModelPlan}
    {α I : Type}

namespace Actor

def still (a : Letter) : Actor :=
  ⟨a, 0, by simp⟩

variable (s : Actor)

def Split : Prop :=
  ∃ h, s.d.matrix * h + h * s.d.matrix = 1

@[instance_reducible]
def role (x : I) (c : α → ℝ) (w : α → Wrd I) (i : α) : Wrd I :=
  Wrd.ins s.a x (c i) * w i

lemma avail (x : I) (c : ℝ) :
    (WAtom.coeff (.ins s.a x c) (.ins s.a x c) s.d.matrix).op.Avail := by
  exact WOp.geo_avail (.atom s.a ()) (.atom s.a ()) x c s.d.geo

def brush (x : I) (c : ℝ) : Brush ∅ (.ins s.a x c) (.ins s.a x c) :=
  .coeff _ _ _ _ (s.avail x c)

def action (x : I) (c : α → ℝ) (w : α → Wrd I) (i : α) :
    Brush ∅ (s.role x c w i) (s.role x c w i) :=
  (s.brush _ _).right _

/-- Permission on pantry P, template (alphabet/cost) N. -/
structure Pass (R : Realization) [R.World] (P : Pantry) (N : ModelPlan) : Prop where
  mem : s.a ∈ N.alphabet
  pay : ∃ g < N.cost s.a, ∃ k, Germ.Offers R (P.style k).Allows s.a s.d.matrix g

end Actor

/-- Permission at zero operator, for every letter in the alphabet. -/
def Stove (R : Realization) [R.World] (P : Pantry) (N : ModelPlan) : Prop :=
  ∀ a ∈ N.alphabet, (Actor.still a).Pass R P N

variable {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}
    {F : Orchard P} {n : ℕ}

lemma back_valid {n m : ℕ∞} (l : n ≤ m) (h : (F.layer m N).Valid b B w) :
    (F.layer n N).Valid b B w :=
  ⟨fun i => (F.fits l).allows (h.allows i),h.ctrl,h.accepts,h.weight⟩

lemma back_earlier (h : (F.layer n.succ N).Valid b B w) :
    (F.layer n N).Valid b B w :=
  back_valid (Nat.cast_le.mpr (Nat.le_succ n)) h

namespace Actor.Pass
variable {s : Actor} (p : s.Pass R P N)
    (hb : b.Light) (hw : (F.layer n.succ N).OK n b B w)
    (x : I) {c : α → ℝ} (hc : Lin b.u c)

@[instance_reducible]
def job : Job R (F.layer n N) n b I (.ordinary R) :=
  let k := p.pay.choose_spec.2.choose
  let t i := F.trio (hw.allows i) x k
  { light _ := hb
    B := B
    A i := (t i).choose
    Y i := (t i).choose_spec.choose
    Z i := (t i).choose_spec.choose_spec.choose
    trio i := (t i).choose_spec.choose_spec.choose_spec.1
    x := x
    O := w
    ok := ⟨back_earlier hw.valid,hw.2⟩
    c := c
    hc := hc
    a := s.a
    ha := p.mem
    g := max p.pay.choose s.a.poleHeight
    hg := le_max_right ..
    price := N.cost s.a
    paidUp := le_rfl
    priced _ := rfl
    cost := max_lt p.pay.choose_spec.1 (N.paysCost _)
    δ := s.d.matrix
    sq := congrArg Coeff.Hom.matrix s.sq
    commute := s.d.act
    avail := s.avail
    offers _ :=
      ⟨(P.style k).Allows,
        fun i => (t i).choose_spec.choose_spec.choose_spec.2,
        p.pay.choose_spec.2.choose_spec.mono (le_max_left ..)⟩ }

end Actor.Pass

lemma Actor.valid (s : Actor) (hs : s.a ∈ M.alphabet)
    (hb : b.Light) (hw : M.Valid b B w)
    (x : I) {c} (hc : Lin b.u c) :
    M.Valid b B (s.role x c w) :=
  (ModelPlan.Valid.ins hb hw.allows hs _ hc).mul hw

lemma light (hw : M.Valid b B w) (hl : ∀ i, (w i).length ≠ 0) : b.Light := by
  rcases isEmpty_or_nonempty α with k|⟨⟨i⟩⟩
  · exact b.light_finite
  · exact hw.weight.resolve_right (fun h => hl i (h i))

/-- Peel out a pivot letter. -/
lemma peel (hw : M.Valid b B w) (x : I) (c : α → ℝ) (a : Letter)
    (hp : ∀ i, (w i).Pivot x (c i) a) :
    b.Light ∧ Lin b.u c ∧ ∃ z, M.Valid b B z ∧
      (∀ i, (z i).Ceiling x (c i)) ∧
      (∀ i, (z i).length < (w i).length) ∧
      Nonempty (∀ i, WW.Weave (w i) (Wrd.ins a x (c i) * z i)) := by
  obtain ⟨z,hz,⟨e⟩⟩ := hw.ctrl.peel (fun i => (hp i).mem)
  have l i : (z i).length < (w i).length := by rw [(e i).length_eq]; simp
  refine ⟨light hw (fun i => by have := l i; omega),
    hw.ctrl.lin_pivot (fun i => ⟨_,hp i⟩), z, hw.of_sub hz ?_, fun i =>
      (WW.ceiling_mul.mp ((WW.ceiling_perm (e i).perm).mp (hp i).ceiling)).2, l, ⟨e⟩⟩
  exact fun i => (List.sublist_append_right ..).subperm.trans (e i).perm.symm.subperm

/-- Choose such pivots on pieces of a finite partition, with an optional
fallback (the actor is already a peak, or the word is short). -/
lemma color (hw : M.Valid b B w) (q : α → Prop)
    {J : Type} [Finite J] (x : J → I) (p : α → J → ℝ → Prop)
    (h : ∀ i, q i ∨ ∃ j c a, (w i).Pivot (x j) c a ∧ p i j c) :
    ∃ (κ : Type) (_ : Finite κ) (t : α → κ), ∀ k,
      (∀ i : {i // t i = k}, q i) ∨
      ∃ (j : J) (a : Letter) (c : {i // t i = k} → ℝ), a ∈ M.alphabet ∧
        (∀ i, (w i.val).Pivot (x j) (c i) a) ∧ (∀ i, p i.val j (c i)) := by
  obtain ⟨s,hs⟩ := hw.ctrl.letters
  let D := {a : s // a.val ∈ M.alphabet}
  let P (i : α) (ja : J × D) := ∃ c, (w i).Pivot (x ja.1) c ja.2.val.val ∧ p i ja.1 c
  have h' i : ∃ k : Option (J × D), k.elim (q i) (P i) := by
    rcases h i with hi | ⟨j,c,a,e,g⟩
    · exact ⟨none,hi⟩
    exact ⟨some (j,⟨⟨a,hs i _ _ e.mem⟩,hw.accepts i _ _ e.mem⟩), c,e,g⟩
  choose t ht using h'
  have l k (i : {i // t i = k}) : Option.elim k (q i) (P i) := by
    rcases i with ⟨i,rfl⟩; exact ht i
  refine ⟨_, inferInstance, t, ?_⟩
  rintro (_ | ⟨j,a⟩)
  · exact .inl (l none)
  · have k (i : {i // t i = some (j,a)}) : P i (j,a) := l _ i
    choose c hc pc using k
    exact .inr ⟨j,a.val,c,a.2,hc,pc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
