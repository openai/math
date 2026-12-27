module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query.Divide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sep.Fork

/-!
# Joint assembly

DAG solves in the visible category, to use for each of the two recurrences
in the proof. Also records two definitionally true pull comparison lemmas whose
proofs are written out for performance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

/-! ## Assembling affine recurrences in visible categories -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {Z : α → AxBlock ℝ J} {U : α → AxBlock ℝ K}

/-- A fibered binary DAG of polynomial depth, with vertices labeled at fixed
budget and support along each connected component. -/
structure Arbor (v : Budget α) where
  fiber : α → Type
  inner : (Σ i, fiber i) → Prop
  sprout : Bool → (j : Subtype inner) → fiber j.val.fst
  height : (Σ i, fiber i) → ℕ
  lower (e j) : height ⟨_,sprout e j⟩ < height j
  cheap : Bound.Poly (v.comp Sigma.fst).v (fun j => height j)

namespace Arbor

variable (d : Arbor v)

abbrev Node := Σ i, d.fiber i
abbrev Leaf := { i // ¬d.inner i }
abbrev Bud := Subtype d.inner

abbrev leaf : d.Leaf → d.Node := Subtype.val
abbrev bud : d.Bud → d.Node := Subtype.val
abbrev kid (e : Bool) (j : d.Bud) : d.Node := ⟨_,d.sprout e j⟩

abbrev base : d.Node → α := Sigma.fst
abbrev budget := v.comp d.base

@[elab_as_elim]
lemma induction {p : d.Node → Prop} (leaf : ∀ i, p (d.leaf i))
    (step : ∀ i, (∀ e, p (d.kid e i)) → p (d.bud i)) (i) : p i := by
  induction i using WellFounded.induction (measure d.height).wf with
  | h i ih =>
    by_cases h : d.inner i
    · exact step ⟨_,h⟩ (fun e => ih _ (d.lower e ⟨i,h⟩))
    · exact leaf ⟨_,h⟩

end Arbor

abbrev Token.re (x : Token R v B) (r : β → α) := x.pull r (.refl _)

abbrev Query.re (q : Query R v B) (r : β → α) := q.pull r (.refl _)

abbrev see (r : β → α) : Seen R v B ⥤ Seen R (v.comp r) (fun i => B (r i)) :=
  Seen.pull (v.comp r) r

namespace Token

private abbrev ground (x : Token R v B) := x.rig.extract x.represented

private abbrev over (x : Token R v B) (r : β → α) :
    Rig (reps _ ⋙ saw R (v.comp r) (fun i => B (r i))) (x.re r).obj where
  rep := (House.pull B r (.refl _)).obj x.ground.rep
  iso := (see r).mapIso x.ground.iso

private lemma compat (x : Token R v B) (r : β → α) :
    (x.re r).rig.LIso (x.over r).post (.refl _) := by
  have h := (Rig.lIso_extract x.represented).pull r (.refl _)
  rw [Functor.mapIso_refl] at h
  exact h.symm

private lemma ap_see (x y : Token R v B) (r : β → α) (f : x.ground.rep ⟶ y.ground.rep) :
    (see r).map (x.ground.ap y.ground f) =
      (x.over r).ap (y.over r) ((House.pull B r (.refl _)).map f) := rfl

end Token

namespace Arbor

variable (d : Arbor v)

private abbrev tree (R : Realization) [R.World] (B : α → AxBlock ℝ I) :
    Sep.Tree d.budget (fun i => R.live (B (d.base i)).s) where
  parent := d.inner
  child := d.kid
  rel _ _ := le_rfl
  scale _ _ := rfl
  sub _ _ := le_rfl
  depth := d.height
  lower := d.lower
  poly := d.cheap

private lemma ap_joint {P C : Type*} [Category* P] [Category* C] [Preadditive P]
    [Preadditive C] {F : P ⥤ C} [F.Additive]
    {X Y : C} {N M : Bool → C} (u : Rig F X) (v : Rig F Y)
    (s : ∀ e, Rig F (N e)) (t : ∀ e, Rig F (M e))
    {w : X ⟶ Y} {a : ∀ e, X ⟶ N e} {z : ∀ e, M e ⟶ Y}
    (hw : u.Lift v w)
    (ha : ∀ e, u.Lift (s e) (a e)) (hz : ∀ e, (t e).Lift v (z e))
    {f : u.rep ⟶ v.rep} (g : ∀ e, (s e).rep ⟶ (t e).rep)
    (h : f = hw.pick + ∑ e, ((ha e).pick ≫ g e ≫ (hz e).pick)) :
    u.ap v f = w + ∑ e, (a e ≫ (s e).ap (t e) (g e) ≫ z e) := by
  rw [h, Fintype.sum_bool, Fintype.sum_bool, Rig.ap_add, Rig.ap_add]
  simp only [Rig.ap_comp u (s _) v, Rig.ap_comp (s _) (t _) v, Rig.Lift.ap_pick]

/-- Recursive assembly. Joint at *all* vertices; coefficient families
need only lift jointly at leaves/branches respectively. -/
lemma solve (x y : Token R d.budget (fun i => B (d.base i)))
    {t w}
    (ht : (x.re d.leaf).rig.Lift (y.re d.leaf).rig t)
    (hw : (x.re d.bud).rig.Lift (y.re d.bud).rig w)
    {a : ∀ e, (x.re d.bud).obj ⟶ (x.re (d.kid e)).obj}
    {z : ∀ e, (y.re (d.kid e)).obj ⟶ (y.re d.bud).obj}
    (ha : ∀ e, (x.re d.bud).rig.Lift (x.re (d.kid e)).rig (a e))
    (hz : ∀ e, (y.re (d.kid e)).rig.Lift (y.re d.bud).rig (z e)) :
    ∃ f, x.rig.Lift y.rig f ∧ (see d.leaf).map f = t ∧
      (see d.bud).map f = w + ∑ e, (a e ≫ (see (d.kid e)).map f ≫ z e) := by
  have T := Rig.lift_post_iff.mp (ht.replace (x.compat _) (y.compat _))
  have W := Rig.lift_post_iff.mp (hw.replace (x.compat _) (y.compat _))
  have A e := Rig.lift_post_iff.mp ((ha e).replace (x.compat d.bud) (x.compat (d.kid e)))
  have Z e := Rig.lift_post_iff.mp ((hz e).replace (y.compat (d.kid e)) (y.compat d.bud))
  obtain ⟨f,h,k⟩ := (d.tree R B).solve (X := x.ground.rep) (Y := y.ground.rep)
    T.pick W.pick (fun e => (A e).pick) (fun e => (Z e).pick)
  refine ⟨x.ground.ap y.ground f, (Rig.lift_extract_iff x.represented y.represented).mp
    (x.ground.lift_ap _ _), ?_, ?_⟩
  · rw [Token.ap_see]
    exact (congrArg ((x.over d.leaf).ap (y.over d.leaf)) h).trans T.ap_pick
  · simp only [Token.ap_see]
    exact ap_joint (x.over d.bud) (y.over d.bud)
      (fun e => x.over (d.kid e)) (fun e => y.over (d.kid e))
      (f := (d.tree R B).forks.map f) W A Z (fun e => ((d.tree R B).below e).map f) k

end Arbor

end

/-! ## Strict pullbacks -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {U : α → AxBlock ℝ K}

namespace Query

variable (q : Query R v B) {γ : Type} {u : Budget γ}

private lemma strict (p : Query R v B)
    (a : q.A = p.A) (x : q.X = p.X) (y : q.Y = p.Y) (d : q.D = p.D)
    (h : q.a ≍ p.a) (k : q.b ≍ p.b) (l : q.d ≍ p.d) : q = p := by
  cases q; cases p; dsimp only at *
  cases a; cases x; cases y; cases d
  cases h; cases k; cases l; rfl

lemma pull_comp (p : β → α) (le : (v.comp p).Le w)
    (r : γ → β) (le' : (w.comp r).Le u) (hle : (v.comp (p ∘ r)).Le u) :
    (q.pull p le).pull r le' = q.pull (p ∘ r) hle := by
  have get (x : Token R v B) :
      (x.pull p le).pull r le' = x.pull (p ∘ r) hle := rfl
  exact strict _ _ (get q.A) (get q.X) (get q.Y) (get q.D) .rfl .rfl .rfl

private lemma arrow {C : Type*} [Category* C] (F : C ⥤ C) {X Y : C}
    (h : F = 𝟭 _) (f : X ⟶ Y) : F.map f ≍ f := by cases h; rfl

private lemma tid (x : Token R v B) : x.pull id (.refl _) = x := rfl

lemma pull_id : q.pull id (.refl _) = q := by
  let F : Seen R v B ⥤ Seen R v B := Seen.pull v id
  have h : F = 𝟭 _ := rfl
  exact strict _ _ (tid q.A) (tid q.X) (tid q.Y) (tid q.D)
    (arrow F h q.a) (arrow F h q.b) (arrow F h q.d)

end Query

end

/-! ## Recursive division -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {U : α → AxBlock ℝ K}

def Query.cost (q : Query R v B) (f : q.Var) (s : Sonde R v B) : ENNReal :=
  s.sense.len.rk ((q.res f) s)

lemma Query.cost_send {q p r : Query R v B}
    (c : Lane q p) (d : Lane q r) (h : c.mass + d.mass = q.d)
    (f : p.Var) (g : r.Var) (s : Sonde R v B) :
    q.cost (c.send f + d.send g) s ≤ p.cost f s + r.cost g s := by
  rw [cost, c.bills d h]
  exact (s.sense.len.rk_add_le _ _).trans (add_le_add (c.toll f s) (d.toll g s))

lemma Arbor.approx (d : Arbor v)
    (q : Query R d.budget (fun i => B (d.base i))) (p : d.Node → ℝ)
    (pos : ∀ i, 0 ≤ p i)
    (add : ∀ i, p (d.kid true i) + p (d.kid false i) ≤ p (d.bud i))
    (base : (q.re d.leaf).Approx (p ∘ d.leaf))
    (divide : (q.re d.bud).Both (q.re (d.kid true)) (q.re (d.kid false))) :
    q.Approx p := by
  obtain ⟨a,b,h⟩ := divide
  obtain ⟨f,l,u⟩ := base
  let c : ∀ e, (q.re d.bud).Lane (q.re (d.kid e)) := Bool.rec b a
  obtain ⟨g,r,hg,recurrence⟩ := d.solve q.X q.Y l (Rig.lift_zero _ _)
    (fun e => (c e).lx) (fun e => (c e).ly)
  rw [zero_add, Fintype.sum_bool] at recurrence
  refine ⟨g,r,fun s => ?_⟩
  suffices ∀ i : d.Node, q.cost g (s.atIndex i) ≤ ENNReal.ofReal (p i) from this s.i
  intro i
  induction i using d.induction with
  | leaf i =>
    change (q.re d.leaf).cost ((see d.leaf).map g) (s.atIndex i) ≤ _
    rw [hg]
    exact u (s.atIndex i)
  | step i ih =>
    change (q.re d.bud).cost ((see d.bud).map g) (s.atIndex i) ≤ _
    rw [recurrence]
    refine (Query.cost_send a b h _ _ _).trans ?_
    refine (add_le_add (ih true) (ih false)).trans ?_
    rw [← ENNReal.ofReal_add (pos _) (pos _)]
    exact ENNReal.ofReal_le_ofReal (add i)

end

/-! ## Linear chain with affine forcing -/

section
variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {U : α → AxBlock ℝ K}

abbrev Tries (α : Type) := Σ _ : α, ℕ

abbrev start : Tries α → α := Sigma.fst

abbrev spot (s : Sonde R v B) (j : ℕ) :
    Sonde R (v.comp start) (fun i => B (start i)) :=
  s.atIndex ⟨s.i,j⟩

private lemma rc (x : Token R v B) (r : β → α) {γ : Type} (s : γ → β) :
    ((x.re r).re s).rig = (x.re (r ∘ s)).rig :=
  (Rig.pull_comp x.rig r (.refl _) s (.refl _) (.refl _)).symm

namespace Arbor

variable (n : α → ℕ) (cheap : Bound.Poly v.v (fun i => n i))

@[instance_reducible]
private def chain (cheap : Bound.Poly v.v (fun i => n i)) : Arbor v where
  fiber _ := ℕ
  inner i := 0 < i.2 ∧ i.2 ≤ n i.1
  sprout _ j := j.val.2.pred
  height i := min i.2 (n i.1)
  lower _ := by
    rintro ⟨⟨i,k⟩,h⟩
    change 0 < k ∧ k ≤ n i at h
    change min k.pred (n i) < min k (n i)
    rw [Nat.pred_eq_sub_one]
    omega
  cheap := (cheap.comp start).of_le fun i => by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Nat.cast_le]
    exact min_le_right ..

include cheap

lemma climb (x y : Token R v B)
    {t} (ht : (x.re start).rig.Lift (y.re start).rig t)
    {a} (ha : (x.re start).rig.Lift (x.re start).rig a)
    {z} (hz : (y.re start).rig.Lift (y.re start).rig z) :
    ∃ f, (x.re start).rig.Lift (y.re start).rig f ∧
    ∀ s : Sonde R v B, ∀ j < n s.i,
      f (spot s (j+1)) = t (spot s j) + a (spot s j) ≫ f (spot s j) ≫ z (spot s j) := by
  let d := chain n cheap
  let X := x.re start
  let Y := y.re start
  let r := d.kid true
  let T := (see r).map t
  let A := (see r).map a
  let Z := (see r).map z
  have lx : (X.re r).rig = (X.re d.bud).rig := (rc x start r).trans (rc x start d.bud).symm
  have ly : (Y.re r).rig = (Y.re d.bud).rig := (rc y start r).trans (rc y start d.bud).symm
  have hT : (X.re d.bud).rig.Lift (Y.re d.bud).rig T := by
    rw [← lx, ← ly]
    exact ht.pull r (.refl _)
  have hA : (X.re d.bud).rig.Lift (X.re r).rig A := by
    rw [← lx]; exact ha.pull r (.refl _)
  have hZ : (Y.re r).rig.Lift (Y.re d.bud).rig Z := by
    rw [← ly]; exact hz.pull r (.refl _)
  obtain ⟨f,l,_,eq⟩ := d.solve X Y (Rig.lift_zero _ _) hT
    (a := Bool.rec 0 A) (z := Bool.rec 0 Z)
    (Bool.rec (Rig.lift_zero _ _) hA) (Bool.rec (Rig.lift_zero _ _) hZ)
  simp only [Fintype.sum_bool, comp_zero, add_zero] at eq
  refine ⟨f,l,fun s j hj => ?_⟩
  let i : d.Bud := ⟨⟨s.i,j+1⟩,Nat.succ_pos _,Nat.succ_le_of_lt hj⟩
  exact congrFun eq (s.atIndex i)

end Arbor

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
