module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.EntropyLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm

/-! Synchronizing lattice operations, scores, entropy weights. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open SharedCat Filter Topology

section closure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closure of a relation. -/
def Close (r : X → Y → Prop) (x : X) (y : Y) :=
  (x,y) ∈ closure {p : X × Y | r p.1 p.2}

variable {r : X → Y → Prop} {x : X} {y : Y}

lemma Close.of (h : r x y) : Close r x y :=
  subset_closure h

lemma closed_close (r : X → Y → Prop) : IsClosed {p : X × Y | Close r p.1 p.2} :=
  isClosed_closure

lemma Close.induction {s : X → Y → Prop} (h : Close r x y)
    (hs : IsClosed {p : X × Y | s p.1 p.2}) (hrs : ∀ ⦃x y⦄, r x y → s x y) :
    s x y :=
  closure_minimal (fun _ hp => hrs hp) hs h


variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]

lemma Close.map (h : Close r x y) {s : U → V → Prop} {f : X → U} {g : Y → V}
    (hf : Continuous f) (hg : Continuous g)
    (e : ∀ x y, r x y → s (f x) (g y)) :
    Close s (f x) (g y) := by
  have : Set.MapsTo (Prod.map f g) {p | r p.1 p.2} {p | s p.1 p.2} :=
    fun _ hp => e _ _ hp
  exact this.closure (hf.prodMap hg) h

lemma Close.map₂ (h : Close r x y) {x' y'} (h' : Close r x' y')
    {s : U → V → Prop} {f : X → X → U} {g : Y → Y → V}
    (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (e : ∀ x y x' y', r x y → r x' y' → s (f x x') (g y y')) :
    Close s (f x x') (g y y') := by
  let R : Set (X × Y) := {p | r p.1 p.2}
  have cont : Continuous (fun p : (X×Y) × (X×Y) => (f p.1.1 p.2.1, g p.1.2 p.2.2)) :=
    (hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hg.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  have mem : ((x,y), (x',y')) ∈ closure (R ×ˢ R) := by
    rw [closure_prod_eq]; exact ⟨h,h'⟩
  refine Set.MapsTo.closure (t := {p | s p.1 p.2}) ?_ cont mem
  exact fun _ hp => e _ _ _ _ hp.1 hp.2

end closure


section
variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  {r : X → Y → Prop}

structure Link (r : X → Y → Prop) : Prop where
  top : r ⊤ ⊤
  bot : r ⊥ ⊥
  inf {x y x' y'} : r x y → r x' y' → r (x ⊓ x') (y ⊓ y')
  sup {x y x' y'} : r x y → r x' y' → r (x ⊔ x') (y ⊔ y')

variable {I : Type*}

lemma Link.finset_inf (h : Link r) (s : Finset I) {f : I → X} {g : I → Y}
    (e : ∀ i, r (f i) (g i)) :
    r (s.inf f) (s.inf g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.top
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact h.inf (e _) ih

lemma Link.finset_sup (h : Link r) (s : Finset I) {f : I → X} {g : I → Y}
    (e : ∀ i, r (f i) (g i)) :
    r (s.sup f) (s.sup g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.bot
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact h.sup (e _) ih

variable [MetricSpace X] [MetricSpace Y]

structure ClosedLink (r : X → Y → Prop) : Prop extends Link r where
  closed : IsClosed {p : X × Y | r p.1 p.2}

variable [LengthLattice X] [LengthLattice Y]


lemma Link.sync (h : Link r) : ClosedLink (Close r) where
  top := Close.of h.top
  bot := Close.of h.bot
  inf hx hx' := Close.map₂ hx hx' continuous_inf continuous_inf (fun _ _ _ _ => h.inf)
  sup hx hx' := Close.map₂ hx hx' continuous_sup continuous_sup (fun _ _ _ _ => h.sup)
  closed := closed_close _

namespace ClosedLink

variable [CompleteSpace X] [CompleteSpace Y]
variable (h : ClosedLink r)
include h

lemma iInf {f : I → X} {g : I → Y} (e : ∀ i, r (f i) (g i)) :
    r (⨅ i, f i) (⨅ i, g i) :=
  h.closed.mem_of_tendsto ((tendsto_finset_inf f).prodMk_nhds (tendsto_finset_inf g))
    (Eventually.of_forall fun s => h.finset_inf s e)

lemma iSup {f : I → X} {g : I → Y} (e : ∀ i, r (f i) (g i)) :
    r (⨆ i, f i) (⨆ i, g i) :=
  h.closed.mem_of_tendsto ((tendsto_finset_sup f).prodMk_nhds (tendsto_finset_sup g))
    (Eventually.of_forall fun s => h.finset_sup s e)


lemma eval {v : I → Score X} {w : I → Score Y}
    (a : Term I) (e : ∀ i ∈ a.vars, ∀ t, r ((v i).level t) ((w i).level t))
    (t) :
    r ((a.eval v).level t) ((a.eval w).level t) := by
  have const (c t) : r ((Score.const c).level t) ((Score.const c).level t) := by
    rw [Score.level_const, Score.level_const]
    split
    · exact h.top
    · exact h.bot
  induction a generalizing t with
  | atom i => exact e _ (by simp) t
  | const c => exact const c t
  | shift _ _ ih => exact ih e _
  | scale _ c ih =>
    rw [Term.eval, Term.eval]
    rcases lt_or_ge 0 c with hc|hc
    · rw [Score.level_scale _ hc, Score.level_scale _ hc]
      exact ih e _
    rw [Score.scale_of_nonpos _ hc, Score.scale_of_nonpos _ hc]
    exact const 0 _
  | inf _ _ ih jh =>
    exact h.inf (ih (fun i hi => e i (by simp [hi])) _) (jh (fun i hi => e i (by simp [hi])) _)
  | add _ _ ih jh =>
    rw [Term.eval, Term.eval, Score.level_add, Score.level_add]
    refine h.iInf fun x => h.iInf fun y => ?_
    by_cases hxy : x+y < t
    · simp only [hxy, iInf_pos]
      exact h.sup (ih (fun i hi => e i (by simp [hi])) _) (jh (fun i hi => e i (by simp [hi])) _)
    · simpa [hxy] using h.top


lemma entropy {c : ℝ} (hc : 0 ≤ c) (mass : ∀ {x y}, r x y → size y = c * size x)
    {v : I → Score X} {w : I → Score Y}
    (e : ∀ i t, r ((v i).level t) ((w i).level t)) (b : EntropyLaw v) :
    EntropyLaw w := by
  have f (s : Finset (Term I)) :
      size (s.inf fun a => (a.eval w).level 0) =
        c * size (s.inf fun a => (a.eval v).level 0) :=
    mass (h.finset_inf _ fun a => h.eval a (fun _ _ => e _) 0)
  apply EntropyLaw.of_terms
  simp only [f]
  exact EntropyIneq.mul b.terms hc

end ClosedLink
end


/-! ## Matching by lengths of finite lattice terms -/

section

variable {X Y : Type*} [Lattice X] [Lattice Y] [BoundedOrder X] [BoundedOrder Y]
  [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]
  {I : Type*}

/-- The same lattice table, up to a factor. -/
structure Table (c : ℝ) (v : I → X) (w : I → Y) : Prop where
  top : size (⊤ : Y) = c * size (⊤ : X)
  each (a : LatTerm I) : size (a.eval w) = c * size (a.eval v)

namespace Table

variable {c : ℝ} {v : I → X} {w : I → Y}

lemma atom (h : Table c v w) (i : I) :
    size (w i) = c * size (v i) :=
  h.each (.atom i)

lemma distance (h : Table c v w) (a b : LatTerm I) :
    dist (a.eval w) (b.eval w) = c * dist (a.eval v) (b.eval v) := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, mul_sub]
  exact congrArg₂ _ (h.each (.sup a b)) (h.each (.inf a b))

lemma transfer (h : Table c v w) (a b : LatTerm I)
    (eq : a.eval v = b.eval v) : a.eval w = b.eval w := by
  rw [← dist_eq_zero, h.distance, eq, dist_self, mul_zero]

lemma square (h : Table c v w) {i j m s}
    (sq : Square (v i) (v j) (v m) (v s)) :
    Square (w i) (w j) (w m) (w s) :=
  ⟨h.transfer (.inf (.atom i) (.atom j)) (.atom m) sq.1,
    h.transfer (.sup (.atom i) (.atom j)) (.atom s) sq.2⟩


variable {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]

lemma post (h : Table c v w) (f : Y → Z)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (ht : f ⊤ = ⊤) (hz : ∀ x, size (f x) = size x) :
    Table c v (f ∘ w) where
  top := by rw [← ht, hz, h.top]
  each e := by rw [Function.comp_def, ← e.map_eval _ hi hs, hz, h.each]

end Table
end


variable {X Y : Type*} [CompleteLattice X] [CompleteLattice Y]
  {I : Type*} {c : ℝ} {v : I → X} {w : I → Y}

inductive JointTerm (v : I → X) (w : I → Y) : X → Y → Prop where
  | top : JointTerm v w ⊤ ⊤
  | bot : JointTerm v w ⊥ ⊥
  | eval (a : LatTerm I) : JointTerm v w (a.eval v) (a.eval w)

lemma JointTerm.link : Link (JointTerm v w) where
  top := top
  bot := bot
  inf h g := by
    cases h with
    | top => simpa using g
    | bot => rw [bot_inf_eq, bot_inf_eq]; exact bot
    | eval a =>
      cases g with
      | top => rw [inf_top_eq, inf_top_eq]; exact eval a
      | bot => rw [inf_bot_eq, inf_bot_eq]; exact bot
      | eval b => exact eval (.inf a b)
  sup h g := by
    cases h with
    | top => rw [top_sup_eq, top_sup_eq]; exact top
    | bot => simpa using g
    | eval a =>
      cases g with
      | top => rw [sup_top_eq, sup_top_eq]; exact top
      | bot => rw [sup_bot_eq, sup_bot_eq]; exact eval a
      | eval b => exact eval (.sup a b)

variable [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]


lemma Table.mass (h : Table c v w) {x y} (e : Close (JointTerm v w) x y) :
    size y = c * size x := by
  refine e.induction (s := fun a b => size b = c * size a)
    (isClosed_eq (continuous_size.comp continuous_snd)
      (continuous_const.mul (continuous_size.comp continuous_fst))) ?_
  intro x y he
  cases he with
  | top => exact h.top
  | bot => simp
  | eval a => exact h.each a

/-- Transfer the entropy inequality along matching of all lattice terms.
The generators of the table here are, or include, the levels of the
basic scores. -/
lemma Table.entropy [CompleteSpace X] [CompleteSpace Y] (h : Table c v w)
    (hc : 0 ≤ c) {J : Type*} {s : J → Score X} {t : J → Score Y}
    (a : J → ℝ → I) (hs : ∀ j x, (s j).level x = v (a j x))
    (ht : ∀ j x, (t j).level x = w (a j x)) (b : EntropyLaw s) : EntropyLaw t :=
  JointTerm.link.sync.entropy hc h.mass
    (fun j x => by rw [hs, ht]; exact Close.of (.eval (.atom (a j x)))) b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
