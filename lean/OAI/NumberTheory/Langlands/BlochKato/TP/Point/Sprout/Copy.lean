module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Pool

/-!
# Copies

Enlarge a system to one on all variables by grafting a fresh copy
of the whole DAG, conditioned on that system (which can read countably
many variables). The copy lives on a base, enabling relative extensions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {α : Type}

public structure Copy (S : Set (Endo W)) where
  f : Endo W
  mem : f ∈ S
  s : Set (Node W)
  base : Base s
  dec : Var W → Var W
  assigns : ∀ m ∈ S, Assignment s (m.values ∘ dec)
  link : ∀ q m : Endo W, q * f = m ↔ EqOn q.values (m.values ∘ dec) (vars s)

/-- Patterns guarded by tags from a supply. -/
private structure Plan (W : Field) where
  P : Pool W
  root : Node W
  base : Base {root}
  tag : ℕ × Bool → ℕ
  inj : Function.Injective tag
  fresh : root.tag ∉ range tag

private def Plan.child (pl : Plan W) (n : Node W)
    (par : n.L.idx → Var W) : Node W := by
  classical
  -- Keep label; if original inactive, disable the copy.
  exact Node.make n.L (pl.tag (n.tag,n.allow)) (decide (n ∈ active)) par

private structure Draft (W : Field) extends Plan W where
  enc : Var W → Var W
  within : ∀ v ∈ vars P.s, enc v = (root,P.idx v)
  outside : ∀ n ∉ P.s, ∀ k, enc (n,k) = (toPlan.child n (enc ∘ n.up),k)

private theorem Plan.draft (pl : Plan W) : ∃ d : Draft W, d.toPlan = pl := by
  classical
  obtain ⟨enc,h⟩ := recur (fun n p k =>
    if n ∈ pl.P.s then (pl.root,pl.P.idx (n,k)) else (pl.child n p,k))
  refine ⟨⟨pl,enc,?_,?_⟩,rfl⟩
  · rintro ⟨n,k⟩ hn
    rw [h,ite_eq_left (show n ∈ pl.P.s from hn)]
  · intro n hn k
    rw [h,ite_eq_right hn]

namespace Draft

variable (d : Draft W)

private def copyOf (n : Node W) := d.toPlan.child n (d.enc ∘ n.up)

private theorem codec : ∃ f, Function.LeftInverse f d.enc := by
  classical
  let split := Function.invFun d.tag
  obtain ⟨f,h⟩ := recur (fun n p k => if n.tag = d.root.tag then d.P.read k
    else (Node.make n.L (split n.tag).1 (split n.tag).2 p,k))
  refine ⟨f,?_⟩
  suffices r : ∀ n k, f (d.enc (n,k)) = (n,k) from fun ⟨n,k⟩ => r n k
  refine propagate _ d.P.base ?_ ?_
  · intro n hn k
    rw [d.within _ hn,h,ite_eq_left rfl,d.P.read_idx _ hn]
  · intro s _ le ok n hn ready k
    rw [d.outside _ (mt (@le n) hn),h]
    split
    next e => exact (d.fresh ⟨(n.tag,n.allow),e⟩).elim
    change (Node.make n.L (split (d.tag (n.tag,n.allow))).1
      (split (d.tag (n.tag,n.allow))).2 (f ∘ d.enc ∘ n.up),k) = _
    rw [show split (d.tag (n.tag,n.allow)) = _ from Function.leftInverse_invFun d.inj _,
      show f ∘ d.enc ∘ n.up = n.up from
        funext fun i => ok _ (ready i) _,Node.eta]

private def image : Set (Node W) :=
  insert d.root (d.copyOf '' d.P.sᶜ)

private theorem onpool (i : ℕ) : d.enc (d.P.read i) = (d.root,i) := by
  rw [d.within _ (d.P.mem i),d.P.idx_read]

private theorem domain : range d.enc = vars d.image := by
  ext ⟨m,i⟩
  constructor
  · rintro ⟨⟨n,k⟩,e⟩
    rw [← e]
    by_cases hn : n ∈ d.P.s
    · rw [d.within _ hn]; exact .inl rfl
    · rw [d.outside n hn]; exact .inr ⟨n,hn,rfl⟩
  · change m ∈ d.image → _
    rintro (e|⟨n,hn,rfl⟩)
    · subst m; exact ⟨_,d.onpool i⟩
    · exact ⟨_,d.outside n hn i⟩

private theorem below : Base d.image := by
  rintro m (e|⟨n,hn,rfl⟩)
  · subst m
    exact (d.base rfl).mono (singleton_subset_iff.mpr (.inl rfl))
  · intro i
    change d.enc (n.up i) ∈ vars d.image
    rw [← d.domain]
    exact mem_range_self _

private theorem rename (n) (hn : n ∉ d.P.s) :
    (d.copyOf n).vars = d.enc ∘ n.vars := by
  funext i
  cases i with
  | inl => rfl
  | inr k => exact (d.outside n hn k).symm

private theorem forward
    (init : Assignment d.P.s (var ∘ d.enc)) :
    Assignment univ (var ∘ d.enc) := by
  refine fun n _ => propagate (Checks (var ∘ d.enc)) d.P.base init ?_ n
  intro s base le ok m hm ready a
  have c : d.copyOf m ∈ active := by
    apply activate
    · simp [copyOf,Plan.child,Node.make,Node.allow,a]
    · intro B b
      apply eval_var.mp
      exact Assignment.trigger ok base ready a B b
  rw [Function.comp_assoc, ← d.rename m (mt (@le m) hm)]
  exact assignment_var (s := univ) _ trivial c

private theorem backward {z : Var W → X W}
    (root : Assignment {d.root} z)
    (all : Assignment univ (z ∘ d.enc)) : Assignment d.image z := by
  rintro m (e|⟨n,hn,rfl⟩)
  · subst m; exact root _ rfl
  · intro a
    have ha := (active_eq.le a).1
    simp [copyOf,Plan.child,Node.make,Node.allow] at ha
    rw [d.rename _ hn]
    exact all _ trivial ha

variable (S : Set (Endo W))

private def req (S : Set (Endo W)) (P : Pool W) :=
  theory ((fun m => m.values ∘ P.read) '' S)

private theorem required (P : Pool W) {m : Endo W} (hm : m ∈ S) :
    (req S P).sat (m.values ∘ P.read) :=
  fun _ h => h ⟨m,hm,rfl⟩

private theorem assembled
    (detect : ∀ m : Endo W, (req S d.P).sat (m.values ∘ d.P.read) → m ∈ S)
    (rules : ctx {d.root} = ((req S d.P).sub (Prod.mk d.root)).basis) :
    ∃ c : Copy S, c.s = d.image := by
  obtain ⟨dec,left⟩ := d.codec
  have pool (z : Var W → X W) :
      Assignment {d.root} z ↔ (req S d.P).sat ((z ∘ d.enc) ∘ d.P.read) := by
    rw [assignment_iff,rules,Function.comp_assoc,
      show d.enc ∘ d.P.read = Prod.mk d.root from funext d.onpool]
    exact ⟨fun h A a => h _ ⟨A,a,rfl⟩, by rintro h _ ⟨A,a,rfl⟩; exact h A a⟩
  have t := (pool _).mp assignment_var
  obtain ⟨f,hf⟩ := (d.forward (d.P.assignment_of_preserves _ (fun A a => t A (by
      rintro _ ⟨m,_,rfl⟩
      exact m.preserves A _ a)))).realize base_univ
  have fe : f.values = var ∘ d.enc := funext fun _ => hf trivial
  have fs := detect f (by rwa [fe])
  refine ⟨⟨f,fs,d.image,d.below,dec,?_,?_⟩,rfl⟩
  · intro m hm
    have e : (m.values ∘ dec) ∘ d.enc = m.values := funext fun _ => congrArg _ (left _)
    refine d.backward ((pool _).mpr ?_) ?_ <;> rw [e]
    · exact required S d.P hm
    · exact m.assigns _
  · intro q m
    rw [← d.domain]
    have k (v) : (q*f).values v = q.values (d.enc v) :=
      congrArg q.act (congrFun fe v)
    constructor
    · rintro rfl _ ⟨v,rfl⟩
      exact (k v).symm.trans (congrArg _ (left v).symm)
    · exact fun h => Endo.ext_var (funext fun v =>
        (k v).trans ((h (mem_range_self v)).trans (congrArg _ (left v))))

end Draft

public theorem clone [Countable α] (x : α → X W) (T : System W α)
    (S : Set (Endo W)) (trace : ∀ m : Endo W, m ∈ S ↔ T.sat (m • x))
    (ne : S.Nonempty) (supply : ℕ → ℕ) (inj : Function.Injective supply) :
    ∃ c : Copy S, ∀ n ∈ c.s, n.tag ∈ range supply := by
  obtain ⟨P,hP⟩ := pool x
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (Option (ℕ × Bool))
  obtain ⟨m,hm⟩ := ne
  obtain ⟨root,e,b,rules⟩ := install (Draft.req S P)
    (fun _ a => eval_possible (Draft.required S P hm _ a)) id Function.injective_id (supply (g none))
  let pl : Plan W := ⟨P,root,b,_,
    inj.comp (hg.comp (show Function.Injective (@some _) from fun _ _ => Option.some.inj)),by
    rintro ⟨k,hk⟩
    cases hg (inj (hk.trans e))⟩
  obtain ⟨d,de⟩ := pl.draft
  have decode (m : Endo W) :
      (m.values ∘ P.read) ∘ (P.idx ∘ name ∘ x) = m • x :=
    funext fun i => (congrArg m.values (P.read_idx _ (hP i))).trans (congrArg m.act (named _))
  obtain ⟨c,hc⟩ := d.assembled S (by
    rw [de]
    change ∀ m : Endo W, (Draft.req S P).sat _ → _
    intro m h
    apply (trace m).mpr
    rw [← decode]
    intro A a
    apply eval_sub.mp
    apply h
    rintro _ ⟨q,hq,rfl⟩
    exact eval_sub.mpr (by rw [decode]; exact (trace _).mp hq _ a)) (by rw [de]; exact rules)
  refine ⟨c,?_⟩
  rw [hc]
  rintro n (rfl|⟨k,_,rfl⟩)
  · rw [de]
    exact ⟨_,e.symm⟩
  · change d.tag (k.tag,k.allow) ∈ _
    rw [de]
    exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
