module

public import Mathlib.Order.Directed
import Mathlib.Order.Zorn

set_option autoImplicit false

universe u v

namespace OAI.NumberTheory.BSD.C10

set_option linter.checkUnivs false in
public structure Demand where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  seq : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_seq : ∀ {X Y} (f : Hom X Y), seq (id X) f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f (id Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    seq (seq f g) h = seq f (seq g h)
  Code : Type
  Hit : Code → ∀ {X Y}, Hom X Y → Prop

namespace Demand

variable (C : Demand.{u,v})

public structure Diagram where
  Node : Type
  [pre : Preorder Node]
  [bot : OrderBot Node]
  [dir : IsDirectedOrder Node]
  obj : Node → C.Obj
  step : ∀ {i j}, i ≤ j → C.Hom (obj i) (obj j)
  step_refl : ∀ i, step (le_refl i) = C.id _
  step_trans : ∀ {i j k} (h : i ≤ j) (g : j ≤ k),
    C.seq (step h) (step g) = step (h.trans g)
  hit : ∀ i d, ∃ (j : Node) (h : i ≤ j), C.Hit d (step h)

attribute [instance] Diagram.pre Diagram.bot Diagram.dir

public structure Patch (X : C.Obj) where
  obj : ∀ {Y}, C.Hom X Y → C.Obj
  η : ∀ {Y} (f : C.Hom X Y), C.Hom Y (obj f)
  map : ∀ {Y Z} {f : C.Hom X Y} {g : C.Hom X Z}
    (h : C.Hom Y Z), C.seq f h = g → C.Hom (obj f) (obj g)
  natural : ∀ {Y Z} {f : C.Hom X Y} {g : C.Hom X Z}
    (h : C.Hom Y Z) (e : C.seq f h = g),
    C.seq (η f) (map h e) = C.seq h (η g)
  map_id : ∀ {Y} (f : C.Hom X Y), map _ (C.seq_id f) = C.id _
  map_seq : ∀ {Y Z W} {f : C.Hom X Y} {g : C.Hom X Z} {k : C.Hom X W}
    (a : C.Hom Y Z) (b : C.Hom Z W) (e : C.seq f a = g) (e' : C.seq g b = k),
    C.seq (map a e) (map b e') = map (C.seq a b) (by rw [← C.assoc, e, e'])

inductive Label (D : Type) where
| root
| graft (i : Label D) (d : D) (j : Label D)

structure V where
  label : Label C.Code
  obj : C.Obj

abbrev Net := ∀ i j : C.V, C.Hom i.obj j.obj → Prop

variable {C}

def Net.live (N : C.Net) (i : C.V) : Prop := N i i (C.id _)
def Net.hit (N : C.Net) (i : C.V) (d : C.Code) : Prop :=
  ∃ j f, N i j f ∧ C.Hit d f

structure Good (root : C.V) (N : C.Net) : Prop where
  live : N.live root
  bot : ∀ {i}, N.live i → ∃ f, N root i f
  src : ∀ {i j f}, N i j f → N.live i
  tgt : ∀ {i j f}, N i j f → N.live j
  seq : ∀ {i j k f g}, N i j f → N j k g → N i k (C.seq f g)
  thin : ∀ {i j f g}, N i j f → N i j g → f = g
  inj : ∀ {i j}, N.live i → N.live j → i.label = j.label → i = j
  dir : ∀ {i j}, N.live i → N.live j → ∃ k f g, N i k f ∧ N j k g
  fresh : ∀ {j a d b}, N.live j → j.label = .graft a d b →
    ∃ i, i.label = a ∧ N.hit i d

/-! ### Building nets via charts -/

structure Chart (root : C.V) (I : Type*) where
  v : I → C.V
  le : I → I → Prop
  arr : ∀ {i j}, le i j → C.Hom (v i).obj (v j).obj
  bot : I
  inj : Function.Injective (fun i => (v i).label)
  root_eq : v bot = root
  bot_le : ∀ i, le bot i
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  id : ∀ i, arr (refl i) = C.id _
  seq : ∀ {i j k} (h : le i j) (g : le j k), C.seq (arr h) (arr g) = arr (trans h g)
  dir : ∀ i j, ∃ k, le i k ∧ le j k
  fresh : ∀ {j a d b}, (v j).label = .graft a d b →
    ∃ (i k : I) (h : le i k), (v i).label = a ∧ C.Hit d (arr h)

namespace Chart

variable {r : C.V} {I : Type*} (D : Chart r I)

inductive Edge : ∀ i j : C.V, C.Hom i.obj j.obj → Prop
| intro {i j} (h : D.le i j) : Edge (D.v i) (D.v j) (D.arr h)

abbrev net : C.Net := D.Edge

lemma live_v (i) : D.net.live (D.v i) := by
  rw [Net.live, ← D.id i]
  exact .intro _

lemma src_range {i j f} (h : D.net i j f) : i ∈ Set.range D.v := by
  cases h; exact Set.mem_range_self _

lemma tgt_range {i j f} (h : D.net i j f) : j ∈ Set.range D.v := by
  cases h; exact Set.mem_range_self _

lemma invert {i j f} (h : D.net (D.v i) (D.v j) f) :
    ∃ g : D.le i j, D.arr g = f := by
  suffices ∀ {i' j' f'}, D.net i' j' f' →
      i' = D.v i → j' = D.v j → ∃ g : D.le i j, HEq (D.arr g) f' by
    simpa using this h rfl rfl
  rintro _ _ _ ⟨g⟩ ei ej
  cases D.inj (congrArg V.label ei)
  cases D.inj (congrArg V.label ej)
  exact ⟨g, HEq.rfl⟩

lemma good : Good r D.net where
  live := (congrArg D.net.live D.root_eq).mp (D.live_v D.bot)
  bot hi := by
    obtain ⟨i, rfl⟩ := D.src_range hi
    have hr : ∃ f, D.net (D.v D.bot) (D.v i) f := ⟨_, .intro (D.bot_le i)⟩
    rwa [D.root_eq] at hr
  src h := by cases h; exact D.live_v _
  tgt h := by cases h; exact D.live_v _
  seq := by
    rintro _ _ _ _ _ ⟨h⟩ hg
    obtain ⟨k,rfl⟩ := D.tgt_range hg
    obtain ⟨g,rfl⟩ := D.invert hg
    rw [D.seq]
    exact .intro _
  thin := by
    rintro _ _ _ _ ⟨h⟩ hg
    exact (D.invert hg).choose_spec
  inj hi hj e := by
    obtain ⟨i,rfl⟩ := D.src_range hi
    obtain ⟨j,rfl⟩ := D.src_range hj
    exact congrArg D.v (D.inj e)
  dir hi hj := by
    obtain ⟨i,rfl⟩ := D.src_range hi
    obtain ⟨j,rfl⟩ := D.src_range hj
    obtain ⟨k,hi,hj⟩ := D.dir i j
    exact ⟨_,_,_,.intro hi,.intro hj⟩
  fresh hj e := by
    obtain ⟨j,rfl⟩ := D.src_range hj
    obtain ⟨i,k,h,hi,hk⟩ := D.fresh e
    exact ⟨_,hi,_,_,.intro h,hk⟩

end Chart

lemma Good.exists_chart {r : C.V} {N : C.Net} (h : Good r N) :
    ∃ (I : Type) (D : Chart r I), D.net = N := by
  let I := {a // ∃ i, N.live i ∧ i.label = a}
  choose v hv ev using (fun i : I => i.property)
  have hsur : ∀ {j}, N.live j → ∃ i, v i = j :=
    fun {j} hj =>
      ⟨⟨_, j, hj, rfl⟩, h.inj (hv _) hj (ev _)⟩
  obtain ⟨bot,hbot⟩ := hsur h.live
  let le := fun i j => ∃ f, N (v i) (v j) f
  choose arr ha using (fun {i j} (p : le i j) => p)
  let D : Chart r I := {
    v, le, arr, bot
    inj := fun i j hij => Subtype.ext (((ev i).symm.trans hij).trans (ev j))
    root_eq := hbot
    bot_le i := by unfold le; rw [hbot]; exact h.bot (hv i)
    refl i := ⟨_, hv i⟩
    trans p q := ⟨_, h.seq (ha p) (ha q)⟩
    id i := h.thin (ha _) (hv i)
    seq p q := h.thin (h.seq (ha p) (ha q)) (ha _)
    dir i j := by
      obtain ⟨_,_,_,hf,hg⟩ := h.dir (hv i) (hv j)
      obtain ⟨k,rfl⟩ := hsur (h.tgt hf)
      exact ⟨k, ⟨_,hf⟩, _,hg⟩
    fresh e := by
      obtain ⟨_,ei,_,_,hf,hh⟩ := h.fresh (hv _) e
      obtain ⟨i,rfl⟩ := hsur (h.src hf)
      obtain ⟨k,rfl⟩ := hsur (h.tgt hf)
      refine ⟨i,k,⟨_,hf⟩,ei,?_⟩
      rwa [h.thin (ha _) hf]
  }
  refine ⟨I, D, le_antisymm ?_ ?_⟩
  · rintro _ _ _ ⟨p⟩
    exact ha p
  · intro i j f hf
    obtain ⟨i,rfl⟩ := hsur (h.src hf)
    obtain ⟨j,rfl⟩ := hsur (h.tgt hf)
    rw [← h.thin (ha (show le i j from ⟨_,hf⟩)) hf]
    exact Chart.Edge.intro (D := D) (show le i j from ⟨_,hf⟩)

/-! ### Grafting -/

lemma Patch.map_congr {X Y Z : C.Obj} (F : C.Patch X)
    {f : C.Hom X Y} {g : C.Hom X Z} {h h' : C.Hom Y Z}
    (p : h = h') (e : C.seq f h = g) (e' : C.seq f h' = g) :
    F.map h e = F.map h' e' := by
  cases p; rfl

lemma Chart.fill {r : C.V} {I : Type*} (D : Chart r I)
    (hmax : Maximal (Good r) D.net)
    (x : I) (d : C.Code) (F : C.Patch (D.v x).obj)
    (hF : C.Hit d (F.η (C.id _))) :
    ∃ j, ∃ h : D.le x j, C.Hit d (D.arr h) := by
  by_contra bad
  let label j := Label.graft (D.v x).label d (D.v j).label
  have skip i j : (D.v i).label ≠ label j := by
    intro e
    obtain ⟨k,w,h,hk,hh⟩ := D.fresh e
    cases D.inj hk
    exact bad ⟨w,h,hh⟩
  -- Indices for the copy
  let J := {j // D.le x j}
  let x' : J := ⟨x,D.refl x⟩
  let v : I ⊕ J → C.V
    | .inl i => D.v i
    | .inr j => ⟨label j.val, F.obj (D.arr j.property)⟩
  let le : I ⊕ J → I ⊕ J → Prop
    | .inl i, .inl j => D.le i j
    | .inl i, .inr j => D.le i j.val
    | .inr _, .inl _ => False
    | .inr i, .inr j => D.le i.val j.val
  let arr : ∀ {i j}, le i j → C.Hom (v i).obj (v j).obj
    | .inl _, .inl _, h => D.arr h
    | .inl _, .inr j, h => C.seq (D.arr h) (F.η (D.arr j.property))
    | .inr _, .inl _, h => False.elim h
    | .inr i, .inr _, h => F.map (D.arr h) (D.seq i.property h)
  have hxx : le (.inl x) (.inr x') := D.refl x
  have hhit : C.Hit d (@arr (.inl x) (.inr x') hxx) := by
    change C.Hit d (C.seq (D.arr (D.refl x)) (F.η (D.arr (D.refl x))))
    rw [D.id, C.id_seq]
    exact hF
  let D' : Chart r (I ⊕ J) := {
    v, le, arr
    bot := .inl D.bot
    inj := by
      rintro (i | i) (j | j) e
      · exact congrArg _ (D.inj e)
      · exact False.elim (skip _ _ e)
      · exact False.elim (skip _ _ e.symm)
      · exact congrArg _ (Subtype.ext (D.inj (Label.graft.inj e).2.2))
    root_eq := D.root_eq
    bot_le
    | .inl i => D.bot_le i
    | .inr i => D.bot_le _
    refl
    | .inl i => D.refl i
    | .inr i => D.refl i.val
    trans := by
      rintro (_|_) (_|_) (_|_) h g
      all_goals first | exact False.elim h | exact False.elim g | exact D.trans h g
    id := by
      rintro (i|i)
      · exact D.id _
      · exact ((F.map_congr (D.id _) _ _).trans (F.map_id _))
    seq := by
      rintro (i|i) (j|j) (k|k) h g
      all_goals try exact False.elim h
      all_goals try exact False.elim g
      · exact D.seq h g
      · change C.seq (D.arr h) (C.seq (D.arr g) (F.η (D.arr k.property))) = _
        rw [← C.assoc, D.seq]
      · change C.seq (C.seq (D.arr h) (F.η (D.arr j.property)))
          (F.map (D.arr g) (D.seq j.property g)) = _
        rw [C.assoc, F.natural, ← C.assoc, D.seq]
      · exact (F.map_seq (D.arr h) (D.arr g) (D.seq i.property h) (D.seq j.property g)).trans
          (F.map_congr (D.seq h g) _ _)
    dir := by
      let idx : I ⊕ J → I := Sum.elim _root_.id Subtype.val
      have lift {i : I ⊕ J} {k : J} (h : D.le (idx i) k.val) : le i (.inr k) := by
        cases i <;> exact h
      intro i j
      obtain ⟨k,hi,hj⟩ := D.dir (idx i) (idx j)
      obtain ⟨w,hx,hk⟩ := D.dir x k
      exact ⟨.inr ⟨w,hx⟩, lift (D.trans hi hk), lift (D.trans hj hk)⟩
    fresh := by
      rintro (j|j) a d' b e
      · obtain ⟨i,k,h,hi,hh⟩ := D.fresh e
        exact ⟨.inl i, .inl k, h, hi, hh⟩
      · obtain ⟨rfl,rfl,_⟩ := Label.graft.inj e
        exact ⟨.inl x, .inr x', hxx, rfl, hhit⟩
  }
  have hsub : D.net ≤ D'.net := by
    rintro _ _ _ ⟨h⟩
    exact Edge.intro (D := D') (show D'.le (.inl _) (.inl _) from h)
  have hle := hmax.2 D'.good hsub
  obtain ⟨i,ei⟩ := D.src_range (hle _ _ _ (D'.live_v (.inr x')))
  exact skip i x (congrArg V.label ei)

/-! ### Maximal nets -/

lemma exists_maximal_net (root : C.V) (hr : root.label = .root) :
    ∃ N, Maximal (Good root) N := by
  let D : Chart root Unit := {
    v := fun _ => root
    le := fun _ _ => True
    arr := fun _ => C.id _
    inj := fun _ _ _ => rfl
    bot := ()
    root_eq := rfl
    bot_le _ := trivial
    refl _ := trivial
    trans _ _ := trivial
    id _ := rfl
    seq _ _ := C.id_seq _
    dir _ _ := ⟨(), trivial, trivial⟩
    fresh h := by rw [hr] at h; cases h
  }
  refine (zorn_le_nonempty₀ {N | Good root N} ?_ D.net D.good).imp (fun _ h => h.2)
  intro c hg hc N₀ h₀
  change ∀ ⦃N⦄, N ∈ c → Good root N at hg
  let U : C.Net := fun i j f => ∃ N ∈ c, N i j f
  have pair {i j f i' j' g} (hf : U i j f) (hg : U i' j' g) :
      ∃ N ∈ c, N i j f ∧ N i' j' g := by
    obtain ⟨A,hA,hf⟩ := hf
    obtain ⟨B,hB,hg⟩ := hg
    obtain ⟨N,hN,ha,hb⟩ := hc.directedOn A hA B hB
    exact ⟨N,hN,ha _ _ _ hf,hb _ _ _ hg⟩
  refine ⟨U, show Good root U from ?_, fun N hN _ _ _ hf => ⟨N,hN,hf⟩⟩
  exact {
    live := ⟨N₀,h₀,(hg h₀).live⟩
    bot h := by
      obtain ⟨N,hN,h⟩ := h
      obtain ⟨f,hf⟩ := (hg hN).bot h
      exact ⟨f,N,hN,hf⟩
    src h := by
      obtain ⟨N,hN,h⟩ := h
      exact ⟨N,hN,(hg hN).src h⟩
    tgt h := by
      obtain ⟨N,hN,h⟩ := h
      exact ⟨N,hN,(hg hN).tgt h⟩
    seq h g := by
      obtain ⟨N,hN,h,g⟩ := pair h g
      exact ⟨N,hN,(hg hN).seq h g⟩
    thin h g := by
      obtain ⟨N,hN,h,g⟩ := pair h g
      exact (hg hN).thin h g
    inj h g := by
      obtain ⟨N,hN,h,g⟩ := pair h g
      exact (hg hN).inj h g
    dir h g := by
      obtain ⟨N,hN,h,g⟩ := pair h g
      obtain ⟨_,_,_,hi,hj⟩ := (hg hN).dir h g
      exact ⟨_,_,_,⟨N,hN,hi⟩,N,hN,hj⟩
    fresh h e := by
      obtain ⟨N,hN,h⟩ := h
      obtain ⟨_,hi,_,_,hf,hh⟩ := (hg hN).fresh h e
      exact ⟨_,hi,_,_,⟨N,hN,hf⟩,hh⟩
  }

variable (C)

/-- Small saturated diagram starting from any root, given functorial
solutions of single demands. -/
public theorem exists_diagram (X : C.Obj)
    (patch : ∀ (Y : C.Obj) (d : C.Code),
      ∃ F : C.Patch Y, C.Hit d (F.η (C.id _))) :
    ∃ D : C.Diagram, D.obj ⊥ = X := by
  obtain ⟨N,hN⟩ := exists_maximal_net (C := C) ⟨.root,X⟩ rfl
  obtain ⟨I,D,rfl⟩ := hN.1.exists_chart
  let pre : Preorder I := {
    le := D.le
    le_refl := D.refl
    le_trans _ _ _ := D.trans
  }
  let bot : OrderBot I := { bot := D.bot, bot_le := D.bot_le }
  exact ⟨{
    Node := I
    dir := ⟨D.dir⟩
    obj i := (D.v i).obj
    step := D.arr
    step_refl := D.id
    step_trans := D.seq
    hit i d := by
      obtain ⟨F,hF⟩ := patch (D.v i).obj d
      exact D.fill hN i d F hF
  }, congrArg V.obj D.root_eq⟩

end Demand
end OAI.NumberTheory.BSD.C10
