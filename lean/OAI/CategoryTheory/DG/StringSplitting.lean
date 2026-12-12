import OAI.CategoryTheory.DG.CyclicBarStrings

/-!
Splitting a vertex string at a vertex gives a prefix and a suffix with a common endpoint.
-/

/-! `VertexString`s index our coherent module calculus. -/

namespace OAI.CategoryTheory.DG.VertexString

noncomputable section

open _root_.CategoryTheory Category

variable {V W : Type} {loose : Bool}
variable {x y z l r : VertexString V}

def relabel (j : V → W) (x : VertexString V) : VertexString W :=
  ⟨x.n, fun i => j (x.color i)⟩

abbrev initial (x : VertexString V) : V := x.color 0

abbrev finalColor (x : VertexString V) : V := x.color x.top

/-- Active arrows. -/
structure ActiveMap (loose : Bool) (x y : VertexString V) where
  hom : x ⟶ y
  first : hom 0 = 0
  final_of : loose = false → hom y.top = x.top

namespace ActiveMap

instance : CoeFun (ActiveMap loose x y) (fun _ => y.Pos → x.Pos) := ⟨fun f => f.hom⟩

theorem mono (f : ActiveMap loose x y) : Monotone f := f.hom.mono

theorem preservesColor (f : ActiveMap loose x y) (i) : x.color (f i) = y.color i :=
  f.hom.preservesColor i

theorem final (f : ActiveMap false x y) : f y.top = x.top :=
  f.final_of rfl

theorem initial_eq (f : ActiveMap loose x y) : x.initial = y.initial := by
  rw [initial, ← f.first]
  exact f.preservesColor _

theorem finalColor_eq (f : ActiveMap false x y) : x.finalColor = y.finalColor := by
  rw [finalColor, ← f.final]
  exact f.preservesColor _

@[ext] theorem ext {f g : ActiveMap loose x y} (h : ∀ i, f i = g i) : f = g := by
  have h' := hom_ext h
  cases f; cases g; cases h'; rfl

def id (x : VertexString V) : ActiveMap loose x x :=
  ⟨𝟙 x, rfl, fun _ => rfl⟩

def comp (f : ActiveMap loose x y) (g : ActiveMap loose y z) : ActiveMap loose x z where
  hom := f.hom ≫ g.hom
  first := by rw [comp_apply, g.first, f.first]
  final_of := fun h => by rw [comp_apply, g.final_of h, f.final_of h]

def flex (f : ActiveMap loose x y) : ActiveMap true x y :=
  ⟨f.hom, f.first, by simp⟩

def relabel (j : V → W) (f : ActiveMap loose x y) :
    ActiveMap loose (x.relabel j) (y.relabel j) :=
  ⟨⟨f, f.mono, fun i => congrArg j (f.preservesColor i)⟩, f.first, f.final_of⟩

end ActiveMap

/-- Cut into two, with the vertex at the cut repeated. -/
structure CutAt (x l r : VertexString V) : Prop where
  size : x.n = l.n + r.n
  left (i : l.Pos) : x.color ⟨i.val, by rw [size]; omega⟩ = l.color i
  right (i : r.Pos) : x.color ⟨l.n + i.val, by rw [size]; omega⟩ = r.color i

namespace CutAt

variable (p : CutAt x l r)

def fst (p : CutAt x l r) : x ⟶ l :=
  ⟨fun i => ⟨i.val, by rw [p.size]; omega⟩, fun _ _ h => h, p.left⟩

/-- Projection to suffix. -/
def snd (p : CutAt x l r) : x ⟶ r :=
  ⟨fun i => ⟨l.n + i.val, by rw [p.size]; omega⟩,
    fun _ _ h => Nat.add_le_add_left h _, p.right⟩

theorem snd_top : p.snd r.top = x.top := Fin.ext p.size.symm

include p in
theorem initial_eq : x.initial = l.initial := p.left 0

include p in
theorem finalColor_eq : x.finalColor = r.finalColor := by
  rw [finalColor, ← p.snd_top]
  exact p.right _

include p in
theorem meet : l.finalColor = r.initial := (p.left l.top).symm.trans (p.right 0)

theorem relabel (j : V → W) (p : CutAt x l r) :
    CutAt (x.relabel j) (l.relabel j) (r.relabel j) :=
  ⟨p.size, fun i => congrArg j (p.left i), fun i => congrArg j (p.right i)⟩

/-- `CutAt` off the vertex in front. -/
theorem start (x : VertexString V) : CutAt x (one x.initial) x where
  size := (Nat.zero_add x.n).symm
  left i := by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]; rfl
  right i := congrArg x.color (Fin.ext (Nat.zero_add i.val))

/-- `CutAt` off the vertex in back. -/
theorem finish (x : VertexString V) : CutAt x x (one x.finalColor) where
  size := rfl
  left _ := rfl
  right i := by
    change Fin 1 at i
    rw [Subsingleton.elim i 0]; rfl

variable {l' r' : VertexString V}

structure Fits (p : CutAt x l r) (q : CutAt y l' r')
    (f : ActiveMap loose x y) (g : ActiveMap false l l') (h : ActiveMap loose r r') : Prop where
  left : f.hom ≫ q.fst = p.fst ≫ g.hom
  right : f.hom ≫ q.snd = p.snd ≫ h.hom

theorem Fits.relabel {p : CutAt x l r} {q : CutAt y l' r'}
    {f : ActiveMap loose x y} {g : ActiveMap false l l'} {h : ActiveMap loose r r'}
    (j : V → W) (e : p.Fits q f g h) :
    (p.relabel j).Fits (q.relabel j) (f.relabel j) (g.relabel j) (h.relabel j) where
  left := hom_ext fun i => congrArg (fun a : x ⟶ l' => a i) e.left
  right := hom_ext fun i => congrArg (fun a : x ⟶ r' => a i) e.right

end CutAt

private def snocColor (v : V) : (n : ℕ) → (Fin n → V) → (Fin (n+1) → V) :=
  Nat.rec (fun _ _ => v)
    (fun _ ih g => Fin.cases (g 0) (ih (fun i => g i.succ)))

private theorem snocColor_last (v : V) (n) (g : Fin n → V) :
    snocColor v n g (Fin.last n) = v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun i => g i.succ)

private theorem snocColor_cast (v : V) (n) (g : Fin n → V) (i : Fin n) :
    snocColor v n g i.castSucc = g i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih (fun i => g i.succ) j

def snoc (x : VertexString V) (v : V) : VertexString V :=
  ⟨x.n + 1, snocColor v _ x.color⟩

theorem finalColor_snoc (x : VertexString V) (v : V) : (x.snoc v).finalColor = v :=
  snocColor_last ..

theorem color_snoc (x : VertexString V) (v : V) (i : x.Pos) :
    (x.snoc v).color i.castSucc = x.color i := snocColor_cast v _ x.color i

theorem CutAt.snoc (v : V) (p : CutAt x l r) :
    CutAt (x.snoc v) l (r.snoc v) where
  size := congrArg Nat.succ p.size
  left i := (x.color_snoc v (p.fst i)).trans (p.left i)
  right i := by
    change Fin (r.n+1+1) at i
    induction i using Fin.lastCases with
    | last =>
      exact (congrArg (x.snoc v).color (Fin.ext
        (congrArg Nat.succ p.size.symm))).trans
        ((x.finalColor_snoc v).trans (r.finalColor_snoc v).symm)
    | cast i =>
      exact ((x.color_snoc v (p.snd i)).trans (p.right i)).trans
        (r.color_snoc v i).symm

/-- `CutAt` off last edge. -/
theorem CutAt.lastEdge (x : VertexString V) (v : V) :
    CutAt (x.snoc v) x tune⟦x.finalColor, v⟧ :=
  (CutAt.finish x).snoc v

def ActiveMap.consume (x : VertexString V) (v : V) : ActiveMap true (x.snoc v) x :=
  ⟨(CutAt.lastEdge x v).fst, rfl, by simp⟩

theorem CutAt.Fits.consume (v : V) (p : CutAt x l r) :
    (p.snoc v).Fits p (.consume x v) (.id l) (.consume r v) :=
  ⟨rfl, rfl⟩

namespace ActiveMap

variable (f : ActiveMap loose x y) {v : V} (hv : x.finalColor = v)

private def growFn (f : ActiveMap loose x y) :
    Fin (y.n + 1 + 1) → x.Pos := Fin.lastCases x.top f

private theorem grow_mono : Monotone f.growFn := by
  intro i j
  induction j using Fin.lastCases with
  | last =>
    unfold growFn
    rw [Fin.lastCases_last]
    exact fun _ => Fin.le_last _
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact fun hij => absurd hij (Fin.castSucc_lt_last _).not_ge
    | cast i =>
      unfold growFn
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact fun h => f.mono (show i ≤ j from h)

def grow (f : ActiveMap loose x y) (hv : x.finalColor = v) :
    ActiveMap false x (y.snoc v) where
  hom := ⟨f.growFn, f.grow_mono, by
    intro i
    change Fin (y.n + 1 + 1) at i
    induction i using Fin.lastCases with
    | last =>
      rw [growFn, Fin.lastCases_last]
      exact hv.trans (y.finalColor_snoc v).symm
    | cast i =>
      rw [growFn, Fin.lastCases_castSucc]
      exact (f.preservesColor i).trans (y.color_snoc v i).symm⟩
  first := by
    change f.growFn (0 : y.Pos).castSucc = 0
    rw [growFn, Fin.lastCases_castSucc]
    exact f.first
  final_of _ := by
    change f.growFn (Fin.last (y.n+1)) = x.top
    rw [growFn, Fin.lastCases_last]

theorem grow_cast (i : y.Pos) :
    f.grow hv i.castSucc = f i := by
  change f.growFn i.castSucc = f i
  rw [growFn, Fin.lastCases_castSucc]

theorem grow_consume :
    (f.grow hv).flex.comp (.consume y v) = f.flex :=
  ext (f.grow_cast hv)

theorem via_consume {a b : ActiveMap false x (y.snoc v)}
    (h : a.flex.comp (.consume y v) = b.flex.comp (.consume y v)) : a = b := by
  apply ext
  intro i
  change Fin (y.n+1+1) at i
  induction i using Fin.lastCases with
  | last => exact a.final.trans b.final.symm
  | cast i => exact congrArg (fun g : ActiveMap true x y => g i) h

def snoc (f : ActiveMap loose x y) (v : V) :
    ActiveMap false (x.snoc v) (y.snoc v) :=
  ((consume x v).comp f.flex).grow (x.finalColor_snoc v)

theorem snoc_consume (v : V) :
    (f.snoc v).flex.comp (.consume y v) = (consume x v).comp f.flex :=
  ((consume x v).comp f.flex).grow_consume _

theorem snoc_cast (v : V) (i : y.Pos) :
    f.snoc v i.castSucc = (f i).castSucc :=
  ((consume x v).comp f.flex).grow_cast _ i

theorem id_snoc (x : VertexString V) (v : V) :
    (id (loose := loose) x).snoc v = .id _ :=
  via_consume ((id x).snoc_consume v)

theorem flex_comp (g : ActiveMap loose y z) :
    (f.comp g).flex = f.flex.comp g.flex := rfl

theorem assoc {w : VertexString V} (g : ActiveMap loose y z) (k : ActiveMap loose z w) :
    (f.comp g).comp k = f.comp (g.comp k) := rfl

theorem comp_snoc (g : ActiveMap loose y z) (v : V) :
    (f.comp g).snoc v = (f.snoc v).comp (g.snoc v) := by
  apply via_consume
  rw [snoc_consume, flex_comp, flex_comp, assoc, snoc_consume, ← assoc, ← assoc, snoc_consume]

abbrev repeatLast (x : VertexString V) : ActiveMap false x (x.snoc x.finalColor) :=
  (id (loose := false) x).grow rfl

theorem repeat_consume (x : VertexString V) :
    (repeatLast x).flex.comp (.consume _ _) = .id x :=
  (id (loose := false) x).grow_consume rfl

end ActiveMap

namespace CutAt.Fits

variable {l' r' : VertexString V}
  {p : CutAt x l r} {q : CutAt y l' r'}
  {f : ActiveMap loose x y} {g : ActiveMap false l l'} {h : ActiveMap loose r r'}

theorem flex (e : p.Fits q f g h) : p.Fits q f.flex g h.flex :=
  ⟨e.left, e.right⟩

theorem id (p : CutAt x l r) :
    p.Fits p (.id (loose := loose) _) (.id _) (.id _) :=
  ⟨rfl, rfl⟩

theorem comp {l'' r''} {p' : CutAt z l'' r''}
    {f' : ActiveMap loose y z} {g' : ActiveMap false l' l''} {h' : ActiveMap loose r' r''}
    (e : p.Fits q f g h) (e' : q.Fits p' f' g' h') :
    p.Fits p' (f.comp f') (g.comp g') (h.comp h') where
  left := by
    change (f.hom ≫ f'.hom) ≫ _ = _
    rw [assoc, e'.left, ← assoc, e.left]
    rfl
  right := by
    change (f.hom ≫ f'.hom) ≫ _ = _
    rw [assoc, e'.right, ← assoc, e.right]
    rfl

theorem grow (e : p.Fits q f g h)
    {v : V} (hv : x.finalColor = v) :
    p.Fits (q.snoc v) (f.grow hv) g (h.grow (p.finalColor_eq.symm.trans hv)) where
  left := hom_ext fun i =>
    (f.grow_cast hv _).trans
      (congrArg (fun a : x ⟶ l' => a i) e.left)

  right := by
    let hv' := p.finalColor_eq.symm.trans hv
    apply hom_ext; intro i
    change f.grow hv ((q.snoc v).snd i) = p.snd (h.grow hv' i)
    change Fin (r'.n+1+1) at i
    induction i using Fin.lastCases with
    | last =>
      change f.grow hv ((q.snoc v).snd (r'.snoc v).top) =
        p.snd (h.grow hv' (r'.snoc v).top)
      rw [(q.snoc v).snd_top, (f.grow hv).final, (h.grow hv').final, p.snd_top]
    | cast i =>
      change f.grow hv (q.snd i).castSucc = _
      rw [f.grow_cast, h.grow_cast]
      exact congrArg (fun a : x ⟶ r' => a i) e.right

theorem snoc (v : V) (e : p.Fits q f g h) :
    (p.snoc v).Fits (q.snoc v) (f.snoc v) g (h.snoc v) :=
  ((consume v p).comp e.flex).grow _

end CutAt.Fits

namespace ActiveMap

def toInitial (x : VertexString V) : ActiveMap true x (one x.initial) :=
  ⟨x.vertex 0, rfl, by simp⟩

/-- Stack the whole string to one edge. Also creates through-edge. -/
def toEndpoints (x : VertexString V) : ActiveMap false x tune⟦x.initial, x.finalColor⟧ :=
  (toInitial x).grow rfl

end ActiveMap

private def rest (n : ℕ) (f : Fin (n+1+1) → V) : VertexString V :=
  ⟨n, fun i => f i.castSucc⟩

@[elab_as_elim]
theorem snocInduction {motive : VertexString V → Prop}
    (one : ∀ v, motive (one v))
    (more : ∀ x v, motive x → motive (x.snoc v)) (x : VertexString V) :
    motive x := by
  rcases x with ⟨n, f⟩
  induction n with
  | zero =>
    have : f = fun _ => f 0 :=
      funext fun i => congrArg f (Subsingleton.elim (α := Fin 1) i 0)
    rw [this]
    exact one (f 0)
  | succ n ih =>
    let x := rest n f
    have : f = (x.snoc (f (Fin.last _))).color := by
      funext i
      induction i using Fin.lastCases with
      | last => exact (x.finalColor_snoc _).symm
      | cast i => exact (x.color_snoc _ i).symm
    rw [this]
    exact more _ _ (ih (rest n f).color)

end

end OAI.CategoryTheory.DG.VertexString
