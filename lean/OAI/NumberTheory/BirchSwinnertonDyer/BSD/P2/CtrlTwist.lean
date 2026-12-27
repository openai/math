module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}

variable [Controls S] [ControlsFlip S] [Controls P]

namespace SeamTuple

section

def atIndexHom (u : ι → ℝ) (a : ι) :
    SeamTuple I (Ctrl u S) →+o SeamTuple I S :=
  mapHom (Ctrl.evalOrderHom u a) (fun _ => rfl)

def atIndex (D : SeamTuple I (Ctrl u S)) (a : ι) : SeamTuple I S :=
  atIndexHom u a D

variable (a : ι)

@[simp] theorem atIndexHom_apply (x : SeamTuple I (Ctrl u S)) : atIndexHom u a x = atIndex x a := rfl

@[simp] theorem atIndex_zero : atIndex (0 : SeamTuple I (Ctrl u S)) a = 0 :=
  map_zero (atIndexHom u a)

@[simp] theorem atIndex_add (x y : SeamTuple I (Ctrl u S)) :
    atIndex (x + y) a = atIndex x a + atIndex y a :=
  map_add (atIndexHom u a) x y

@[simp] theorem atIndex_neg (x : SeamTuple I (Ctrl u S)) :
    atIndex (-x) a = -(atIndex x a) :=
  map_neg (atIndexHom u a) x

@[simp] theorem atIndex_sub (x y : SeamTuple I (Ctrl u S)) :
    atIndex (x - y) a = atIndex x a - atIndex y a :=
  map_sub (atIndexHom u a) x y

@[simp] theorem atIndex_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I (Ctrl u S)) :
    atIndex (∑ z ∈ s, x z) a = ∑ z ∈ s, atIndex (x z) a :=
  map_sum (atIndexHom u a) _ _



variable (D : SeamTuple I (Ctrl u S))

@[simp] theorem atIndex_apply (i j) : D.atIndex a i j = ((D i j) a) := rfl

@[simp] theorem atIndex_restrict (f : J → I) :
    (D.restrict f).atIndex a = (D.atIndex a).restrict f := rfl

@[simp] theorem atIndex_extend (f : I ↪ J) :
    (D.extend f).atIndex a = (D.atIndex a).extend f := map_extend (Ctrl.evalOrderHom u a) (fun _ => rfl) D f

@[simp] theorem atIndex_pair (i j : I) (s : (Ctrl u S)) :
    (pair i j s).atIndex a = pair i j (s a) :=
  map_pair (Ctrl.evalOrderHom u a) (fun _ => rfl) _ _ _

end

section

def constHom (u : ι → ℝ) :
    SeamTuple I S →+o SeamTuple I (Ctrl u S) :=
  mapHom (Ctrl.constOrderHom u) (fun _ => rfl)

def const (D : SeamTuple I S) (u : ι → ℝ) : SeamTuple I (Ctrl u S) :=
  constHom u D

variable (u : ι → ℝ)

@[simp] theorem constHom_apply (x : SeamTuple I S) : constHom u x = const x u := rfl

@[simp] theorem const_zero : const (0 : SeamTuple I S) u = 0 :=
  map_zero (constHom u)

@[simp] theorem const_add (x y : SeamTuple I S) :
    const (x + y) u = const x u + const y u :=
  map_add (constHom u) x y

@[simp] theorem const_neg (x : SeamTuple I S) :
    const (-x) u = -(const x u) :=
  map_neg (constHom u) x

@[simp] theorem const_sub (x y : SeamTuple I S) :
    const (x - y) u = const x u - const y u :=
  map_sub (constHom u) x y

@[simp] theorem const_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I S) :
    const (∑ z ∈ s, x z) u = ∑ z ∈ s, const (x z) u :=
  map_sum (constHom u) _ _



variable (D : SeamTuple I S)

@[simp] theorem const_apply (i j) : D.const u i j = (Ctrl.const u (D i j)) := rfl

@[simp] theorem const_restrict (f : J → I) :
    (D.restrict f).const u = (D.const u).restrict f := rfl

@[simp] theorem const_extend (f : I ↪ J) :
    (D.extend f).const u = (D.const u).extend f := map_extend (Ctrl.constOrderHom u) (fun _ => rfl) D f

@[simp] theorem const_pair (i j : I) (s : S) :
    (pair i j s).const u = pair i j (Ctrl.const u s) :=
  map_pair (Ctrl.constOrderHom u) (fun _ => rfl) _ _ _

end

section

def reindexHom (r : κ → ι) (hr : Lin v (u ∘ r)) :
    SeamTuple I (Ctrl u S) →+o SeamTuple I (Ctrl v S) :=
  mapHom (Ctrl.reindexOrderHom r hr) (fun _ => rfl)

def reindex (D : SeamTuple I (Ctrl u S)) (r : κ → ι) (hr : Lin v (u ∘ r)) : SeamTuple I (Ctrl v S) :=
  reindexHom r hr D

variable (r : κ → ι) (hr : Lin v (u ∘ r))

@[simp] theorem reindexHom_apply (x : SeamTuple I (Ctrl u S)) : reindexHom r hr x = reindex x r hr := rfl

@[simp] theorem reindex_zero : reindex (0 : SeamTuple I (Ctrl u S)) r hr = 0 :=
  map_zero (reindexHom r hr)

@[simp] theorem reindex_add (x y : SeamTuple I (Ctrl u S)) :
    reindex (x + y) r hr = reindex x r hr + reindex y r hr :=
  map_add (reindexHom r hr) x y

@[simp] theorem reindex_neg (x : SeamTuple I (Ctrl u S)) :
    reindex (-x) r hr = -(reindex x r hr) :=
  map_neg (reindexHom r hr) x

@[simp] theorem reindex_sub (x y : SeamTuple I (Ctrl u S)) :
    reindex (x - y) r hr = reindex x r hr - reindex y r hr :=
  map_sub (reindexHom r hr) x y

@[simp] theorem reindex_sum {L : Type*} (s : Finset L) (x : L → SeamTuple I (Ctrl u S)) :
    reindex (∑ z ∈ s, x z) r hr = ∑ z ∈ s, reindex (x z) r hr :=
  map_sum (reindexHom r hr) _ _



variable (D : SeamTuple I (Ctrl u S))

@[simp] theorem reindex_apply (i j) : D.reindex r hr i j = (Ctrl.reindex r hr (D i j)) := rfl

@[simp] theorem reindex_restrict (f : J → I) :
    (D.restrict f).reindex r hr = (D.reindex r hr).restrict f := rfl

@[simp] theorem reindex_extend (f : I ↪ J) :
    (D.extend f).reindex r hr = (D.reindex r hr).extend f := map_extend (Ctrl.reindexOrderHom r hr) (fun _ => rfl) D f

@[simp] theorem reindex_pair (i j : I) (s : (Ctrl u S)) :
    (pair i j s).reindex r hr = pair i j (Ctrl.reindex r hr s) :=
  map_pair (Ctrl.reindexOrderHom r hr) (fun _ => rfl) _ _ _

end

end SeamTuple

namespace Twist

section

def evalHom (u : ι → ℝ) (a : ι) :
    Twist I (Ctrl u P) (Ctrl u S) →+o Twist I P S :=
  mapHom (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl)

def eval (D : Twist I (Ctrl u P) (Ctrl u S)) (a : ι) : Twist I P S :=
  evalHom u a D

variable (a : ι)

@[simp] theorem evalHom_apply (x : Twist I (Ctrl u P) (Ctrl u S)) : evalHom u a x = eval x a := rfl

@[simp] theorem eval_zero : eval (0 : Twist I (Ctrl u P) (Ctrl u S)) a = 0 :=
  map_zero (evalHom u a)

@[simp] theorem eval_add (x y : Twist I (Ctrl u P) (Ctrl u S)) :
    eval (x + y) a = eval x a + eval y a :=
  map_add (evalHom u a) x y

@[simp] theorem eval_neg (x : Twist I (Ctrl u P) (Ctrl u S)) :
    eval (-x) a = -(eval x a) :=
  map_neg (evalHom u a) x

@[simp] theorem eval_sub (x y : Twist I (Ctrl u P) (Ctrl u S)) :
    eval (x - y) a = eval x a - eval y a :=
  map_sub (evalHom u a) x y

@[simp] theorem eval_sum {L : Type*} (s : Finset L) (x : L → Twist I (Ctrl u P) (Ctrl u S)) :
    eval (∑ z ∈ s, x z) a = ∑ z ∈ s, eval (x z) a :=
  map_sum (evalHom u a) _ _



variable (D : Twist I (Ctrl u P) (Ctrl u S))

@[simp] theorem pole_eval (i) : (D.eval a).pole i = ((D.pole i) a) := rfl
@[simp] theorem seam_eval : (D.eval a).seam = D.seam.atIndex a := rfl

@[simp] theorem eval_restrict (f : J → I) :
    (D.restrict f).eval a = (D.eval a).restrict f := rfl

@[simp] theorem eval_extend (f : I ↪ J) :
    (D.extend f).eval a = (D.eval a).extend f := map_extend (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) D f

@[simp] theorem eval_pair (i j : I) (s : (Ctrl u S)) :
    (pair (P := (Ctrl u P)) i j s).eval a = pair i j (s a) :=
  map_pair (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) _ _ _

@[simp] theorem eval_rectangle (p : I → (Ctrl u P)) :
    (rectangle (S := (Ctrl u S)) p).eval a = rectangle (fun i => ((p i) a)) :=
  map_rectangle (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) _

@[simp] theorem eval_unary (i : I) (p : (Ctrl u P)) :
    (unary (S := (Ctrl u S)) i p).eval a = unary i (p a) :=
  map_unary (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) _ _

@[simp] theorem eval_base (p : (Ctrl u P)) :
    (base p : Twist I (Ctrl u P) (Ctrl u S)).eval a = base (p a) :=
  map_base (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) _

@[simp] theorem eval_inflate (p : (Ctrl u P)) (f : I ↪ J) :
    (D.inflate p f).eval a = (D.eval a).inflate (p a) f :=
  map_inflate (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) D p f

@[simp] theorem eval_boxplus (E : Twist I (Ctrl u P) (Ctrl u S)) (p : (Ctrl u P)) :
    (D.boxplus p E).eval a = (D.eval a).boxplus (p a) (E.eval a) :=
  map_boxplus (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) D E p

theorem live_eval (p : (Ctrl u P)) : (D.eval a).live (p a) ⊆ D.live p :=
  live_map (Ctrl.evalOrderHom u a) (Ctrl.evalOrderHom u a) (fun _ => rfl) D p

end

section

def constHom (u : ι → ℝ) :
    Twist I P S →+o Twist I (Ctrl u P) (Ctrl u S) :=
  mapHom (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl)

def const (D : Twist I P S) (u : ι → ℝ) : Twist I (Ctrl u P) (Ctrl u S) :=
  constHom u D

variable (u : ι → ℝ)

@[simp] theorem constHom_apply (x : Twist I P S) : constHom u x = const x u := rfl

@[simp] theorem const_zero : const (0 : Twist I P S) u = 0 :=
  map_zero (constHom u)

@[simp] theorem const_add (x y : Twist I P S) :
    const (x + y) u = const x u + const y u :=
  map_add (constHom u) x y

@[simp] theorem const_neg (x : Twist I P S) :
    const (-x) u = -(const x u) :=
  map_neg (constHom u) x

@[simp] theorem const_sub (x y : Twist I P S) :
    const (x - y) u = const x u - const y u :=
  map_sub (constHom u) x y

@[simp] theorem const_sum {L : Type*} (s : Finset L) (x : L → Twist I P S) :
    const (∑ z ∈ s, x z) u = ∑ z ∈ s, const (x z) u :=
  map_sum (constHom u) _ _



variable (D : Twist I P S)

@[simp] theorem pole_const (i) : (D.const u).pole i = (Ctrl.const u (D.pole i)) := rfl
@[simp] theorem seam_const : (D.const u).seam = D.seam.const u := rfl

@[simp] theorem const_restrict (f : J → I) :
    (D.restrict f).const u = (D.const u).restrict f := rfl

@[simp] theorem const_extend (f : I ↪ J) :
    (D.extend f).const u = (D.const u).extend f := map_extend (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) D f

@[simp] theorem const_pair (i j : I) (s : S) :
    (pair (P := P) i j s).const u = pair i j (Ctrl.const u s) :=
  map_pair (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) _ _ _

@[simp] theorem const_rectangle (p : I → P) :
    (rectangle (S := S) p).const u = rectangle (fun i => (Ctrl.const u (p i))) :=
  map_rectangle (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) _

@[simp] theorem const_unary (i : I) (p : P) :
    (unary (S := S) i p).const u = unary i (Ctrl.const u p) :=
  map_unary (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) _ _

@[simp] theorem const_base (p : P) :
    (base p : Twist I P S).const u = base (Ctrl.const u p) :=
  map_base (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) _

@[simp] theorem const_inflate (p : P) (f : I ↪ J) :
    (D.inflate p f).const u = (D.const u).inflate (Ctrl.const u p) f :=
  map_inflate (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) D p f

@[simp] theorem const_boxplus (E : Twist I P S) (p : P) :
    (D.boxplus p E).const u = (D.const u).boxplus (Ctrl.const u p) (E.const u) :=
  map_boxplus (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) D E p

theorem live_const (p : P) : (D.const u).live (Ctrl.const u p) ⊆ D.live p :=
  live_map (Ctrl.constOrderHom u) (Ctrl.constOrderHom u) (fun _ => rfl) D p

end

section

def reindexHom (r : κ → ι) (hr : Lin v (u ∘ r)) :
    Twist I (Ctrl u P) (Ctrl u S) →+o Twist I (Ctrl v P) (Ctrl v S) :=
  mapHom (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl)

def reindex (D : Twist I (Ctrl u P) (Ctrl u S)) (r : κ → ι) (hr : Lin v (u ∘ r)) : Twist I (Ctrl v P) (Ctrl v S) :=
  reindexHom r hr D

variable (r : κ → ι) (hr : Lin v (u ∘ r))

@[simp] theorem reindexHom_apply (x : Twist I (Ctrl u P) (Ctrl u S)) : reindexHom r hr x = reindex x r hr := rfl

@[simp] theorem reindex_zero : reindex (0 : Twist I (Ctrl u P) (Ctrl u S)) r hr = 0 :=
  map_zero (reindexHom r hr)

@[simp] theorem reindex_add (x y : Twist I (Ctrl u P) (Ctrl u S)) :
    reindex (x + y) r hr = reindex x r hr + reindex y r hr :=
  map_add (reindexHom r hr) x y

@[simp] theorem reindex_neg (x : Twist I (Ctrl u P) (Ctrl u S)) :
    reindex (-x) r hr = -(reindex x r hr) :=
  map_neg (reindexHom r hr) x

@[simp] theorem reindex_sub (x y : Twist I (Ctrl u P) (Ctrl u S)) :
    reindex (x - y) r hr = reindex x r hr - reindex y r hr :=
  map_sub (reindexHom r hr) x y

@[simp] theorem reindex_sum {L : Type*} (s : Finset L) (x : L → Twist I (Ctrl u P) (Ctrl u S)) :
    reindex (∑ z ∈ s, x z) r hr = ∑ z ∈ s, reindex (x z) r hr :=
  map_sum (reindexHom r hr) _ _



variable (D : Twist I (Ctrl u P) (Ctrl u S))

@[simp] theorem pole_reindex (i) : (D.reindex r hr).pole i = (Ctrl.reindex r hr (D.pole i)) := rfl
@[simp] theorem seam_reindex : (D.reindex r hr).seam = D.seam.reindex r hr := rfl

@[simp] theorem reindex_restrict (f : J → I) :
    (D.restrict f).reindex r hr = (D.reindex r hr).restrict f := rfl

@[simp] theorem reindex_extend (f : I ↪ J) :
    (D.extend f).reindex r hr = (D.reindex r hr).extend f := map_extend (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) D f

@[simp] theorem reindex_pair (i j : I) (s : (Ctrl u S)) :
    (pair (P := (Ctrl u P)) i j s).reindex r hr = pair i j (Ctrl.reindex r hr s) :=
  map_pair (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) _ _ _

@[simp] theorem reindex_rectangle (p : I → (Ctrl u P)) :
    (rectangle (S := (Ctrl u S)) p).reindex r hr = rectangle (fun i => (Ctrl.reindex r hr (p i))) :=
  map_rectangle (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) _

@[simp] theorem reindex_unary (i : I) (p : (Ctrl u P)) :
    (unary (S := (Ctrl u S)) i p).reindex r hr = unary i (Ctrl.reindex r hr p) :=
  map_unary (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) _ _

@[simp] theorem reindex_base (p : (Ctrl u P)) :
    (base p : Twist I (Ctrl u P) (Ctrl u S)).reindex r hr = base (Ctrl.reindex r hr p) :=
  map_base (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) _

@[simp] theorem reindex_inflate (p : (Ctrl u P)) (f : I ↪ J) :
    (D.inflate p f).reindex r hr = (D.reindex r hr).inflate (Ctrl.reindex r hr p) f :=
  map_inflate (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) D p f

@[simp] theorem reindex_boxplus (E : Twist I (Ctrl u P) (Ctrl u S)) (p : (Ctrl u P)) :
    (D.boxplus p E).reindex r hr = (D.reindex r hr).boxplus (Ctrl.reindex r hr p) (E.reindex r hr) :=
  map_boxplus (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) D E p

theorem live_reindex (p : (Ctrl u P)) : (D.reindex r hr).live (Ctrl.reindex r hr p) ⊆ D.live p :=
  live_map (Ctrl.reindexOrderHom r hr) (Ctrl.reindexOrderHom r hr) (fun _ => rfl) D p

end

end Twist
namespace SeamTuple

variable {D E : SeamTuple I (Ctrl u S)}

theorem le_iff_atIndex : D ≤ E ↔ ∀ i, D.atIndex i ≤ E.atIndex i :=
  ⟨fun h i => (atIndexHom u i).monotone' h,
    fun h _ _ i => h i _ _⟩

theorem ext_atIndex (he : ∀ i, D.atIndex i = E.atIndex i) : D = E :=
  le_antisymm (le_iff_atIndex.mpr fun _ => (he _).le) (le_iff_atIndex.mpr fun _ => (he _).ge)

@[simp] theorem atIndex_const (D : SeamTuple I S) (i : ι) :
    (D.const u).atIndex i = D := rfl

@[simp] theorem atIndex_reindex (D : SeamTuple I (Ctrl u S)) (r : κ → ι) (hr : Lin v (u ∘ r)) (j) :
    (D.reindex r hr).atIndex j = D.atIndex (r j) := rfl

variable [Nulls S]

theorem null_iff_atIndex : D.Null ↔ ∀ i, (D.atIndex i).Null :=
  ⟨fun h i _ _ => h _ _ i,fun h _ _ i => h i _ _⟩

theorem Null.atIndex (hh : D.Null) (i) : (D.atIndex i).Null :=
  null_iff_atIndex.mp hh i

theorem Null.const {D : SeamTuple I S} (hD : D.Null) (u : ι → ℝ) :
    (D.const u).Null := null_iff_atIndex.mpr (fun _ => hD)

theorem Null.reindex (hD : D.Null) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (D.reindex r hr).Null := null_iff_atIndex.mpr (fun _ => hD.atIndex _)

end SeamTuple

namespace Twist

variable {D E : Twist I (Ctrl u P) (Ctrl u S)}

theorem le_iff_eval : D ≤ E ↔ ∀ i, D.eval i ≤ E.eval i :=
  ⟨fun h i => (evalHom u i).monotone' h,
    fun h => ⟨fun _ i => (h i).1 _,fun _ _ i => (h i).2 _ _⟩⟩

theorem ext_eval (he : ∀ i, D.eval i = E.eval i) : D = E :=
  le_antisymm (le_iff_eval.mpr fun _ => (he _).le) (le_iff_eval.mpr fun _ => (he _).ge)

@[simp] theorem eval_const (D : Twist I P S) (i : ι) :
    (D.const u).eval i = D := rfl

@[simp] theorem eval_reindex (D : Twist I (Ctrl u P) (Ctrl u S)) (r : κ → ι) (hr : Lin v (u ∘ r)) (j) :
    (D.reindex r hr).eval j = D.eval (r j) := rfl

variable [Nulls S]

theorem null_iff_eval : D.Null ↔ ∀ i, (D.eval i).Null :=
  ⟨fun h i _ _ => h _ _ i,fun h _ _ i => h i _ _⟩

theorem Null.eval (hh : D.Null) (i) : (D.eval i).Null :=
  null_iff_eval.mp hh i

theorem Null.const {D : Twist I P S} (hD : D.Null) (u : ι → ℝ) :
    (D.const u).Null := null_iff_eval.mpr (fun _ => hD)

theorem Null.reindex (hD : D.Null) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (D.reindex r hr).Null := null_iff_eval.mpr (fun _ => hD.eval _)

end Twist
variable [Mass S ℝ] [ControlsMass S] [Mass P ℝ] [ControlsMass P]

namespace SeamTuple

theorem offset_atIndex_of_rowFinite {s : SeamTuple I (Ctrl u S)} (hs : s.RowFinite) (a i) :
    (s.atIndex a).offset i = s.offset i a := by
  unfold offset
  exact (map_finsum (Ctrl.eval u a) (hs.mass_finite i)).symm

@[simp] theorem offset_atIndex [Finite I] (s : SeamTuple I (Ctrl u S)) (a i) :
    (s.atIndex a).offset i = s.offset i a :=
  offset_atIndex_of_rowFinite (rowFinite_of_finite _) a i

@[simp] theorem offset_const [Finite I] (s : SeamTuple I S) (i) :
    (s.const u).offset i = Ctrl.const u (s.offset i) := by
  ext; rw [← offset_atIndex]; rfl

@[simp] theorem offset_reindex [Finite I] (s : SeamTuple I (Ctrl u S))
    (r : κ → ι) (hr : Lin v (u ∘ r)) (i) :
    (s.reindex r hr).offset i = Ctrl.reindex r hr (s.offset i) := by
  ext
  rw [← offset_atIndex, atIndex_reindex, offset_atIndex, Ctrl.reindex_apply]

end SeamTuple

namespace Twist

theorem width_eval_of_rowFinite {D : Twist I (Ctrl u P) (Ctrl u S)}
    (hf : D.seam.RowFinite) (a i) : (D.eval a).width i = D.width i a := by
  simp [width,SeamTuple.offset_atIndex_of_rowFinite hf]

variable [Finite I]
@[simp] theorem width_eval (D : Twist I (Ctrl u P) (Ctrl u S)) (a i) :
    (D.eval a).width i = D.width i a :=
  width_eval_of_rowFinite (SeamTuple.rowFinite_of_finite _) a i

@[simp] theorem width_const (D : Twist I P S) (i) :
    (D.const u).width i = Ctrl.const u (D.width i) := by
  ext; rw [← width_eval]; rfl

@[simp] theorem width_reindex (D : Twist I (Ctrl u P) (Ctrl u S))
    (r : κ → ι) (hr : Lin v (u ∘ r)) (i) :
    (D.reindex r hr).width i = Ctrl.reindex r hr (D.width i) := by
  ext
  rw [← width_eval,eval_reindex,width_eval,Ctrl.reindex_apply]

end Twist

variable [Apart S] [Nulls S]

namespace GeoMap

variable (P S) in
def eval (u : ι → ℝ) (a : ι) : GeoMap (Ctrl u P) (Ctrl u S) P S where
  pole := Ctrl.evalOrderHom u a
  seam := Ctrl.evalOrderHom u a
  scale := Ctrl.evalOrderHom u a
  mass_pole _ := rfl
  mass_seam _ := rfl
  rev_seam _ := rfl
  null_seam _ h := h a
  apart_seam _ _ h := h a

theorem eval_twist (D : Twist I (Ctrl u P) (Ctrl u S)) (a : ι) :
    (GeoMap.eval P S u a).twist D = D.eval a := rfl

theorem preservesApart_eval [Apart P] (a : ι) :
    (GeoMap.eval P S u a).PreservesApart :=
  fun _ _ h => h a

end GeoMap

namespace Twist

variable [Finite I] {D : Twist I (Ctrl u P) (Ctrl u S)} {U : Set I} {m : I → (Ctrl u ℝ)}

theorem BigOn.eval (h : D.BigOn U m) (a : ι) :
    (D.eval a).BigOn U (fun i => ((m i) a)) :=
  h.map (GeoMap.eval P S u a)

theorem WideWith.eval (h : D.WideWith m) (a : ι) :
    (D.eval a).WideWith (fun i => ((m i) a)) :=
  h.map (GeoMap.eval P S u a)

theorem Wide.eval (h : D.Wide) (a : ι) : (D.eval a).Wide :=
  h.map (GeoMap.eval P S u a)

end Twist

namespace GeoMap

variable (P S) in
def const (u : ι → ℝ) : GeoMap P S (Ctrl u P) (Ctrl u S) where
  pole := Ctrl.constOrderHom u
  seam := Ctrl.constOrderHom u
  scale := Ctrl.constOrderHom u
  mass_pole _ := rfl
  mass_seam _ := rfl
  rev_seam _ := rfl
  null_seam _ h _ := h
  apart_seam _ _ h _ := h

theorem const_twist (D : Twist I P S) (u : ι → ℝ) :
    (GeoMap.const P S u).twist D = D.const u := rfl

theorem preservesApart_const [Apart P] (u : ι → ℝ) :
    (GeoMap.const P S u).PreservesApart :=
  fun _ _ h _ => h

end GeoMap

namespace Twist

variable [Finite I] {D : Twist I P S} {U : Set I} {m : I → ℝ}

theorem BigOn.const (h : D.BigOn U m) (u : ι → ℝ) :
    (D.const u).BigOn U (fun i => (Ctrl.const u (m i))) :=
  h.map (GeoMap.const P S u)

theorem WideWith.const (h : D.WideWith m) (u : ι → ℝ) :
    (D.const u).WideWith (fun i => (Ctrl.const u (m i))) :=
  h.map (GeoMap.const P S u)

theorem Wide.const (h : D.Wide) (u : ι → ℝ) : (D.const u).Wide :=
  h.map (GeoMap.const P S u)

end Twist

namespace GeoMap

variable (P S) in
def reindex (r : κ → ι) (hr : Lin v (u ∘ r)) : GeoMap (Ctrl u P) (Ctrl u S) (Ctrl v P) (Ctrl v S) where
  pole := Ctrl.reindexOrderHom r hr
  seam := Ctrl.reindexOrderHom r hr
  scale := Ctrl.reindexOrderHom r hr
  mass_pole _ := rfl
  mass_seam _ := rfl
  rev_seam _ := rfl
  null_seam _ h _ := h _
  apart_seam _ _ h _ := h _

theorem reindex_twist (D : Twist I (Ctrl u P) (Ctrl u S)) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (GeoMap.reindex P S r hr).twist D = D.reindex r hr := rfl

theorem preservesApart_reindex [Apart P] (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (GeoMap.reindex P S r hr).PreservesApart :=
  fun _ _ h _ => h _

end GeoMap

namespace Twist

variable [Finite I] {D : Twist I (Ctrl u P) (Ctrl u S)} {U : Set I} {m : I → (Ctrl u ℝ)}

theorem BigOn.reindex (h : D.BigOn U m) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (D.reindex r hr).BigOn U (fun i => (Ctrl.reindex r hr (m i))) :=
  h.map (GeoMap.reindex P S r hr)

theorem WideWith.reindex (h : D.WideWith m) (r : κ → ι) (hr : Lin v (u ∘ r)) :
    (D.reindex r hr).WideWith (fun i => (Ctrl.reindex r hr (m i))) :=
  h.map (GeoMap.reindex P S r hr)

theorem Wide.reindex (h : D.Wide) (r : κ → ι) (hr : Lin v (u ∘ r)) : (D.reindex r hr).Wide :=
  h.map (GeoMap.reindex P S r hr)

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
