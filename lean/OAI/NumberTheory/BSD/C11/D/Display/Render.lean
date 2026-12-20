module

public import OAI.NumberTheory.BSD.C11.D.Display.Defs
public import OAI.NumberTheory.BSD.C11.D.Grid.Map
public import OAI.NumberTheory.BSD.C11.D.Random.Core

/-!
# Rendering a site code

The sitewise scalar path evaluations in the raw frames form an ordinary
grid code. To obtain a row we need only undo the origin translation in
each coordinate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Function OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.D

instance : Sites Tors where
  tors t := by
    obtain ⟨n,hn,e⟩ := Tors.exists_grid t
    exact ⟨⟨n,hn⟩,e⟩
  div n t := Tors.surjective_nsmul (ne_of_gt n.prop) t
  card n := by
    have : NeZero (n : ℕ) := ⟨ne_of_gt n.prop⟩
    change Nat.card (Tors.grid n) = _
    rw [Nat.card_eq_fintype_card, Tors.card_grid]

variable {C : Stage} {V : C.Obj} {ι S T : Type}

/-- Replace a site (summand and starting point) by a translate. -/
def Site.move (b : ι → Tors) : Site ι S ≃ Site ι S :=
  (Equiv.refl S).prodCongr (Equiv.addRight b)

lemma Site.move_apply (b : ι → Tors) (p : Site ι S) :
    Site.move b p = (p.1, p.2 + b) := rfl

namespace Display

variable (g : Display V ι S)

def grid : Grid Kalg (Site ι S) V := ⟨g.ρ⟩

@[simp] lemma grid_act : g.grid.act = g.ρ := rfl

lemma shift_act (b : ι → Tors) (f : Site ι S → Kalg) (v : V) :
    g.shift b (g.ρ f v) = g.ρ (f ∘ Site.move b) (g.shift b v) :=
  DFunLike.congr_fun (g.shift_mul b f) v

variable (L : Code Kalg (Site ι S) T) (x : T → ι → Tors)

/-- Render the vector code as a row. -/
@[implicit_reducible] def render : Row T V where
  W := g.grid.obj L
  eval t := (g.shift (-(x t))).comp (g.grid.eval L t)

lemma render_eval (t : T) (v : g.grid.obj L) :
    (g.render L x).eval t v = g.shift (-(x t)) (g.grid.eval L t v) := rfl

lemma render_ext {v w : (g.render L x).W}
    (h : ∀ t, (g.render L x).eval t v = (g.render L x).eval t w) : v = w :=
  g.grid.ext_word L fun t => (g.shift_bijective _).injective (h t)

lemma render_ext_on {v w : (g.render L x).W} {J : Finset T} (hJ : L.Detects J)
    (h : ∀ t ∈ J, (g.render L x).eval t v = (g.render L x).eval t w) : v = w :=
  g.grid.ext_word_on L hJ fun t ht => (g.shift_bijective _).injective (h t ht)

-- Re-indexing the sites by translation.

variable (b : ι → Tors)

lemma move_mem (v : g.grid.obj L) :
    (fun t => g.shift b (g.grid.eval L t v)) ∈
        g.grid.vec (L.reindex (Site.move b)) := by
  induction v using g.grid.induction L with
  | col s y =>
    simp_rw [Grid.eval_col, grid_act, shift_act]
    exact g.grid.column_mem (L.reindex (Site.move b)) (fun p => s (Site.move b p)) (g.shift b y)
  | add _ _ a c =>
    simp_rw [map_add]
    exact add_mem a c

/-- Change of origin by the same translation in all coordinates. -/
def gridMove : g.grid.obj L ≅ₒ g.grid.obj (L.reindex (Site.move b)) :=
  ⟨⟨fun v => ⟨_, g.move_mem L b v⟩, g.grid.isHom _ fun t =>
        ((g.shift b).comp (g.grid.eval L t)).ok⟩,
    fun _ _ h => g.grid.ext_word L fun t => (g.shift_bijective b).injective
        (congrArg (g.grid.eval (L.reindex (Site.move b)) t) h),
    fun v => by
      have h := g.move_mem _ (-b) v
      have e : (L.reindex (Site.move b)).reindex (Site.move (-b)) = L := by
        ext p
        simp [Site.move_apply]
      rw [e] at h
      exact ⟨⟨_, h⟩, g.grid.ext_word _ fun t => DFunLike.congr_fun (g.shift_mul_neg b) _⟩⟩

lemma eval_gridMove (v : g.grid.obj L) (t : T) :
    g.grid.eval _ t (g.gridMove L b v) = g.shift b (g.grid.eval L t v) := rfl

lemma render_gridMove (v : g.grid.obj L) (t : T) (x' : T → ι → Tors)
    (h : x' t = b + x t) :
    (g.render _ x').eval t (g.gridMove L b v) = (g.render L x).eval t v := by
  rw [render_eval, eval_gridMove, ← Hom.mul_apply, ← g.shift_add, h,
      neg_add_rev, neg_add_cancel_right]
  rfl

variable {T' : Type} {L} {L' : Code Kalg (Site ι S) T'}

-- Speed up instance search.
attribute [local instance 10000] Submodule.module
variable (f : ∀ p, L p →ₗ[Kalg] L' p)

/-- Reading a coordinate of a code map. -/
lemma grid_eval_map {t : T} {t' : T'} {a : Site ι S → Kalg}
    (h : ∀ p s, (f p s).val t' = a p * s.val t) (v : g.grid.obj L) :
    g.grid.eval _ t' (g.grid.map _ _ f v) = g.ρ a (g.grid.eval _ t v) := by
  induction v using g.grid.induction L with
  | col s y =>
    have he : L'.coeff (fun p => f p (s p)) t' = a * L.coeff s t :=
      funext fun p => h p (s p)
    rw [Grid.map_col, Grid.eval_col, Grid.eval_col, he, map_mul]
    rfl
  | add _ _ a c => simp only [map_add, a, c]

variable {x} {x' : T' → ι → Tors}

/-- Reading a coordinate of a code map on rendered rows. -/
lemma render_eval_map {t : T} {t' : T'} {a : Site ι S → Kalg}
    (hx : x' t' = x t)
    (h : ∀ p s, (f p s).val t' = a p * s.val t) (v : g.grid.obj L) :
    (g.render _ x').eval t' (g.grid.map _ _ f v) =
      g.ρ (a ∘ Site.move (-x t)) ((g.render L x).eval t v) := by
  rw [render_eval, hx, g.grid_eval_map f h, g.shift_act]
  rfl

lemma render_eval_map_scalar {t : T} {t' : T'} {c : Kalg}
    (hx : x' t' = x t)
    (h : ∀ p s, (f p s).val t' = c * s.val t) (v : g.grid.obj L) :
    (g.render _ x').eval t' (g.grid.map _ _ f v) =
      g.scal.map V c ((g.render L x).eval t v) := by
  rw [g.render_eval_map f hx (a := fun _ => c) h, ← g.constant]; rfl

/-- A common way to define site maps. -/
def restrictMap (r : T' → T) (a : Site ι S → T' → Kalg)
    (h : ∀ p (s : L p), (fun t' => a p t' * s.val (r t')) ∈ L' p)
    (p : Site ι S) : L p →ₗ[Kalg] L' p where
  toFun s := ⟨_, h p s⟩
  map_add' _ _ := Subtype.ext (funext fun _ => mul_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_left_comm ..)

/--
A scalar multiplier on evaluation values, even when sites must be shifted
to realize it. For exactness or injectivity results use Grid.map separately,
with this lemma or its ingredients.
-/
lemma render_eval_after_move
    (f : ∀ p, (L.reindex (Site.move b)) p →ₗ[Kalg] L' p)
    {t : T} {t' : T'} {c : Kalg} (hx : x' t' = b + x t)
    (h : ∀ p s, (f p s).val t' = c * s.val t) (v : g.grid.obj L) :
    (g.render _ x').eval t' (g.grid.map _ _ f (g.gridMove L b v)) =
      g.scal.map V c ((g.render L x).eval t v) := by
  rw [g.render_eval_map_scalar f (x := fun t => b + x t) (t := t) hx h,
      g.render_gridMove L x b v t _ rfl]

lemma render_compare (r : T' → T) (c : T' → Kalg)
    (hx : ∀ t', x' t' = b + x (r t'))
    (h : ∀ p (s : L (Site.move b p)), (fun t' => c t' * s.val (r t')) ∈ L' p) :
    ∃ F : (g.render L x).W ⟶ₒ (g.render L' x').W, ∀ t' v,
      (g.render L' x').eval t' (F v) = g.scal.map V (c t') ((g.render L x).eval (r t') v) :=
  let f := restrictMap (L := L.reindex (Site.move b)) (L' := L') r (fun _ => c) h
  ⟨(g.grid.map _ _ f).comp (g.gridMove L b).hom,
    fun t' => g.render_eval_after_move b f (hx t') (fun _ _ => rfl)⟩

end Display
end OAI.NumberTheory.BSD.C11.D
