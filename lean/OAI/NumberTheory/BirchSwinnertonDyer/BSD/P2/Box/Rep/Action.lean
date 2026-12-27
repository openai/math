module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Realizations of box presentations

A box system with an action of the coefficient ring at the base,
agreeing on loops. Such a system evaluates all box matrices and is
canonically identified with realization of the raw boxes.
-/

namespace BSD.P2.Box.Rep

open Log

variable {I : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {D E F : Box I r} {u : Route I P}

variable (ρ : Rep V A)
variable {C' : Type*} [Category C'] [Preadditive C']
variable {W : Box I r ⥤ C'} [Binary W]

/-- Action compatible with loops. -/
structure Action (W : Box I r ⥤ C') [Binary W] where
  act : A →+* End (W.obj base)
  loop {u : Route I P} (h : IsLoop r u) : act (ρ.loop h) = h.eval W

/-- Defining action. -/
@[instance_reducible]
def native : ρ.Action V := ⟨ρ.emb, fun _ => ρ.emb_loop _⟩

namespace Action

variable {ρ} (σ : ρ.Action W)

/-- Rectangle coordinate frame, with columns and rows witnessing
realization by this matrix. -/
@[instance_reducible]
def frame (D : Box I r) : Raw.Frame σ.act (ρ.rect.obj D) where
  obj := W.obj D
  incl := d W D
  proj := c W D
  incl_proj i j := by rw [ρ.entry_obj, σ.loop, d, c, Valid.eval_eval]
  total := recovery W D

/-- Interpretation of any raw box map. -/
def read (f : ρ.rect.obj D ⟶ ρ.rect.obj E) : W.obj D ⟶ W.obj E :=
  (σ.frame D).map (σ.frame E) f

@[reassoc]
lemma read_entry (f : ρ.rect.obj D ⟶ ρ.rect.obj E) (i : D.Index) (j : E.Index) :
    d W D i ≫ σ.read f ≫ c W E j = σ.act (f.matrix j i) :=
  (σ.frame D).incl_map_proj (σ.frame E) f i j

lemma read_base (f : ρ.rect.obj base ⟶ ρ.rect.obj base) (i j : Index (base : Box I r)) :
    σ.read f = σ.act (f.matrix j i) := by
  rw [← read_entry]; simp

@[simp] lemma read_id (D : Box I r) : σ.read (𝟙 (ρ.rect.obj D)) = 𝟙 _ :=
  (σ.frame D).map_id

lemma read_comp (f : ρ.rect.obj D ⟶ ρ.rect.obj E) (g : ρ.rect.obj E ⟶ ρ.rect.obj F) :
    σ.read (f ≫ g) = σ.read f ≫ σ.read g :=
  (σ.frame D).map_comp (σ.frame E) (σ.frame F) f g

lemma read_add (f g : ρ.rect.obj D ⟶ ρ.rect.obj E) :
    σ.read (f + g) = σ.read f + σ.read g :=
  (σ.frame D).map_add (σ.frame E) f g

def readAddMonoidHom (D E : Box I r) :
    (ρ.rect.obj D ⟶ ρ.rect.obj E) →+ (W.obj D ⟶ W.obj E) :=
  AddMonoidHom.mk' σ.read σ.read_add

@[simp] lemma read_zero : σ.read (0 : ρ.rect.obj D ⟶ ρ.rect.obj E) = 0 :=
  (σ.readAddMonoidHom D E).map_zero

lemma read_eq_iff (f : ρ.rect.obj D ⟶ ρ.rect.obj E) (g : W.obj D ⟶ W.obj E) :
    σ.read f = g ↔ ∀ j i, σ.act (f.matrix j i) = d W D i ≫ g ≫ c W E j := by
  refine ⟨fun h j i => by rw [← h, read_entry], fun h => ?_⟩
  exact ext_d W fun i => ext_c W fun j => by rw [Category.assoc, Category.assoc, read_entry, h]

@[simp] lemma read_eval (h : u.Valid D E) :
    σ.read (h.eval ρ.rect) = h.eval W := by
  apply (σ.read_eq_iff ..).mpr
  intro j i
  rw [ρ.entry_eval, σ.loop, d, c, ← Category.assoc, Valid.eval_eval, Valid.eval_eval]

@[simp] lemma read_inc (h : D ≤ E) : σ.read (inc ρ.rect h) = inc W h := by
  simpa [Valid.eval_base] using σ.read_eval (valid_base.mpr h)

@[simp] lemma read_proj {i} (h : Split i D E F) :
    σ.read (h.proj ρ.rect) = h.proj W := by rw [← Split.eval_node, read_eval, Split.eval_node]

@[simp] lemma read_c (D : Box I r) (i) : σ.read (c ρ.rect D i) = c W D i :=
  σ.read_eval (valid_c D i)

@[simp] lemma read_d (D : Box I r) (i) : σ.read (d ρ.rect D i) = d W D i :=
  σ.read_eval (valid_d D i)

/-! ## Comparison with realizations -/

variable (F : ∀ X, Raw.Frame σ.act X)

/-- Comparison with arbitrary realization frames. -/
def compare (D : Box I r) : (F (ρ.rect.obj D)).obj ≅ W.obj D :=
  (F (ρ.rect.obj D)).transportIso (σ.frame D) (Iso.refl _) (by intro i j; simp)

@[reassoc]
lemma incl_compare (D : Box I r) (i : D.Index) :
    (F (ρ.rect.obj D)).incl i ≫ (σ.compare F D).hom = d W D i := by
  have := (F (ρ.rect.obj D)).incl_transport (σ.frame D) (𝟙 _) (by intro i j; simp) i
  rw [Category.id_comp] at this
  exact this

@[reassoc]
lemma compare_c (D : Box I r) (i : D.Index) :
    (σ.compare F D).hom ≫ c W D i = (F (ρ.rect.obj D)).proj i := by
  have := (F (ρ.rect.obj D)).transport_proj (σ.frame D) (𝟙 _) (by intro i j; simp) i
  rw [Category.comp_id] at this
  exact this

lemma compare_base (i : Index (base : Box I r)) :
    (σ.compare F base).hom = (F (ρ.rect.obj base)).proj i := by
  rw [← compare_c, c_base, Category.comp_id]

@[reassoc]
lemma compare_read (f : ρ.rect.obj D ⟶ ρ.rect.obj E) :
    (σ.compare F D).hom ≫ σ.read f =
      (Raw.Frame.functor F).map f ≫ (σ.compare F E).hom := by
  apply (F (ρ.rect.obj D)).incl_ext
  intro i
  refine ext_c W fun j => ?_
  rw [incl_compare_assoc, Category.assoc, read_entry, Category.assoc, Category.assoc, compare_c]
  exact ((F _).incl_map_proj (F _) f i j).symm

/-- Realization agrees on all boxes. -/
def iso : (ρ.rect ⋙ Raw.Frame.functor F) ≅ W :=
  NatIso.ofComponents (σ.compare F) fun f => by
    have := (σ.compare_read F (inc ρ.rect f.le)).symm
    rw [read_inc] at this
    exact this

variable {W' : Box I r ⥤ C'} [Binary W'] (τ : ρ.Action W')

@[reassoc]
lemma read_natural (g : W ⟶ W')
    (f : ρ.rect.obj D ⟶ ρ.rect.obj E)
    (h : ∀ j i, σ.act (f.matrix j i) ≫ g.app base = g.app base ≫ τ.act (f.matrix j i)) :
    σ.read f ≫ g.app E = g.app D ≫ τ.read f :=
  ext_d W fun _ => ext_c W' fun _ => by
    rw [d_natural_assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← c_natural, read_entry_assoc, h, read_entry]

@[reassoc]
lemma compare_natural (G : ∀ X, Raw.Frame τ.act X) (g : W ⟶ W')
    (h : ∀ a, σ.act a ≫ g.app base = g.app base ≫ τ.act a) (D : Box I r) :
    (σ.compare F D).hom ≫ g.app D =
      (Raw.Frame.natTrans F G _ h).app (ρ.rect.obj D) ≫ (τ.compare G D).hom := by
  apply (F _).incl_ext
  intro i
  rw [incl_compare_assoc, d_natural, Raw.Frame.natTrans_app,
    Raw.Frame.incl_transport_assoc _ _ _ (fun _ _ => h _), τ.incl_compare]

end Action

lemma hits_native (f : ρ.rect.obj D ⟶ ρ.rect.obj E) (g : V.obj D ⟶ V.obj E) :
    ρ.Hits f g ↔ ρ.native.read f = g :=
  (ρ.native.read_eq_iff ..).symm

lemma hits_read (f : ρ.rect.obj D ⟶ ρ.rect.obj E) :
    ρ.Hits f (ρ.native.read f) := (ρ.hits_native ..).mpr rfl

lemma read_injective : Function.Injective (ρ.native.read (D := D) (E := E)) :=
  fun f g => (ρ.hits_read f).reflect (ρ.hits_read g)

namespace Action

variable {ρ} (σ : ρ.Action W)

@[simp] lemma read_back (h : D ≤ E) : σ.read (back ρ.rect h) = back W h := by
  unfold back
  split <;> simp

variable {C'' : Type*} [Category C''] [Preadditive C''] (H : C' ⥤ C'') [H.Additive]

@[instance_reducible]
def push : ρ.Action (W ⋙ H) where
  act := Raw.pushRing H σ.act
  loop h := by
    change H.map (σ.act _) = _
    rw [σ.loop, Valid.map_eval]

lemma read_push (f : ρ.rect.obj D ⟶ ρ.rect.obj E) :
    (σ.push H).read f = H.map (σ.read f) := by
  apply (read_eq_iff ..).mpr
  intro j i
  change H.map (σ.act _) = _
  rw [← read_entry, d, c, H.map_comp, H.map_comp, Valid.map_eval, Valid.map_eval]
  rfl

end Action
end BSD.P2.Box.Rep

end OAI.NumberTheory.BirchSwinnertonDyer
