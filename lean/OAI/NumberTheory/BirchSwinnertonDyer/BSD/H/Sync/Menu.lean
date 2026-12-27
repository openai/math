module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Label

/-!
# Common rig and labeling for finite data

Uses the menu and realization of Row. Here we take a single rig
shared by **all** finite approximations over a given number field.
Alphabet labels have tokens with rows the literal N-tuples.
We also provide arbitrary matrix dimension tokens, later used
for the matrix markings. The only restriction is growth at each
fixed Shot (logarithm negligible against temperature).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open H2 Approx Row
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2.Count (Scale)
open scoped NumberField

/-- Positive matrix dimension labels of sub-temperature growth. -/
structure Size where
  dim : Tick → ℕ
  pos (i) : 0 < dim i
  small (b : Shot) : Tendsto (fun t => Real.log (dim ⟨b,t⟩) / t) uTemp (𝓝 0)

abbrev Size.rows (r : Size) : Shape Tick :=
  .of fun i => Fin (r.dim i)

/- Coherent fintype for labels, overriding `ofFinite` choices on product letters. -/
scoped instance letterFintype : (A : Letter) → Fintype A :=
  Letter.rec (fun _ _ => Fintype.ofFinite _) (inferInstanceAs (Fintype Unit))
    fun A B _ _ => inferInstanceAs (Fintype (A × B))

variable {s : Option Scale}

abbrev tape (A : Label s) (b : Shot) := Fin (b.N:ℕ) → A b.n

/-- Row alphabet corresponding to N independent copies of a label. -/
abbrev rows (A : Label s) : Shape Tick where
  atIdx i := tape A i.toShot
  finite _ := inferInstance

/-- Single rig for all samples and places; integer matrices. -/
@[instance_reducible]
def menu : Menu Tick where
  Tok := Label none ⊕ Size
  shape := Sum.elim rows Size.rows
  pos x i := by
    cases x with
    | inl A =>
      change 0 < Fintype.card ((rows A).atIdx i)
      exact Fintype.card_pos_iff.mpr (inferInstanceAs (Nonempty (tape A i.toShot)))
    | inr r =>
      change 0 < Fintype.card (Fin (r.dim i))
      simpa using r.pos i

variable (F : Type) [Field F] [NumberField F]
abbrev G := menu.rig (𝓞 F)

private lemma grade_small (b : Shot) (w : Word menu) :
    Tendsto (fun t => Real.log (w.grade ⟨b,t⟩) / t) uTemp (𝓝 0) := by
  induction w with
  | nil => simp
  | atom a =>
    rcases a with A | r
    · have c (t) : (rows A).card ⟨b,t⟩ = Nat.card (tape A b) :=
        (@Nat.card_eq_fintype_card _ ((rows A).finite ⟨b,t⟩)).symm
      change Tendsto (fun t => Real.log ((rows A).card ⟨b,t⟩) / t) _ _
      simp_rw [c]
      exact tendsto_const_nhds.div_atTop uTemp_real
    · change Tendsto (fun t => Real.log (Fintype.card (Fin (r.dim ⟨b,t⟩))) / t) _ _
      simpa using r.small b
  | add _ _ h => exact h
  | mul u v h k =>
    refine (show Tendsto _ _ _ by simpa using h.add k).congr' ?_
    exact Eventually.of_forall fun t => by
      dsimp only
      rw [Word.grade_mul, Pi.mul_apply, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast (u.grade_pos _).ne') (by exact_mod_cast (v.grade_pos _).ne'),
        add_div]

lemma small {F} [Field F] [NumberField F] (X : G F) (b : Shot) :
    Tendsto (fun t => Real.log (X.shape.card ⟨b,t⟩) / t) uTemp (𝓝 0) := by
  have z := (grade_small b X.word).add
    ((tendsto_const_nhds (x := Real.log X.cnt)).div_atTop uTemp_real)
  rw [add_zero] at z
  refine z.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [X.card, Nat.cast_mul, Real.log_mul, add_div]
  · rfl
  · exact_mod_cast (X.grade_pos _).ne'
  · exact_mod_cast X.cnt_pos.ne'

def renum {F} [Field F] [NumberField F] {X Y : G F}
    (h : X.cnt = Y.cnt) (e : Reindex X.shape Y.shape) : X.Renum Y :=
  ⟨by funext i
      apply mul_right_cancel₀ X.cnt_pos.ne'
      rw [← X.card, e.card_eq i, h, ← Y.card],
   e⟩

namespace Labeling

variable {A B : Label s}

@[instance_reducible]
def obj (A : Label s) : G F := Reg.atom (.inl ⟨A.val,trivial⟩)

abbrev permTape (f : A ⟶ B) (b : Shot) : tape A b ≃ tape B b :=
  Equiv.piCongrRight fun _ => f.e b.n

def perm (f : A ⟶ B) : (obj F A).Renum (obj F B) :=
  renum rfl fun i => permTape f i.toShot

abbrev zip (A B : Label s) (b : Shot) :
    tape A b × tape B b ≃ tape (A ⊗ B) b where
  toFun p i := (p.1 i, p.2 i)
  invFun f := ((f · |>.1), (f · |>.2))
  left_inv _ := rfl
  right_inv _ := rfl

def join (A B : Label s) : (obj F A ⊗ obj F B).Renum (obj F (A ⊗ B)) :=
  renum rfl fun i => zip A B i.toShot

def one : (𝟙_ (G F).Ob).Renum (obj F (𝟙_ (Label s))) :=
  renum rfl fun _ => ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩

end Labeling

open Labeling

/-- Alphabet register as a monoidal functor on labels. -/
@[instance_reducible]
def labels (s : Option Scale) (F : Type) [Field F] [NumberField F] : Label s ⥤ (G F).Ob where
  obj := obj F
  map f := (Reg.perm (perm F f)).hom
  map_id _ := Reg.perm_refl_hom
  map_comp f g := Reg.perm_trans_hom (perm F f) (perm F g)

lemma label_map {A B} (f : A ⟶ B) :
    (labels s F).map f = (Reg.perm (perm F f)).hom := rfl

lemma label_iso {A B} (e : A ≅ B) :
    (labels s F).mapIso e = Reg.perm (perm F e.hom) :=
  Iso.ext rfl

instance : (labels s F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Reg.perm (one F)
  μIso A B := Reg.perm (join F A B)
  μIso_hom_natural_left f X := by
    rw [label_map, label_map, ← tensorHom_id, ← Reg.perm_refl_hom, ← Reg.perm_mul,
        ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
  μIso_hom_natural_right X f := by
    rw [label_map, label_map, ← id_tensorHom, ← Reg.perm_refl_hom, ← Reg.perm_mul,
        ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
  associativity _ _ _ := by
    rw [Reg.associator_eq, ← tensorHom_id, ← id_tensorHom, label_map,
        ← Reg.perm_refl_hom, ← Reg.perm_mul,
        ← Reg.perm_refl_hom, ← Reg.perm_mul,
        ← Reg.perm_trans_hom, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
  left_unitality _ := by
    rw [Reg.leftUnitor_eq, ← tensorHom_id, label_map, ← Reg.perm_refl_hom,
      ← Reg.perm_mul, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
  right_unitality _ := by
    rw [Reg.rightUnitor_eq, ← id_tensorHom, label_map, ← Reg.perm_refl_hom,
      ← Reg.perm_mul, ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
}

lemma label_μIso (A B) :
    Functor.Monoidal.μIso (labels s F) A B = Reg.perm (join F A B) := rfl

instance : (labels s F).Braided where
  braided A B := by
    rw [← Functor.Monoidal.μIso_hom, label_μIso,
      ← Functor.Monoidal.μIso_hom, label_μIso, Reg.braiding_eq, label_map,
      ← Reg.perm_trans_hom, ← Reg.perm_trans_hom]; rfl
/-- Forget the rate condition. All labeling operations ignore it. -/
abbrev allLabel (A : Label s) : Label none := ⟨A.val,trivial⟩

lemma labels_all (A : Label s) :
    (labels none F).obj (allLabel A) = (labels s F).obj A := rfl

lemma slow {F} [Field F] [NumberField F] (X : G F) : Slow X.shape := small X

@[simp] lemma cnt_labels (σ) (A) : cnt ((labels σ F).obj A) = 1 := rfl

abbrev stage {F} [Field F] [NumberField F] [BSD.Places F]
    (σ : Scale) {v : FPlace F} (z : Site v) :=
  z.atlas σ menu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
