module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Rectangular

/-!
# A weak window as a preadditive seed

The amplified relation implies universal equations and inequalities in
matrix maps, comaps, and lattice operations. Thus these operations form
a Seed over the matrix category. Moreover the canonical witness works for
the weak pullback axiom: the unconditional projection formula transfers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

open Builder

namespace MatrixSeed

abbrev pair (I J : Slots) := Slots.of (I ⊕ J)

def fst (I J : Slots) : Route (pair I J) I where
  toFun x i := x (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd (I J : Slots) : Route (pair I J) J where
  toFun x j := x (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inl (I J : Slots) : Route I (pair I J) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

def inr (I J : Slots) : Route J (pair I J) where
  toFun x := Sum.elim 0 x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

/-- Preadditive category of rational matrices. -/
def preadd : Preadd Slots Route where
  id _ := LinearMap.id
  comp := LinearMap.comp
  plus := pair
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  comp_add _ _ _ := LinearMap.comp_add ..
  add_comp _ _ _ := rfl
  fst_inl _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  snd_inr _ _ := rfl
  biprod _ _ := LinearMap.ext fun _ => funext fun
    | .inl _ => add_zero _
    | .inr _ => zero_add _

def scalar (I : Slots) (r : ℚ) : Route I I := r • LinearMap.id

lemma expand_scalar (r : ℚ) (x : I → V) : expand V (scalar I r) x = r • x := by
  funext i
  refine dual_ext fun φ => ?_
  simp [eval_expand,scalar]

def row (K I : Slots) (k : K) : Route (K.prod I) I where
  toFun x i := x (k,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand_row (k : K) (x : K.prod I → V) (i : I) :
    expand V (row K I k) x i = x (k,i) := dual_ext fun φ => eval_expand φ _ x i

/-- Cell operations are read off from the seed, and rational scalars
preserve each cut. -/
structure Fits (s : Seed preadd P) (c : Cell P) : Prop where
  stable (I : Slots) (r : ℚ) (x) : s.map (scalar I r) x ≤ x
  perm (I J : Slots) (e : I ≃ J) (x) :
    c.perm I J e x = s.map (relabel ℚ e).toLinearMap x
  mix (I : Slots) (g : I.GLQ) (x) : c.mix I g x = s.map g.toLinearMap x
  stack (K I : Slots) (x : K → P I) :
    c.stack K I x = Finset.univ.inf (fun k => s.comap (row K I k) (x k))


lemma striped_eq (K I : Slots) (B : K → Submodule ℚ (I → V)) :
    striped V B =
      Finset.univ.inf (fun k => (B k).comap (expand V (row K I k))) := by
  ext x
  have e (k : K) : expand V (row K I k) x = fun i => x (k,i) := funext (expand_row k x)
  simp [Finset.inf_eq_iInf, Submodule.mem_iInf, e]

end MatrixSeed

open MatrixSeed

private lemma expand_zero (x : I → V) :
    expand V (0 : Route I J) x = 0 := by
  ext; simp [expand_apply]

private lemma expand_sub (f g : Route I J) (x : I → V) :
    expand V (f - g) x = expand V f x - expand V g x := by
  ext; simp [expand_apply, sub_smul, Finset.sum_sub_distrib]

private lemma expand_fst (x : pair I J → V) (i : I) :
    expand V (fst I J) x i = x (.inl i) := dual_ext fun φ => eval_expand φ _ x i

private lemma expand_snd (x : pair I J → V) (j : J) :
    expand V (snd I J) x j = x (.inr j) := dual_ext fun φ => eval_expand φ _ x j

namespace Cover
variable {c : Cell P}
variable (w : c.Cover ⊥ ⊤ V) (h : c.Corner)

include h in
private lemma tr_le {x y : P I} {B D}
    (hx : w.Amp x B) (hy : w.Amp y D) (e : B ≤ D) : x ≤ y := by
  have z := w.amp_inf hx hy
  rw [inf_eq_left.mpr e] at z
  exact inf_eq_left.mp (w.amp_uniq h z hx)

include h in
private lemma tr_eq {x y : P I} {B D}
    (hx : w.Amp x B) (hy : w.Amp y D) (e : B = D) : x = y :=
  w.amp_uniq h hx (e ▸ hy)

private def send (h : c.Corner) (f : Route I J) (x : P I) : P J :=
  (w.amp_map h f x).choose

private def back (h : c.Corner) (f : Route I J) (x : P J) : P I :=
  (w.amp_comap h f x).choose

private lemma tr_send (f : Route I J) {x B} (hx : w.Amp x B) :
    w.Amp (w.send h f x) (B.map (expand V f)) :=
  (w.amp_map h f x).choose_spec hx

private lemma tr_back (f : Route I J) {x B} (hx : w.Amp x B) :
    w.Amp (w.back h f x) (B.comap (expand V f)) :=
  (w.amp_comap h f x).choose_spec hx

private lemma tr_gc (f : Route I J) (x : P I) (y : P J) :
    w.send h f x ≤ y ↔ x ≤ w.back h f y := by
  obtain ⟨B,b⟩ := w.amp_total x
  obtain ⟨D,d⟩ := w.amp_total y
  constructor
  · intro e
    have d' := w.amp_sup (w.tr_send h f b) d
    rw [sup_eq_right.mpr e] at d'
    exact w.tr_le h b (w.tr_back h f d') (Submodule.map_le_iff_le_comap.mp le_sup_left)
  · intro e
    have b' := w.amp_inf b (w.tr_back h f d)
    rw [inf_eq_left.mpr e] at b'
    exact w.tr_le h (w.tr_send h f b') d (Submodule.map_le_iff_le_comap.mpr inf_le_right)

private def seed (w : c.Cover ⊥ ⊤ V) (h : c.Corner) : Seed preadd P where
  map := w.send h
  comap := w.back h
  gc := w.tr_gc h
  map_id x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h LinearMap.id b) b ?_
    rw [expand_id,Submodule.map_id]
  map_comp f g x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h (f.comp g) b) (w.tr_send h f (w.tr_send h g b)) ?_
    rw [expand_comp,Submodule.map_comp]
  map_zero I J x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h 0 b) (w.amp_bot _) ?_
    have z : expand V (0 : Route I J) = 0 := LinearMap.ext expand_zero
    rw [z,Submodule.map_zero]
  map_sub f g x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_le h (w.tr_send h (f-g) b)
      (w.amp_sup (w.tr_send h f b) (w.tr_send h g b)) ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [expand_sub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_,ht,rfl⟩)
      (Submodule.mem_sup_right ⟨_,ht,rfl⟩)

private lemma seed_pb : (w.seed h).WeakPB := by
  intro I J K f g x y cmp
  let p := fst I J
  let q := snd I J
  let test := f.comp p - g.comp q
  let z := w.back h p x ⊓ (w.back h q y ⊓ w.back h test ⊥)
  refine ⟨pair I J,p,q,z,le_antisymm ((w.tr_gc ..).mpr inf_le_left) ?_,
    (w.tr_gc ..).mpr (inf_le_right.trans inf_le_left),
    bot_unique ((w.tr_gc ..).mpr (inf_le_right.trans inf_le_right))⟩
  have e : x ⊓ w.back h f (w.send h g y) = x := inf_eq_left.mpr ((w.tr_gc ..).mp cmp)
  rw [← e]
  obtain ⟨B,b⟩ := w.amp_total x
  obtain ⟨D,d⟩ := w.amp_total y
  refine w.tr_le h (w.amp_inf b (w.tr_back h f (w.tr_send h g d)))
    (w.tr_send h p (w.amp_inf (w.tr_back h p b)
      (w.amp_inf (w.tr_back h q d) (w.tr_back h test (w.amp_bot _))))) ?_
  rintro u ⟨hu,v,hv,t⟩
  let a := Sum.elim u v
  have pa : expand V p a = u := funext (expand_fst a)
  have qa : expand V q a = v := funext (expand_snd a)
  refine ⟨a,⟨Submodule.mem_comap.mpr (pa ▸ hu),Submodule.mem_comap.mpr (qa ▸ hv),
    Submodule.mem_comap.mpr ?_⟩,pa⟩
  rw [Submodule.mem_bot]
  unfold test
  rw [expand_sub (I := pair I J)]
  simp [expand_comp,pa,qa,t]

private lemma tr_fin {α : Type} {x : α → P I} {B} (hx : ∀ a, w.Amp (x a) (B a)) (s : Finset α) :
    w.Amp (s.inf x) (s.inf B) := by
  induction s using Finset.induction_on with
  | empty => exact w.amp_top _
  | insert _ _ _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact w.amp_inf (hx _) ih

private lemma seed_fits : Fits (w.seed h) c where
  stable I r x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_le h (w.tr_send h _ b) b ?_
    rintro _ ⟨u,hu,rfl⟩
    rw [expand_scalar]
    exact B.smul_mem r hu
  perm I J e x := by
    obtain ⟨B,b⟩ := w.witness x
    refine w.tr_eq h (w.amp (w.perm I J e b)) (w.tr_send h _ (w.amp b)) ?_
    rw [expand_relabel]
  mix I g x := by
    obtain ⟨B,b⟩ := w.witness x
    exact w.amp_uniq h (w.amp (w.mix I g b)) (w.tr_send h _ (w.amp b))
  stack K I x := by
    choose B b using fun k => w.witness (x k)
    exact w.tr_eq h (w.amp (w.stack K I b))
      (w.tr_fin (fun k => w.tr_back h _ (w.amp (b k))) _) (striped_eq K I B)

include w h in
theorem exists_seed : ∃ s : Seed preadd P, s.WeakPB ∧ Fits s c :=
  ⟨w.seed h,w.seed_pb h,w.seed_fits h⟩

end Cover
end OAI.NumberTheory.BSD.RADCOM.C02.Cell
