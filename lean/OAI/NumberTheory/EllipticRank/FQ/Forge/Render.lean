module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Letters

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

variable {F : Frame}

/-- Assignment of names for variables, additive in given source. -/
abbrev Assign (X : Material F) :=
  ∀ j : (letters F).Key, X.A →+ j.tag.r.Band

namespace Assign

variable {X Y : Material F} (p q : Assign X)
variable {t : (letters F).Target} (x : (letters F).Expr t)

def pre (p : Assign X) (f : Y.Hom X) : Assign Y := fun j => (p j).comp f
def cut (U : Set (letters F).Store) : Assign X := fun j => if j.store ∈ U then p j else 0
def inner (i : (letters F).Socket) (d : ℝ) : Assign X := fun j => p (j.rename i d)
def outer (i : (letters F).Socket) (d : ℝ) : Assign X := fun j =>
  if h : j.store ∈ Set.range i then p ⟨j.tag,j.time-d,h.choose⟩ else 0

theorem outer_rename (i : (letters F).Socket) (d : ℝ) (j : (letters F).Key) :
    p.outer i d (j.rename i d) = p j := by
  have h : i j.store ∈ Set.range i := ⟨_,rfl⟩
  simp [outer, Alphabet.Key.rename, h]
  rw [add_sub_cancel_right,i.injective h.choose_spec]

@[simp] theorem inner_outer (i : (letters F).Socket) (d : ℝ) :
    (p.outer i d).inner i d = p := funext (p.outer_rename i d)

/-- Evaluate expression in assignment. Gives cold and hot readings. -/
def render : (letters F).Expr t →+ (X.A →+ Amp t) :=
  DFinsupp.sumAddHom fun j => {
    toFun c := (amp c).comp (p j)
    map_zero' := by simp
    map_add' := by intros; rw [map_add]; rfl
  }

@[simp] theorem render_single (j) (c) :
    p.render (DFinsupp.single j c : (letters F).Expr t) = (amp c).comp (p j) := by
  rw [render,DFinsupp.sumAddHom_single]; rfl

theorem render_sum (S : Finset (letters F).Key) (h : x.support ⊆ S) :
    p.render x = ∑ j ∈ S, (amp (x j)).comp (p j) := by
  have e : ∑ j ∈ S, DFinsupp.single j (x j) = x := by
    apply DFinsupp.ext; intro j
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single j, DFinsupp.single_eq_same]
    · intro i _ l; exact DFinsupp.single_eq_of_ne l.symm
    · intro m
      rw [DFinsupp.single_eq_same]
      by_contra k; exact m (h (by simpa))
  conv => lhs; rw [← e]
  rw [map_sum]; simp

theorem render_agree (h : ∀ j ∈ x.support, p j = q j) :
    p.render x = q.render x := by
  rw [render_sum _ _ _ le_rfl, render_sum q _ _ le_rfl]
  exact Finset.sum_congr rfl fun j m => by rw [h j m]

@[simp] theorem render_pre (f : Y.Hom X) :
    (p.pre f).render x = (p.render x).comp f := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha j b x _ _ ih =>
    rw [map_add,map_add,render_single,render_single,ih]; rfl

@[simp] theorem render_zero :
    (0 : Assign X).render x = 0 := by rw [render_sum _ _ _ le_rfl]; simp

@[simp] theorem render_add :
    (p+q).render x = p.render x + q.render x := by
  rw [render_sum _ _ _ le_rfl,render_sum p _ _ le_rfl,render_sum q _ _ le_rfl]
  simp [AddMonoidHom.comp_add,Finset.sum_add_distrib]

@[simp] theorem render_sub :
    (p-q).render x = p.render x - q.render x := by
  rw [eq_sub_iff_add_eq,← render_add]; simp

@[simp] theorem render_map {a b : Shape F.g} (f : a.Hom b)
    (y : (letters F).Expr (port F a)) :
    p.render (Alphabet.Expr.map (route F f) y) =
      (wire F f).comp (p.render y) := by
  induction y using DFinsupp.induction with
  | h0 => simp
  | ha j c y _ _ ih =>
    have e : Alphabet.Expr.map (route F f) (DFinsupp.single j c) =
        DFinsupp.single j (route F f _ c) := by
      apply DFinsupp.ext; intro k
      rcases eq_or_ne k j with rfl|h
      · simp
      · simp [DFinsupp.single_eq_of_ne h]
    rw [map_add,map_add,map_add,e,render_single,render_single,ih,
      AddMonoidHom.comp_add]
    rfl

@[simp] theorem render_post (i : (letters F).Socket) (d) :
    p.render (Alphabet.post i d _ x) = (p.inner i d).render x := by
  unfold Alphabet.post
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha j c y _ _ ih =>
    rw [map_add,map_add,map_add,Alphabet.Expr.post_single,render_single,render_single,ih]
    rfl

@[simp] theorem render_cut (U) :
    p.render (Alphabet.cut U _ x) = (p.cut U).render x := by
  have h : (Alphabet.cut U _ x).support ⊆ x.support := by
    intro j
    simp [Alphabet.cut]
  rw [render_sum _ _ _ h, render_sum _ _ _ le_rfl]
  apply Finset.sum_congr rfl
  intro j _
  by_cases l : j.store ∈ U <;> simp [cut,Alphabet.cut,l]

@[simp] theorem render_peek (i) :
    p.render (Alphabet.peek i _ x) = (p.outer i 0).render x := by
  have h : Alphabet.post i 0 _ (Alphabet.peek i _ x) =
      Alphabet.cut (Set.range i) _ x := by
    apply DFinsupp.ext; intro j
    unfold Alphabet.post Alphabet.peek Alphabet.cut
    by_cases m : j.store ∈ Set.range i
    · obtain ⟨k,rfl⟩ := Alphabet.Key.mem_range i 0 j m; simp [m]
    · simp [Alphabet.Expr.post_off i _ _ _ m,m]
  have u : (p.outer i 0).cut (Set.range i) = p.outer i 0 := by
    funext j; by_cases m : j.store ∈ Set.range i <;> simp [outer,cut,m]
  have := congrArg (fun z => (p.outer i 0).render z) h
  simpa [u] using this
