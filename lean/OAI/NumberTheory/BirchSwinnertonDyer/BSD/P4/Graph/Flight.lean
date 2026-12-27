module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Schur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Graph

noncomputable section

variable {C : Type*} [Category C] [Preadditive C]

section

variable {S N D : C} (head tail : SumFrame D N S) (A : D ≅ D)

/-- Cut out of a pair the summands where the pivot `A` will live. -/
def LaneCut.ofFrame : LaneCut S N where
  h := tail.fst ≫ A.inv ≫ head.inl
  k := head.fst ≫ A.hom ≫ tail.inl
  eEcho := tail.inr
  eHead := head.inr
  rEcho := tail.snd
  rHead := head.snd
  echo_h := by simp
  h_head := by simp
  er_echo := tail.inr_snd
  er_head := head.inr_snd
  total_echo := eq_sub_of_add_eq' (by simp)
  total_head := eq_sub_of_add_eq' (by simp)

lemma LaneCut.ofFrame_fit (p : S ⟶ S) (hp : head.inl ≫ p ≫ tail.fst = A.hom) :
    (ofFrame head tail A).h ≫ p ≫ (ofFrame head tail A).h =
      (ofFrame head tail A).h := by
  have h := hp =≫ A.inv ≫ head.inl
  simp only [Category.assoc] at h
  simp [ofFrame, h]

end

variable {I : Type*} [AddCommGroup I] [One I]

/-- Stabilization and graph data. `X` is the initial lane family, `S` the
stabilized one, `N` the reduced one. `D` is the part to cancel (here: port);
`F` the surviving part, `Z` the one added. -/
structure Flight (X S N : I → C) where
  D : I → C
  F : I → C
  Z : I → C
  base : ∀ i, SumFrame (D i) (F i) (X i)
  plus : ∀ i, SumFrame (X i) (Z i) (S i)
  core : ∀ i, SumFrame (F i) (Z i) (N i)
  A : ∀ i, D i ≅ D i
  u : ∀ i, D i ⟶ Z i
  v : ∀ i, Z i ⟶ D i

namespace Flight

variable {X S N : I → C} (G : Flight X S N) (x : Blocks X)

/-- Condition on the pivot block. -/
def Fits : Prop :=
  ∀ i, (G.base i).inl ≫ x.p i ≫ (G.base i).fst =
    (G.A i).hom + G.u i ≫ G.v i

/-- Add identity pairs. -/
def stable : Blocks S where
  a i := (G.plus i).bin.map (G.plus (i+1)).bin (x.a i) 0
  b i := (G.plus i).bin.map (G.plus (i+1+1)).bin (x.b i) 0
  c i := (G.plus i).bin.map (G.plus (i+1)).bin (x.c i) 0
  p i := (G.plus i).bin.map (G.plus i).bin (x.p i) (𝟙 _)

lemma stable_isDiff (hx : IsDiff x) : IsDiff (G.stable x) := by
  constructor <;> intro i <;> dsimp only [stable] <;>
    rw [BinSum.map_map, BinSum.map_map, ← BinSum.map_add]
  · simp [hx.aa]
  · simp [hx.ab]
  · simp [hx.pa]
  · simp [hx.pb]

lemma stable_inl : Inter x (G.stable x) (fun i => (G.plus i).inl) := by
  constructor <;> simp [stable]

lemma stable_fst : Inter (G.stable x) x (fun i => (G.plus i).fst) := by
  constructor <;> simp [stable]

/-- The (unadjusted) splitting after reassociation. -/
def both (i : I) : SumFrame (G.D i) (N i) (S i) :=
  (G.plus i).assoc (G.base i) (G.core i)

def lower (i : I) : G.D i ⟶ N i := G.u i ≫ (G.core i).inr

def upper (i : I) : N i ⟶ G.D i := (G.core i).snd ≫ G.v i

/-- Head splitting: first inclusion is graph of `u`. -/
def head (i : I) : SumFrame (G.D i) (N i) (S i) :=
  ((G.both i).swap.shear (G.lower i)).swap

/-- Echo splitting: in the second inclusion shift by `v`. -/
def echo (i : I) : SumFrame (G.D i) (N i) (S i) :=
  (G.both i).shear (G.upper i)

omit [AddCommGroup I] [One I] in
lemma head_inl (i : I) :
    (G.head i).inl = (G.plus i).bin.lift (G.base i).inl (G.u i) := by
  change (G.both i).inl + G.lower i ≫ (G.both i).inr = _
  apply (G.plus i).hom_ext <;>
    simp [both, SumFrame.assoc_inl, lower, SumFrame.assoc_inr]

omit [AddCommGroup I] [One I] in
lemma echo_fst (i : I) :
    (G.echo i).fst = (G.plus i).bin.desc (G.base i).fst (-G.v i) := by
  change (G.both i).fst - (G.both i).snd ≫ G.upper i = _
  apply (G.plus i).hom_ext' <;>
    simp [both, SumFrame.assoc_fst, upper, SumFrame.assoc_snd]

lemma pivot (g : G.Fits x) (i : I) :
    (G.head i).inl ≫ (G.stable x).p i ≫ (G.echo i).fst = (G.A i).hom := by
  simp [head_inl, echo_fst, stable, BinSum.map_desc, g i]

/-- Cancel identity pairs: gives back `X`. -/
def idle : Schur S X where
  lane i := LaneCut.ofFrame (G.plus i).swap (G.plus i).swap (Iso.refl _)

/-- Cancel graph pairs. -/
def schur : Schur S N where
  lane i := LaneCut.ofFrame (G.head i) (G.echo i) (G.A i)

lemma idle_fits : G.idle.Fits (G.stable x) := by
  intro i
  apply LaneCut.ofFrame_fit
  simp [stable, SumFrame.swap_fst, SumFrame.swap_inl]

lemma schur_fits (g : G.Fits x) : G.schur.Fits (G.stable x) :=
  fun i => LaneCut.ofFrame_fit _ _ _ _ (G.pivot x g i)

/-- Reduced differential. -/
def red : Blocks N := G.schur.out (G.stable x)

variable (s : Sums X) (t : Sums S) (n : Sums N) (hx : IsDiff x) (g : G.Fits x)

include t n hx g in
lemma isDiff : IsDiff (G.red x) :=
  G.schur.isDiff _ t n (G.stable_isDiff x hx) (G.schur_fits x g)

def first : Retraction ((G.stable x).d t) (x.d s) :=
  (G.idle.cuts _ t s (G.stable_isDiff x hx) (G.idle_fits x)).simple _
    (fun i => ((G.stable_inl x).d s t i).symm)
    (fun i => ((G.stable_fst x).d t s i).symm)

def second : Retraction ((G.stable x).d t) ((G.red x).d n) :=
  G.schur.retract _ t n (G.stable_isDiff x hx) (G.schur_fits x g)

/-- Explicit homotopy equivalence data. -/
def move : Move (x.d s) ((G.red x).d n) :=
  (G.first x s t hx).exchange (G.second x t n hx g)

/-! ### Formulas on slots

Lanes alone do not localize for the integral comparison; it is convenient
to have formulas using whole differentials. -/

lemma first_q (i : I) :
    (G.first x s t hx).q i =
      (t i).map (s i) (G.plus (i-1)).fst (G.plus i).fst := rfl

lemma first_j (i : I) :
    (G.first x s t hx).j i =
      (s i).map (t i) (G.plus (i-1)).inl (G.plus i).inl := rfl

lemma first_h (i : I) :
    (G.first x s t hx).h i =
      (t (i+1)).fst ≫ eqToHom (congrArg S (add_sub_cancel_right i 1)) ≫
      (G.plus i).snd ≫ (G.plus i).inr ≫ (t i).inr := by
  change G.idle.h t i = _
  simp [idle, Schur.h, LaneCut.ofFrame, SumFrame.swap_fst, SumFrame.swap_inl]

def h (i : I) := G.schur.h t i

def embed (i : I) : (n i).pt ⟶ (t i).pt :=
  (n i).map (t i) (G.echo (i-1)).inr (G.head i).inr

def drop (i : I) : (t i).pt ⟶ (n i).pt :=
  (t i).map (n i) (G.echo (i-1)).snd (G.head i).snd

lemma h_def (i : I) :
    G.h t i =
      (t (i+1)).fst ≫ eqToHom (congrArg S (add_sub_cancel_right i 1)) ≫
      (G.echo i).fst ≫ (G.A i).inv ≫ (G.head i).inl ≫ (t i).inr := by
  simp [h, schur, Schur.h, LaneCut.ofFrame]

lemma red_d (i : I) :
    (G.red x).d n i =
      G.embed t n i ≫
        ((G.stable x).d t i - (G.stable x).d t i ≫ G.h t i ≫ (G.stable x).d t i) ≫
          G.drop t n (i+1) :=
  G.schur.d_formula _ t n i

lemma second_q (i : I) :
    (G.second x t n hx g).q (i+1) = G.drop t n (i+1) -
      G.h t i ≫ (G.stable x).d t i ≫ G.drop t n (i+1) :=
  G.schur.retract_q ..

lemma second_j (i : I) :
    (G.second x t n hx g).j i = G.embed t n i -
      G.embed t n i ≫ (G.stable x).d t i ≫ G.h t i :=
  G.schur.retract_j ..

lemma second_h : (G.second x t n hx g).h = G.h t := rfl

@[reassoc]
lemma embed_q (i : I) :
    G.embed t n i ≫ (G.second x t n hx g).q i = 𝟙 _ :=
  G.schur.e_q ..

lemma red_eq (i : I) :
    (G.red x).d n i = G.embed t n i ≫ (G.stable x).d t i ≫
      (G.second x t n hx g).q (i+1) :=
  G.schur.d_eq ..

lemma move_hom (i : I) :
    (G.move x s t n hx g).hom i =
      (G.first x s t hx).j i ≫ (G.second x t n hx g).q i := rfl

lemma move_inv (i : I) :
    (G.move x s t n hx g).inv i =
      (G.second x t n hx g).j i ≫ (G.first x s t hx).q i := rfl

lemma move_left (i : I) :
    (G.move x s t n hx g).left i =
      (G.first x s t hx).j (i+1) ≫ G.h t i ≫ (G.first x s t hx).q i := rfl

lemma move_right (i : I) :
    (G.move x s t n hx g).right i =
      (G.second x t n hx g).j (i+1) ≫ (G.first x s t hx).h i ≫
        (G.second x t n hx g).q i := rfl

lemma stable_block {i j j' k : I} (w : i + 1 = j) (u : j = j') (v : j + 1 = k)
    (a : BinSum (X i) (X j)) (b : BinSum (X j') (X k))
    (c : BinSum (S i) (S j)) (e : BinSum (S j') (S k)) :
    (G.stable x).block' w u v c e =
      c.map a (G.plus i).fst (G.plus j).fst ≫ x.block' w u v a b ≫
        b.map e (G.plus j').inl (G.plus k).inl +
      c.snd ≫ (G.plus j).snd ≫ eqToHom (congrArg G.Z u) ≫ (G.plus j').inr ≫ e.inl := by
  subst j' k j
  rw [Blocks.block'_rfl, Blocks.block'_rfl, Blocks.block, Blocks.block,
    BinSum.mat_map, BinSum.map_mat]
  apply c.hom_ext' <;> apply e.hom_ext <;> simp [stable]
  all_goals apply (G.plus _).hom_ext <;> simp

lemma stable_d (i : I) :
    (G.stable x).d t i =
      (t i).map (s i) (G.plus (i-1)).fst (G.plus i).fst ≫ x.d s i ≫
        (s (i+1)).map (t (i+1)) (G.plus (i+1-1)).inl (G.plus (i+1)).inl +
      (t i).snd ≫ (G.plus i).snd ≫
        eqToHom (congrArg G.Z (add_sub_cancel_right i 1).symm) ≫
        (G.plus (i+1-1)).inr ≫ (t (i+1)).inl :=
  G.stable_block ..

end Flight

end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
