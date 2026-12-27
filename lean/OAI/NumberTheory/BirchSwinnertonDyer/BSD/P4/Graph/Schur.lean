module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Eliminate

/-!
# Schur complement formula on paired terms

A lane-by-lane datum `Schur R N` corresponding to the elimination of certain
pairs. Applied to a differential `x` on the pairs `R`, we get a reduced
differential `out x` on the pairs `N`, and retraction data.

The hypothesis `Fits x` needed here only involves the pivots `x.p i`.

All explicit to ensure compatibility with additive functors, folds, etc.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Graph

noncomputable section

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I]

/-- Pair-cancellation data on one lane. The terms `X` are split into the
pairs to be cancelled (forward by `k`, backward by `h`) and the terms `Y`
to keep (included and projected by `eEcho`, `eHead`, etc.). -/
structure LaneCut (X Y : C) where
  h : X ⟶ X
  k : X ⟶ X
  eEcho : Y ⟶ X
  eHead : Y ⟶ X
  rEcho : X ⟶ Y
  rHead : X ⟶ Y
  echo_h : eEcho ≫ h = 0
  h_head : h ≫ rHead = 0
  er_echo : eEcho ≫ rEcho = 𝟙 _
  er_head : eHead ≫ rHead = 𝟙 _
  total_echo : rEcho ≫ eEcho = 𝟙 _ - h ≫ k
  total_head : rHead ≫ eHead = 𝟙 _ - k ≫ h

attribute [reassoc] LaneCut.echo_h LaneCut.h_head

structure Schur (R N : I → C) where
  lane : ∀ i, LaneCut (R i) (N i)

namespace Schur

variable {R N : I → C} (G : Schur R N)

def Fits (x : Blocks R) : Prop :=
  ∀ i, (G.lane i).h ≫ x.p i ≫ (G.lane i).h = (G.lane i).h

/-- Result on paired terms by the Schur complement formula. -/
def out (x : Blocks R) : Blocks N where
  a i := (G.lane i).eEcho ≫
    (x.a i - x.a i ≫ (G.lane (i+1)).h ≫ x.p (i+1)) ≫
    (G.lane (i+1)).rEcho
  b i := (G.lane i).eEcho ≫
    (x.b i - x.a i ≫ (G.lane (i+1)).h ≫ x.c (i+1)) ≫
    (G.lane (i+1+1)).rHead
  c i := (G.lane i).eHead ≫
    (x.c i - x.p i ≫ (G.lane i).h ≫ x.c i) ≫
    (G.lane (i+1)).rHead
  p i := (G.lane i).eHead ≫
    (x.p i - x.p i ≫ (G.lane i).h ≫ x.p i) ≫
    (G.lane i).rEcho

variable (x : Blocks R) (s : Sums R) (t : Sums N)

def h (i : I) : (s (i+1)).pt ⟶ (s i).pt :=
  (s (i+1)).fst ≫ eqToHom (congrArg R (add_sub_cancel_right i 1)) ≫
    (G.lane i).h ≫ (s i).inr

def k (i : I) : (s i).pt ⟶ (s (i+1)).pt :=
  (s i).snd ≫ (G.lane i).k ≫ eqToHom (congrArg R (add_sub_cancel_right i 1).symm) ≫
    (s (i+1)).inl

def e (i : I) : (t i).pt ⟶ (s i).pt :=
  (t i).map (s i) (G.lane (i-1)).eEcho (G.lane i).eHead

def r (i : I) : (s i).pt ⟶ (t i).pt :=
  (s i).map (t i) (G.lane (i-1)).rEcho (G.lane i).rHead

lemma hdh (hx : G.Fits x) (i : I) :
    G.h s i ≫ x.d s i ≫ G.h s i = G.h s i := by
  simp [h, Blocks.d, Blocks.block']
  rw [← Category.assoc (x.p i), ← Category.assoc (G.lane i).h, hx i]

lemma hh (i : I) : G.h s (i+1) ≫ G.h s i = 0 := by simp [h]

lemma h_echo (i : I) :
    G.h s i = (s (i+1)).fst ≫ (G.lane (i+1-1)).h ≫
      eqToHom (congrArg R (add_sub_cancel_right i 1)) ≫ (s i).inr := by
  have w {j k : I} (p : j = k) :
      eqToHom (congrArg R p) ≫ (G.lane k).h = (G.lane j).h ≫ eqToHom (congrArg R p) := by
    subst k; simp
  rw [h, ← Category.assoc _ (G.lane i).h, w (add_sub_cancel_right _ _), Category.assoc]

lemma k_echo (i : I) :
    G.k s i = (s i).snd ≫ eqToHom (congrArg R (add_sub_cancel_right i 1).symm) ≫
      (G.lane (i+1-1)).k ≫ (s (i+1)).inl := by
  have w {j k : I} (p : j = k) :
      (G.lane j).k ≫ eqToHom (congrArg R p) = eqToHom (congrArg R p) ≫ (G.lane k).k := by
    subst k; simp
  rw [k, ← Category.assoc (G.lane i).k, w (add_sub_cancel_right _ _).symm, Category.assoc]

lemma eh (i : I) : G.e s t (i+1) ≫ G.h s i = 0 := by
  simp [e, h_echo, LaneCut.echo_h_assoc]

lemma hr (i : I) : G.h s i ≫ G.r s t i = 0 := by
  simp [h, r, LaneCut.h_head_assoc]

lemma er (i : I) : G.e s t i ≫ G.r s t i = 𝟙 _ := by
  simp [e, r, BinSum.map_map, LaneCut.er_echo, LaneCut.er_head]

lemma total (i : I) :
    G.r s t (i+1) ≫ G.e s t (i+1) =
      𝟙 _ - G.h s i ≫ G.k s i - G.k s (i+1) ≫ G.h s (i+1) := by
  rw [r, e, BinSum.map_map, LaneCut.total_echo, LaneCut.total_head, h_echo, k_echo]
  apply (s (i+1)).hom_ext <;> simp [k, h]

lemma block'_formula {i j j' k : I}
    (w : i + 1 = j) (u : j = j') (v : j + 1 = k)
    (a : BinSum (R i) (R j)) (b : BinSum (R j') (R k))
    (a' : BinSum (N i) (N j)) (b' : BinSum (N j') (N k)) :
    (G.out x).block' w u v a' b' =
      a'.map a (G.lane i).eEcho (G.lane j).eHead ≫
      (x.block' w u v a b -
        x.block' w u v a b ≫
          (b.fst ≫ eqToHom (congrArg R u.symm) ≫ (G.lane j).h ≫ a.inr) ≫
            x.block' w u v a b) ≫
      b.map b' (G.lane j').rEcho (G.lane k).rHead := by
  subst j' k j
  have hmat : b.fst ≫ (G.lane (i+1)).h ≫ a.inr =
      b.mat a 0 0 (G.lane (i+1)).h 0 := by
    apply a.hom_ext <;> simp
  simp only [Blocks.block'_rfl, eqToHom_refl, Category.id_comp, hmat,
    Blocks.block, BinSum.mat_mat, ← BinSum.mat_sub, BinSum.mat_map, BinSum.map_mat]
  simp only [out, zero_comp, comp_zero, zero_add, add_zero]

lemma d_formula (i : I) :
    (G.out x).d t i =
      G.e s t i ≫ (x.d s i - x.d s i ≫ G.h s i ≫ x.d s i) ≫ G.r s t (i+1) :=
  G.block'_formula ..

def cuts (hx : IsDiff x) (g : G.Fits x) :
    Cuts (x.d s) (fun i => (t i).pt) where
  h := G.h s
  k := G.k s
  e := G.e s t
  r := G.r s t
  sq := hx.d_sq s
  hdh := G.hdh x s g
  hh := G.hh s
  eh := G.eh s t
  hr := G.hr s t
  er := G.er s t
  total := G.total s t

def retract (hx : IsDiff x) (g : G.Fits x) :
    Retraction (x.d s) ((G.out x).d t) :=
  (G.cuts x s t hx g).retractionTo _ (G.d_formula x s t)

include s t in
lemma isDiff (hx : IsDiff x) (g : G.Fits x) : IsDiff (G.out x) :=
  (isDiff_iff _ t).mpr ((G.retract x s t hx g).sq (hx.d_sq s))

variable (hx : IsDiff x) (g : G.Fits x)

lemma retract_q (i : I) :
    (G.retract x s t hx g).q (i+1) =
      G.r s t (i+1) - G.h s i ≫ x.d s i ≫ G.r s t (i+1) :=
  (G.cuts x s t hx g).q_formula i

lemma retract_j (i : I) :
    (G.retract x s t hx g).j i =
      G.e s t i - G.e s t i ≫ x.d s i ≫ G.h s i :=
  (G.cuts x s t hx g).j_formula i

lemma retract_h : (G.retract x s t hx g).h = G.h s := rfl

@[reassoc]
lemma e_q (i : I) : G.e s t i ≫ (G.retract x s t hx g).q i = 𝟙 _ :=
  (G.cuts x s t hx g).eq i

@[reassoc]
lemma d_eq (i : I) :
    (G.out x).d t i = G.e s t i ≫ x.d s i ≫ (G.retract x s t hx g).q (i+1) :=
  (G.d_formula x s t i).trans ((G.cuts x s t hx g).out_eq_e i)

end Schur


end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
