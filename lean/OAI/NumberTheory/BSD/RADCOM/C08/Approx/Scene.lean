module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Template
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Test

/-!
# Charts over the stock
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

namespace Template
open Wing Tile Chart Word

variable (T : Template M S) (P : Stock S)

abbrev spectator := T.F * T.A
abbrev V := M.X * T.spectator
abbrev Y := M.X * T.F
abbrev H := T.Y * T.Y

lemma rankSpectator : T.spectator.rk = 1 := by
  rw [spectator,rk_mul,T.rkF,T.rkA,inv_mul_cancel₀ M.pos.ne']

lemma rankAux : T.H.rk = 1 := by
  rw [H,Y,rk_mul,rk_mul,T.rkF,mul_inv_cancel₀ M.pos.ne',one_mul]

def root (v) := T.a.move (P.place (core v))

def tail (w) := T.f.move (P.place (wing w))

lemma moved_point (w) :
    (M.point S.y).move (P.place (wing w)) = M.point (P.pin w) :=
  M.point_move ..

omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma apart_move {X Y : C.Ob} {x : Chart X} {y : Chart Y}
    (h : x #⊥ y) (σ) : x.move σ #⊥ y.move σ := by
  change Disjoint (x.word.move σ).set (y.word.move σ).set
  rw [set_move,set_move]
  exact Disjoint.image h (Letter.inj _).injOn (Set.subset_univ _) (Set.subset_univ _)

@[wt] lemma point_tail (w) : M.point (P.pin w) #⊥ T.tail P w := by
  rw [← moved_point]; exact apart_move T.d₁ _

def fin (w : Wing) : Chart T.Y := M.point (P.pin w) ⋈ₒ T.tail P w

lemma root_colors (v) : (T.root P v).word.colors ⊆ P.zone (core v) := by
  change (T.a.word.move _).colors ⊆ _
  rw [colors_move]
  exact Set.image_mono T.colors_a

lemma fin_colors (w) : (T.fin P w).word.colors ⊆ P.zone (wing w) := by
  change ((M.point _).word.join (T.f.word.move _) (T.point_tail P w)).colors ⊆ _
  rw [colors_join,M.point_colors,colors_move]
  exact Set.union_subset (Set.singleton_subset_iff.mpr (P.pin_in w)) (Set.image_mono T.colors_f)

@[wt] lemma root_fin (v w) : T.root P v #⊥ T.fin P w :=
  Word.disjoint_colors ((P.cw v w).mono (T.root_colors P v) (T.fin_colors P w))

lemma root_root {v v'} (ne : v ≠ v') : T.root P v #⊥ T.root P v' :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.core.inj h))).mono
    (T.root_colors P _) (T.root_colors P _))

lemma fin_fin {w w'} (ne : w ≠ w') : T.fin P w #⊥ T.fin P w' :=
  Word.disjoint_colors ((P.sep (fun h => ne (Tile.wing.inj h))).mono
    (T.fin_colors P _) (T.fin_colors P _))

lemma root_pair (v w) : T.a.move (P.pair v w) = T.root P v :=
  T.a.move_eq ((P.pair_core v w).mono T.colors_a)

lemma tail_pair (v w) : T.f.move (P.pair v w) = T.tail P w :=
  T.f.move_eq ((P.pair_wing v w).mono T.colors_f)

omit [C.Rectangle] [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C] in
private lemma move_two {X Y : C.Ob} {x x' : Chart X} {y y' : Chart Y} {σ}
    {d : x #⊥ y} {e : x' #⊥ y'}
    (hx : x.move σ = x') (hy : y.move σ = y') :
    (x.join y d).move σ = x'.join y' e := by
  subst x'; subst y'; exact move_join ..

lemma plays_pair (v w) : (T.root P v ⋈ₒ T.fin P w).Plays T.d (P.D v w) := by
  have pt : (M.point S.y).move (P.pair v w) = M.point (P.pin w) := by
    rw [M.point_move,P.pair_wing v w S.star.has]; rfl
  have e : (T.a.join ((M.point S.y).join T.f T.d₁) T.d₂).move (P.pair v w) =
      (T.root P v ⋈ₒ T.fin P w) :=
    move_two (T.root_pair ..) (move_two pt (T.tail_pair ..))
  rw [← e]
  exact T.plays.move _

lemma root_cut (v) : (T.root P v).cut = (P.tile (core v)).cut := by
  rw [root,Chart.cut,move_e,T.ea]; rfl

lemma tail_cut (w) : (T.tail P w).cut = (P.tile (wing w)).cut := by
  rw [tail,Chart.cut,move_e,T.ef]; rfl

lemma point_cut (w) : (M.point (P.pin w)).cut = ⊤ := by rw [Chart.cut,M.point_e,im_one]

lemma fin_cut (w) : (T.fin P w).cut = (P.tile (wing w)).cut := by
  rw [fin,join_cut,point_cut,T.tail_cut,top_inf_eq]

@[wt] lemma root_tail (v w) : T.root P v #⊥ T.tail P w := by
  have h := T.root_fin P v w
  unfold fin at h; wt

@[wt] lemma root_point (v w) : T.root P v #⊥ M.point (P.pin w) := by
  have h := T.root_fin P v w
  unfold fin at h; wt

def spec (v : Vertex) : Chart T.spectator :=
  T.tail P (here v) ⋈ₒ T.root P v

@[wt] lemma point_spec (v) : M.point (P.pin (here v)) #⊥ T.spec P v := by
  unfold spec; wt

def node (v : Vertex) : Chart T.V :=
  M.point (P.pin (here v)) ⋈ₒ T.spec P v

@[wt] lemma adj_sep (c) : T.fin P (aux c false) #⊥ T.fin P (aux c true) :=
  T.fin_fin P (by simp)

def adj (c : Bool) : Chart T.H :=
  T.fin P (aux c false) ⋈ₒ T.fin P (aux c true)

lemma node_node {v v'} (ne : v ≠ v') : T.node P v #⊥ T.node P v' := by
  have rr := T.root_root P ne
  have ff := T.fin_fin P (show here v ≠ here v' by simpa)
  unfold fin at ff; unfold node spec; wt

@[wt] lemma node_fin (v c b) : T.node P v #⊥ T.fin P (aux c b) := by
  have ff := T.fin_fin P (show here v ≠ aux c b by simp)
  unfold fin at ff; unfold node spec fin; wt

@[wt] lemma node_adj (v c) : T.node P v #⊥ T.adj P c := by unfold adj; wt

lemma adj_adj {c c'} (ne : c ≠ c') : T.adj P c #⊥ T.adj P c' := by
  have h (b b') := T.fin_fin P (show aux c b ≠ aux c' b' by simp [ne])
  unfold adj; wt

lemma node_cut (v) :
    (T.node P v).cut = (P.tile (wing (here v))).cut ⊓ (P.tile (core v)).cut := by
  rw [node, join_cut, point_cut, top_inf_eq, spec, join_cut, tail_cut, root_cut]

lemma adj_cut (c) :
    (T.adj P c).cut = (P.tile (wing (aux c false))).cut ⊓ (P.tile (wing (aux c true))).cut := by
  rw [adj, join_cut, fin_cut, fin_cut]

@[wt] lemma layout_sep (b : Layout) : T.node P b.v #⊥ T.node P b.u :=
  T.node_node P b.ne

def triple (b : Layout) : Chart (T.V * T.V * T.H) :=
  T.node P b.v ⋈ₒ T.node P b.u ⋈ₒ T.adj P b.c

@[wt] lemma apart01 : T.node P 0 #⊥ T.node P 1 := T.node_node P (by decide)
@[wt] lemma apart02 : T.node P 0 #⊥ T.node P 2 := T.node_node P (by decide)
@[wt] lemma apart12 : T.node P 1 #⊥ T.node P 2 := T.node_node P (by decide)
@[wt] lemma apartTF : T.adj P false #⊥ T.adj P true := T.adj_adj P (by decide)

def pair : Chart (pairHost T.V T.H) :=
  T.node P 0 ⋈ₒ T.node P 1 ⋈ₒ (T.node P 2 ⋈ₒ (T.adj P false ⋈ₒ T.adj P true))

private lemma vertex_cases (v : Vertex) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

lemma pair_cut : (T.pair P).cut = P.U := by
  simp only [pair, join_cut, node_cut, adj_cut]
  apply le_antisymm
  · rw [P.le_U]
    intro i x hx
    simp only [Cut.mem_inf] at hx
    obtain ⟨⟨⟨h0,c0⟩,h1,c1⟩,⟨h2,c2⟩,⟨a00,a01⟩,a10,a11⟩ := hx
    rcases i with v | (_|_)
    · rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i v; rcases vertex_cases v with rfl|rfl|rfl <;> assumption
    · rename_i c b; cases c <;> cases b <;> assumption
  · simp only [le_inf_iff, P.sub_tile, and_self]

end Template
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
