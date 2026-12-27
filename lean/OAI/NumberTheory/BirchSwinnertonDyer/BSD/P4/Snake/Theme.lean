module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
public import Mathlib.Data.Finset.Union


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake

open P3.Stars

/-- Lists in order, each at least triple the size of the next. -/
structure Trio (L A B : Finset ℝ) : Prop where
  la : Ahead L A
  ab : Ahead A B
  longL : 3 * A.card ≤ L.card
  longA : 3 * B.card ≤ A.card
  evenA : Even A.card
  neB : B.Nonempty

namespace Trio
variable {L A B : Finset ℝ}

lemma cardBA (q : Trio L A B) : B.card ≤ A.card := by have := q.longA; omega
lemma cardAL (q : Trio L A B) : A.card ≤ L.card := by have := q.longL; omega

lemma neA (q : Trio L A B) : A.Nonempty :=
  Finset.card_pos.mp ((Finset.card_pos.mpr q.neB).trans_le q.cardBA)

lemma neL (q : Trio L A B) : L.Nonempty :=
  Finset.card_pos.mp ((Finset.card_pos.mpr q.neA).trans_le q.cardAL)

lemma lb (q : Trio L A B) : Ahead L B := q.la.trans q.ab q.neA

end Trio

/-- Windows in earlier (leaf) units, globally short with positive delay. -/
structure Tempo where
  W : ℝ → ℝ → Window
  δ : ℝ
  τ : ℝ
  pos : 0 < δ
  interval : δ ≤ τ
  fast : τ ≤ 1 / 10
  support (x y t) : 0 < W x y t → t ∈ Set.Icc δ τ

namespace Tempo

variable (T : Tempo)

/-- Strong triangle with last edge dominating. -/
def Span (x y z : ℝ) : Prop :=
  ∀ t u, 0 < T.W x y t → 0 < T.W y z u →
    3 * (T.W x y t + Real.exp (-t) * T.W y z u) ≤ T.W x z (t + u)

/-- Strong triangle with first edge dominating. -/
def Horn (x y z : ℝ) : Prop :=
  ∀ t u, 0 < T.W x z t → 0 < T.W y z u →
    3 * (T.W x z t + Real.exp (u-t) * T.W y z u) ≤ T.W x y (t-u)

/-- Positive triangles. -/
def Tuned (K : Finset ℝ) : Prop :=
  ∀ ⦃x y z⦄, x ∈ K → y ∈ K → z ∈ K → x < y → y < z → T.Horn x y z

/-- Internal edges are supercritical. -/
def Thick (b : ℝ) (K : Finset ℝ) : Prop :=
  ∀ ⦃x y⦄, x ∈ K → y ∈ K → x < y → b < (T.W x y).mass

/-- Edges on an adjacent pair of lists. -/
structure Bridge (b : ℝ) (I J : Finset ℝ) : Prop where
  left {x y z} : x ∈ I → y ∈ I → x < y → z ∈ J → T.Horn x y z
  right {x y z} : x ∈ I → y ∈ J → z ∈ J → y < z → T.Span x y z
  supercritical {x y} : x ∈ I → idx I x < J.card → y ∈ J → b < (T.W x y).mass
  critical {y} : y ∈ J → ∃ x ∈ I, ∃ z ∈ I, x ≠ z ∧ (T.W x y).mass = b ∧ (T.W z y).mass = b

/-- Theme condition for one link. -/
structure For (b : ℝ) (L A B : Finset ℝ) : Prop where
  trio : Trio L A B
  b_pos : 0 < b
  pos : T.Tuned (L ∪ B)
  neg : T.Tuned A
  pos_thick : T.Thick b (L ∪ B)
  neg_thick : T.Thick b A
  left : T.Bridge b L A
  right : T.Bridge b A B
  joint {x y z} : x ∈ L → y ∈ A → z ∈ B → T.Span x y z

end Tempo

/-- Lists and windows for one link. -/
structure Theme extends Tempo where
  b : ℝ
  L : Finset ℝ
  A : Finset ℝ
  B : Finset ℝ
  good : toTempo.For b L A B

namespace Theme

variable (T : Theme)

abbrev trio : Trio T.L T.A T.B := T.good.trio

abbrev posLists := T.L ∪ T.B
abbrev BA := T.A ∪ T.B
abbrev AL := T.L ∪ T.A

/-- Whole list (in axis order L,A,B). -/
abbrev all := T.L ∪ T.A ∪ T.B

lemma L_AL : T.L ⊆ T.AL := Finset.subset_union_left
lemma A_AL : T.A ⊆ T.AL := Finset.subset_union_right
lemma A_BA : T.A ⊆ T.BA := Finset.subset_union_left
lemma B_BA : T.B ⊆ T.BA := Finset.subset_union_right
lemma L_pos : T.L ⊆ T.posLists := Finset.subset_union_left
lemma B_pos : T.B ⊆ T.posLists := Finset.subset_union_right

lemma AL_all : T.AL ⊆ T.all := Finset.subset_union_left
lemma L_all : T.L ⊆ T.all := T.L_AL.trans T.AL_all
lemma A_all : T.A ⊆ T.all := T.A_AL.trans T.AL_all
lemma B_all : T.B ⊆ T.all := Finset.subset_union_right
lemma BA_all : T.BA ⊆ T.all := Finset.union_subset T.A_all T.B_all
lemma pos_all : T.posLists ⊆ T.all := Finset.union_subset T.L_all T.B_all

end Theme

namespace Tempo

variable {T : Tempo} {I J K L A B : Finset ℝ} {b : ℝ}

/-- Packaging a theme. -/
abbrev For.theme (h : T.For b L A B) : Theme := ⟨T,b,L,A,B,h⟩

lemma Tuned.sub (h : T.Tuned K) (s : I ⊆ K) : T.Tuned I :=
  fun _ _ _ hx hy hz => h (s hx) (s hy) (s hz)

lemma Thick.sub (h : T.Thick b K) (s : I ⊆ K) : T.Thick b I :=
  fun _ _ hx hy => h (s hx) (s hy)

variable (T)

lemma slow_pos : 0 < T.τ := T.pos.trans_le T.interval

lemma shortWind (x y : ℝ) : ShortWind T.τ (fun _ : Unit => T.W x y) :=
  ⟨_,_,sub_lt_self _ T.pos,fun _ => T.support x y⟩

/-- Star at a positive face (use when tuned). -/
def star (s : Finset ℝ) (h : s.Nonempty) : Aster ℝ Unit where
  face := s
  root := s.max' h
  root_mem := Finset.max'_mem ..
  wind x _ := T.W x (s.max' h)

@[simp] lemma star_face (s h) : (T.star s h).face = s := rfl

@[simp] lemma star_root (s h) : (T.star s h).root = s.max' h := rfl

@[simp] lemma star_wind (s h x g) : (T.star s h).wind x g = T.W x (s.max' h) := rfl

lemma starShort {s : Finset ℝ} {h : s.Nonempty} {a : Base ℝ Unit} {ℓ : ℝ}
    (hs : ↑s ⊆ a.axes) (ht : T.τ ≤ ℓ) : a.Short ℓ (T.star s h) :=
  ⟨⟨hs, fun _ => a.palette.const _⟩, fun _ _ => (T.shortWind ..).mono ht⟩

variable {T}

lemma Tuned.star_mono (h : T.Tuned K) {s t : Finset ℝ}
    (u : s ⊆ t) (v : t ⊆ K) (hs : s.Nonempty) (ht : t.Nonempty) :
    T.star s hs ≤ T.star t ht := by
  let y := s.max' hs
  let z := t.max' ht
  have hy : y ∈ s := Finset.max'_mem ..
  have hz : z ∈ t := Finset.max'_mem ..
  rcases (Finset.le_max' t y (u hy)).eq_or_lt with eq|yz
  · exact Aster.le_root u eq (by
      intro i _ g
      simp [← eq, y])
  refine ⟨u, ?_⟩
  rintro x ⟨hp,hx⟩
  refine ⟨fun i hi => hp i (u hi), ?_⟩
  rintro i ⟨hi,n⟩
  change x.a i + Real.exp (x.t y - x.t i) * x.a y < T.W i y (x.t i - x.t y)
  have small {j : ℝ} (hj : j ∈ t) (ne : j ≠ z) :
      x.a j < T.W j z (x.t j - x.t z) :=
    (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (hp z hz))).trans (hx j ⟨hj,ne⟩)
  have iy : i < y := lt_of_le_of_ne (Finset.le_max' s _ hi) n
  have ii := small (u hi) (iy.trans yz).ne
  have yy := small (u hy) yz.ne
  have pi := (hp i (u hi)).trans ii
  have py := (hp y (u hy)).trans yy
  have hh := h (v (u hi)) (v (u hy)) (v hz) iy yz _ _ pi py
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hh
  refine (add_lt_add ii (mul_lt_mul_of_pos_left yy (Real.exp_pos _))).trans_le (le_trans ?_ hh)
  exact le_mul_of_one_le_left (add_pos pi (mul_pos (Real.exp_pos _) py)).le (by norm_num)

/-- Positive scheme. -/
def Tuned.mesh (h : T.Tuned K) : Mesh K Unit where
  star s := T.star s.val s.property.2
  face _ := rfl
  mono _ t u := h.star_mono u t.property.1 _ _

@[simp] lemma Tuned.mesh_star (h : T.Tuned K) (s) :
    h.mesh.star s = T.star s.val s.property.2 := rfl

@[simp] lemma Tuned.mesh_res (h : T.Tuned K) (u : I ⊆ K) :
    h.mesh.res u = (h.sub u).mesh := rfl

variable (T)

/-- Vertices with a large tile in every window. -/
structure Firm (K : Finset ℝ) (bw : ℝ) : Prop where
  tuned : T.Tuned K
  firm : tuned.mesh.Firm T.τ (fun _ => bw)

variable {T} {bw : ℝ}

lemma Firm.sub (h : T.Firm K bw) (u : I ⊆ K) : T.Firm I bw := by
  refine ⟨h.tuned.sub u, ?_⟩
  obtain ⟨r,large,tile⟩ := h.firm
  exact ⟨r,fun i hi => large i (u hi),fun s => tile (liftFace u s)⟩

lemma Firm.large (h : T.Firm K bw) {ℓ : ℝ} (ht : T.τ ≤ ℓ)
    {w : ℝ → ℝ} (hw : ∀ i ∈ K, w i ≤ bw) :
    h.tuned.mesh.Firm ℓ w := by
  obtain ⟨r,large,tile⟩ := h.firm
  exact ⟨r,fun i hi => ⟨(large i hi).1.trans_le ht,
    (hw i hi).trans_lt (large i hi).2⟩,tile⟩

end Tempo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake
