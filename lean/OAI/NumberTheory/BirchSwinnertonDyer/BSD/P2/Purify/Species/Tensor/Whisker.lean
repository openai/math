module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Reindex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Graph.Abelian


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open CategoryTheory

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}
variable {I J K : Shape}

namespace Tensor

lemma dom_eq (f : X ⟶ Y) : f.code.dom = X.num :=
  Cut.ext fun _ => ⟨by rintro ⟨_, h⟩; exact f.src h, f.total⟩

def distrib (I J K : Shape) :
    V ((I.mul K).sum (J.mul K)) ((I.sum J).mul K) where
  idx p := Sum.elim (fun i => .inl (i, p.2)) (fun j => .inr (j, p.2)) p.1
  supp_idx := by rintro ⟨i|j, k⟩ <;> rfl
  idx_move := by rintro σ ⟨i|j, k⟩ <;> rfl

lemma col_code (f : X ⟶ Y) (A : Cut M I) :
    Def₂ (fun x y =>
      x ∈ X.num.box A ∧ y ∈ Y.num.box A ∧ ∀ i, f.r (x.col i) (y.col i)) := by
  refine Def.cong ((f.code.graph.box A).code.sel (distrib X.shape Y.shape I)) ?_
  intro z

  constructor
  · intro h
    refine ⟨⟨fun i => f.src (h.col i), fun j => h.row (.inl j), fun j => h.overlap (.inl j)⟩,
      ⟨fun i => f.tgt (h.col i), fun j => h.row (.inr j), fun j => h.overlap (.inr j)⟩,
      fun i => h.col i⟩
  · rintro ⟨hx, hy, h⟩
    refine ⟨fun i => h i, ?_, ?_⟩
    · rintro (j|j)
      · exact hx.row j
      · exact hy.row j
    · rintro (j|j)
      · exact hx.overlap j
      · exact hy.overlap j

variable [Rank M]

lemma lift_col (f : X ⟶ Y) (A : Cut M I) {x} (hx : x ∈ X.num.box A) :
    ∃ y ∈ Y.num.box A, ∀ i, f.r (x.col i) (y.col i) := by
  rw [← dom_eq f, ← Def₂.push_L, ← Cut.push_box_left] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  let v : V ((X.shape.sum Y.shape).mul I) (Y.shape.mul I) := V.R.mul .id
  refine ⟨v.sel z, ?_, fun i => hz.col i⟩
  exact ⟨fun i => f.tgt (hz.col i), fun j => hz.row (.inr j), fun j => hz.overlap (.inr j)⟩

lemma lift_col_ran (f : X ⟶ Y) (A : Cut M I) {y} (hy : y ∈ f.ran.box A) :
    ∃ x ∈ X.num.box A, ∀ i, f.r (x.col i) (y.col i) := by
  rw [Graph.ran, ← Def₂.push_R, ← Cut.push_box_left] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  let v : V ((X.shape.sum Y.shape).mul I) (X.shape.mul I) := V.L.mul .id
  refine ⟨v.sel z, ?_, fun i => hz.col i⟩
  exact ⟨fun i => f.src (hz.col i), fun j => hz.row (.inl j), fun j => hz.overlap (.inl j)⟩

lemma right_good (f : X ⟶ Y) (Z : Obj M) :
    Graph.Good (obj X Z) (obj Y Z) (fun x y =>
      x ∈ (obj X Z).num ∧ y ∈ (obj Y Z).num ∧ ∀ i, f.r (x.col i) (y.col i)) where
  code := col_code f Z.num
  src h := h.1
  tgt h := h.2.1
  total hx := by
    obtain ⟨y, hy⟩ := lift_col f Z.num hx
    exact ⟨y, hx, hy⟩
  null := by
    rintro x y ⟨_, hy, h⟩ ⟨x₁, h₁, x₂, h₂, rfl⟩
    change Arr M (Y.shape.mul Z.shape) at y
    obtain ⟨y₂, hy₂, h'⟩ := lift_col f Z.den h₂
    have hy₁ := (obj Y Z).num.sub hy (Cut.box_mono le_rfl Z.le hy₂)
    refine ⟨y-y₂, ⟨fun i => ?_, hy₁.row, hy₁.overlap⟩, y₂, hy₂, sub_add_cancel ..⟩
    apply f.null (f.code.sub (h i) (h' i))
    change x₁.col i + x₂.col i - x₂.col i ∈ _
    rw [add_sub_cancel_right]
    exact h₁.col i

def wr (f : X ⟶ Y) (Z : Obj M) : obj X Z ⟶ obj Y Z :=
  (right_good f Z).gen

lemma wr_r (f : X ⟶ Y) (Z : Obj M) {x y}
    (hx : x ∈ (obj X Z).num) (hy : y ∈ (obj Y Z).num)
    (h : ∀ i, f.r (x.col i) (y.col i)) :
    (wr f Z).r x y := (right_good f Z).rel ⟨hx, hy, h⟩

/-- Whisker range is the graph rectangle's output projection,
plus the target denominator. -/
lemma ran_wr (f : X ⟶ Y) (Z : Obj M) :
    (wr f Z).ran = f.ran.box Z.num ⊔ (obj Y Z).den := by
  apply le_antisymm
  · rintro y ⟨x, y', ⟨_, hy', h⟩, hd⟩
    exact ⟨y', ⟨fun i => ⟨_, h i⟩, hy'.row, hy'.overlap⟩, _, hd, add_sub_cancel ..⟩
  · refine sup_le ?_ (wr f Z).le_ran
    intro y hy
    obtain ⟨x, hx, h⟩ := lift_col_ran f Z.num hy
    exact ⟨x, wr_r f Z hx (Cut.box_mono f.ran_le le_rfl hy) h⟩

/-- Kernel after descent through a spectator interval. -/
lemma ker_wr (f : X ⟶ Y) (Z : Obj M) :
    (wr f Z).ker = f.ker.box Z.num ⊔ (obj X Z).den := by
  apply le_antisymm
  · intro x hx
    have hn := (wr f Z).ker_le hx
    obtain ⟨y,hy,h⟩ := lift_col f Z.num hn
    obtain ⟨y₁,h₁,y₂,h₂,rfl⟩ := ((wr f Z).ker_test (wr_r f Z hn hy h)).mp hx
    have ran : y₂ ∈ f.ran.box Z.den := by
      refine ⟨fun i => ?_, h₂.row, h₂.overlap⟩
      have : y₁.col i + y₂.col i ∈ f.ran := ⟨_, h i⟩
      simpa using f.ran.sub this (f.le_ran (h₁.col i))
    obtain ⟨x₂,hx₂,e⟩ := lift_col_ran f Z.den ran
    change Arr M (obj X Z).shape at x₂
    refine ⟨x-x₂, ?_, x₂, Cut.mem_sup_right hx₂, sub_add_cancel ..⟩
    have hr := (obj X Z).num.sub hn (Cut.box_mono le_rfl Z.le hx₂)
    refine ⟨fun i => ?_,hr.row,hr.overlap⟩
    apply (f.ker_test (f.code.sub (h i) (e i))).mpr
    change y₁.col i + y₂.col i - y₂.col i ∈ _
    simpa using h₁.col i
  · refine sup_le ?_ (wr f Z).le_ker
    intro x hx
    exact wr_r f Z (Cut.box_mono f.ker_le le_rfl hx) (obj Y Z).num.zero hx.col

lemma Acts.wr {f : X ⟶ Y} {v} (h : Acts f v) (Z : Obj M) :
    Acts (wr f Z) (v.mul (.id (I := Z.shape))) := by
  intro x hx
  refine wr_r f Z hx ?_ (fun i => h (hx.col i))
  exact ⟨fun i => f.tgt (h (hx.col i)), fun j => hx.row (v.idx j),
    fun j i ho => hx.overlap _ _ (by simpa)⟩

lemma wr_id (X Z : Obj M) : wr (𝟙 X) Z = 𝟙 _ :=
  ((Acts.id X).wr Z).eq (Acts.id _) (fun _ => rfl)

lemma wr_comp (f : X ⟶ Y) (g : Y ⟶ Z) (W : Obj M) :
    wr (f ≫ g) W = wr f W ≫ wr g W :=
  Graph.ext fun x hx => by
    obtain ⟨y, hy, h⟩ := lift_col f W.num hx
    obtain ⟨z, hz, k⟩ := lift_col g W.num hy
    exact ⟨z, wr_r _ _ hx hz (fun i => Graph.comp_r (h i) (k i)), y,
      wr_r f W hx hy h, wr_r g W hy hz k⟩

lemma wr_add (f g : X ⟶ Y) (Z : Obj M) : wr (f+g) Z = wr f Z + wr g Z :=
  Graph.ext fun x hx => by
    obtain ⟨y, hy, h⟩ := lift_col f Z.num hx
    obtain ⟨y', hy', k⟩ := lift_col g Z.num hx
    exact ⟨y+y', wr_r _ _ hx ((obj Y Z).num.add hy hy')
      (fun i => Graph.add_r (h i) (k i)),
      Graph.add_r (wr_r f Z hx hy h) (wr_r g Z hx hy' k)⟩

def wl (Z : Obj M) (f : X ⟶ Y) : obj Z X ⟶ obj Z Y :=
  (swap Z X).hom ≫ wr f Z ≫ (swap Y Z).hom

lemma Acts.wl {f : X ⟶ Y} {v} (h : Acts f v) (Z : Obj M) :
    Acts (wl Z f) ((V.id (I := Z.shape)).mul v) := by
  intro x hx
  exact ((swap_acts Z X).comp ((h.wr Z).comp (swap_acts Y Z))) hx

lemma wl_r (Z : Obj M) (f : X ⟶ Y) {x y}
    (hx : x ∈ (obj Z X).num) (hy : y ∈ (obj Z Y).num)
    (h : ∀ i, f.r (x.row i) (y.row i)) :
    (wl Z f).r x y := by
  have hx' := (sw_ch Z X).mem hx
  have hy' := (sw_ch Z Y).mem hy
  exact ⟨_, swap_acts Z X hx, _, wr_r f Z hx' hy' h, swap_acts Y Z hy'⟩

omit [Rank M] in
lemma sw_mem {A : Cut M I} {B : Cut M J} {x} (hx : x ∈ A.box B) :
    (sw I J).sel x ∈ B.box A := by rw [← sw_box]; exact ⟨_, hx, rfl⟩

lemma lift_row (A : Cut M I) (f : X ⟶ Y) {x} (hx : x ∈ A.box X.num) :
    ∃ y ∈ A.box Y.num, ∀ i, f.r (x.row i) (y.row i) := by
  obtain ⟨_, hy, h⟩ := lift_col f A (sw_mem hx)
  exact ⟨_, sw_mem hy, h⟩

lemma ran_wl (Z : Obj M) (f : X ⟶ Y) :
    (wl Z f).ran = Z.num.box f.ran ⊔ (obj Z Y).den := by
  apply le_antisymm
  · rintro y ⟨x, hxy⟩
    have hx := (wl Z f).src hxy
    obtain ⟨y', hy', h⟩ := lift_row Z.num f hx
    exact ⟨y', ⟨hy'.col, fun i => ⟨_, h i⟩, hy'.overlap⟩, _,
      (wl Z f).diff hxy (wl_r Z f hx hy' h), add_sub_cancel ..⟩
  · refine sup_le ?_ (wl Z f).le_ran
    intro y hy
    obtain ⟨x, hx, h⟩ := lift_col_ran f Z.num (sw_mem hy)
    exact ⟨_, wl_r Z f (sw_mem hx) (Cut.box_mono le_rfl f.ran_le hy) h⟩

lemma wl_id (Z X : Obj M) : wl Z (𝟙 X) = 𝟙 _ :=
  ((Acts.id X).wl Z).eq (Acts.id _) (fun _ => rfl)

lemma wl_comp (W : Obj M) (f : X ⟶ Y) (g : Y ⟶ Z) :
    wl W (f ≫ g) = wl W f ≫ wl W g := by
  unfold wl
  rw [wr_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (swap Y W).hom, swap_sq, Category.id_comp]

/-- The two paths through the rectangle of two graphs. -/
lemma exchange (f : X ⟶ Y) (g : Z ⟶ W) :
    wl X g ≫ wr f W = wr f Z ≫ wl Y g := by
  let s (U : Obj M) : V (U.shape.mul (Z.shape.sum W.shape)) (U.shape.mul Z.shape) :=
    V.id.mul .L
  let t (U : Obj M) : V (U.shape.mul (Z.shape.sum W.shape)) (U.shape.mul W.shape) :=
    V.id.mul .R
  have L (U : Obj M) :
      (U.num.box g.code.graph).push (s U) = (obj U Z).num := by
    dsimp only [obj, s]
    rw [Cut.push_box_right, Def₂.push_L, dom_eq g]
  have R (U : Obj M) :
      (U.num.box g.code.graph).push (t U) ≤ (obj U W).num := by
    dsimp only [obj, t]
    rw [Cut.push_box_right, Def₂.push_R]
    exact Cut.box_mono le_rfl g.ran_le
  refine Graph.ext fun z hz => ?_
  have hm : z ∈ (X.num.box g.code.graph).push (s X) := by rw [L]; exact hz
  obtain ⟨x, hx, rfl⟩ := hm
  obtain ⟨y, hy, h⟩ := lift_col f g.code.graph hx
  have hxt : (t X).sel x ∈ (obj X W).num := R X ⟨x, hx, rfl⟩
  have hyt : (t Y).sel y ∈ (obj Y W).num := R Y ⟨y, hy, rfl⟩
  have hys : (s Y).sel y ∈ (obj Y Z).num := (L Y).le ⟨y, hy, rfl⟩
  exact ⟨(t Y).sel y,
    ⟨_, wl_r X g hz hxt (fun i => hx.row i), wr_r f W hxt hyt (fun j => h (.inr j))⟩,
    _, wr_r f Z hz hys (fun j => h (.inl j)), wl_r Y g hys hyt (fun i => hy.row i)⟩

end Tensor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
