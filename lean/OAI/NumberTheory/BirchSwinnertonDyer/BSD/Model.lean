module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Expand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LaurentWindow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}



/-! ## Shape with leading core -/

abbrev optDepth (S : Shape) : Option S.ι → ℤ :=
  Option.rec 0 S.d

def optBallEquiv (S : Shape) (n : ℕ) :
    {i // (optDepth S i).natAbs ≤ n} ≃ Option (S.Ball n) where
  toFun
    | ⟨none,_⟩ => none
    | ⟨some i,h⟩ => some ⟨i,h⟩
  invFun
    | none => ⟨none,Nat.zero_le _⟩
    | some i => ⟨some i.1,i.2⟩
  left_inv := by rintro ⟨_|i,_⟩ <;> rfl
  right_inv := by rintro (_|i) <;> rfl

lemma optBall_card (S : Shape) (n : ℕ) :
    (Nat.card {i // (optDepth S i).natAbs ≤ n} : ℝ) = Nat.card (S.Ball n) + 1 := by
  let := Fintype.ofFinite (S.Ball n)
  rw [Nat.card_congr (optBallEquiv S n)]
  simp [Nat.card_eq_fintype_card]

abbrev opt (S : Shape) : Shape where
  ι := Option S.ι
  d := optDepth S
  finite n := Finite.of_injective _ (optBallEquiv S n).injective
  moderate := (S.moderate.add (.const _ 1)).congr fun _ => (optBall_card ..).symm

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Format.opt {I : Type*} {u : I → ℝ} {S : I → Shape} (h : Format u S) :
    Format u (fun i => Laurent.opt (S i)) :=
  (Moderate.add h (.const _ 1)).congr fun _ => (optBall_card ..).symm

/-! ## Model layout -/

structure Layout (X : Wide V C) (s : Finset V) (a : Pole V) where
  nonempty : s.Nonempty
  H : ℤ
  pos : 0 < H
  high : X.High (fill s a H)
  low : X.Low (fill s a (-(H:ℝ)))
  Γobj : Option ((X.LA s).head (-H)).ι → C
  Yobj : Option ((X.LA s).tail H).ι → C
  Γ_some (x) : Γobj (some x) = (X.LA s).obj x.1
  Y_some (x) : Yobj (some x) = (X.LA s).obj x.1

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}

namespace Layout

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

variable (L : Layout X s a)

abbrev head : DSeq C := (X.LA s).head (-L.H)
abbrev tail : DSeq C := (X.LA s).tail L.H
abbrev Γ : DSeq C := ⟨opt L.head.toShape, L.Γobj⟩
abbrev Y : DSeq C := ⟨opt L.tail.toShape, L.Yobj⟩

lemma high_of_le [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    {d : ℝ} (h : (L.H:ℝ) ≤ d) : X.High (fill s a d) :=
  L.high.mono (fill_mono s a h)

lemma low_of_le [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    {d : ℝ} (h : d ≤ -(L.H:ℝ)) : X.Low (fill s a d) :=
  L.low.mono (fill_mono s a h)

lemma Γ_nonpos [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    (i) : L.Γ.d i ≤ 0 := by
  cases i with
  | none => exact le_rfl
  | some i => exact i.2.le.trans (neg_nonpos.mpr L.pos.le)

lemma Y_nonneg [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a) : L.Y.Nonneg := by
  rintro (_|i)
  · exact le_rfl
  · exact L.pos.le.trans i.2

/-- Open pole for the generator at a coordinate. -/
abbrev width : L.Γ.ι → ℤ := Option.rec L.H (fun i => -L.head.d i)

lemma width_eq [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    (i) : L.width i = max L.H (-L.Γ.d i) := by
  cases i with
  | none => exact (max_eq_left (by simpa using L.pos.le)).symm
  | some i => exact (max_eq_right (le_neg.mpr i.2.le)).symm

lemma width_ge [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    (i) : L.H ≤ L.width i :=
  (le_max_left ..).trans_eq (L.width_eq i).symm

abbrev genPole (i) := fill s a (L.width i)

lemma genHigh [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    (i) : X.High (L.genPole i) :=
  L.high_of_le (Int.cast_le.mpr (L.width_ge i))

lemma genCovers [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {V : Type} {X : Wide V C} {s : Finset V} {a : Pole V} (L : Layout X s a)
    (i) : Covers s a (L.genPole i) :=
  covers_fill ..

end Layout

/-! ## Literal Laurent model -/

structure Content (c : X.Coords) (L : Layout X s a) where
  incl : L.Γ ⟶ X.LA s
  proj : X.LA s ⟶ L.Y
  ret : X.LA s ⟶ L.Γ
  sec : L.Y ⟶ X.LA s
  incl_proj : incl ≫ proj = 0
  incl_ret : incl ≫ ret = 𝟙 _
  sec_proj : sec ≫ proj = 𝟙 _
  total : ret ≫ incl + proj ≫ sec = 𝟙 _
  ret_row (x : L.head.ι) : ret ≫ L.Γ.πCore (some x) =
    (X.LA s).πCore x.1 ≫ coreMap (eqToHom (L.Γ_some x).symm)
  sec_col (x : L.tail.ι) : L.Y.ιCore (some x) ≫ sec =
    coreMap (eqToHom (L.Y_some x)) ≫ (X.LA s).ιCore x.1
  expand_proj {b : Pole V} (hb : X.High b) (h : Covers s a b) :
    c.expandAll s hb ≫ proj = 0
  gen (i : L.Γ.ι) : L.Γ.obj i ⟶ X.E (L.genPole i)
  gen_expand (i) : coreMap (gen i) ≫ c.expandAll s (L.genHigh i) =
    L.Γ.ιCore i ≫ incl

structure Model (c : X.Coords) (s : Finset V) (a : Pole V)
    extends Layout X s a, Content c toLayout

attribute [reassoc (attr := simp)] Content.incl_proj Content.incl_ret Content.sec_proj
attribute [reassoc] Content.ret_row Content.sec_col Content.expand_proj Content.gen_expand

namespace Content
variable {L : Layout X s a} (M : Content c L) {D : DSeq C}

abbrev splitting : Splitting M.incl M.proj :=
  ⟨M.ret,M.sec,M.incl_proj,M.incl_ret,M.sec_proj,M.total⟩

@[reassoc (attr := simp)] lemma sec_ret : M.sec ≫ M.ret = 0 :=
  M.splitting.s_r

instance : Mono M.incl := M.splitting.ses.mono
instance : Epi M.proj := M.splitting.ses.epi

@[reassoc] lemma factor_incl (f : D ⟶ X.LA s) (h : f ≫ M.proj = 0) :
    f ≫ M.ret ≫ M.incl = f :=
  M.splitting.factor_i f h

@[reassoc] lemma factor_proj (f : X.LA s ⟶ D) (h : M.incl ≫ f = 0) :
    M.proj ≫ M.sec ≫ f = f :=
  M.splitting.factor_p f h

/-! ### Extreme rows and columns -/

@[reassoc] lemma via_ret (x : L.head.ι) :
    M.ret ≫ L.Γ.πCore (some x) ≫ coreMap (eqToHom (L.Γ_some x)) =
    (X.LA s).πCore x.1 := by
  rw [M.ret_row_assoc]; simp

@[reassoc] lemma via_sec (x : L.tail.ι) :
    coreMap (eqToHom (L.Y_some x).symm) ≫ L.Y.ιCore (some x) ≫ M.sec =
    (X.LA s).ιCore x.1 := by
  rw [M.sec_col]; simp

@[reassoc] lemma incl_row (x : L.head.ι) :
    M.incl ≫ (X.LA s).πCore x.1 =
    L.Γ.πCore (some x) ≫ coreMap (eqToHom (L.Γ_some x)) := by
  rw [← M.via_ret x, M.incl_ret_assoc]

@[reassoc] lemma proj_col (x : L.tail.ι) :
    (X.LA s).ιCore x.1 ≫ M.proj =
    coreMap (eqToHom (L.Y_some x).symm) ≫ L.Y.ιCore (some x) := by
  rw [← M.via_sec x]; simp

@[reassoc] lemma ret_tail (x : L.tail.ι) : (X.LA s).ιCore x.1 ≫ M.ret = 0 := by
  rw [← M.via_sec x]; simp

@[reassoc] lemma sec_head (x : L.head.ι) : M.sec ≫ (X.LA s).πCore x.1 = 0 := by
  rw [← M.via_ret x, M.sec_ret_assoc]; simp

lemma ret_some (x : L.head.ι) (y) :
    M.ret (some x) y = Mat.id (X.LA s) x.1 y ≫ eqToHom (L.Γ_some x).symm := by
  simpa using ent_congr (M.ret_row x) () y

lemma incl_some (x : L.head.ι) (y) :
    M.incl x.1 y = Mat.id L.Γ (some x) y ≫ eqToHom (L.Γ_some x) := by
  simpa using ent_congr (M.incl_row x) () y

lemma sec_some (x : L.tail.ι) (y) :
    M.sec y (some x) = eqToHom (L.Y_some x) ≫ Mat.id (X.LA s) y x.1 := by
  simpa using ent_congr (M.sec_col x) y ()

lemma proj_some (x : L.tail.ι) (y) :
    M.proj y x.1 = eqToHom (L.Y_some x).symm ≫ Mat.id L.Y y (some x) := by
  simpa using ent_congr (M.proj_col x) y ()

lemma incl_support {y x} (h : M.incl y x ≠ 0) :
    L.Γ.d x = (X.LA s).d y ∨ -L.H ≤ (X.LA s).d y := by
  rcases lt_or_ge ((X.LA s).d y) (-L.H) with hy|hy
  · left
    have : some ⟨y,hy⟩ = x := by
      by_contra e
      exact h ((M.incl_some ⟨y,hy⟩ x).trans (by simp [e]))
    subst x; rfl
  · exact Or.inr hy

lemma proj_support {y x} (h : M.proj y x ≠ 0) :
    (X.LA s).d x = L.Y.d y ∨ (X.LA s).d x < L.H := by
  rcases le_or_gt L.H ((X.LA s).d x) with hx|hx
  · left
    have : y = some ⟨x,hx⟩ := by
      by_contra e
      exact h ((M.proj_some ⟨x,hx⟩ y).trans (by simp [e]))
    subst y; rfl
  · exact Or.inr hx

lemma ret_support {y x} (h : M.ret y x ≠ 0) :
    (X.LA s).d x = L.Γ.d y ∨ (X.LA s).d x < L.H ∧ y = none := by
  cases y with
  | none =>
      right
      refine ⟨lt_of_not_ge fun e => h ?_,rfl⟩
      simpa using ent_congr (M.ret_tail ⟨x,e⟩) none ()
  | some y =>
      left
      have : y.1 = x := by
        by_contra e
        exact h ((M.ret_some y x).trans (by simp [e]))
      subst x; rfl

lemma sec_support {y x} (h : M.sec y x ≠ 0) :
    L.Y.d x = (X.LA s).d y ∨ -L.H ≤ (X.LA s).d y ∧ x = none := by
  cases x with
  | none =>
      right
      refine ⟨le_of_not_gt fun e => h ?_,rfl⟩
      simpa using ent_congr (M.sec_head ⟨y,e⟩) () none
  | some x =>
      left
      have : y = x.1 := by
        by_contra e
        exact h ((M.sec_some x y).trans (by simp [e]))
      subst y; rfl

lemma incl_drop : M.incl.Drop L.H := by
  intro y x e; norm_cast
  have := L.pos
  have := L.Γ_nonpos x
  rcases M.incl_support e with h|h <;> omega

lemma proj_drop : M.proj.Drop L.H := by
  intro y x e; norm_cast
  have := L.pos
  have := L.Y_nonneg y
  rcases M.proj_support e with h|h <;> omega

lemma ret_drop : M.ret.Drop L.H := by
  intro y x e; norm_cast
  rcases M.ret_support e with h|⟨h,rfl⟩
  · rw [h,sub_self]; exact L.pos.le
  · simpa using h.le

lemma sec_drop : M.sec.Drop L.H := by
  intro y x e; norm_cast
  rcases M.sec_support e with h|⟨h,rfl⟩
  · rw [h,sub_self]; exact L.pos.le
  · simpa using neg_le.mp h

lemma incl_allows {k : ℤ} (h : k ≤ -L.H) : M.incl.Allows k k := by
  intro y x e hx
  exact (M.incl_support e).elim (fun a => hx.trans_eq a) (le_trans h)

lemma proj_allows {k : ℤ} (h : L.H ≤ k) : M.proj.Allows k k := by
  intro y x e hx
  exact (M.proj_support e).elim (fun a => hx.trans_eq a) (fun a => (a.not_ge (h.trans hx)).elim)

lemma ret_allows {k : ℤ} (h : k ≤ 0) : M.ret.Allows k k := by
  intro y x e hx
  rcases M.ret_support e with a|⟨_,rfl⟩
  · exact hx.trans_eq a
  · exact h

lemma sec_allows {k : ℤ} (h : 0 < k) : M.sec.Allows k k := by
  intro y x e hx
  rcases M.sec_support e with a|⟨_,rfl⟩
  · exact hx.trans_eq a
  · exact (h.not_ge hx).elim

end Content

namespace Model
variable (M : Model c s a)

/-- Section column in Γ. -/
def embed (hb : X.High b) (_h : Covers s a b) : core (X.E b) ⟶ M.Γ :=
  c.expandAll s hb ≫ M.ret

variable (hb : X.High b) (h : Covers s a b)

@[reassoc (attr := simp)] lemma embed_incl :
    M.embed hb h ≫ M.incl = c.expandAll s hb := by
  rw [embed,Category.assoc,M.factor_incl _ (M.expand_proj hb h)]

instance : Mono (M.embed hb h) :=
  letI : Mono (M.embed hb h ≫ M.incl) := by
    rw [embed_incl]; exact c.mono_expandAll M.nonempty hb
  mono_of_mono _ M.incl

lemma embed_allows {k : ℤ} (hk : k ≤ 0) (e : ∀ v ∈ s, (k:ℝ) ≤ -b v) :
    (M.embed hb h).Allows 0 k :=
  (c.expandAll_allows s hb e).comp (M.ret_allows hk)

@[reassoc (attr := simp)]
lemma inc_embed {b'} (g : b ≤ b') (h' : Covers s a b') :
    coreMap (X.inc hb g) ≫ M.embed (hb.mono g) h' =
    M.embed hb (h'.trans (.of_le g)) := by
  simp [embed]

@[reassoc (attr := simp)]
lemma gen_embed (i) :
    coreMap (M.gen i) ≫ M.embed (M.genHigh i) (M.genCovers i) =
    M.Γ.ιCore i := by
  rw [← cancel_mono M.incl, Category.assoc,embed_incl,M.gen_expand]

lemma embed_ext {D : DSeq C} {f g : M.Γ ⟶ D}
    (e : ∀ {b} hb (h : Covers s a b), M.embed hb h ≫ f = M.embed hb h ≫ g) :
    f = g :=
  ιCore_ext fun i => by
    rw [← M.gen_embed i,Category.assoc,e,Category.assoc]

end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
