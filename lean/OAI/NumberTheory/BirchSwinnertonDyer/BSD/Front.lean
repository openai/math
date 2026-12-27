module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.LASplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Prefix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

-- Uniform assumptions in a family of results (even for simple helpers).

namespace BSD.Depth.DSeq.Hom

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C] {X Y : DSeq C} in
/-- Strict at both ends with head threshold `d`.
The threshold composes with max, not additively. -/
structure Fringe (f : X ⟶ Y) (d : ℤ) : Prop where
  low : ∀ ⦃k⦄, k ≤ -d → f.Allows k k
  high : ∀ ⦃k⦄, d ≤ k → f.Allows k k

theorem Drop.fringe [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : DSeq C} {f : X ⟶ Y} {d : ℤ}
    (h : f.Drop 0) : f.Fringe d :=
  ⟨fun _ _ => h.allows (by simp),fun _ _ => h.allows (by simp)⟩

namespace Fringe

theorem mono [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : DSeq C} {f : X ⟶ Y} {d e : ℤ}
    (h : f.Fringe d) (i : d ≤ e) : f.Fringe e :=
  ⟨fun _ k => h.low (k.trans (neg_le_neg i)), fun _ k => h.high (i.trans k)⟩

theorem support [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : DSeq C} {f : X ⟶ Y} {d : ℤ}
    (h : f.Fringe d) {y x} (p : f y x ≠ 0) :
    X.d x ≤ Y.d y ∨ X.d x < d ∧ -d ≤ Y.d y := by
  rcases le_or_gt (X.d x) (-d) with a|a
  · exact Or.inl (h.low a p le_rfl)
  rcases le_or_gt d (X.d x) with b|b
  · exact Or.inl (h.high b p le_rfl)
  exact Or.inr ⟨b,h.low le_rfl p a.le⟩

theorem of_support [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : DSeq C} {f : X ⟶ Y} {d : ℤ}
    (h : ∀ y x, f y x ≠ 0 → (X.d x ≤ Y.d y ∨ X.d x < d ∧ -d ≤ Y.d y)) :
    f.Fringe d := by
  constructor <;> intro k hk y x p hx <;> rcases h y x p with a|⟨a,b⟩ <;> omega

end Fringe
end BSD.Depth.DSeq.Hom

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C] {V : Type}

namespace BSD.Depth.DSeq.Hom

variable {X Y Z : DSeq C} {f f' : X ⟶ Y} {g : Y ⟶ Z} {d e : ℤ}

namespace Fringe

theorem id : Fringe (𝟙 X) d := Drop.id.fringe
theorem zero : Fringe (0 : X ⟶ Y) d := Drop.zero.fringe

theorem comp (h : f.Fringe d) (p : g.Fringe d) : Fringe (f ≫ g) d :=
  ⟨fun _ k => (h.low k).comp (p.low k), fun _ k => (h.high k).comp (p.high k)⟩

theorem add (h : f.Fringe d) (p : f'.Fringe d) : Fringe (f + f') d :=
  ⟨fun _ k => (h.low k).add (p.low k), fun _ k => (h.high k).add (p.high k)⟩

theorem neg (h : f.Fringe d) : Fringe (-f) d :=
  ⟨fun _ k => (h.low k).neg, fun _ k => (h.high k).neg⟩

theorem sub (h : f.Fringe d) (p : f'.Fringe d) : Fringe (f - f') d := by
  rw [sub_eq_add_neg]; exact h.add p.neg

theorem sum {I : Type*} (s : Finset I) {F : I → (X ⟶ Y)}
    (h : ∀ i ∈ s, (F i).Fringe d) :
    Fringe (∑ i ∈ s, F i) d :=
  ⟨fun _ k => .sum s fun i p => (h i p).low k,
   fun _ k => .sum s fun i p => (h i p).high k⟩

theorem drop (h : f.Fringe d) : f.Drop (2 * |(d:ℝ)|) := by
  intro y x p; norm_cast
  have := abs_nonneg d; have := le_abs_self d
  rcases h.support p with a|⟨a,b⟩ <;> omega

theorem σdesc {I : Type} [Finite I] {W : I → DSeq C} {i : ∀ j, W j ⟶ X}
    (h : ∀ j, (i j).Fringe d) :
    Fringe (σdesc i) d :=
  ⟨fun _ k => .σdesc fun j => (h j).low k,fun _ k => .σdesc fun j => (h j).high k⟩

theorem σlift {I : Type} [Finite I] {W : I → DSeq C} {i : ∀ j, X ⟶ W j}
    (h : ∀ j, (i j).Fringe d) :
    Fringe (σlift i) d :=
  ⟨fun _ k => .σlift fun j => (h j).low k,fun _ k => .σlift fun j => (h j).high k⟩

theorem sigmaMap {I : Type} [Finite I] {W W' : I → DSeq C} {i : ∀ j, W j ⟶ W' j}
    (h : ∀ j, (i j).Fringe d) :
    Fringe (sigmaMap i) d :=
  ⟨fun _ k => .sigmaMap fun j => (h j).low k,fun _ k => .sigmaMap fun j => (h j).high k⟩

end Fringe
end BSD.Depth.DSeq.Hom

namespace BSD.P4.Laurent
open Wide

variable {X X' : Wide V C} {s : Finset V} {a b : Pole V} {c : X.Coords}

namespace Content
variable {L : Layout X s a} (M : Content c L)

theorem incl_fringe : M.incl.Fringe L.H :=
  ⟨fun _ => M.incl_allows,fun _ k _ x _ h =>
    (L.pos.not_ge (k.trans (h.trans (L.Γ_nonpos x)))).elim⟩

theorem proj_fringe : M.proj.Fringe L.H :=
  ⟨fun _ k y _ _ _ => (k.trans (neg_nonpos.mpr L.pos.le)).trans (L.Y_nonneg y),
   fun _ => M.proj_allows⟩

theorem ret_fringe : M.ret.Fringe L.H :=
  .of_support fun _ _ p => (M.ret_support p).imp Eq.le (by
    rintro ⟨a,rfl⟩; exact ⟨a,neg_nonpos.mpr L.pos.le⟩)

theorem sec_fringe : M.sec.Fringe L.H :=
  .of_support fun _ _ p => (M.sec_support p).imp Eq.le (by
    rintro ⟨a,rfl⟩; exact ⟨L.pos,a⟩)

end Content

namespace Model
variable (M : Model c s a)

/-- Obtaining Fringe from below only, for arrows out of Γ. -/
theorem fringe_Γ {D : DSeq C} {f : M.Γ ⟶ D} {d : ℤ} (hd : 0 < d)
    (h : ∀ k ≤ -d, f.Allows k k) :
    f.Fringe d :=
  ⟨h,fun _ r _ x _ p => (hd.not_ge (r.trans (p.trans (M.Γ_nonpos x)))).elim⟩

/-- Obtaining Fringe from above only, for arrows into Y. -/
theorem fringe_Y {D : DSeq C} {f : D ⟶ M.Y} {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ k, d ≤ k → f.Allows k k) :
    f.Fringe d :=
  ⟨fun _ p y _ _ _ => p.trans ((neg_nonpos.mpr hd).trans (M.Y_nonneg y)),h⟩

theorem exp_fringe_mem {v : V} (e : v ∈ s) : (M.exp v).Fringe M.H := by
  change (M.exp (⟨v,e⟩ : s)).Fringe _
  rw [← M.incl_σπ]
  exact M.incl_fringe.comp (σπ_drop ..).fringe

theorem exp_fringe_notMem {v : V} (e : v ∉ s) {d : ℤ} (hd : 0 < d)
    (h : a v ≤ d) : (M.exp v).Fringe d :=
  M.fringe_Γ hd fun _ k => M.exp_allows e
    ((Int.cast_le.mpr k).trans (by simpa using neg_le_neg h)) _

theorem embed_fringe (hb : X.High b) (i : Covers s a b) {d : ℤ} (hd : 0 < d)
    (h : ∀ v ∈ s, b v ≤ d) :
    (M.embed hb i).Fringe d :=
  .of_support fun _ _ p => Or.inr ⟨hd,M.embed_allows hb i (neg_nonpos.mpr hd.le)
    (fun v hv => by simpa using neg_le_neg (h v hv)) p le_rfl⟩

theorem full_fringe {d : ℤ} (hd : M.H ≤ d) : (M.full hd).Fringe d :=
  M.embed_fringe _ _ (M.pos.trans_le hd) (fun _ e => (fill_mem _ _ _ e).le)

variable {c' : X'.Coords} (N : Model c' s b) {f : X ⟶ X'}

theorem actΓ_fringe (hf : f.Fits 1) : (M.actΓ N f).Fringe M.H :=
  M.fringe_Γ M.pos fun _ k => M.actΓ_allows N k (k.trans (neg_nonpos.mpr M.pos.le))
    (fun v _ => (hf v).refl _)

theorem actY_fringe (hf : f.Fits 1) : (M.actY N f).Fringe N.H :=
  N.fringe_Y N.pos.le fun _ k => M.actY_allows N (N.pos.trans_le k) k
    (fun v _ => (hf v).refl _)

end Model
end BSD.P4.Laurent

/-! ## Triangular lifting and splitting in the literal category -/

namespace BSD.P4.Wide
open Splitting

structure Triple (C : Type u₀) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] where
  A : DSeq C
  B : DSeq C
  D : DSeq C
  i : A ⟶ B
  p : B ⟶ D
  split : Splitting i p

namespace Triple

structure Step (R S : Triple C) where
  a : R.A ⟶ S.A
  b : R.B ⟶ S.B
  d : R.D ⟶ S.D
  i : R.i ≫ b = a ≫ S.i
  p : R.p ≫ d = b ≫ S.p

namespace Step
section
variable {R S T : Triple C} (f : Step R S) (g : Step S T)

def epic (A : SplitEpi g.a) (D : SplitEpi g.d) : SplitEpi g.b :=
  (aligned₂ S.split T.split A g.i g.p).middleEpic A D

lemma epic_p (A : SplitEpi g.a) (D : SplitEpi g.d) :
    (g.epic A D).section_ ≫ S.p = T.p ≫ D.section_ :=
  (aligned₂ S.split T.split A g.i g.p).middleEpic_p A D

variable (z : f.b ≫ g.b = 0) (A : Splitting f.a g.a) (D : Splitting f.d g.d)

def ses : Splitting f.b g.b :=
  (aligned₁ R.split S.split T.split A z f.i g.i f.p).middle
    (aligned₂ S.split T.split A.right g.i g.p) A D

lemma ses_s :
    (f.ses g z A D).s = (g.epic A.right D.right).section_ := rfl

lemma ses_s_p :
    (f.ses g z A D).s ≫ S.p = T.p ≫ D.s := g.epic_p A.right D.right

lemma ses_r_p :
    (f.ses g z A D).r ≫ R.p = S.p ≫ D.r :=
  (aligned₁ R.split S.split T.split A z f.i g.i f.p).middle_r_p
    (aligned₂ S.split T.split A.right g.i g.p) A D

end

variable {I : Type} {R S T : I → Triple C}

structure Tame (P : TameSys C) (u : I → ℝ) (f : ∀ i, Step (R i) (S i)) : Prop where
  src : Splitting.LiteralTame P u (fun i => (R i).split)
  tgt : Splitting.LiteralTame P u (fun i => (S i).split)
  a : DSeq.Tame P u (fun i => (f i).a)
  b : DSeq.Tame P u (fun i => (f i).b)

namespace Tame

variable {P : TameSys C} [P.Law] {u : I → ℝ} {f : ∀ i, Step (R i) (S i)} {g : ∀ i, Step (S i) (T i)}

section
variable (hg : Tame P u g)
  {A : ∀ i, SplitEpi (g i).a} {D : ∀ i, SplitEpi (g i).d}
  (hA : DSeq.Tame P u (fun i => (A i).section_))
  (hD : DSeq.Tame P u (fun i => (D i).section_))
include hg hA

lemma align : Splitting.HasLiteral P u
    (fun i => align₂ (S i).split (T i).split (A i) (g i).i) :=
  have r := hg.src.r.add (((hg.b.comp hg.tgt.r).sub (hg.src.r.comp hg.a)).comp hA)
  ⟨r, hg.src.s.sub (hg.src.s.comp (r.comp hg.src.incl))⟩

include hD in
lemma epic : DSeq.Tame P u (fun i => ((g i).epic (A i) (D i)).section_) :=
  (hg.tgt.r.comp (hA.comp hg.src.incl)).add
    (hg.tgt.proj.comp (hD.comp (hg.align hA).s))

end

lemma ses (hf : Tame P u f) (hg : Tame P u g) (z : ∀ i, (f i).b ≫ (g i).b = 0)
    {A : ∀ i, Splitting (f i).a (g i).a} {D : ∀ i, Splitting (f i).d (g i).d}
    (hA : Splitting.HasLiteral P u A) (hD : Splitting.HasLiteral P u D) :
    Splitting.HasLiteral P u (fun i => (f i).ses (g i) (z i) (A i) (D i)) := by
  have y := hg.align (A:=fun i => (A i).right) hA.s
  have r := hf.b.comp (hf.tgt.r.comp hA.r)
  have s := hf.src.s.sub (hf.src.s.comp (r.comp hf.src.incl))
  exact ⟨(y.r.comp (hA.r.comp hf.src.incl)).add (hf.tgt.proj.comp (hD.r.comp s)),
    hg.epic (A:=fun i => (A i).right) (D:=fun i => (D i).right) hA.s hD.s⟩

end Tame
end Step
end Triple
end BSD.P4.Wide

/-! ## Restricting splittings to prefixes -/

namespace BSD.Depth.DSeq
open P4.Wide

def Hom.front {A B : DSeq C} (f : A ⟶ B) (k : ℤ) : A.head k ⟶ B.head k :=
  A.incl _ ≫ f ≫ B.proj _

variable {A B D : DSeq C} {f : A ⟶ B} {g : B ⟶ D}

lemma Hom.Drop.front (hf : f.Drop 0) (k : ℤ) : (f.front k).Drop 0 := by
  simpa only [Hom.front,add_zero] using (incl_drop A (A.lt k)).comp
    (hf.comp (proj_drop B (B.lt k)))

@[reassoc]
lemma Hom.Drop.proj_front (hf : f.Drop 0) (k : ℤ) :
    A.proj _ ≫ f.front k = f ≫ B.proj _ := by
  rw [Hom.front, proj_incl_assoc, (hf.allows (k:=k) (l:=k) (by simp)).head]

def frontEpic (k : ℤ) (G : SplitEpi g) (hg : g.Drop 0) : SplitEpi (g.front k) where
  section_ := G.section_.front k
  id := by
    rw [Hom.front,Category.assoc,Category.assoc,hg.proj_front,G.id_assoc,incl_proj]

def frontSES (k : ℤ) (H : Splitting f g) (hf : f.Drop 0) (hg : g.Drop 0)
    (hr : H.r.Drop 0) (hs : H.s.Drop 0) : Splitting (f.front k) (g.front k) :=
  H.descend _ _ _ _ _ (hf.proj_front k) (hg.proj_front k) (hr.proj_front k) (hs.proj_front k)

lemma Tame.front {I : Type} {P : TameSys C} [P.Law] {u : I → ℝ}
    {A B : I → DSeq C} {f : ∀ i, A i ⟶ B i} (hf : Tame P u f) (k : I → ℤ) :
    Tame P u (fun i => (f i).front (k i)) :=
  (Tame.incl hf.source _).comp (hf.comp (Tame.proj hf.target _))

end BSD.Depth.DSeq

/-! ## The grid on Γ at a common pole -/

namespace BSD.P4.Laurent.Model
open Wide

section
variable {X Y : Wide V C} {c : X.Coords} {d : Y.Coords} {s : Finset V} {a : Pole V}
  (M : Model c s a) (N : Model d s a) (F : X.Frame) (G : Y.Frame) {k : ℤ}

lemma edgeWidth (hx : X.High (fill s a k)) :
    M.Edge (fill s a k) (fun _ => -k) where
  high := hx
  closed _ hv := fill_notMem _ _ _ hv
  edge _ := by simp

abbrev toLow (k : ℤ) : M.Γ ⟶ (X.LA s).head (-k) :=
  M.incl ≫ (X.LA s).proj _

abbrev frontTriple (hx : X.High (fill s a k)) : Triple C where
  A := core (X.E (fill s a k))
  B := M.Γ
  D := (X.LA s).head (-k)
  i := M.embed hx (covers_fill ..)
  p := M.toLow k
  split := M.frontSplit F (M.edgeWidth hx)

abbrev frontStep [Nontrivial V] (hx : X.High (fill s a k)) (hy : Y.High (fill s a k))
    {f : X ⟶ Y} (hf : f.Fits 1) : Triple.Step (M.frontTriple F hx) (N.frontTriple G hy) where
  a := coreMap (f.onE hx hy (hf.refl _))
  b := M.actΓ N f
  d := (f.LA c d s).front (-k)
  i := M.embed_actΓ N hx (covers_fill ..) hy (covers_fill ..) (hf.refl _)
  p := by
    change M.toLow k ≫ (f.LA c d s).front (-k) = M.actΓ N f ≫ N.toLow k
    rw [toLow,toLow,Category.assoc,hf.LA_drop.proj_front,M.actΓ_incl_assoc N ((hf.refl a).off _)]

lemma fringe_of_low (hk : M.H ≤ k)
    {f : M.Γ ⟶ N.Γ} {d : (X.LA s).head (-k) ⟶ (Y.LA s).head (-k)}
    (h : f ≫ N.toLow k = M.toLow k ≫ d) (hd : d.Drop 0) : f.Fringe k := by
  have hp := M.pos.trans_le hk
  refine M.fringe_Γ hp fun l hl => ?_
  have p : ((f ≫ N.incl) ≫ (Y.LA s).proj ((Y.LA s).lt (-k))).Allows l l := by
    rw [Category.assoc,← toLow,h]
    exact ((M.incl_allows (hl.trans (neg_le_neg hk))).comp
      ((proj_drop ..).allows (l:=l) (by simp))).comp (hd.allows (by simp))
  have i : (f ≫ N.incl).Allows l l := by
    intro y x h hx
    by_contra! a
    have : (Y.LA s).lt (-k) y := a.trans_le hl
    exact a.not_ge (@p ⟨y,this⟩ x (by rwa [comp_proj_apply]) hx)
  simpa using i.comp (N.ret_allows (hl.trans (neg_nonpos.mpr hp.le)))

end

lemma Tame.frontStep [Nontrivial V]
    {I : Type} {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
    {X Y : I → Wide V C} {c : ∀ i, (X i).Coords} {d : ∀ i, (Y i).Coords}
    {s : I → Finset V} {a : I → Pole V} {k : I → ℤ}
    {M : ∀ i, Model (c i) (s i) (a i)} {N : ∀ i, Model (d i) (s i) (a i)}
    {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {f : ∀ i, X i ⟶ Y i}
    (hM : Tame T h u M) (hN : Tame T h u N) (hF : Frame.Tame T h u F)
    (hG : Frame.Tame T h u G) (hf : MapTame T h u f)
    (mb : SmallPole h u (fun i => Laurent.fill (s i) (a i) (k i)))
    (hx : ∀ i, (X i).High (Laurent.fill (s i) (a i) (k i)))
    (hy : ∀ i, (Y i).High (Laurent.fill (s i) (a i) (k i)))
    (e : ∀ i, (f i).Fits 1) :
    Triple.Step.Tame T u (fun i => (M i).frontStep (N i) (F i) (G i) (hx i) (hy i) (e i)) :=
  ⟨hM.frontSplit hF mb _, hN.frontSplit hG mb _,
   .coreMap (hM.obj.here.E mb hx) (hN.obj.here.E mb hy)
      (hf.here.onE mb mb hx hy (fun i => (e i).refl _)),
   hM.actΓ hN hf (.one ..) e⟩

end BSD.P4.Laurent.Model

end OAI.NumberTheory.BirchSwinnertonDyer
