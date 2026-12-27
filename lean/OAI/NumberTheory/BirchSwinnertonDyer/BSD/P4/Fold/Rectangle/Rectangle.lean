module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Folds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FoldSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Algebra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Constant


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3.Vol BSD.P3.Dyad

namespace BSD.P4.Fold.Rectangle

section Formal
variable {C : Type*} [Category C] [Preadditive C] {X Y : C}
  (b : BinSum X Y) (S : End X) (T : End Y) (f : X ⟶ Y) (L : ℕ → (Y ⟶ X))

def H : Series Y X
  | 0 => 0
  | n+1 => L n

def Q : Series X X := 𝟙 _ - Formal.monomial 1 S

def G : Series X X := fun n => S ^ n

def mat (a : Series X X) (c : Series Y X) (d : Series X Y) (e : Series Y Y) :
    Series b.pt b.pt :=
  let B := b.image (Formal.embed C)
  B.mat B a c d e

def forward : Series b.pt b.pt :=
  mat b (Q S) (-(H L ≫ Q S)) (Formal.const f) (G T - H L ≫ Formal.const f)

def back : Series b.pt b.pt :=
  mat b (G S - Formal.const f ≫ H L) (Q T ≫ H L) (-Formal.const f) (Q T)

theorem mat_comp
    (a a' : Series X X) (c c' : Series Y X) (d d' : Series X Y) (e e' : Series Y Y) :
    mat b a c d e ≫ mat b a' c' d' e' =
      mat b (a ≫ a' + d ≫ c') (c ≫ a' + e ≫ c')
        (a ≫ d' + d ≫ e') (c ≫ d' + e ≫ e') :=
  BinSum.mat_mat ..

theorem mat_id : mat b (𝟙 _) 0 0 (𝟙 _) = 𝟙 _ :=
  BinSum.mat_id ..

theorem mat_apply
    (a : Series X X) (c : Series Y X) (d : Series X Y) (e : Series Y Y) (n : ℕ) :
    mat b a c d e n = b.mat b (a n) (c n) (d n) (e n) := by
  simp [mat,BinSum.mat,BinSum.desc,BinSum.lift,
    BinSum.image, Formal.embed, Formal.comp_const_apply, Formal.const_comp_apply]

theorem Q_G : Q S ≫ G S = 𝟙 _ := by
  apply Formal.ext
  rintro (_|n) <;> simp [Q,G, Formal.monomial_comp_apply,
    Formal.id_apply, pow_succ, End.mul_def]

theorem G_Q : G S ≫ Q S = 𝟙 _ := by
  apply Formal.ext
  rintro (_|n) <;> simp [Q,G, Formal.comp_monomial_apply,
    Formal.id_apply, pow_succ', End.mul_def]

theorem Q_inter (h : S ≫ f = f ≫ T) :
    Q S ≫ Formal.const f = Formal.const f ≫ Q T := by
  apply Formal.ext
  intro n
  rw [Formal.comp_const_apply,Formal.const_comp_apply]
  simp [Q,Formal.id_apply,Formal.monomial_apply]
  split_ifs <;> simp [h]

theorem G_inter (h : S ≫ f = f ≫ T) :
    G S ≫ Formal.const f = Formal.const f ≫ G T := by
  rw [← Category.comp_id (G S ≫ _), ← Q_G T, Category.assoc,
    ← Category.assoc (Formal.const f), ← Q_inter S T f h, Category.assoc (Q S),
    ← Category.assoc, G_Q, Category.id_comp]

theorem forward_factor :
    forward b S T f L =
      mat b (𝟙 _) (-H L) 0 (𝟙 _) ≫ mat b (Q S) 0 (Formal.const f) (G T) := by
  simp [forward,mat_comp,sub_eq_neg_add]

theorem back_factor :
    back b S T f L =
      mat b (G S) 0 (-Formal.const f) (Q T) ≫ mat b (𝟙 _) (H L) 0 (𝟙 _) := by
  simp [back,mat_comp,sub_eq_add_neg]

theorem forward_back (h : S ≫ f = f ≫ T) :
    forward b S T f L ≫ back b S T f L = 𝟙 _ := by
  rw [forward_factor,back_factor,Category.assoc, ← Category.assoc _ _ (mat _ _ (H L) _ _),
    mat_comp]
  simp [Q_G,G_Q,Q_inter S T f h,mat_id,mat_comp]

theorem back_forward (h : S ≫ f = f ≫ T) :
    back b S T f L ≫ forward b S T f L = 𝟙 _ := by
  rw [back_factor,forward_factor,Category.assoc, ← Category.assoc (mat _ _ (H L) _ _),
    mat_comp]
  simp [Q_G,G_Q,G_inter S T f h,mat_id,mat_comp]

def errX (n : ℕ) : X ⟶ X := (S^(n+1)).asHom - f ≫ L n
def errY (n : ℕ) : Y ⟶ Y := (T^(n+1)).asHom - L n ≫ f
def errBack (n : ℕ) : Y ⟶ X := L (n+1) - T ≫ L n
def errFor (n : ℕ) : Y ⟶ X := L (n+1) - L n ≫ S

theorem forward_zero :
    forward b S T f L 0 = b.mat b (𝟙 _) 0 f (𝟙 _) := by
  simp [forward,mat_apply, Q,G, Formal.id_apply, Formal.monomial_apply,
    Formal.comp_monomial_apply, Formal.comp_const_apply,H]

theorem forward_one :
    forward b S T f L 1 = b.mat b (-S.asHom) (-L 0) 0 (errY T f L 0) := by
  simp [forward,mat_apply,Q,G,Formal.id_apply,
    Formal.comp_monomial_apply, Formal.comp_const_apply,H,errY]

theorem forward_tail (n : ℕ) :
    forward b S T f L (n+2) = b.mat b 0 (-errFor S L n) 0 (errY T f L (n+1)) := by
  simp [forward,mat_apply, Q,G, Formal.id_apply, Formal.monomial_apply,
    Formal.comp_monomial_apply, Formal.comp_const_apply,H,errY,errFor]

theorem back_zero :
    back b S T f L 0 = b.mat b (𝟙 _) 0 (-f) (𝟙 _) := by
  simp [back,mat_apply,Q,G,Formal.id_apply,Formal.monomial_apply,
    Formal.monomial_comp_apply,Formal.const_comp_apply,H]

theorem back_one :
    back b S T f L 1 = b.mat b (errX S f L 0) (L 0) 0 (-T.asHom) := by
  simp [back,mat_apply,Q,G,Formal.id_apply,
    Formal.monomial_comp_apply,Formal.const_comp_apply,H,errX]

theorem back_tail (n : ℕ) :
    back b S T f L (n+2) = b.mat b (errX S f L (n+1)) (errBack T L n) 0 0 := by
  simp [back,mat_apply,Q,G,Formal.id_apply,Formal.monomial_apply,
    Formal.monomial_comp_apply,Formal.const_comp_apply,H,errX,errBack]

end Formal

variable {P : Probe} [P.Saturated] {X Y : Ban ℂ P}

abbrev One (E : RankDeck Y) (f : X ⟶ Y) :=
  Strong (fun _ => 0) (fun _ => 0) (fun _ => E) (fun _ : Unit => f)

abbrev Gaussian (E : RankDeck Y) (F : ℕ → (X ⟶ Y)) :=
  Strong (fun _ => 0) (fun n : ℕ => -2 * ((n:ℝ)+2)^2) (fun _ => E) F

/-- Estimates on one parity. -/
structure Good (D : RankDeck X) (E : RankDeck Y)
    (S : End X) (T : End Y) (f : X ⟶ Y) (L : ℕ → (Y ⟶ X)) : Prop where
  move : S ≫ f = f ≫ T
  s : One D S
  t : One E T
  compare : One E f
  return0 : One D (L 0)
  pre : Gaussian D (errX S f L)
  post : Gaussian E (errY T f L)
  nextPre : Gaussian D (errBack T L)
  nextPost : Gaussian D (errFor S L)

variable {D : RankDeck X} {E : RankDeck Y}

theorem Gaussian.one {F : ℕ → (X ⟶ Y)} (h : Gaussian E F) (n : ℕ) : One E (F n) :=
  (h.reindex (fun _ => n)).of_le (fun _ => by nlinarith [sq_nonneg ((n:ℝ)+2)])

theorem Gaussian.succ {F : ℕ → (X ⟶ Y)} (h : Gaussian E F) :
    Gaussian E (fun n => F (n+1)) :=
  (h.reindex Nat.succ).of_le (fun n => by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])

local notation "B" => Ban.bin X Y

private theorem prepend {F : ℕ → (X ⟶ Y)} {w : ℕ → ℝ}
    (h0 : One E (F 0))
    (h : Strong (fun _ => 0) (fun n => w (n+1)) (fun _ => E) (fun n => F (n+1))) :
    Strong (fun _ => 0) w (fun _ => E) F := by
  apply Strong.cases (fun n => n = 0)
  · refine ((h0.reindex fun _ => ()).congr ?_).of_le_add
      (Bound.Poly.const _ (-w 0)) ?_
    · rintro ⟨_,rfl⟩; rfl
    · rintro ⟨_,rfl⟩; simp
  · refine ((h.reindex fun n => n.val-1).congr ?_).of_le ?_
    · intro n; rw [show n.val-1+1 = n.val by have := n.property; omega]
    · intro n; rw [show n.val-1+1 = n.val by have := n.property; omega]

theorem strongSquare_of_tail (F : Series X X)
    (h0 : One D (F 0 - 𝟙 _)) (h1 : One D (F 1))
    (h2 : Gaussian D (fun n => F (n+2))) :
    StrongSquare D (F - 𝟙 _) := by
  refine Strong.mono ?_ (.const _ 0)
  refine prepend h0 ?_
  simp only [Formal.sub_apply,Formal.id_apply,Nat.succ_ne_zero,↓reduceIte,sub_zero]
  refine prepend h1 ?_
  exact h2.of_le fun n => by push_cast; apply le_of_eq; ring

namespace Good

variable {S : End X} {T : End Y} {f : X ⟶ Y} {L : ℕ → (Y ⟶ X)}
  (h : Good D E S T f L)
include h

theorem forward_strong : StrongSquare (D.bin E) (forward B S T f L - 𝟙 _) := by
  apply strongSquare_of_tail
  · rw [forward_zero,← (B).mat_id, ← BinSum.mat_sub, sub_self, sub_self, sub_self, sub_zero]
    exact Strong.mat (.zero h.s.light) (.zero h.s.light) h.compare (.zero h.t.light)
  · rw [forward_one]
    exact Strong.mat h.s.neg h.return0.neg (.zero h.t.light) (h.post.one 0)
  · simp_rw [forward_tail]
    exact Strong.mat (.zero h.pre.light) h.nextPost.neg (.zero h.post.light) h.post.succ

theorem back_strong : StrongSquare (D.bin E) (back B S T f L - 𝟙 _) := by
  apply strongSquare_of_tail
  · rw [back_zero,← (B).mat_id, ← BinSum.mat_sub, sub_self, sub_self, sub_self, sub_zero]
    exact Strong.mat (.zero h.s.light) (.zero h.s.light) h.compare.neg (.zero h.t.light)
  · rw [back_one]
    exact Strong.mat (h.pre.one 0) h.return0 (.zero h.t.light) h.t.neg
  · simp_rw [back_tail]
    exact Strong.mat h.pre.succ h.nextPre (.zero h.post.light) (.zero h.post.light)

end Good

theorem entire_of_deviation {F : Series X X} (h : StrongSquare D (F - 𝟙 _)) :
    IsEntire F := by
  simpa using h.isEntire.add (IsEntire.id X)

theorem eval_const_L {F G : Series X X} (h : StrongSquare D (F - 𝟙 _))
    (h' : StrongSquare D (G - 𝟙 _)) (hfg : F ≫ G = 𝟙 _) (hgf : G ≫ F = 𝟙 _) (z : ℂ) :
    IsIso (Formal.eval F z) ∧ Fast (Formal.eval F z - 𝟙 _) ∧
    L (Formal.eval F z) = L (F 0) := by
  let f : Entire.of X ⟶ Entire.of X := ⟨F,entire_of_deviation h⟩
  let g : Entire.of X ⟶ Entire.of X := ⟨G,entire_of_deviation h'⟩
  have hfg : f ≫ g = 𝟙 _ := Entire.ext hfg
  have : IsIso f := ⟨g,hfg,Entire.ext hgf⟩
  have hs : Strong (fun z : ℂ => Bound.ell ‖z‖) (fun _ => 0) (fun _ => D)
      (fun z => (Entire.eval z).map f - 𝟙 _) := by
    refine h.eval.congr fun z => ?_
    rw [← (Entire.eval z).map_id, ← CategoryTheory.Functor.map_sub]
    rfl
  refine ⟨inferInstanceAs (IsIso ((Entire.eval z).map f)), hs.fast z, ?_⟩
  rw [← Formal.eval_zero (𝕜 := ℂ) F]
  refine P3.Det.L_const (f := f) h.strongEntire.nSeries ?_ ?_ hs.fast z 0
  · rw [IsIso.inv_eq_of_hom_inv_id hfg]
    exact h'.strongEntire.nSeries
  · simpa [abs_of_nonneg (Bound.ell_nonneg _)] using hs.soft.bound

private theorem hasSum_one {F : Series X X} (h : IsEntire F) :
    HasSum (fun n => F n) (Formal.eval F (1:ℂ)) := by
  simpa using h.hasSum_eval (1:ℂ)

private theorem two {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] {f : ℕ → M} {x : M} (h : HasSum f x)
    (ht : ∀ n, f (n+2) = 0) : x = f 0 + f 1 := by
  apply h.unique
  have htail : HasSum (fun n => f (n+2)) 0 := by simp [ht]
  simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff 2).mp htail

namespace Good

variable {S : End X} {T : End Y} {f : X ⟶ Y} {L : ℕ → (Y ⟶ X)}
  (h : Good D E S T f L)
include h

theorem left :
    (B).inl ≫ Formal.eval (forward B S T f L) (1:ℂ) =
      (B).lift (𝟙 _ - S.asHom) f := by
  rw [two ((hasSum_one (entire_of_deviation h.forward_strong)).pre (B).inl)]
  · rw [forward_zero,forward_one]
    rw [BinSum.inl_mat,BinSum.inl_mat, ← BinSum.lift_add, add_zero, sub_eq_add_neg]
  · intro n
    rw [forward_tail]
    simp

theorem right :
    Formal.eval (back B S T f L) (1:ℂ) ≫ (B).snd =
      (B).desc (-f) (𝟙 _ - T.asHom) := by
  rw [two ((hasSum_one (entire_of_deviation h.back_strong)).post (B).snd)]
  · rw [back_zero,back_one]
    rw [BinSum.mat_snd,BinSum.mat_snd, ← BinSum.desc_add, add_zero, sub_eq_add_neg]
  · intro n
    rw [back_tail]
    simp

/-- Evaluation packet for dyadic rectangle comparison. -/
theorem packet :
    ∃ d : (B).pt ⟶ (B).pt, IsIso d ∧ Fast (d - 𝟙 _) ∧ P3.Dyad.L d = 0 ∧
      (B).inl ≫ d = (B).lift (𝟙 _ - S.asHom) f ∧
      d ≫ (B).desc (-f) (𝟙 _ - T.asHom) = (B).snd := by
  have fb := forward_back B S T f L h.move
  have cp := eval_const_L h.forward_strong h.back_strong fb (back_forward B S T f L h.move)
  refine ⟨_, (cp 1).1, (cp 1).2.1, (cp 1).2.2.trans ?_, h.left, ?_⟩
  · apply L_sq
    · simpa only [Formal.eval_zero] using (cp 0).2.1
    · rw [forward_zero, ← (B).mat_id, ← BinSum.mat_sub,BinSum.mat_mat]
      simp
  · rw [← h.right, ← Category.assoc, ← (entire_of_deviation h.forward_strong).eval_comp
      (entire_of_deviation h.back_strong), fb]
    rw [← Formal.const_id, Formal.eval_const, Category.id_comp]

end Good
end BSD.P4.Fold.Rectangle

end OAI.NumberTheory.BirchSwinnertonDyer
