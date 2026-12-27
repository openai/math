module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Knife
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Step


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


open _root_.HomologicalComplex HomologicalComplex P3.Paired

/-- Finite geometric in 1 - p. -/
def geo {X : C} (p : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 0
  | k+1 => 𝟙 _ + (𝟙 _ - p) ≫ geo p k

lemma map_geo {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X : C} (p : X ⟶ X) (k) :
    F.map (geo p k) = geo (F.map p) k := by
  induction k <;> simp_all [geo]

section
variable (X : Pair C ℤ) (x : Sums X.R)

/-- Once the shift homotopy is inserted at the new lane, all its
iterations sum to a single geometric series on the incoming Echo.
-/
lemma shift_back (i) :
    (X.shiftHomotopy x).hom (i+1) i = πecho x i ≫ (x i).inr := by
  rw [X.shiftHomotopy_hom _ rfl]
  simp [Pair.backwardMap,backward,BinSum.mat,BinSum.lift,BinSum.desc,πecho]

@[reassoc]
lemma shift_echo (i) :
    (X.shiftMap x).f (i+1) ≫ πecho x i =
      πecho x i ≫ (𝟙 _ - X.blocks.p i) := by
  simp [Pair.shiftMap_f,stepX,StepBlocks.p,πecho,BinSum.desc]

lemma shift_shift (n) :
    X.shiftIter x (n+1) = X.shiftMap x ≫ X.shiftIter x n := by
  induction n with
  | zero => simp [Pair.shiftIter]
  | succ n ih => rw [X.shiftIter_succ,ih,assoc, ← X.shiftIter_succ,ih]

lemma shift_h_succ (n i j) :
    (X.shiftIterHomotopy x (n+1)).hom i j =
    (X.shiftHomotopy x).hom i j +
      (X.shiftMap x).f i ≫ (X.shiftIterHomotopy x n).hom i j := by
  induction n with
  | zero =>
    simp [Pair.shiftIterHomotopy_zero_hom,Pair.shiftIterHomotopy_succ_hom]
  | succ n ih =>
    rw [Pair.shiftIterHomotopy_succ_hom]
    conv_lhs => rw [ih]
    rw [Pair.shiftIterHomotopy_succ_hom,shift_shift,comp_f,assoc,comp_add,add_assoc]

lemma shift_geo (n i) :
    (X.shiftIterHomotopy x n).hom (i+1) i =
      πecho x i ≫ geo (X.blocks.p i) n ≫ (x i).inr := by
  induction n with
  | zero => simp [Pair.shiftIterHomotopy_zero_hom,geo]
  | succ n ih =>
    rw [shift_h_succ,shift_back,ih,shift_echo_assoc,geo,add_comp,comp_add,id_comp,assoc]

end

namespace Deck.Optic.Repair

variable {X : Pair C ℤ} {x : Sums X.R} {r : Radii} {K Cpt L : CochainComplex C ℤ}
  {D : Deck r (X.complex' x) K} {P : D.Optic Cpt} {H : Head C}
  (S : P.Repair L H)

/-- Route output. `k` is delay (one plus Spot tier).
The delayed evaluation agrees with shifted direct reading on the high
outputs, and exactly in degree one.
-/
structure Casting (k : ℕ) where
  slow : X.complex' x ⟶ S.cx
  w : ∀ i, (x i).pt ⟶ H.val i
  one : slow.f 1 = (X.shiftIter x k).f 1 ≫ S.tap w 1
  high i : slow.f i ≫ S.high i =
    (X.shiftIter x k).f i ≫ S.tap w i ≫ S.high i
  empty : IsZero (x 0).pt

namespace Casting

variable {S} {k} (U : S.Casting k)

def bypass : Back (X.complex' x) S.cx :=
  fun i => (X.shiftIterHomotopy x k).hom (i+1) i ≫ S.tap U.w i

/-- Horizontal residue map (F). -/
def map : X.complex' x ⟶ S.cx := U.bypass.edge + U.slow

lemma map_f (i) :
    U.map.f (i+1) =
      (X.complex' x).d (i+1) (i+1+1) ≫ U.bypass (i+1) +
      U.bypass i ≫ S.cx.d i (i+1) + U.slow.f (i+1) := by
  rw [map,add_f_apply,Back.edge_f]

lemma bypass_pad : U.bypass 0 = 0 := by
  rw [bypass,U.empty.eq_of_src (S.tap U.w 0) 0,comp_zero]

lemma formula (i) (W : C) (a : S.cx.X (i+1) ⟶ W)
    (hs : U.slow.f (i+1) ≫ a =
      (X.shiftIter x k).f (i+1) ≫ S.tap U.w (i+1) ≫ a)
    (hd : S.tap U.w i ≫ S.cx.d i (i+1) ≫ a =
      (X.complex' x).d i (i+1) ≫ S.tap U.w (i+1) ≫ a) :
    U.map.f (i+1) ≫ a = S.tap U.w (i+1) ≫ a := by
  have e := (X.shiftIterHomotopy x k).comm (i+1) =≫ S.tap U.w (i+1) ≫ a
  rw [id_f,id_comp,dNext_eq _ (i' := i+1+1) rfl,prevD_eq _ (j' := i) rfl] at e
  rw [map_f,add_comp,hs]
  simpa only [add_comp,bypass,assoc,hd] using! e.symm

lemma exact_one : U.map.f 1 = S.tap U.w 1 := by
  rw [← cancel_mono (𝟙 _)]
  exact U.formula 0 _ _ ((reassoc_of% U.one) _) (U.empty.eq_of_src ..)

@[reassoc] lemma exact_high (i) :
    U.map.f i ≫ S.high i = (D.s i).p ≫ (D.s i).tail r.a := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  rw [U.formula j _ _ (U.high _) (S.tap_diff_high ..), S.tap_high]


def close : Homotopy U.map U.slow :=
  (U.bypass.homotopy.add (Homotopy.refl _)).trans (Homotopy.ofEq (zero_add _))

lemma close_hom (i) : U.close.hom (i+1) i = U.bypass i := by
  simp [close, Back.homotopy_hom]

def read (i) : X.R i ⟶ S.cx.X i := (x i).inr ≫ S.tap U.w i

lemma bypass_geo (i) :
    U.bypass i = πecho x i ≫ geo (X.blocks.p i) k ≫ U.read i := by
  simp [bypass, read, shift_geo]

lemma new (i) :
    (x i).inr ≫ U.map.f i =
    (x i).inr ≫ U.slow.f i +
      X.blocks.p i ≫ geo (X.blocks.p i) k ≫ U.read i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  rw [map_f]
  simp [bypass_geo,Pair.complex'_d,X.blocks.inr_d_πecho_assoc,add_comm]

lemma old (i) :
    echo x i ≫ U.map.f (i+1) =
    echo x i ≫ U.slow.f (i+1) +
    X.blocks.a i ≫ geo (X.blocks.p (i+1)) k ≫ U.read (i+1) +
    geo (X.blocks.p i) k ≫ U.read i ≫ S.cx.d i (i+1) := by
  rw [map_f]
  simp only [bypass_geo, Pair.complex'_d, comp_add, assoc, echo_πecho_assoc,
    X.blocks.echo_d_πecho_assoc]
  rw [add_assoc (_ ≫ U.slow.f _)]
  exact add_comm ..

end Casting
end Deck.Optic.Repair

namespace Deck.Optic.Repair

variable {X : Pair C ℤ} {x : Sums X.R} {r : Radii} {K Cpt L : CochainComplex C ℤ}
  {D : Deck r (X.complex' x) K} {P : D.Optic Cpt}
  {R : Stack C} {S : P.Repair L R.head} {k} (U : S.Casting k) (T : D.Knife R)

namespace Casting

def low (i) : (x i).pt ⟶ (R.slot r.ell).term i := U.map.f i ≫ S.out T r.ell i

lemma low_new (i) :
    (x i).inr ≫ U.low T i =
    (x i).inr ≫ U.slow.f i ≫ S.out T r.ell i +
      X.blocks.p i ≫ geo (X.blocks.p i) k ≫ U.read i ≫ S.out T r.ell i := by
  rw [low,reassoc_of% U.new,add_comp]; simp

lemma low_old (i) :
    echo x i ≫ U.low T (i+1) =
    echo x i ≫ U.slow.f (i+1) ≫ S.out T r.ell (i+1) +
    X.blocks.a i ≫ geo (X.blocks.p (i+1)) k ≫ U.read (i+1) ≫ S.out T r.ell (i+1) +
    geo (X.blocks.p i) k ≫ U.read i ≫ S.out T r.ell i ≫ S.cut T r.ell i := by
  rw [low,reassoc_of% U.old,add_comp]
  simp [out_cut,cx_d]

lemma out {s} (hs : r.a ≤ s) (v i) :
    U.map.f i ≫ S.out T v i =
    (U.map.f i ≫ S.out T s i) ≫ R.slide s v i +
    (D.s i).p ≫ (D.s i).tail s ≫ T.view v i := by
  have ha : r.ν ≤ s := by radii r
  have h : U.map.f i ≫ S.toA i ≫ (D.s i).tail s = (D.s i).p ≫ (D.s i).tail s := by
    rw [← (D.s i).tail_tail hs,← assoc (S.toA i), ← Repair.high,U.exact_high_assoc]
  rw [← S.into_out T _ v]
  rw [Repair.out]
  simp only [assoc,comp_add]
  rw [into_fst_assoc,out_base_assoc,into_toA_assoc,out_flow_assoc,max_eq_right ha,
      ← reassoc_of% h]
  simp [Trim.band,(S.toA_from _).tail_assoc,add_assoc]

lemma at_stage {s} (hs : r.a ≤ s) {i W} (w : W ⟶ (x i).pt)
    (h : (D.s i).Below s (w ≫ (D.s i).p)) :
    w ≫ U.map.f i ≫ S.out T s i ≫ S.into T s i = w ≫ U.map.f i := by
  rw [← assoc, S.factor _ (by radii r)]
  rw [Trim.Below, ← (D.s i).tail_tail hs,assoc,assoc, ← assoc (S.toA i),
    ← Repair.high,U.exact_high_assoc,(D.s _).tail_tail hs]
  simpa using h.tail

end Casting
end Deck.Optic.Repair

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
