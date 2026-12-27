module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Easy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankSigma

/-! # Arithmetic depth costs on lane layouts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

/-! ## Adjusting delay and budget -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


namespace ChargeAt

variable {a b : ℝ} {X Y : I → RCat T r} {f : ∀ i, X i ⟶ Y i}

/-- With supported source or target the lo delay is free. -/
lemma hurry (h : ChargeAt u a f) (b : ℝ)
    (p : ∀ i, (∀ x, (X i).seq.d x ≤ 0) ∨ (∀ y, (Y i).seq.d y ≤ 0)) :
    ChargeAt u b f := by
  obtain ⟨l, -, h⟩ := h
  let m : Label := ⟨b, max b l.b, l.K, le_max_left .., l.pos⟩
  refine ⟨m, le_rfl, { h with toRWt := { h.toRWt with charge := ?_ } }⟩
  refine h.charge.of_le fun e => ?_
  rcases le_or_gt (e.dy:ℝ) 0 with hy | hy
  · refine Label.phi_le_phi ?_ le_rfl
    rw [Label.s_of_nonpos _ hy, Label.s_of_nonpos _ hy]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (neg_le_neg (le_max_right ..))) hy
  · have hx : (e.dx:ℝ) ≤ 0 := by
      rcases p e.i with hp|hp
      · exact_mod_cast hp e.x
      · exact (hy.not_ge (by exact_mod_cast hp e.y)).elim
    rw [Label.phi_eq_zero (l := m)]
    · exact Label.phi_nonpos ..
    · rw [Label.s_of_nonneg _ hy.le]
      exact hx.trans (by positivity)


/-- Variable polynomial rate budgets can be absorbed in the ranking charge itself. -/
lemma rebase {l : I → Label} (h : SRWt T r u l (fun i => (f i).mat))
    (lo : ∀ i, a ≤ (l i).a) (hi : ∀ i, (l i).b ≤ b)
    (p : Poly u fun i => (l i).K) : ChargeAt u a f := by
  let m : Label := ⟨a, max a b, 1, le_max_left .., one_pos⟩
  refine ⟨m, le_rfl, { h with toRWt := { h.toRWt with charge := ?_ } }⟩
  obtain ⟨P,hP⟩ := h.charge
  obtain ⟨Q,hQ⟩ := p
  refine ⟨P*Q, fun e t ht hr => ?_⟩
  let z := |e.param u| + t
  have he : |u e.i| ≤ z :=
    calc
      _ ≤ e.param u := by unfold Entry.param; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := (le_abs_self _).trans (le_add_of_nonneg_right (by linarith : 0 ≤ t))
  calc
    -m.phi e.dx e.dy
        ≤ -(l e.i).phi e.dx e.dy * (l e.i).K := by
          simp only [Label.phi, neg_neg, div_mul_cancel₀ _ (l e.i).pos.ne']
          rw [show m.K = 1 from rfl, div_one]
          apply max_le_max_right
          apply sub_le_sub_left
          let l' := { m with K := (l e.i).K, pos := (l e.i).pos }
          exact Label.s_mono (m := l') ⟨lo _, (hi _).trans (le_max_right ..), le_rfl⟩ _
      _ ≤ P z * Q z :=
        mul_le_mul (hP _ t ht hr)
          ((le_abs_self _).trans ((hQ _).trans (Q.mono he))) (l e.i).pos.le (P.nonneg _)

end ChargeAt

section

variable {A B : I → C} {f : ∀ i, A i ⟶ B i} {a : ℝ}
variable [T.Law] [T.RankComplete] [T.AllObj] [T.AllMap]

lemma EasyAt.core (h : T.integral.GoodObj u A) :
    EasyAt u (fun i => (RCat.core T r).obj (A i)) :=
  RTame.core h

lemma ChargeAt.core (ha : T.integral.GoodObj u A) (hb : T.integral.GoodObj u B)
    (hf : T.strong.GoodMap u f) :
    ChargeAt u a (fun i => (RCat.core T r).map (f i)) :=
  ⟨.single a 1 one_pos, le_rfl, .solo ha hb hf⟩

lemma ChargeAt.core_i (ha : T.integral.GoodObj u A) (hb : T.integral.GoodObj u B)
    (hf : T.integral.GoodMap u f) :
    ChargeAt u a (fun i => (RCat.core T r).map (f i)) :=
  ⟨.single a 1 one_pos, le_rfl, (RWt.core ha hb hf).strong⟩

lemma EasyAt.reflect_core (h : EasyAt u (fun i => (RCat.core T r).obj (A i))) :
    T.integral.GoodObj u A := by
  refine (h.rtame.obj.reindex (fun i : I => ⟨i, ()⟩)).mono ?_
  change Poly u (fun i => |u i| + ell (↑(0 : ℤ)))
  exact (Poly.refl u).abs.add (.const ..)

lemma ChargeAt.reflect_core (h : ChargeAt u a (fun i => (RCat.core T r).map (f i))) :
    T.strong.GoodMap u f := by
  obtain ⟨_, _, h⟩ := h
  refine ⟨(h.entries.reindex (fun i : I => ⟨i, (), ()⟩)).mono ?_,
    h.clear.imp fun i _ _ hi => hi () ()⟩
  let z : ℝ := ↑(0 : ℤ)
  change Poly u (fun i => r.param (|u i| + ell z + ell z) z z)
  cases r <;> simp only [Regime.param]
  all_goals repeat' first | exact Poly.const .. | apply Poly.add | exact (Poly.refl u).abs

lemma ChargeAt.hurry_from_core {Y : I → RCat T r}
    {g : ∀ i, (RCat.core T r).obj (A i) ⟶ Y i}
    (h : ChargeAt u a g) (b : ℝ) :
    ChargeAt u b g :=
  h.hurry b fun _ => .inl fun _ => le_rfl

lemma ChargeAt.hurry_to_core {Y : I → RCat T r}
    {g : ∀ i, Y i ⟶ (RCat.core T r).obj (A i)}
    (h : ChargeAt u a g) (b : ℝ) :
    ChargeAt u b g :=
  h.hurry b fun _ => .inr fun _ => le_rfl

end

end BSD.P4.Rec

/-! ## Pointwise integrity -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


variable {x y z : RCat T r}

structure Whole (f : x ⟶ y) : Prop where
  source : x.Integral
  target : y.Integral
  integral : f.Integral

namespace Whole

variable {f g : x ⟶ y}

lemma potent (h : Whole f) : f.Potent :=
  h.integral.potent h.source h.target

lemma bound (h : Whole f) :
    ∃ l, RBound T.integral r l f.mat := by
  obtain ⟨l,p⟩ := f.rbound
  exact ⟨l, p.integral (fun _ => h.source) (fun _ => h.target) fun _ => h.integral⟩

variable [T.Law] [T.RankComplete]

lemma id (hx : x.Integral) : Whole (𝟙 x) :=
  ⟨hx, hx, (RWt.id (r:=r) (x.rseq.integral fun _ => hx)).int ()⟩

lemma cast (hx : x.Integral) (e : x = y) : Whole (eqToHom e) := by
  subst e; exact .id hx

lemma zero (hx : x.Integral) (hy : y.Integral) : Whole (0 : x ⟶ y) :=
  ⟨hx, hy, fun _ _ => IntMap.zero⟩

lemma add (h : Whole f) (k : Whole g) : Whole (f + g) :=
  ⟨h.source, h.target, Mat.Integral.add h.integral k.integral⟩

lemma neg (h : Whole f) : Whole (-f) :=
  ⟨h.source, h.target, Mat.Integral.neg h.integral⟩

lemma sub (h : Whole f) (k : Whole g) : Whole (f - g) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma comp [T.integral.RankComplete] {k : y ⟶ z} (h : Whole f) (p : Whole k) :
    Whole (f ≫ k) :=
  ⟨h.source, p.target, (RBound.comp h.bound.choose_spec p.bound.choose_spec).int ()⟩

omit [T.Law] [T.RankComplete] in
lemma congr (h : Whole f) (e : f = g) : Whole g := e ▸ h

end Whole

variable [T.Law] [T.RankComplete]

namespace IntFrame

variable {s : SumFrame x y z} (h : IntFrame s)
include h

lemma wfst : Whole s.fst := ⟨h.pt, h.left, h.fst⟩
lemma wsnd : Whole s.snd := ⟨h.pt, h.right, h.snd⟩
lemma winl : Whole s.inl := ⟨h.left, h.pt, h.inl⟩
lemma winr : Whole s.inr := ⟨h.right, h.pt, h.inr⟩

omit h in
lemma mk' (f : Whole s.fst) (g : Whole s.snd) (i : Whole s.inl) (j : Whole s.inr) :
    IntFrame s := ⟨f.target, g.target, f.source, f.integral, g.integral, i.integral, j.integral⟩

variable [T.integral.RankComplete] {w : RCat T r}

lemma lift {f : w ⟶ x} {g : w ⟶ y} (p : Whole f) (q : Whole g) :
    Whole (s.bin.lift f g) :=
  (p.comp h.winl).add (q.comp h.winr)

lemma desc {f : x ⟶ w} {g : y ⟶ w} (p : Whole f) (q : Whole g) :
    Whole (s.bin.desc f g) :=
  (h.wfst.comp p).add (h.wsnd.comp q)

variable {x' y' z' : RCat T r} {t : SumFrame x' y' z'}
variable (k : IntFrame t)
include k

lemma mat {a : x ⟶ x'} {b : y ⟶ x'} {c : x ⟶ y'} {d : y ⟶ y'}
    (pa : Whole a) (pb : Whole b) (pc : Whole c) (pd : Whole d) :
    Whole (s.bin.mat t.bin a b c d) :=
  k.lift (h.desc pa pb) (h.desc pc pd)

lemma map {f : x ⟶ x'} {g : y ⟶ y'}
    (p : Whole f) (q : Whole g) :
    Whole (s.bin.map t.bin f g) :=
  h.mat k p (.zero h.right k.left) (.zero h.left k.right) q

end IntFrame

namespace IntSlots

variable {A B D : Slots (RCat T r)} (h : IntSlots A)
include h

lemma lane (i) : (A.lane i).Integral := (h.sum i).right
lemma term (i) : (A.term i).Integral := (h.sum i).pt

lemma fst (i) : Whole (A.sum i).fst := (h.sum i).wfst
lemma snd (i) : Whole (A.sum i).snd := (h.sum i).wsnd
lemma inl (i) : Whole (A.sum i).inl := (h.sum i).winl
lemma inr (i) : Whole (A.sum i).inr := (h.sum i).winr

variable [T.integral.RankComplete]

open P3.Paired

lemma echo (i) : Whole (echo A.sum i) :=
  (Whole.cast (h.lane _) _).comp (h.inl _)

lemma d0 (i) : Whole (A.d0 i) :=
  ((h.snd _).comp (h.echo _)).congr (A.d0_eq i).symm

lemma dia (k : IntSlots B) {f : ∀ i, A.lane i ⟶ B.lane i}
    (p : ∀ i, Whole (f i)) (i) :
    Whole (A.dia B f i) :=
  ((h.sum i).map (k.sum i) (p _) (p _)).congr (EasySlots.bin_dia A B f i)

lemma seat (k : IntSlots B) (m : IntSlots D) (L : Layers A B D)
    (p : ∀ i, IntFrame (L.lane i)) (i) :
    IntFrame (L.seat i) :=
  .mk'
    (m.dia h (fun _ => (p _).wfst) i)
    (m.dia k (fun _ => (p _).wsnd) i)
    (h.dia m (fun _ => (p _).winl) i)
    (k.dia m (fun _ => (p _).winr) i)

end IntSlots

end BSD.P4.Rec

/-! ## The standard arithmetic layouts -/

namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable {I J : Type} {u : I → ℝ} {v : J → ℝ}


variable [T.Law] [T.RankComplete]
variable {X Y Z : I → RCat T r} {x y z : RCat T r}

omit [T.RankComplete] in
lemma Whole.level (hx : x.Integral) (hy : y.Integral)
    {f : x ⟶ y} (h : f.mat.LevelId) : Whole f :=
  ⟨hx, hy, (RWt.level (r:=r) (x.rseq.integral fun _ => hx)
    (y.rseq.integral fun _ => hy) (fun _ => h)).int ()⟩

omit [T.RankComplete] in
lemma ChargeAt.level (hx : EasyAt u X) (hy : EasyAt u Y)
    {f : ∀ i, X i ⟶ Y i} (h : ∀ i, (f i).mat.LevelId) :
    ChargeAt u 0 f :=
  ⟨.basic, le_rfl, (RWt.level hx hy h).strong⟩

lemma RowFrame.int {s : SumFrame x y z} (h : RowFrame s)
    (hx : x.Integral) (hy : y.Integral) (hz : z.Integral) :
    IntFrame s :=
  .mk' (.level hz hx h.fst.levelId) (.level hz hy h.snd.levelId)
    (.level hx hz h.inl.levelId) (.level hy hz h.inr.levelId)

lemma EasyFrameAt.of_row {s : ∀ i, SumFrame (X i) (Y i) (Z i)}
    (h : ∀ i, RowFrame (s i))
    (hx : EasyAt u X) (hy : EasyAt u Y) (hz : EasyAt u Z) :
    EasyFrameAt u s where
  fst := .level hz hx fun i => (h i).fst.levelId
  snd := .level hz hy fun i => (h i).snd.levelId
  inl := .level hx hz fun i => (h i).inl.levelId
  inr := .level hy hz fun i => (h i).inr.levelId

open RCat

lemma EasyAt.bin (hx : EasyAt u X) (hy : EasyAt u Y) :
    EasyAt u (fun i => (bin (X i) (Y i)).pt) := by
  refine RTame.sigma (U := fun i b => (binPair (X i) (Y i) b).seq) (.const ..)
    (RTame.cover (fun b i => ⟨i,b⟩) ?_ (fun p => ⟨p.2, p.1, rfl⟩))
  rintro (_|_)
  · exact hx
  · exact hy

omit [IntegralCat C] in
lemma RowFrame.bin (x y : RCat T r) : RowFrame (bin x y).fixed where
  fst := .proj (fun b => (binPair x y b).seq) false
  snd := .proj (fun b => (binPair x y b).seq) true
  inl := .inj (fun b => (binPair x y b).seq) false
  inr := .inj (fun b => (binPair x y b).seq) true

lemma IntFrame.bin (hx : x.Integral) (hy : y.Integral) :
    IntFrame (bin x y).fixed := by
  refine (RowFrame.bin x y).int hx hy ?_
  rintro ⟨(_|_),v⟩
  · exact hx v
  · exact hy v

lemma EasyFrameAt.bin (hx : EasyAt u X) (hy : EasyAt u Y) :
    EasyFrameAt u (fun i => (bin (X i) (Y i)).fixed) :=
  .of_row (fun _ => .bin ..) hx hy (hx.bin hy)

/-! We use a sum whose implementation details are opaque to definitional equality.
The projection-heavy depth matrices shouldn't reduce all the way to Bool legs. -/

omit [IntegralCat C] in
opaque basketAux (x y : RCat T r) : {s : BinSum x y // s = bin x y} :=
  ⟨_, rfl⟩

def basket (x y : RCat T r) : BinSum x y := (basketAux x y).1

omit [IntegralCat C] in
lemma basket_eq (x y : RCat T r) : basket x y = bin x y := (basketAux x y).2

abbrev Sunny (x : RCat T r) := x.seq.toShape.Nonneg

omit [IntegralCat C] in
lemma Sunny.basket (hx : Sunny x) (hy : Sunny y) : Sunny (basket x y).pt := by
  rw [basket_eq]
  rintro ⟨(_|_),v⟩
  · exact hx v
  · exact hy v

omit [IntegralCat C] in
lemma RowFrame.basket (x y : RCat T r) : RowFrame (basket x y).fixed := by
  rw [basket_eq]; exact .bin ..

lemma IntFrame.basket (hx : x.Integral) (hy : y.Integral) :
    IntFrame (basket x y).fixed := by
  rw [basket_eq]; exact .bin hx hy

lemma EasyFrameAt.basket (hx : EasyAt u X) (hy : EasyAt u Y) :
    EasyFrameAt u (fun i => (basket (X i) (Y i)).fixed) := by
  have e : (@Rec.basket C _ _ _ T r _ _) = RCat.bin := funext fun _ => funext fun _ => basket_eq _ _
  rw [e]; exact .bin hx hy


abbrev weave (M : ℤ → RCat T r) : Slots (RCat T r) where
  lane := M
  sum _ := basket _ _

omit [IntegralCat C] in
lemma RowSlots.weave (M : ℤ → RCat T r) : RowSlots (weave M) where
  sum _ := .basket ..

lemma IntSlots.weave {M : ℤ → RCat T r} (h : ∀ i, (M i).Integral) : IntSlots (weave M) where
  sum _ := .basket (h _) (h _)

lemma EasySlots.weave {M : ℤ → RCat T r} (h : Easy M) : EasySlots (weave M) where
  sum := .basket (h.minus 1) h

structure SunnySlots (s : Slots (RCat T r)) : Prop where
  lane (i) : Sunny (s.lane i)
  term (i) : Sunny (s.term i)

omit [IntegralCat C] in
lemma SunnySlots.weave {M : ℤ → RCat T r} (h : ∀ i, Sunny (M i)) :
    SunnySlots (weave M) where
  lane := h
  term _ := (h _).basket (h _)

structure Weft (s : Slots (RCat T r)) : Prop where
  easy : EasySlots s
  int : IntSlots s
  row : RowSlots s

lemma Weft.weave {M : ℤ → RCat T r} (h : Easy M) :
    Weft (weave M) :=
  ⟨.weave h, .weave h.integral, .weave _⟩

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
