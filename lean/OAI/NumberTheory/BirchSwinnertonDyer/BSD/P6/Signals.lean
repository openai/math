module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FeeTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RankRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.SupportSys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame

/-! # Signal hypotheses for Cable -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {W : C}

namespace PBase
variable [Linear ℝ C] {I J : Type*}

/-- Budget tracking depth: polynomial after dividing by the rate unit. -/
def Bill (b : PBase W I) (h : I → ℝ) : Prop :=
  Poly b.u (fun i => h i / b.rate i)

namespace Bill

variable {b : PBase W I} {x y : I → ℝ}

lemma div_rate (hx : b.Bill x) : Poly b.u (fun i => x i / b.rate i) := hx

lemma congr (hx : b.Bill x) (e : ∀ i, x i = y i) : b.Bill y := funext e ▸ hx

lemma add (hx : b.Bill x) (hy : b.Bill y) : b.Bill (fun i => x i + y i) :=
  (hx.div_rate.add hy).congr (by simp [add_div])

lemma abs (hx : b.Bill x) : b.Bill (fun i => |x i|) :=
  hx.div_rate.abs.congr (fun i => by rw [abs_div, abs_of_pos (b.rate_pos i)])

lemma mul (hx : b.Bill x) (hy : Poly b.u y) : b.Bill (fun i => x i * y i) :=
  (hx.div_rate.mul hy).congr (by simp [div_mul_eq_mul_div])

lemma of_le (hx : b.Bill x) (h : ∀ i, |y i| ≤ x i) : b.Bill y := by
  refine hx.div_rate.of_le' (fun i => ?_)
  rw [abs_div, abs_of_pos (b.rate_pos i)]
  gcongr
  · exact (b.rate_pos i).le
  exact h i

lemma of_poly (hx : Poly b.u x) : b.Bill x := by
  refine hx.of_le (fun i => ?_)
  rw [abs_div, abs_of_pos (b.rate_pos i)]
  exact div_le_self (by positivity) (b.one_le_rate _)

lemma const (b : PBase W I) (c : ℝ) : b.Bill (fun _ => c) := of_poly (.const ..)

lemma rate (b : PBase W I) : b.Bill b.rate :=
  (Poly.const _ 1).congr (fun i => (div_self (b.rate_pos i).ne').symm)

lemma moderate (hx : b.Bill x) : Moderate b.u x :=
  (hx.div_rate.moderate.mul b.moderate_rate).congr (fun i => div_mul_cancel₀ _ (b.rate_pos i).ne')

lemma reindex (hx : b.Bill x) {c : PBase W J} {r : J → I} (hr : b.CanReindex c r) :
    c.Bill (fun j => x (r j)) := by
  have hq : Poly c.u (fun j => b.rate (r j) / c.rate j) := by
    obtain ⟨K,hK⟩ := hr.rate
    refine (Poly.const _ K).of_le' (fun j => ?_)
    rw [abs_div, abs_of_pos (b.rate_pos _), abs_of_pos (c.rate_pos _)]
    exact (div_le_iff₀ (c.rate_pos _)).mpr (hK j)
  refine (((hx.div_rate.comp r).mono hr.param).mul hq).congr (fun j => ?_)
  rw [← mul_div_assoc, div_mul_cancel₀ _ (b.rate_pos _).ne']

end Bill
end PBase

namespace Cable

/-- Station with a plot-preserving realization of coefficients to
an Archimedean ring. -/
structure Signal (V : Type) (R : Type*) [Ring R] (W : C) where
  D : Station V
  L : Plot R
  ρ : PlotHom L (archPlot W)

namespace Signal
variable {V I J : Type} {R : Type*} [Ring R] (s : Signal V R W)

abbrev realize : Raw R ⥤ Raw (End W) := Raw.baseChange s.ρ.f

variable [Linear ℝ C] (b : PBase W I)

abbrev supp (i : I) : Subring R := (b.S i).toSubring.comap s.ρ.f

/-- Hypotheses for both port objects. -/
structure Good (X : I → Oval V R) : Prop where
  tame : Wide.Frame.Tame (Raw.tameSys s.L) s.D.h b.u
    (X := fun i => (X i).wide) (fun i => (X i).frame)
  support (i : I) (U : Subring R) : s.supp b i ≤ U →
    Wide.Frame.Tame (Raw.supportSys U) s.D.h (fun _ : Unit => 0)
      (X := fun _ => (X i).wide) (fun _ => (X i).frame)

/-- Additional budget hypothesis to define maps on the positive port. -/
structure Ready (X : I → Oval V R) : Prop extends Good s b X where
  bill : b.Bill (fun i => (X i).head)

/-- Tameness and support on maps. -/
structure GoodMap {X Y : I → Wide V (Raw R)} (f : ∀ i, X i ⟶ Y i) : Prop where
  tame : Wide.MapTame (Raw.tameSys s.L) s.D.h b.u f
  support (i : I) (U : Subring R) : s.supp b i ≤ U →
    Wide.MapTame (Raw.supportSys U) s.D.h (fun _ : Unit => 0) (fun _ => f i)

/-- Further hypotheses for action on the positive port, with depth shift rate ≥ a. -/
structure ReadyMap {X Y : I → Wide V (Raw R)} (a : ℝ) (f : ∀ i, X i ⟶ Y i)
    : Prop extends GoodMap s b f where
  fee : ∃ τ : I → Fee V, Fee.Tame s.D.h b.u τ ∧ ∀ i, (f i).Fits (τ i)
  book : ∃ w : I → ℝ, b.Bill w ∧ (∀ i, 0 ≤ w i) ∧
    ∀ (i : I) (x y : ℝ), 0 ≤ y → Real.exp (-a) * y + w i ≤ x →
      (f i).Allows (s.D.diag (-x)) (s.D.diag (-y))

variable {s b} {X Y : I → Oval V R}
variable {c : PBase W J} {r : J → I}

lemma supp_le (s : Signal V R W) (hr : b.CanReindex c r) (j : J) :
    s.supp b (r j) ≤ s.supp c j :=
  fun _ hx => hr.supp j hx

lemma Good.reindex (hx : s.Good b X) (hr : b.CanReindex c r) :
    s.Good c (fun j => X (r j)) where
  tame := (hx.tame.reindex r).mono hr.param
  support j U h := hx.support _ U ((s.supp_le hr j).trans h)

lemma Ready.reindex (hx : s.Ready b X) (hr : b.CanReindex c r) :
    s.Ready c (fun j => X (r j)) where
  toGood := hx.toGood.reindex hr
  bill := hx.bill.reindex hr

lemma Good.moderate_head (hx : s.Good b X) :
    Moderate b.u (fun i => (X i).head) :=
  Oval.moderate_head hx.tame.obj

lemma Good.ready (hx : s.Good b X)
    (hc : b.Bill (fun i => (X i).wide.ceil)) (hf : b.Bill (fun i => (X i).wide.floor)) :
    s.Ready b X where
  toGood := hx
  bill := by
    refine ((PBase.Bill.const b 3).add (hc.abs.add hf.abs)).of_le ?_
    intro i
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (X i).head)]
    exact (X i).head_bounds.2.le

variable {A B : I → Wide V (Raw R)} {a : ℝ} {f : ∀ i, A i ⟶ B i}

lemma GoodMap.reindex (hf : s.GoodMap b f) (hr : b.CanReindex c r) :
    s.GoodMap c (fun j => f (r j)) where
  tame := (hf.tame.reindex r).mono hr.param
  support j U h := hf.support _ U ((s.supp_le hr j).trans h)

lemma ReadyMap.reindex (hf : s.ReadyMap b a f) (hr : b.CanReindex c r) :
    s.ReadyMap c a (fun j => f (r j)) where
  toGoodMap := hf.toGoodMap.reindex hr
  fee := by
    obtain ⟨τ,ht,h⟩ := hf.fee
    exact ⟨_,(ht.reindex r).mono hr.param,fun j => h (r j)⟩
  book := by
    obtain ⟨w,hw,h,h'⟩ := hf.book
    exact ⟨_,hw.reindex hr,fun _ => h _,fun _ => h' _⟩

lemma ReadyMap.out (hf : s.ReadyMap b a f) (i : I) {v : V} (hv : v ∉ s.D.S) :
    ((f i).localMap v).Allows 0 0 := by
  obtain ⟨w,_,_,h⟩ := hf.book
  simpa only [s.D.diag_out _ hv, neg_zero] using h i _ 0 le_rfl le_rfl v

lemma ReadyMap.mono (hf : s.ReadyMap b a f) {a'} (h : a' ≤ a) : s.ReadyMap b a' f where
  toGoodMap := hf.toGoodMap
  fee := hf.fee
  book := by
    obtain ⟨w,hw,h0,hf⟩ := hf.book
    refine ⟨_,hw,h0,fun i x y hy hxy => hf i x y hy ((?_ : _ ≤ _).trans hxy)⟩
    gcongr

/-- Special case of strict maps (one fee). -/
lemma GoodMap.ready (hf : s.GoodMap b f) (h : ∀ i, (f i).Fits 1) :
    s.ReadyMap b 0 f where
  toGoodMap := hf
  fee := ⟨_, .one .., h⟩
  book := by
    refine ⟨_, .const _ 0, fun _ => le_rfl, fun i x y _ hxy => (h i).le ?_⟩
    apply Station.diag_mono
    simpa using hxy

/-- Special case of additive loss at open places. -/
lemma GoodMap.shift (hf : s.GoodMap b f)
    {w : I → ℝ} (hw : b.Bill w) (h : ∀ i, (f i).Fits (Fee.shift (s.D.diag (w i)))) :
    s.ReadyMap b 0 f where
  toGoodMap := hf
  fee := ⟨_, .shift (s.D.small_diag hw.moderate), h⟩
  book := by
    refine ⟨_,hw.abs, fun _ => abs_nonneg _, fun i x y _ hxy => (h i).allows ?_⟩
    rw [Fee.shift_pay]
    intro v
    rw [Finsupp.add_apply]
    simp only [neg_zero, Real.exp_zero, one_mul] at hxy
    by_cases hv : v ∈ s.D.S
    · simp only [s.D.diag_mem _ hv]
      linarith [le_abs_self (w i)]
    · simp [s.D.diag_out _ hv]

private lemma feePoint {τ : I → Fee V} (h : Fee.Tame s.D.h b.u τ) (i : I) :
    Fee.Tame s.D.h (fun _ : Unit => 0) (fun _ => τ i) :=
  (h.reindex (fun _ => i)).mono (.const ..)

variable [Nontrivial V]

lemma Good.idGood (hx : s.Good b X) : s.GoodMap b (fun i => 𝟙 (X i).wide) where
  tame := Wide.MapTame.id hx.tame
  support i U h := Wide.MapTame.id (hx.support i U h)

lemma Good.idReady (hx : s.Good b X) : s.ReadyMap b 0 (fun i => 𝟙 (X i).wide) :=
  hx.idGood.ready (fun _ => .id _)

lemma ReadyMap.comp {f' : ∀ i, (X i).wide ⟶ A i} {g : ∀ i, A i ⟶ (Y i).wide} {a' : ℝ}
    (hf : s.ReadyMap b a f') (hg : s.ReadyMap b a' g) (hx : s.Good b X) (hy : s.Good b Y) :
    s.ReadyMap b (a+a') (fun i => f' i ≫ g i) := by
  obtain ⟨τ,ht,ft⟩ := hf.fee
  obtain ⟨ν,hn,gn⟩ := hg.fee
  refine ⟨⟨hf.tame.comp hg.tame hx.tame hy.tame ht hn ft gn, fun i U h => ?_⟩,
    ⟨_, hn.mul ht, fun i => (ft i).comp (gn i)⟩,
    ?_⟩
  · exact (hf.support i U h).comp (hg.support i U h)
      (hx.support i U h) (hy.support i U h) (feePoint ht i) (feePoint hn i)
      (fun _ => ft i) (fun _ => gn i)
  obtain ⟨w,hw,w0,fw⟩ := hf.book
  obtain ⟨z,hz,z0,gz⟩ := hg.book
  refine ⟨_, (hz.mul (.const _ (Real.exp (-a)))).add hw, fun i =>
    add_nonneg (mul_nonneg (z0 i) (by positivity)) (w0 i), fun i x y hy0 hxy => ?_⟩
  refine (fw i _ _ ?_ ?_).comp (gz i _ _ hy0 le_rfl)
  · exact add_nonneg (by positivity) (z0 i)
  · rw [neg_add, Real.exp_add] at hxy
    exact le_trans (le_of_eq (by ring)) hxy

lemma GoodMap.zero : s.GoodMap b (fun i => (0 : A i ⟶ B i)) where
  tame := .zero
  support _ _ _ := .zero

lemma ReadyMap.zero : s.ReadyMap b 0 (fun i => (0 : A i ⟶ B i)) :=
  GoodMap.zero.ready (fun _ => .zero _ _ _)

lemma GoodMap.neg (hf : s.GoodMap b f) : s.GoodMap b (fun i => -f i) where
  tame := hf.tame.neg
  support i U h := (hf.support i U h).neg

lemma ReadyMap.neg (hf : s.ReadyMap b a f) : s.ReadyMap b a (fun i => -f i) where
  toGoodMap := hf.toGoodMap.neg
  fee := by obtain ⟨τ,h,k⟩ := hf.fee; exact ⟨_,h,fun i => (k i).neg⟩
  book := by obtain ⟨w,h,k,u⟩ := hf.book; exact ⟨_,h,k,fun i _ _ g r => (u i _ _ g r).neg⟩

lemma ReadyMap.add {f g : ∀ i, (X i).wide ⟶ (Y i).wide}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b a g) (hx : s.Good b X) (hy : s.Good b Y) :
    s.ReadyMap b a (fun i => f i + g i) := by
  obtain ⟨τ,ht,ft⟩ := hf.fee
  obtain ⟨ν,hn,gn⟩ := hg.fee
  have H := ht.sup hn
  have F : ∀ i, (f i).Fits (τ i ⊔ ν i) := fun i => (ft i).mono le_sup_left
  have G : ∀ i, (g i).Fits (τ i ⊔ ν i) := fun i => (gn i).mono le_sup_right
  refine ⟨⟨hf.tame.add hg.tame hx.tame hy.tame H F G, fun i U h => ?_⟩,
    ⟨_, H, fun i => (F i).add (G i)⟩, ?_⟩
  · exact (hf.support i U h).add (hg.support i U h)
      (hx.support i U h) (hy.support i U h) (feePoint H i)
      (fun _ => F i) (fun _ => G i)
  obtain ⟨w,hw,w0,fw⟩ := hf.book
  obtain ⟨z,hz,z0,gz⟩ := hg.book
  exact ⟨_, hw.add hz, fun i => add_nonneg (w0 i) (z0 i), fun i x y h hxy =>
    (fw i x y h (by linarith [z0 i])).add (gz i x y h (by linarith [w0 i]))⟩

end Signal
end Cable
end BSD.P6

/-! # Finite signals

Realizing finite raw data in the exact Archimedean category. All
underlying data are pointwise; `eval` coordinate identities (on objects at
instances transparency, on arrows default transparency).
-/

namespace BSD.P6
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I : Type} {W : C}

namespace Cable
variable {V : Type} {R : Type*} [Ring R] {b : PBase W I}

/-- Admissibility of an exact Archimedean matrix. -/
structure Carries (A B : b.arch.Cat) (M : MF (fun _ => End W) B.n A.n) : Prop where
  good : b.arch.Good M
  right : M * A.e = M
  left : B.e * M = M

abbrev Carries.send {A B : b.arch.Cat} {M : MF (fun _ => End W) B.n A.n}
    (h : Carries A B M) : A ⟶ B :=
  Proj.Hom.mk M h.good (.of_eq B.size A.size h.right) (.of_eq B.size A.size h.left)

namespace Signal
variable (s : Signal V R W) (b : PBase W I)

/-- Realizable object. -/
structure Put (X : I → Raw R) : Prop where
  tame : (Raw.tameSys s.L).GoodObj b.u X
  over : ∀ i, (X i).over (s.supp b i)

/-- Realizable map (with realizable endpoints). -/
structure Wire {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) : Prop where
  tame : (Raw.tameSys s.L).GoodMap b.u f
  over : ∀ i, (f i).over (s.supp b i)

variable {s b} {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

lemma Put.matrix (hx : s.Put b X) : b.arch.Good
    (m := fun i => (X i).shape) (n := fun i => (X i).shape)
    (fun i => (s.realize.obj (X i)).proj) := by
  have h := s.ρ.map_good (Raw.goodObj_iff.mp hx.tame)
  exact ⟨h.row, h.col, hx.over, h.tame⟩

/-- Placed object in the exact Archimedean category. -/
@[instance_reducible] def Put.obj (hx : s.Put b X) : b.arch.Cat where
  n i := (X i).shape
  e i := (s.realize.obj (X i)).proj
  good := hx.matrix
  idem := by
    refine Control.Rel.of_eq (C := b.arch.ctrl) hx.matrix.row hx.matrix.row ?_
    exact MF.ext (fun i => Proj.proj_idem (s.realize.obj (X i)))

lemma Wire.carries (hf : s.Wire b f) (hx : s.Put b X) (hy : s.Put b Y) :
    Carries hx.obj hy.obj (fun i => (s.realize.map (f i)).matrix) := by
  have h := s.ρ.map_good ((Raw.goodMap_iff hx.tame hy.tame).mp hf.tame)
  exact ⟨⟨h.row, h.col, hf.over, h.tame⟩, MF.ext (fun i => Proj.Hom.right_matrix (s.realize.map (f i))),
    MF.ext (fun i => Proj.Hom.left_matrix (s.realize.map (f i)))⟩

/-- Placed arrow. -/
@[instance_reducible] def Wire.map (hf : s.Wire b f) (hx : s.Put b X) (hy : s.Put b Y) :
    hx.obj ⟶ hy.obj := (hf.carries hx hy).send

lemma eval_obj (hx : s.Put b X) (i : I) :
    (Proj.eval b.arch.ctrl i).obj hx.obj = s.realize.obj (X i) := rfl

lemma eval_map (hf : s.Wire b f) (hx : s.Put b X) (hy : s.Put b Y) (i : I) :
    (Proj.eval b.arch.ctrl i).map (hf.map hx hy) = s.realize.map (f i) := rfl

end Signal

lemma finite_ext {A B : b.arch.Cat} {f g : A ⟶ B}
    (h : ∀ i : I, (Proj.eval b.arch.ctrl i).map f = (Proj.eval b.arch.ctrl i).map g) :
    f = g :=
  Proj.Hom.ext (MF.ext fun i => congrArg Proj.Hom.matrix (h i))

namespace Signal
variable (s : Signal V R W) (b : PBase W I)

/-- A high test anchor. -/
structure Anch (X : I → Oval V R) where
  atPole : I → Pole V
  small : SmallPole s.D.h b.u atPole
  high : ∀ i, (X i).wide.High (atPole i)

instance (X : I → Oval V R) : CoeFun (s.Anch b X) (fun _ => I → Pole V) := ⟨Anch.atPole⟩

end Signal

/-- A band window at a fixed place. -/
structure Span (u : I → ℝ) where
  l : I → ℝ
  r : I → ℝ
  ml : Moderate u l
  mr : Moderate u r

namespace Signal
variable {s : Signal V R W} {X Y : I → Oval V R}

lemma Good.support_here (hx : s.Good b X) (i : I) :
    Wide.Frame.Test (Raw.supportSys (s.supp b i)) s.D.h (fun _ : Unit => 0)
      (X := fun _ => (X i).wide) (fun _ => (X i).frame) :=
  (hx.support i _ le_rfl).here

lemma GoodMap.support_here {A B : I → Wide V (Raw R)} {f : ∀ i, A i ⟶ B i}
    (hf : s.GoodMap b f) (i : I) :
    Wide.MapTest (Raw.supportSys (s.supp b i)) s.D.h (fun _ : Unit => 0)
      (fun _ => f i) :=
  (hf.support i _ le_rfl).here

namespace Good

lemma put_E (hx : s.Good b X) (a : s.Anch b X) : s.Put b (fun i => (X i).wide.E (a i)) where
  tame := hx.tame.obj.here.E a.small a.high
  over i := (hx.support_here i).obj.E (.const ..) (fun _ => a.high i) ()

lemma put_B (hx : s.Good b X) (v : V) (k : Span b.u) :
    s.Put b (fun i => ((X i).wide.band v).B (k.l i) (k.r i)) where
  tame := (hx.tame.obj.here.band (v := fun _ => v) (.const ..)).B k.ml k.mr
  over i := ((hx.support_here i).obj.band (v := fun _ => v) (.const ..)).B
    (.const _ (k.l i)) (.const _ (k.r i)) ()

variable (hx : s.Good b X)

/-- Realized E. -/
@[instance_reducible] def E (hx : s.Good b X) (a : s.Anch b X) : b.arch.Cat :=
  (hx.put_E a).obj

/-- Realized band. -/
@[instance_reducible] def B (hx : s.Good b X) (v : V) (k : Span b.u) : b.arch.Cat :=
  (hx.put_B v k).obj

section
variable (a c : s.Anch b X) (ha : ∀ i, a i ≤ c i)

include hx in
lemma wire_inc : s.Wire b (fun i => (X i).wide.inc (a.high i) (ha i)) where
  tame := hx.tame.obj.here.inc a.small c.small a.high ha
  over i := (hx.support_here i).obj.inc (.const ..) (.const ..) (fun _ => a.high i)
    (fun _ => ha i) ()

def inc (ha : ∀ i, a i ≤ c i) : hx.E a ⟶ hx.E c :=
  (hx.wire_inc a c ha).map _ _

lemma eval_inc (i : I) :
    (Proj.eval b.arch.ctrl i).map (hx.inc a c ha) =
      s.realize.map ((X i).wide.inc (a.high i) (ha i)) := rfl

end

section
variable (a : s.Anch b X) (v : V) (k : Span b.u) (hl : ∀ i, k.l i ≤ -a i v)

include hx in
lemma wire_read :
    s.Wire b (fun i => (X i).wide.read v (k.r i) (a.high i) (hl i)) where
  tame := hx.tame.obj.here.read (.const ..) a.small k.ml k.mr a.high hl
  over i := (hx.support_here i).obj.read (v := fun _ => v) (.const ..) (.const ..)
    (.const ..) (.const _ (k.r i)) (fun _ => a.high i) (fun _ => hl i) ()

def read (hl : ∀ i, k.l i ≤ -a i v) : hx.E a ⟶ hx.B v k :=
  (hx.wire_read a v k hl).map _ _

lemma eval_read (i : I) :
    (Proj.eval b.arch.ctrl i).map (hx.read a v k hl) =
      s.realize.map ((X i).wide.read v (k.r i) (a.high i) (hl i)) := rfl

end

variable (hy : s.Good b Y) {f : ∀ i, (X i).wide ⟶ (Y i).wide}

section
variable (hf : s.GoodMap b f) (a : s.Anch b X) (c : s.Anch b Y)
  (ha : ∀ i, (f i).Allows (a i) (c i))

include hf in
lemma wire_onE : s.Wire b (fun i => (f i).onE (a.high i) (c.high i) (ha i)) where
  tame := hf.tame.here.onE a.small c.small a.high c.high ha
  over i := (hf.support_here i).onE (.const ..) (.const ..) (fun _ => a.high i)
    (fun _ => c.high i) (fun _ => ha i) ()

def onE (hf : s.GoodMap b f) (a : s.Anch b X) (c : s.Anch b Y)
    (ha : ∀ i, (f i).Allows (a i) (c i)) : hx.E a ⟶ hy.E c :=
  (wire_onE hf a c ha).map _ _

lemma eval_onE (i : I) :
    (Proj.eval b.arch.ctrl i).map (hx.onE hy hf a c ha) =
      s.realize.map ((f i).onE (a.high i) (c.high i) (ha i)) := rfl

end

section
variable (hf : s.GoodMap b f) (v : V) (k k' : Span b.u)
  (hl : ∀ i, ((f i).localMap v).Allows (k.l i) (k'.l i))
  (hr : ∀ i, ((f i).localMap v).Allows (k.r i) (k'.r i))

include hf in
lemma wire_onB : s.Wire b (fun i => ((f i).localMap v).app (hl i) (hr i)) where
  tame := (hf.tame.here.localMap (.const ..)).app k.ml k.mr k'.ml k'.mr hl hr
  over i := ((hf.support_here i).localMap (.const ..)).app
    (.const ..) (.const ..) (.const ..) (.const ..) (fun _ => hl i) (fun _ => hr i) ()

def onB (hf : s.GoodMap b f) (v : V) (k k' : Span b.u)
    (hl : ∀ i, ((f i).localMap v).Allows (k.l i) (k'.l i))
    (hr : ∀ i, ((f i).localMap v).Allows (k.r i) (k'.r i)) :
    hx.B v k ⟶ hy.B v k' :=
  (wire_onB hf v k k' hl hr).map _ _

lemma eval_onB (i : I) :
    (Proj.eval b.arch.ctrl i).map (hx.onB hy hf v k k' hl hr) =
      s.realize.map (((f i).localMap v).app (hl i) (hr i)) := rfl

end

@[simp] lemma inc_refl (a : s.Anch b X) : hx.inc a a (fun _ => le_rfl) = 𝟙 (hx.E a) := by
  apply finite_ext; intro i
  rw [eval_inc, CategoryTheory.Functor.map_id, Data.inc_refl, CategoryTheory.Functor.map_id]
  rfl

@[reassoc]
lemma inc_inc (a c d : s.Anch b X) (ha : ∀ i, a i ≤ c i) (hc : ∀ i, c i ≤ d i) :
    hx.inc a c ha ≫ hx.inc c d hc = hx.inc a d (fun i => (ha i).trans (hc i)) := by
  apply finite_ext; intro i
  rw [Functor.map_comp, eval_inc, eval_inc, eval_inc, ← Functor.map_comp, Data.inc_inc]

@[reassoc]
lemma inc_read (a c : s.Anch b X) (ha : ∀ i, a i ≤ c i) (v : V) (k : Span b.u)
    (hl : ∀ i, k.l i ≤ -c i v) :
    hx.inc a c ha ≫ hx.read c v k hl =
      hx.read a v k (fun i => (hl i).trans (neg_le_neg (ha i v))) := by
  apply finite_ext; intro i
  rw [Functor.map_comp, eval_inc, eval_read, eval_read, ← Functor.map_comp, Data.inc_read]

lemma onE_id [Nontrivial V] (a c : s.Anch b X) (ha : ∀ i, a i ≤ c i) :
    hx.onE hx hx.idGood a c (fun i => .id _ (ha i)) = hx.inc a c ha := by
  apply finite_ext; intro i
  rw [eval_onE, eval_inc, Wide.Hom.onE_id _ (a.high i) (ha i)]

@[reassoc]
lemma read_onB (hf : s.GoodMap b f) (a : s.Anch b X) (c : s.Anch b Y)
    (ha : ∀ i, (f i).Allows (a i) (c i)) (v : V) (k k' : Span b.u)
    (hl : ∀ i, ((f i).localMap v).Allows (k.l i) (k'.l i))
    (hr : ∀ i, ((f i).localMap v).Allows (k.r i) (k'.r i))
    (h : ∀ i, k.l i ≤ -a i v) (h' : ∀ i, k'.l i ≤ -c i v) :
    hx.read a v k h ≫ hx.onB hy hf v k k' hl hr =
      hx.onE hy hf a c ha ≫ hy.read c v k' h' := by
  apply finite_ext; intro i
  rw [Functor.map_comp, Functor.map_comp, eval_read, eval_onB, eval_onE, eval_read,
    ← Functor.map_comp, ← Functor.map_comp,
    (f i).read_app' _ _ (ha i) v (h i) (h' i) (hl i) (hr i)]

lemma bump (v : V) (a c : s.Anch b X) (ha : ∀ i, Bump v (a i) (c i))
    (k : Span b.u) (hl : ∀ i, k.l i = -c i v) (hr : ∀ i, k.r i = -a i v) :
    Splits (hx.inc a c (fun i => (ha i).le)) (hx.read c v k (fun i => (hl i).le)) := by
  let p := fun i => (X i).frame.bump' (a.high i) (ha i) (hl i) (hr i)
  have h := hx.tame.here.bump' (.const ..) a.small c.small a.high ha hl hr
  have h' := fun i => (hx.support_here i).bump' (.const ..) (.const ..) (.const ..)
    (fun _ => a.high i) (fun _ => ha i) (fun _ => hl i) (fun _ => hr i)
  have hR : s.Wire b (fun i => (p i).r) := ⟨h.r, fun i => (h' i).r ()⟩
  have hS : s.Wire b (fun i => (p i).s) := ⟨h.s, fun i => (h' i).s ()⟩
  refine ⟨⟨hR.map _ _, hS.map _ _, ?_, ?_, ?_, ?_⟩⟩
  · apply finite_ext; intro i
    rw [Functor.map_comp, Functor.map_zero, eval_inc, eval_read, ← Functor.map_comp,
      (p i).zero, Functor.map_zero]
  · apply finite_ext; intro i
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, eval_inc, eval_map,
      ← Functor.map_comp, (p i).i_r, CategoryTheory.Functor.map_id]
    rfl
  · apply finite_ext; intro i
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, eval_read, eval_map,
      ← Functor.map_comp, (p i).s_p, CategoryTheory.Functor.map_id]
    rfl
  · apply finite_ext; intro i
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp,
      CategoryTheory.Functor.map_id, eval_inc, eval_read, eval_map, eval_map,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      (p i).total, CategoryTheory.Functor.map_id]
    rfl

end Good
end Signal
end Cable
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
