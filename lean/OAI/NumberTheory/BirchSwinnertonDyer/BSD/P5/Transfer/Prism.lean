module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Braid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Altitude
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Eval

/-!
# Transfer input

The operations (pointwise); the systems (uniform).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log

variable {I J : Type} {C : Context}

/-- Moment support at all the opens as well as on the port. -/
structure Tinge {d : Port} {x y : Braid C} (f : Linker d x.pool y.pool) : Prop where
  spot (v : places d) : PMInk C (x.pool.LA v.val) (y.pool.LA v.val) (f.spot v)
  port : PMInk C (x.port d) (y.port d) f.port

lemma Tinge.comp {d : Port} {x y z : Braid C}
    {f : Linker d x.pool y.pool} {g : Linker d y.pool z.pool}
    (h : Tinge f) (k : Tinge g) : Tinge (f.comp g) :=
  ⟨fun v => (h.spot v).comp (k.spot v), h.port.comp k.port⟩

abbrev Shades (Y : Primary) := Matrix Y.obj.ι Y.obj.ι ℤ

variable {A A' : Type} [Fintype A] [Fintype A']

/-- A calibrated piece at logarithmic cutoff zero.
The arch equation holds on the whole illuminated Laurent stream. -/
structure Prism (Y : Primary) (m : A → Shades Y) (d : Port) (x y : Braid C) where
  coeff : Linker d (x.prim Y).pool (y.prim Y).pool
  scalar : A → Linker d x.bare.pool y.bare.pool
  tint : Tinge coeff
  pale (a) : Tinge (scalar a)
  square (c) :
    coeff.spot (apex d) ≫ (y.badge d Y c).wet =
    ∑ b, ∑ a, m a c b • ((x.badge d Y b).wet ≫ (scalar a).spot (apex d))

/-- Supported coefficient port stream. -/

@[reducible] def Braid.slot (x : Braid C) (Y : Primary) (d : Port) :=
  InkCat.slot ((x.prim Y).sel_port d)

namespace Prism

variable {Y : Primary} {m : A → Shades Y} {m' : A' → Shades Y}
  {x y z : Braid C} {d : Port} (p : Prism Y m d x y)

/-- Traversal on the slots: this is an entire propagator in Ink. -/

@[reducible] def beam : x.slot Y d ⟶ y.slot Y d :=
  p.tint.port.lift _ _

/-- Palette concatenation (product in path order, matrices next on left). -/
abbrev pair (m : A → Shades Y) (m' : A' → Shades Y) (k : A × A') : Shades Y :=
  m' k.2 * m k.1

private lemma swap {B : Type} [Fintype B] {G : Type*} [AddCommMonoid G]
    (f : B → A' → B → A → G) :
    ∑ c, ∑ a', ∑ b, ∑ a, f c a' b a =
    ∑ b, ∑ a, ∑ a', ∑ c, f c a' b a := by
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

@[reducible] def comp (q : Prism Y m' d y z) : Prism Y (pair m m') d x z where
  coeff := p.coeff.comp q.coeff
  scalar k := (p.scalar k.1).comp (q.scalar k.2)
  tint := p.tint.comp q.tint
  pale k := (p.pale k.1).comp (q.pale k.2)
  square c := by
    simp only [Category.assoc,q.square,Preadditive.comp_sum,Preadditive.comp_zsmul]
    simp_rw [← Category.assoc,p.square,Preadditive.sum_comp,Preadditive.zsmul_comp]
    simp only [Finset.smul_sum,Category.assoc,smul_smul,Fintype.sum_prod_type,pair,Matrix.mul_apply,
      Finset.sum_smul]
    exact swap _

end Prism

/-- Systems. Loss flat in T itself; firm there too. -/
structure Bright (d : I → Port) (u : I → ℝ) (x : I → Braid C) : Prop where
  lin : Lin u (reach d)
  firm : Firm d x
  polished : Polished C (reach d) u (fun i => (x i).X)

namespace Bright

variable {d : I → Port} {u : I → ℝ} {x : I → Braid C} (p : Bright d u x)
include p

lemma comp (e : J → I) : Bright (d ∘ e) (u ∘ e) (x ∘ e) :=
  ⟨p.lin.comp e,p.firm.comp e,p.polished.comp e⟩

lemma mono {v} (le : Lin v u) : Bright d v x :=
  ⟨le.trans p.lin,p.firm,p.polished.mono le⟩

end Bright
end BSD.P5.Transfer
end

/-!
# Sharp giant-place prices for scalar operators

Keep two endpoints admissible when composing the pieces of a traversal.
-/

@[expose] public noncomputable section

namespace BSD.P5.Transfer
open P4 OpenPort _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log

variable {I J : Type}

variable {P : Probe} [P.Saturated] {W : Lat P}
open Real (exp)

variable {d : I → Port} {a b r l c : I → ℝ}

def Room (a b c : I → ℝ) (s t : Strip d) : Prop :=
  ∀ i, ∀ x ∈ Set.Icc (a i) (b i),
    exp x * -(s.lo i : ℝ) + c i ≤ -(t.lo i : ℝ) ∧
    exp x * -(s.hi i : ℝ) + c i ≤ -(t.hi i : ℝ)

private def halfCut
    (ha : Lin (reach d) a) (hb : Lin (reach d) b)
    (hc : ExpLin (reach d) c)
    (s : Cut (reach d)) : Cut (reach d) :=
  -Cut.ceil (((ha.exp.mul s.bound.neg).max (hb.exp.mul s.bound.neg)).add hc)

private lemma mid {a b r l c m z u : ℝ} (ab : a ≤ b)
    (w : ∀ x ∈ Set.Icc (a+r) (b+l),
      exp x * z + (exp l * (|c|+1) + m) ≤ u) :
    let v : ℝ := (⌈max (exp a*z) (exp b*z)+c⌉:ℤ)
    (∀ x ∈ Set.Icc a b, exp x * z + c ≤ v) ∧
    (∀ y ∈ Set.Icc r l, exp y * v + m ≤ u) := by
  constructor
  · intro x hx
    refine le_trans (add_le_add_left ?_ c) (Int.le_ceil _)
    rcases le_total 0 z with e|e
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) e)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hx.1) e)

  · intro y hy
    obtain ⟨x,hx,e⟩ : ∃ x ∈ Set.Icc a b, max (exp a*z) (exp b*z) = exp x*z :=
      (max_choice ..).elim (fun e => ⟨a,⟨le_rfl,ab⟩,e⟩) (fun e => ⟨b,⟨ab,le_rfl⟩,e⟩)
    refine le_trans ?_ (w (x+y) ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩)
    rw [e]
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Int.ceil_lt_add_one _).le (Real.exp_pos _).le) m) ?_
    have : exp y*(c+1) ≤ exp l*(|c|+1) := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self c) 1)
        (Real.exp_pos _).le) ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy.2) (by positivity)
    rw [Real.exp_add]
    linarith

private lemma Room.between {m : I → ℝ}
    (ha : Lin (reach d) a) (hb : Lin (reach d) b) (ab : a ≤ b)
    (hc : ExpLin (reach d) c)
    {s t : Strip d}
    (w : Room (a+r) (b+l) (fun i => exp (l i) * (|c i|+1) + m i) s t) :
    ∃ u, Room a b c s u ∧ Room r l m u t := by
  have L i := mid (r:=r i) (l:=l i) (ab i) (fun x hx => (w i x hx).1)
  have H i := mid (r:=r i) (l:=l i) (ab i) (fun x hx => (w i x hx).2)
  refine ⟨⟨halfCut ha hb hc s.lo, halfCut ha hb hc s.hi⟩, ?_, ?_⟩
  · intro i x hx
    simp only [halfCut,Cut.neg_apply,Int.cast_neg,neg_neg]
    exact ⟨(L i).1 x hx,(H i).1 x hx⟩
  · intro i x hx
    simp only [halfCut,Cut.neg_apply,Int.cast_neg,neg_neg]
    exact ⟨(L i).2 x hx,(H i).2 x hx⟩

def boost (a b : ℝ) (z : ℂ) : ℂ := exp (-typeShift a b z)

lemma norm_boost (a b : ℝ) (z : ℂ) : ‖boost a b z‖ = exp (-typeShift a b z) := by
  simp [boost,Complex.norm_exp]

lemma boost_add {a b r l : ℝ} (ab : a ≤ b) (rl : r ≤ l) (z : ℂ) :
    boost (a+r) (b+l) z = boost a b z * boost r l z := by
  unfold boost
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  rcases le_total 0 z.re with e|e
  · rw [typeShift_of_nonneg ab e,typeShift_of_nonneg rl e,
      typeShift_of_nonneg (add_le_add ab rl) e]
    ring_nf
  · rw [typeShift_of_nonpos ab e,typeShift_of_nonpos rl e,
      typeShift_of_nonpos (add_le_add ab rl) e]
    ring_nf

abbrev Sky (d : I → Port) (z : I → ℂ) : Prop :=
  ExpLin (reach d) (fun i => slopeHeight (z i))

variable {A B C : I → Ocean W}

structure Mint (n : I → ℝ) (f : ∀ i, Surf (d i) (A i) (B i)) : Prop where
  price : ∀ {J : Type} (e : J → I), Lin (reach (d ∘ e)) (n ∘ e) →
    ∀ (z : J → ℂ) (s : Strip (d ∘ e)), Money z 1 s s (fun j => f (e j))

/-- Sharp on every smaller family and sufficiently roomy in both endpoints. -/
structure Silver (n a b : I → ℝ) (f : ∀ i, Surf (d i) (A i) (B i)) : Prop where
  lo : Lin (reach d) a
  hi : Lin (reach d) b
  le : a ≤ b
  fee : ∃ c, ExpLin (reach d) c ∧
    ∀ {J : Type} (e : J → I), Lin (reach (d ∘ e)) (n ∘ e) →
      ∀ {z : J → ℂ}, Sky (d ∘ e) z →
        ∀ {s t : Strip (d ∘ e)}, Room (a ∘ e) (b ∘ e) (c ∘ e) s t →
          Money z (fun j => boost (a (e j)) (b (e j)) (z j)) s t (fun j => f (e j))

variable {n : I → ℝ}
variable {f : ∀ i, Surf (d i) (A i) (B i)} {g : ∀ i, Surf (d i) (B i) (C i)}

namespace Mint

lemma comp (h : Mint n f) (k : Mint n g) : Mint n (fun i => f i ≫ g i) :=
  ⟨fun e hn z s => by simpa using (h.price e hn z s).comp (k.price e hn z s)⟩

end Mint

namespace Silver

lemma pre (h : Mint n f) (k : Silver n a b g) :
    Silver n a b (fun i => f i ≫ g i) :=
  let ⟨_,hc,w⟩ := k.fee
  ⟨k.lo,k.hi,k.le,_,hc,fun e hn _ hz s _ r => by simpa using (h.price e hn _ s).comp (w e hn hz r)⟩

lemma post (h : Silver n a b f) (k : Mint n g) :
    Silver n a b (fun i => f i ≫ g i) :=
  let ⟨_,hc,w⟩ := h.fee
  ⟨h.lo,h.hi,h.le,_,hc,fun e hn _ hz _ t r => by simpa using (w e hn hz r).comp (k.price e hn _ t)⟩

lemma comp (h : Silver n a b f) (k : Silver n r l g) :
    Silver n (a+r) (b+l) (fun i => f i ≫ g i) := by
  obtain ⟨c,hc,v⟩ := h.fee
  obtain ⟨m,hm,w⟩ := k.fee
  refine ⟨h.lo.add k.lo,h.hi.add k.hi,add_le_add h.le k.le,_,
    (k.hi.exp.mul (hc.abs.add (.const _ 1))).add hm,?_⟩
  intro J e hn z hz s t room
  obtain ⟨u,x,y⟩ := Room.between (r:=r ∘ e) (l:=l ∘ e) (m:=m ∘ e)
    (h.lo.comp e) (h.hi.comp e) (fun _ => h.le _) (hc.comp e) room
  simp only [Pi.add_apply,boost_add (h.le _) (k.le _)]
  exact (v e hn hz x).comp (w e hn hz y)

lemma room {p q j : Cut (reach d)}
    (fee : I → ℝ) (delay : ∀ i, 2 ≤ exp (a i)) (hp : ∀ i, |fee i| ≤ p i)
    (hq : ∀ i, 2 * exp (b i) * p i ≤ q i) (hj : ∀ i, |fee i| ≤ j i) :
    Room a b fee (d:=d) ⟨-p,j⟩ ⟨-q,j⟩ := by
  intro i x hx
  simp only [Cut.neg_apply,Int.cast_neg,neg_neg]
  have dx := (delay i).trans (Real.exp_le_exp.mpr hx.1)
  constructor
  · have pos := (abs_nonneg _).trans (hp i)
    linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) pos,
      mul_le_mul_of_nonneg_right dx pos, (le_abs_self _).trans (hp i),hq i]
  · linarith [mul_le_mul_of_nonneg_right dx ((abs_nonneg _).trans (hj i)),(le_abs_self _).trans (hj i)]

end Silver
end BSD.P5.Transfer

end
end OAI.NumberTheory.BirchSwinnertonDyer
