module

public import OAI.NumberTheory.BSD.C02.PriceSpace.Area
import OAI.NumberTheory.BSD.C02.PriceSpace.Tester

/-!
# Completing the row algebra

At a tensor-additive valuation in the orbit closure we extend all operations
to the area envelope by their continuous mapping estimates. We use an abstract
specification of the result (`Extension`), then derive all laws by transfer via
convergent sequences. A realizer comes from a countable product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

universe u
variable {I : Type u} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {c : Catalog S} {P : Panel a c}
variable {p : Paint P} {W : WOps a c} {d : p.Presentation W}


open Filter Topology

namespace WOps

section
variable {α β γ X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

abbrev Approaches (i : α → X) (x : X) (s : ℕ → α) : Prop :=
  Tendsto (fun n => i (s n)) atTop (𝓝 x)

def LiftOne (i : α → X) (k : γ → Z) (f : α → γ) (g : X → Z) : Prop :=
  ∀ ⦃x s⦄, Approaches i x s → Approaches k (g x) (fun n => f (s n))

def LiftTwo (i : α → X) (j : β → Y) (k : γ → Z) (f : α → β → γ) (g : X → Y → Z) : Prop :=
  ∀ ⦃x s y t⦄, Approaches i x s → Approaches j y t →
    Approaches k (g x y) (fun n => f (s n) (t n))

variable {i : α → X} {j : β → Y} {k : γ → Z}

theorem exists_approaches (hi : DenseRange i) (x : X) : ∃ s, Approaches i x s := by
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp (hi x)
  choose s hs using hu
  exact ⟨s, lim.congr (fun n => (hs n).symm)⟩

private theorem lift_one [CompleteSpace Z] {f : α → γ} (hi : DenseRange i)
    {b : ℝ} (h : ∀ x y, dist (k (f x)) (k (f y)) ≤ b * dist (i x) (i y)) :
    ∃ g, LiftOne i k f g := by
  choose s hs using exists_approaches hi
  have c (x : X) : CauchySeq (fun n => k (f (s x n))) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => h _ _) ?_)
    have hh := (cauchySeq_iff_tendsto_dist_atTop_0.mp (hs x).cauchySeq).const_mul b
    rwa [mul_zero] at hh
  choose g hg using fun x => cauchySeq_tendsto_of_complete (c x)
  refine ⟨g, fun x _ ht => (hg x).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => h _ _) ?_)⟩
  have hh := ((hs x).dist ht).const_mul b
  rwa [dist_self, mul_zero] at hh

private theorem lift_two [CompleteSpace Z] {f : α → β → γ}
    (hi : DenseRange i) (hj : DenseRange j) {b : ℝ}
    (h : ∀ x y x' y', dist (k (f x y)) (k (f x' y')) ≤
      b * max (dist (i x) (i x')) (dist (j y) (j y'))) :
    ∃ g, LiftTwo i j k f g := by
  obtain ⟨g, hg⟩ := lift_one (f := Function.uncurry f) (k := k) (hi.prodMap hj) (b := b)
    (fun _ _ => h _ _ _ _)
  exact ⟨Function.curry g, fun _ s _ t hs ht =>
    @hg _ (fun n => (s n,t n)) (hs.prodMk_nhds ht)⟩

end

/-- A dense extension of the lattice, equipped with operations which
map convergent sequences to convergent sequences. -/
structure Extension (e : W.Eval) (X : WOps a c) [WKit X] where
  ι {R A} : W R A → X R A
  dense {R A} : DenseRange (@ι R A)
  ι_zero (R A) : ι (0 : W R A) = 0
  ι_inf {R A} (x y : W R A) : ι (x ⊓ y) = ι x ⊓ ι y
  ι_sup {R A} (x y : W R A) : ι (x ⊔ y) = ι x ⊔ ι y
  ι_shift {R A} (x : W R A) (t : ℝ) : ι (shift x t) = shift (ι x) t
  len_ι {R A} (x : W R A) : len (ι x) = e.v x
  act {R A B} (g : Change a A B) : LiftOne (@ι R A) ι (W.act g) (X.act g)
  pr {R A B} (h : Row.Match a.U A B) : LiftOne (@ι R _) ι (W.pr h) (X.pr h)
  res {R A B} (h : Row.Match a.U A B) : LiftOne (@ι R _) ι (W.res h) (X.res h)
  sum {R A B} (h : Row.Match a.U A B) : LiftTwo (@ι R A) ι ι (W.sum h) (X.sum h)
  via {R T A} (i : Rack.Iso R T) : LiftOne (@ι R A) ι (W.via i) (X.via i)
  ten {R T A B} : LiftTwo (@ι R A) (@ι T B) ι W.ten X.ten

variable {e : W.Eval}

private theorem exists_extension [WAlgebra W] [p.Valid] (he : d.Reach e) (ha : AddTen e) :
    ∃ (X : WOps a c) (_ : WKit X), Nonempty (Extension e X) := by
  obtain ⟨M⟩ := he.envelope
  choose act hact using fun R A B (g : Change a A B) =>
    show ∃ f, LiftOne (M.ι (R := R)) M.ι (W.act g) f from
      lift_one M.dense (b := 1) fun x y => (M.Δ_act he g x y).trans_le (one_mul _).ge
  choose via hvia using fun R T A (i : Rack.Iso R T) =>
    show ∃ f, LiftOne (M.ι (A := A)) M.ι (W.via i) f from
      lift_one M.dense (b := 1) fun x y => (M.Δ_via he i x y).trans_le (one_mul _).ge
  choose pr hpr using fun R A B (h : Row.Match a.U A B) =>
    show ∃ f, LiftOne (M.ι (R := R)) M.ι (W.pr h) f from lift_one M.dense (M.Δ_pr he h)
  choose res hres using fun R A B (h : Row.Match a.U A B) =>
    show ∃ f, LiftOne (M.ι (R := R)) M.ι (W.res h) f from lift_one M.dense (M.Δ_res he h)
  choose sum hsum using fun R A B (h : Row.Match a.U A B) =>
    show ∃ f, LiftTwo (M.ι (R := R)) M.ι M.ι (W.sum h) f from
      lift_two M.dense M.dense (b := 1) fun x y z t =>
        (M.Δ_sum he h x y z t).trans (one_mul _).ge
  choose ten hten using fun R T A B =>
    show ∃ f, LiftTwo (M.ι (R := R) (A := A)) (M.ι (R := T) (A := B)) M.ι W.ten f from
      lift_two M.dense M.dense (b := 2) fun x y z t =>
        (M.Δ_ten he ha x y z t).trans ((add_le_add (le_max_left ..) (le_max_right ..)).trans
          (two_mul _).ge)
  let X : WOps a c :=
    { Pt := M.X
      act := act _ _ _
      via := via _ _ _
      pr := pr _ _ _
      res := res _ _ _
      sum := sum _ _ _
      ten := ten _ _ _ _ }
  let kit : WKit X := ⟨fun R A => ⟨M.bt R A, rfl, rfl, rfl⟩⟩
  exact ⟨X, kit, ⟨{
    ι := M.ι
    dense := M.dense
    ι_zero := M.ι_zero
    ι_inf := M.ι_inf
    ι_sup := M.ι_sup
    ι_shift := M.ι_shift
    len_ι := M.len_ι
    act := hact _ _ _
    via := hvia _ _ _
    pr := hpr _ _ _
    res := hres _ _ _
    sum := hsum _ _ _
    ten := @hten
  }⟩⟩

namespace Extension

variable {X : WOps a c} [WKit X] (M : Extension e X)
variable {A B C D : Row I} {R T U : Rack c}

abbrev env : Envelope e where
  X := X
  ι := M.ι
  dense := M.dense
  ι_zero := M.ι_zero
  ι_inf := M.ι_inf
  ι_sup := M.ι_sup
  ι_shift := M.ι_shift
  len_ι := M.len_ι

theorem mono : Monotone (M.ι (R := R) (A := A)) := M.env.mono

theorem call_ι (x y : W R A) : call (M.ι x) (M.ι y) = e.price x y :=
  M.env.call_ι x y

theorem dist_sq (x y : W R A) : dist (M.ι x) (M.ι y) ^ 2 = e.cost x y :=
  M.env.dist_sq x y

/-! ### Transfer via sequences -/

abbrev Link (x : X R A) (s : ℕ → W R A) := Approaches M.ι x s

theorem link_zero (R A) : M.Link (0 : X R A) (fun _ => 0) :=
  M.ι_zero R A ▸ (show M.Link (M.ι 0) _ from tendsto_const_nhds)

theorem link_ι (x : W R A) : M.Link (M.ι x) (fun _ => x) := tendsto_const_nhds

def seq (x : X R A) : ℕ → W R A := (exists_approaches M.dense x).choose

theorem link (x : X R A) : M.Link x (M.seq x) := (exists_approaches M.dense x).choose_spec

private theorem eq_lim {Y : Type*} [MetricSpace Y] {x y : Y} {s t : ℕ → Y}
    (hx : Tendsto s atTop (𝓝 x)) (hy : Tendsto t atTop (𝓝 y))
    (h : ∀ n, s n = t n) : x = y :=
  tendsto_nhds_unique_of_eventuallyEq hx hy (Eventually.of_forall h)

namespace Link

variable {M}

section
variable {x y : X R A} {s t : ℕ → W R A} (hx : M.Link x s)
include hx

theorem eq' (hy : M.Link y t) (h : ∀ n, M.ι (s n) = M.ι (t n)) : x = y :=
  eq_lim hx hy h

theorem eq (hy : M.Link y t) (h : ∀ n, s n = t n) : x = y :=
  hx.eq' hy fun n => congrArg M.ι (h n)

theorem le (hy : M.Link y t) (h : ∀ n, s n ≤ t n) : x ≤ y :=
  le_of_tendsto_of_tendsto' hx hy fun n => M.mono (h n)

theorem inf (hy : M.Link y t) : M.Link (x ⊓ y) (fun n => s n ⊓ t n) :=
  (Tendsto.inf_nhds hx hy).congr fun _ => (M.ι_inf _ _).symm

theorem sup (hy : M.Link y t) : M.Link (x ⊔ y) (fun n => s n ⊔ t n) :=
  (Tendsto.sup_nhds hx hy).congr fun _ => (M.ι_sup _ _).symm

theorem shift (a : ℝ) : M.Link (shift x a) (fun n => shift (s n) a) :=
  (Tendsto.shift hx tendsto_const_nhds).congr fun _ => (M.ι_shift _ _).symm

theorem len : Tendsto (fun n => e.v (s n)) atTop (𝓝 (len x)) :=
  (Tendsto.len hx).congr fun _ => M.len_ι _

theorem Δ (hy : M.Link y t) :
    Tendsto (fun n => M.env.Δ (s n) (t n)) atTop (𝓝 (dist x y)) :=
  Tendsto.dist hx hy

theorem act (g : Change a A B) : M.Link (X.act g x) (fun n => W.act g (s n)) :=
  M.act g hx

theorem perm (i : Row.Iso A B) : M.Link (X.perm i x) (fun n => W.perm i (s n)) :=
  hx.act _

theorem via (i : Rack.Iso R T) : M.Link (X.via i x) (fun n => W.via i (s n)) :=
  M.via i hx

theorem sum {z : X R B} {u} (h : Row.Match a.U A B) (hz : M.Link z u) :
    M.Link (X.sum h x z) (fun n => W.sum h (s n) (u n)) :=
  M.sum h hx hz

theorem ten {z : X T B} {u} (hz : M.Link z u) :
    M.Link (X.ten x z) (fun n => W.ten (s n) (u n)) :=
  M.ten hx hz

end

theorem swap {x : X (R*T) (A*B)} {s} (hx : M.Link x s) :
    M.Link (X.swap x) (fun n => W.swap (s n)) :=
  (hx.perm _).via _

theorem pr {x : X R (A+B)} {s} (hx : M.Link x s) (h : Row.Match a.U A B) :
    M.Link (X.pr h x) (fun n => W.pr h (s n)) :=
  M.pr h hx

theorem res {x : X R (A+B)} {s} (hx : M.Link x s) (h : Row.Match a.U A B) :
    M.Link (X.res h x) (fun n => W.res h (s n)) :=
  M.res h hx

end Link

theorem ι_act (g : Change a A B) (x : W R A) :
    M.ι (W.act g x) = X.act g (M.ι x) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).act g)

theorem ι_via (i : Rack.Iso R T) (x : W R A) :
    M.ι (W.via i x) = X.via i (M.ι x) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).via i)

theorem ι_sum (h : Row.Match a.U A B) (x : W R A) (y : W R B) :
    M.ι (W.sum h x y) = X.sum h (M.ι x) (M.ι y) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).sum h (M.link_ι y))

theorem ι_pr (h : Row.Match a.U A B) (x : W R (A+B)) :
    M.ι (W.pr h x) = X.pr h (M.ι x) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).pr h)

theorem ι_res (h : Row.Match a.U A B) (x : W R (A+B)) :
    M.ι (W.res h x) = X.res h (M.ι x) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).res h)

theorem ι_ten (x : W R A) (y : W T B) :
    M.ι (W.ten x y) = X.ten (M.ι x) (M.ι y) :=
  tendsto_nhds_unique (M.link_ι _) ((M.link_ι x).ten (M.link_ι y))

/-! ### Lifting a realizer -/

include M
open RowModel in
private theorem realizer (S : W.Realizer R) : Nonempty (X.Realizer R) := by
  let G (_ : ULift.{max 1 u} ℕ) := S.F
  refine ⟨{
    F := RowModel.pi G
    Rel := fun {A} x Z => ∃ (s : ℕ → W R A) (Y : ULift ℕ → S.F.Sub A),
      M.Link x s ∧ (∀ n, S.Rel (s n.down) (Y n)) ∧ Z = piSub G Y
    orig := fun A => piSub G (fun _ => S.orig A)
    total := fun x => ⟨_, _, _, M.link x, fun _ => S.r _, rfl⟩
    rel_zero := fun A => ⟨_, _, M.link_zero R A, fun _ => S.rel_zero A, rfl⟩
    sep := ?_
    orig_im := ?_
    stable := ?_
    rel_inf := ?_
    rel_sup := ?_
    rel_act := ?_
    rel_sum := ?_
    rel_pr := ?_
    rel_res := ?_
  }⟩
  · rintro _ _ _ _ _ ⟨_,_,hx,fx,rfl⟩ ⟨_,_,hy,fy,rfl⟩ h
    exact hx.le hy fun n => S.sep (fx ⟨n⟩) (fy ⟨n⟩) ((piSub_le G).mp h ⟨n⟩)
  · intro _ _ m hm
    rw [im_piSub, piSub_le]
    exact fun _ => S.orig_im m hm
  · rintro _ _ _ ⟨_,_,_,f,rfl⟩
    exact stable_piSub G fun n => S.stable (f n)
  · rintro _ _ _ _ _ ⟨_,_,hx,fx,rfl⟩ ⟨_,_,hy,fy,rfl⟩
    exact ⟨_, _, hx.inf hy, fun n => S.rel_inf (fx n) (fy n), inf_piSub ..⟩
  · rintro _ _ _ _ _ ⟨_,_,hx,fx,rfl⟩ ⟨_,_,hy,fy,rfl⟩
    exact ⟨_, _, hx.sup hy, fun n => S.rel_sup (fx n) (fy n), sup_piSub ..⟩
  · rintro _ _ g _ _ ⟨_,_,hx,f,rfl⟩
    exact ⟨_, _, hx.act g, fun n => S.rel_act g (f n), act_piSub ..⟩
  · rintro _ _ h _ _ _ _ ⟨_,_,hx,fx,rfl⟩ ⟨_,_,hy,fy,rfl⟩
    exact ⟨_, _, hx.sum h hy, fun n => S.rel_sum h (fx n) (fy n), sum_piSub ..⟩
  · rintro _ _ h _ _ ⟨_,_,hx,f,rfl⟩
    exact ⟨_, _, hx.pr h, fun n => S.rel_pr h (f n), pr_piSub ..⟩
  · rintro _ _ h _ _ ⟨_,_,hx,f,rfl⟩
    exact ⟨_, _, hx.res h, fun n => S.rel_res h (f n), res_piSub ..⟩

/-! ### All laws transport -/

variable [WAlgebra W]

local notation "ℓ" => M.link

theorem algebra (he : Law e) : WAlgebra X where
  valid R := M.realizer (W.model R)
  rate_one := M.env.rate_one he
  act_token x s :=
    ((ℓ x).act _).eq ((ℓ x).shift s) fun _ => WAlgebra.act_token _ s
  via_refl x :=
    ((ℓ x).via _).eq (ℓ x) fun _ => WAlgebra.via_refl _
  via_trans i j x :=
    ((ℓ x).via _).eq (((ℓ x).via i).via j) fun _ => WAlgebra.via_trans i j _
  via_zero i A :=
    ((M.link_zero _ A).via i).eq (M.link_zero _ _) fun _ => WAlgebra.via_zero i A
  via_inf i x y :=
    (((ℓ x).inf (ℓ y)).via i).eq (((ℓ x).via i).inf ((ℓ y).via i))
      fun _ => WAlgebra.via_inf i _ _
  via_sup i x y :=
    (((ℓ x).sup (ℓ y)).via i).eq (((ℓ x).via i).sup ((ℓ y).via i))
      fun _ => WAlgebra.via_sup i _ _
  via_act i g x :=
    (((ℓ x).act g).via i).eq (((ℓ x).via i).act g) fun _ => WAlgebra.via_act i g _
  via_sum i h x y :=
    (((ℓ x).sum h (ℓ y)).via i).eq (((ℓ x).via i).sum h ((ℓ y).via i))
      fun _ => WAlgebra.via_sum i h _ _
  via_pr i h x :=
    (((ℓ x).pr h).via i).eq (((ℓ x).via i).pr h) fun _ => WAlgebra.via_pr i h _
  via_res i h x :=
    (((ℓ x).res h).via i).eq (((ℓ x).via i).res h) fun _ => WAlgebra.via_res i h _
  via_ten i j x y :=
    (((ℓ x).ten (ℓ y)).via _).eq (((ℓ x).via i).ten ((ℓ y).via j))
      fun _ => WAlgebra.via_ten i j _ _
  act_ten g f x y :=
    (((ℓ x).ten (ℓ y)).act _).eq (((ℓ x).act g).ten ((ℓ y).act f))
      fun _ => WAlgebra.act_ten g f _ _
  ten_zero R T A B :=
    ((M.link_zero R A).ten (M.link_zero T B)).eq (M.link_zero _ _)
      fun _ => WAlgebra.ten_zero R T A B
  ten_unit x :=
    ((((ℓ x).ten (M.link_zero 1 1)).perm _).via _).eq (ℓ x)
      fun _ => WAlgebra.ten_unit _
  unit_ten x :=
    ((((M.link_zero 1 1).ten (ℓ x)).perm _).via _).eq (ℓ x)
      fun _ => WAlgebra.unit_ten _
  ten_assoc x y z :=
    (((((ℓ x).ten (ℓ y)).ten (ℓ z)).perm _).via _).eq
      ((ℓ x).ten ((ℓ y).ten (ℓ z))) fun _ => WAlgebra.ten_assoc _ _ _
  ten_inf x y z :=
    ((ℓ x).ten ((ℓ y).inf (ℓ z))).eq (((ℓ x).ten (ℓ y)).inf ((ℓ x).ten (ℓ z)))
      fun _ => WAlgebra.ten_inf _ _ _
  ten_sup x y z :=
    ((ℓ x).ten ((ℓ y).sup (ℓ z))).eq (((ℓ x).ten (ℓ y)).sup ((ℓ x).ten (ℓ z)))
      fun _ => WAlgebra.ten_sup _ _ _
  ten_sum h x y z :=
    (((ℓ x).ten ((ℓ y).sum h (ℓ z))).perm _).eq
      (((ℓ x).ten (ℓ y)).sum (h.mul_left _) ((ℓ x).ten (ℓ z)))
      fun _ => WAlgebra.ten_sum h _ _ _
  ten_pr h x y :=
    ((ℓ x).ten ((ℓ y).pr h)).eq ((((ℓ x).ten (ℓ y)).perm _).pr (h.mul_left _))
      fun _ => WAlgebra.ten_pr h _ _
  ten_res h x y :=
    ((ℓ x).ten ((ℓ y).res h)).eq ((((ℓ x).ten (ℓ y)).perm _).res (h.mul_left _))
      fun _ => WAlgebra.ten_res h _ _

private abbrev core [p.Valid] (he : d.Reach e) (ha : AddTen e) : WCore X where
  toWAlgebra := M.algebra he.law
  toWKit := inferInstance
  swap_ten x y :=
    ((ℓ x).ten (ℓ y)).swap.eq' ((ℓ y).ten (ℓ x)) fun _ =>
      M.env.ι_opten he ha _ _
  len_grade h x :=
    eq_lim (ℓ x).len
      ((((ℓ x).pr h).len.const_mul _).add (((ℓ x).res h).len.const_mul _))
      fun _ => he.law.grade h _
  len_sum h x y :=
    eq_lim ((ℓ x).sum h (ℓ y)).len
      (((ℓ x).len.const_mul _).add ((ℓ y).len.const_mul _))
      fun _ => he.law.sum h _ _
  len_act g x :=
    eq_lim ((ℓ x).act g).len
      ((ℓ x).len.add ((M.link_zero _ _).act g).len) fun _ => he.law.act g _
  len_via i x :=
    eq_lim ((ℓ x).via i).len (ℓ x).len fun _ => he.law.via i _
  len_ten x y :=
    eq_lim ((ℓ x).ten (ℓ y)).len ((ℓ x).len.add (ℓ y).len) fun _ => ha _ _
  dist_sq_grade h x y :=
    le_of_tendsto_of_tendsto'
      ((((((ℓ x).pr h).Δ ((ℓ y).pr h)).pow 2).const_mul _).add
        (((((ℓ x).res h).Δ ((ℓ y).res h)).pow 2).const_mul _))
      (((ℓ x).Δ (ℓ y)).pow 2)
      fun _ => M.env.Δ_sq_grade he h _ _
  dist_sq_sum h x y z t :=
    eq_lim
      ((((ℓ x).sum h (ℓ y)).Δ ((ℓ z).sum h (ℓ t))).pow 2)
      (((((ℓ x).Δ (ℓ z)).pow 2).const_mul _).add
        ((((ℓ y).Δ (ℓ t)).pow 2).const_mul _))
      fun _ => M.env.Δ_sq_sum he h _ _ _ _
  dist_act g x y :=
    eq_lim (((ℓ x).act g).Δ ((ℓ y).act g)) ((ℓ x).Δ (ℓ y))
      fun _ => M.env.Δ_act he g _ _
  dist_via i x y :=
    eq_lim (((ℓ x).via i).Δ ((ℓ y).via i)) ((ℓ x).Δ (ℓ y))
      fun _ => M.env.Δ_via he i _ _
  dist_ten_left x y z :=
    eq_lim (((ℓ x).ten (ℓ y)).Δ ((ℓ x).ten (ℓ z))) ((ℓ y).Δ (ℓ z))
      fun _ => M.env.Δ_ten_left ha _ _ _
  dist_ten_right x y z :=
    eq_lim (((ℓ x).ten (ℓ z)).Δ ((ℓ y).ten (ℓ z))) ((ℓ x).Δ (ℓ y))
      fun _ => M.env.Δ_ten_right he ha _ _ _

end Extension

/-- At a reachable tensor-additive valuation, the full core exists with
a dense length-preserving homomorphism from the original algebra. -/
theorem exists_core_extension [WAlgebra W] [p.Valid]
    (he : d.Reach e) (ha : AddTen e) :
    ∃ (X : WOps a c) (_ : WCore X), Nonempty (Extension e X) := by
  obtain ⟨X, _, ⟨M⟩⟩ := exists_extension he ha
  exact ⟨X, M.core he ha, ⟨M⟩⟩

end WOps
end OAI.NumberTheory.BSD.C02
