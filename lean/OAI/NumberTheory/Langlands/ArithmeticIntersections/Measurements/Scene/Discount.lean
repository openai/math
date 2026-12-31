module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.EndBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Capped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Lacing bills

When a connector is pre- or post-composed with a weave, expand labels along
the weave support. Pushing the resulting invoice onto the labels of the
original bill, the end inequality implies domination up to a toll.
For a strand, this also gives a comparison of capped prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

def SeqOK : Prop :=
  ∀ {A B C : Ports D} {I : Type} [Finite I]
    {f : I → Mor A.obj B.obj} {g : I → Mor B.obj C.obj},
    Runnable good A B f → Runnable good B C g →
    p.arrow A C (fun i => f i ≫ₐ g i) ≤ p.arrow A B f * p.arrow B C g

variable {p w}
variable {I J : Type} [Finite I] [Finite J]
variable {X Y Z : Panel (p.canvas w)} {n : ℕ} {H : ℝ}

structure Discount (w : Finset (Book N)) (P : Probe p.data I) (Q : Probe p.data J) (n : ℕ) :
    Prop where
  price : P.price ≤ Q.price + ↑((p.tariff w).toll n)
  capped (hn : n = 1) (u) : p.capped u P ≤ p.capped u Q

lemma Discount.of_expansion {P : Probe p.data I} {Q : Probe p.data J}
    {K : Type} [Finite K] (R : Probe p.data K)
    (l : K → I) (r : K → J) (hl : n = 1 → Function.Injective l)
    (he : R.push l = P) (hle : R.push r ≤ Q.shift ((p.tariff w).toll n)) :
    Discount w P Q n := by
  subst P
  constructor
  · simpa using Probe.price_mono hle
  · intro hn u
    rw [capped_push _ _ _ (hl hn)]
    refine (p.capped_le_push u R r).trans (p.capped_mono u ?_)
    simpa [hn, tariff] using hle

lemma vert_leaf {U V : D} (hu : good U) (hv : good V) (f : I → Mor U V)
    {a b : ℝ} (h : a ≤ b) (t) :
    p.vert t (p.arrow (.leaf U a 0) (.leaf V b 0) f) =
      p.arrow (.leaf U (a+t) 0) (.leaf V (b+t) 0) f :=
  p.vert_arrow t (runs_leaf hu hv h f)

private lemma push_square {K L : Type} [Finite K] [Finite L] {a : I → J} {r : I → K}
    {f : J → L} {g : K → L} (h : Cartesian a r f g)
    (R : Probe p.data K) {P : Probe p.data J} {Q : Probe p.data L}
    {c} (h₀ : P.push f ≤ Q.shift c) :
    (P.pull a * R.pull r).push r ≤ (Q.pull g * R).shift c := by
  rw [Probe.projection, ← Probe.base_change h P, ← Probe.shift_mul, ← Probe.pull_shift]
  exact mul_le_mul_left (Probe.pull_mono _ h₀) _

namespace Lace

variable (hs : SeqOK p) (hw : (0,0) ∈ w) (hH : 0 ≤ H)

include hs hw hH

lemma pre (b : Lace X Y n) (hz : good Z.space.port) (m : Mat Y.space Z.space) :
    Discount w (p.bill H ⟨X,Z,b.matrix ≫ₛ m⟩) (p.bill H ⟨Y,Z,m⟩) n := by
  let l (i : b.S × Z.space.abc) := b.left i.1
  let r (i : b.S × Z.space.abc) := (b.right i.1, i.2)
  let f (y : Y.space.abc × Z.space.abc) := m y.1 y.2
  refine Discount.of_expansion (p.invoice H X Z l Prod.snd
    (fun i => b.a i.1 ≫ₐ f (r i))) (fun i => (l i,i.2)) r
    (fun hn _ _ e => Prod.ext (b.left_inj hn (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    (p.push_invoice H hH b.lower.port hz (b.gather_pre m)) ?_
  have cart : Cartesian Prod.fst r b.right Prod.fst :=
    ⟨fun _ => rfl, fun j k e => ⟨(j,k.2), ⟨rfl, Prod.ext e rfl⟩,
      fun _ h => Prod.ext h.1 (by have := congrArg Prod.snd h.2; exact this)⟩⟩
  let F := p.arrow (.leaf Y.space.port 0 0) (.leaf Z.space.port H 0) f
  let W := p.vert H (p.window' Z)
  change _ ≤ (F * (p.window Y).pull Prod.fst * W.pull Prod.snd).shift _
  rw [mul_comm F, mul_assoc]
  refine le_trans (Probe.push_mono r ?_) (push_square cart _ (b.lower_exchange hw))
  have ha := runs_leaf b.lower.port b.upper.port (le_refl 0) b.a
  have hf := runs_leaf b.upper.port hz hH f
  unfold instant F
  rw [invoice, Probe.pull_mul, Probe.pull_mul, p.pull_arrow ha, p.pull_arrow hf,
    ← Probe.pull_comp, ← Probe.pull_comp, mul_assoc, mul_mul_mul_comm]
  exact mul_le_mul_left (hs (ha.pull Prod.fst) (hf.pull r)) _

lemma post (b : Lace X Y n) (hz : good Z.space.port) (m : Mat Z.space X.space) :
    Discount w (p.bill H ⟨Z,Y,m ≫ₛ b.matrix⟩) (p.bill H ⟨Z,X,m⟩) n := by
  let l (i : b.S × Z.space.abc) := b.right i.1
  let r (i : b.S × Z.space.abc) := (i.2, b.left i.1)
  let f (x : Z.space.abc × X.space.abc) := m x.1 x.2
  refine Discount.of_expansion (p.invoice H Z Y Prod.snd l
    (fun i => f (r i) ≫ₐ b.a i.1)) (fun i => (i.2,l i)) r
    (fun hn _ _ e => Prod.ext (b.right_inj hn (Prod.mk.inj e).2) (Prod.mk.inj e).1)
    (p.push_invoice H hH hz b.upper.port (b.gather_post m)) ?_
  have cart : Cartesian Prod.fst r b.left Prod.snd :=
    ⟨fun _ => rfl, fun j k e => ⟨(j,k.1), ⟨rfl, Prod.ext rfl e⟩,
      fun _ h => Prod.ext h.1 (by have := congrArg Prod.fst h.2; exact this)⟩⟩
  let F := p.arrow (.leaf Z.space.port 0 0) (.leaf X.space.port H 0) f
  have he := p.vert_mono H (b.upper_exchange hw)
  unfold instant at he
  rw [vert_push, vert_mul, vert_leaf b.lower.port b.upper.port b.a le_rfl, zero_add,
    vert_pull, vert_shift] at he
  change _ ≤ (F * (p.window Z).pull Prod.fst * (p.vert H (p.window' X)).pull Prod.snd).shift _
  rw [mul_comm (F * _)]
  refine le_trans (Probe.push_mono r ?_) (push_square cart _ he)
  have ha := runs_leaf b.lower.port b.upper.port (le_refl H) b.a
  have hf := runs_leaf hz b.lower.port hH f
  unfold F
  rw [mul_comm, invoice, Probe.pull_mul, Probe.pull_mul, p.pull_arrow ha, p.pull_arrow hf,
    ← Probe.pull_comp, ← Probe.pull_comp, mul_assoc, mul_mul_mul_comm]
  exact mul_le_mul_left (hs (hf.pull r) (ha.pull Prod.fst)) _

end Lace

lemma weave_pre (hs : SeqOK p) (hw : (0,0) ∈ w) (hH : 0 ≤ H)
    (hx : X.Good) (hy : Y.Good) (hz : Z.Good)
    {f} (hf : Weave X Y f n) (m) :
    Discount w (p.bill H ⟨X,Z,f ≫ₛ m⟩) (p.bill H ⟨Y,Z,m⟩) n := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact Lace.pre hs hw hH ⟨g,hg,hx,hy⟩ hz.port m

lemma weave_post (hs : SeqOK p) (hw : (0,0) ∈ w) (hH : 0 ≤ H)
    (hx : X.Good) (hy : Y.Good) (hz : Z.Good)
    {f} (hf : Weave Y Z f n) (m) :
    Discount w (p.bill H ⟨X,Z,m ≫ₛ f⟩) (p.bill H ⟨X,Y,m⟩) n := by
  obtain ⟨g,hg,rfl⟩ := hf
  exact Lace.post hs hw hH ⟨g,hg,hy,hz⟩ hx.port m

lemma window_tag (X : Panel (p.canvas w)) : p.HasTag (0,0) (p.window X) id :=
  (HasTag.score ..).mul_left _

lemma window'_tag (X : Panel (p.canvas w)) : p.HasTag (0,0) (p.window' X) id :=
  (HasTag.score ..).mul_left _

lemma HasTag.vert {x} {P : Probe p.data I} {f : I → J}
    (h : p.HasTag x P f) (t) : p.HasTag (higher t x) (p.vert t P) f := by
  have := congrArg (p.vert t) h
  rwa [vert_mul, val_record, vert_score] at this

lemma bill_lower_tag (b : Block (p.canvas w)) : p.HasTag (0,0) (p.bill H b) Prod.fst :=
  (((window_tag b.lower).pull Prod.fst).mul_left _).mul_right _

lemma bill_upper_tag (b : Block (p.canvas w)) :
    p.HasTag (higher H (0,0)) (p.bill H b) Prod.snd :=
  (((window'_tag b.upper).vert H).pull Prod.snd).mul_left _

omit [Finite I] [Finite J] in
private lemma gather_product {K : Type} [Fintype K] {M : Type} [AddCommMonoid M]
    (f : (I × J) × K → M) (i) :
    gather Prod.fst f i = ∑ k, f (i,k) := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_eq_of_bijective
    (fun a => a.val.2)
    ⟨fun a b e => Subtype.ext (Prod.ext (a.property.trans b.property.symm) e),
      fun k => ⟨⟨(i,k),rfl⟩,rfl⟩⟩
    (by rintro ⟨⟨_,k⟩,rfl⟩; rfl)

lemma sew_price (h : SeqOK p)
    (hx : good X.space.port) (hy : good Y.space.port) {S : Space D} (hs : good S.port)
    (m : Mat X.space S) (n : Mat S Y.space)
    {H H'} (hH : 0 ≤ H) (hH' : 0 ≤ H') :
    (p.bill (H+H') ⟨X,Y,m ≫ₛ n⟩).price ≤
      (p.bill H ⟨X,.blank _ S,m⟩).price + (p.bill H' ⟨.blank _ S,Y,n⟩).price := by
  let K := (X.space.abc × Y.space.abc) × S.abc
  let l (k : K) := (k.1.1,k.2)
  let r (k : K) := (k.2,k.1.2)
  let f (k : K) := m k.1.1 k.2
  let g (k : K) := n k.2 k.1.2
  have cart : Cartesian l r Prod.snd Prod.fst :=
    ⟨fun _ => rfl, fun a b e =>
      ⟨((a.1,b.2),a.2), ⟨rfl, Prod.ext e rfl⟩, by rintro _ ⟨rfl,rfl⟩; rfl⟩⟩
  rw [← p.price_vert H (p.bill H' _)]
  refine le_trans ?_ ((bill_upper_tag _).price_join_le ((bill_lower_tag _).vert H) cart)
  rw [← p.push_invoice (H+H') (add_nonneg hH hH') hx hy
      (m := m ≫ₛ n) (l := Prod.fst ∘ l) (r := Prod.snd ∘ r)
      (f := fun k => f k ≫ₐ g k) (fun _ _ => gather_product ..), Probe.price_push]
  apply Probe.price_mono
  rw [← vert_pull, p.pull_bill H hH ⟨X,.blank _ S,m⟩ hx hs l,
    p.pull_bill H' hH' ⟨.blank _ S,Y,n⟩ hs hy r]
  change _ ≤ p.invoice H X (.blank _ S) _ _ f *
    p.vert H (p.invoice H' (.blank _ S) Y _ _ g)
  rw [invoice, invoice, invoice, window_blank, window'_blank, vert_mul, vert_mul]
  erw [vert_leaf hs hy g hH' H, zero_add, vert_pull, vert_pull, vert_vert, add_comm H' H]

  have one := Probe.pull_mono (Prod.snd ∘ l) (p.vert_mono H (p.record (0,0) id).one_le)
  rw [vert_one, Probe.pull_one] at one
  have aux {A F G x y t : Probe p.data K} (h : A ≤ F * G) (ht : 1 ≤ t) :
      A * x * y ≤ F * x * t * (G * t * y) := by
    calc
      _ ≤ F * G * x * y := mul_le_mul_left (mul_le_mul_left h _) _
      _ = F * x * 1 * (G * 1 * y) := by rw [mul_one, mul_one]; ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul_right ht _) (mul_le_mul_left (mul_le_mul_right ht _) _)
  exact aux (h (runs_leaf hx hs hH f) (runs_leaf hs hy (le_add_of_nonneg_right hH') g)) one

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
