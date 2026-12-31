module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tick
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain

/-!
# Prepaid posts

Posting a player, one can prepay to the standard amount, before
subtracting its voice-norm term. Keep the coefficient times radius
as its move amount throughout the local ticket calculations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p}
variable {f : Fork} {m : Type}

section
variable [Fintype m]

def spend (z a : ℝ) (σ : Vox n m) := a * ‖σ‖^2 / z

@[simp] lemma spend_zero (z) (σ : Vox n m) : spend z 0 σ = 0 := by simp [spend]

def bounce (f : Fork) (b : ℝ) (σ δ : Vox n m) :=
  b * (‖σ‖^2 / f.y - ‖δ‖^2 / f.s)

def tapPrice (z : ℝ) (Q R : Box n) (u v h : ℝ) (d : Box n) (σ τ : Vox n m) :=
  (h * tr (R * d) - ⟪τ, R * τ⟫ + 2 * ⟪σ, Q * τ⟫ - probeFee Q R u v / 2) / z

lemma tap_zero (z u v h d) (σ τ : Vox n m) :
    tapPrice z 0 0 u v h d σ τ = 0 := by simp [tapPrice,probeFee]

end

structure Post (H : Hall B T) (W : Wave B) (p : B.C.split) where
  b : Badge H
  key : Key W p
  hit : Bool
  u : ℝ

variable [NeZero n]

structure Cleared (p : B.C.split) (w : W.Dot p) (b : Badge H) (k : Key W p) : Prop where
  present : b.Present w
  wired : k.Wired w b.right
  proj : IsProj k.proj

lemma cleared_one (p : B.C.split) {w : W.Dot p} {b : Badge H} (e : b.Present w) :
    Cleared p w b 1 :=
  ⟨e,.one ..,.one⟩

/-- Move coefficient per unit squared weight. -/
def gap (f : Fork) (b : Badge H) (i : Bool) :=
  f.D i - b.factor f (f.z i) * b.τ

namespace Post

structure Pays (L : Leak H W) (w : W.Dot p) (f : Fork) (x : Post H W p)
    (pay rate : ℝ) : Prop where
  cleared : Cleared p w x.b x.key
  size : x.u ∈ Set.Ioc 0 x.b.weight
  rate_eq : x.u * gap f x.b x.hit = rate
  pay_le : pay ≤ rate * x.b.factor f (f.z x.hit) / f.z x.hit *
    tr (x.key.proj * x.b.d L w)

structure Echo (f : Fork) (x y : Post H W p) (a : ℝ) : Prop where
  fst : x.hit = true
  snd : y.hit = true
  tandem : Tandem p f x.b y.b
  eq : f.δ * fuse x.u y.u = a

structure TapOK (f : Fork) (x y : Post H W p) (R : Box n) : Prop where
  hit : x.hit = y.hit
  beam : x.b.beam ≠ y.b.beam
  whole : y.key.proj = 1
  herm : R.IsHermitian
  sep : R = 0 ∨ gap f y.b y.hit = 0

section
variable {b : Badge H} {i : Bool} {u a : ℝ} {k : Key W p}

lemma silent (clr : Cleared p w b k) (sz : u ∈ Set.Ioc 0 b.weight)
    (g : gap f b i = 0) :
    Pays (p:=p) L w f ⟨b,k,i,u⟩ 0 0 :=
  ⟨clr,sz,by simp [g],by simp⟩

lemma pays_one (p : B.C.split) (l : L.Nice) {w : W.Dot p}
    (e : b.Present w) (sz : u ∈ Set.Ioc 0 b.weight)
    (r : u * gap f b i = a)
    {D c} (h : D * c ≤ a * b.factor f (f.z i) / f.z i) :
    Pays (p:=p) L w f ⟨b,1,i,u⟩ (D * (c * tr (b.d L w))) a := by
  refine ⟨cleared_one _ e,sz,r,?_⟩
  change _ ≤ _ * tr (1 * b.d L w)
  rw [one_mul, ← mul_assoc D]
  exact mul_le_mul_of_nonneg_right h (tr_nonneg (b.d_pos l w))

end

lemma Pays.bound [Fintype m] {x : Post H W p} {a r} (s : Pays L w f x a r)
    (σ : Vox n m) :
    a - spend (f.z x.hit) r σ ≤
      (x.b.stat L w x.key x.u f x.hit).amount (f.z x.hit) (f.D x.hit) σ := by
  refine (sub_le_sub_right s.pay_le _).trans (le_of_eq ?_)
  rw [← s.rate_eq]
  simp only [spend,gap,Stat.amount,Stat.bump,Badge.stat]
  ring

def tapped (L : Leak H W) (w : W.Dot p) (f : Fork)
    (x y : Post H W p) (Q R : Box n) [Fintype m] :=
  tapPrice (m:=m) (f.z y.hit) Q R x.u y.u (y.b.factor f (f.z y.hit)) (y.b.d L w)

omit [NeZero n] in
@[simp] lemma tapped_zero [Fintype m] (x y : Post H W p) (σ τ : Vox n m) :
    tapped L w f x y 0 0 σ τ = 0 :=
  tap_zero ..

lemma back {I : Type} [Fintype I] (x : I → Post H W p) (pay rate : I → ℝ)
    (pre : ∀ i, Pays L w f (x i) (pay i) (rate i))
    (inj : Function.Injective (fun i => (x i).b.index))
    {a b c d : I} (ne : a ≠ b) {r} (e : Echo f (x a) (x b) r)
    (Q R : Box n) (ok : TapOK f (x c) (x d) R)
    (bonus v : ℝ) (cost : v ≤ (∑ i, pay i) + bonus)
    (test : ∀ {m : Type} [Fintype m] {A : Bool → Audio w m} {σ : I → Vox n m} {δ},
      (∀ i, Sung p (A (x i).hit) (x i).b (x i).key (σ i)) →
      Duo p (A false) (x a).b (x b).b (x a).key (x b).key δ →
      (∑ i, spend (f.z (x i).hit) (rate i) (σ i)) + bonus ≤
        bounce f r (σ a - σ b) δ + tapped L w f (x c) (x d) Q R (σ c) (σ d)) :
    L.Backed w v := by
  let k : Ticket H W p I := {
    f := f
    hit i := (x i).hit
    a := a
    c := b
    ne := ne
    astop := e.fst
    cstop := e.snd
    b i := (x i).b
    key i := (x i).key
    u i := (x i).u
    probe := ⟨c,d,Q,R⟩
  }
  refine .inr ⟨I,inferInstance,k,?_,?_⟩
  · have n : c ≠ d := fun h => ok.beam (congrArg (fun i => (x i).b.beam) h)
    exact {
      injective := inj
      present i := (pre i).cleared.present
      weight i := (pre i).size.2
      wired i := (pre i).cleared.wired
      relay := e.tandem
      probe := ok.beam
      slate := ⟨fun i => (pre i).size.1, fun i => (pre i).cleared.proj,
        n,ok.hit,ok.whole,ok.herm,ok.sep⟩
    }
  · intro m _ A σ δ heard
    have j := test (A:=A) (σ:=σ) (δ:=δ) heard.song heard.relay
    rw [← e.eq] at j
    rw [Slate.amount,add_assoc]
    refine cost.trans ?_
    rw [← sub_add_cancel (∑ i, pay i) (∑ i, spend (f.z (x i).hit) (rate i) (σ i)),add_assoc,
      ← Finset.sum_sub_distrib]
    exact add_le_add (Finset.sum_le_sum (fun i _ => (pre i).bound _)) j

end Post

end OAI.NumberTheory.Langlands.BlochKato.SW
