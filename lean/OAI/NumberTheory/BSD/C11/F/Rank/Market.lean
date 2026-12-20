module

public import OAI.NumberTheory.BSD.C11.F.Rank.Quote
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.AG.VB.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import OAI.NumberTheory.BSD.C11.F.Rank.Price
public import OAI.NumberTheory.BSD.AG.Rel.Serre
import OAI.NumberTheory.BSD.AG.VB.Subquot
import OAI.NumberTheory.BSD.AG.VB.Triv
import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB
variable {X Y : Space}

def bagSetoid (X : Space) : Setoid (VB X) where
  r A B := Nonempty (A ≃ᵥ B)
  iseqv := ⟨fun A => ⟨.refl A⟩, Nonempty.map Iso.symm, Nonempty.map2 Iso.trans⟩

/-- Isomorphism classes of vector bundles. -/
def Bag (X : Space) := Quotient (bagSetoid X)

namespace Bag

def assoc (A B C : VB X) : (A.prod B).prod C ≃ᵥ A.prod (B.prod C) where
  hom := ((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))
  inv := ((fst _ _).prod ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _))
  inv_hom := by
    simp only [Hom.prod_comp, fst_prod, snd_prod, Hom.assoc]
    rw [← Hom.prod_comp, prod_fst_snd, Hom.id_comp, prod_fst_snd]
  hom_inv := by
    simp only [Hom.prod_comp, fst_prod, snd_prod, Hom.assoc]
    rw [← Hom.prod_comp, prod_fst_snd, Hom.id_comp, prod_fst_snd]

def comm (A B : VB X) : A.prod B ≃ᵥ B.prod A where
  hom := (snd _ _).prod (fst _ _)
  inv := (snd _ _).prod (fst _ _)
  inv_hom := by rw [Hom.prod_comp, snd_prod, fst_prod, prod_fst_snd]
  hom_inv := by rw [Hom.prod_comp, snd_prod, fst_prod, prod_fst_snd]

def zero_left (A : VB X) : (zero X).prod A ≃ᵥ A where
  hom := snd _ _
  inv := inr _ _
  inv_hom := by
    simpa only [(isZero_zero X).to (inl _ A), Hom.zero_comp, zero_add] using
      inl_fst_add_inr_snd (zero X) A
  hom_inv := snd_inr

def piSucc {n : ℕ} (E : Fin (n+1) → VB X) :
    pi E ≃ᵥ (E 0).prod (pi (fun i : Fin n => E i.succ)) where
  hom := (proj _ 0).prod (.pi (fun i => proj _ i.succ))
  inv := .pi (Fin.cons (fst _ _) (fun i => (proj _ i).comp (snd _ _)))
  inv_hom := by
    rw [Hom.pi_comp]
    refine pi_ext fun i => ?_
    rw [proj_pi, Hom.comp_id]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero, fst_prod]
    | succ i => rw [Fin.cons_succ, Hom.assoc, snd_prod, proj_pi]
  hom_inv := by
    rw [Hom.prod_comp, proj_pi, Fin.cons_zero, Hom.pi_comp]
    simp only [proj_pi, Fin.cons_succ]
    rw [← Hom.pi_comp, pi_proj, Hom.id_comp, prod_fst_snd]

variable {A B C : VB X}

def mk : VB X → Bag X := Quotient.mk _

lemma exists_rep (a : Bag X) : ∃ A, mk A = a := Quotient.exists_rep _

lemma eq_iff : mk A = mk B ↔ Nonempty (A ≃ᵥ B) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma iso (i : A ≃ᵥ B) : mk A = mk B := eq_iff.mpr ⟨i⟩

instance : Zero (Bag X) := ⟨mk (zero X)⟩

instance : Add (Bag X) := ⟨Quotient.lift₂ (fun A B => mk (A.prod B))
  (fun _ _ _ _ i j => eq_iff.mpr (Nonempty.map2 Iso.prod i j))⟩

lemma mk_prod (A B : VB X) : mk (A.prod B) = mk A + mk B := rfl

lemma mk_zero : mk (zero X) = 0 := rfl

instance : AddCommMonoid (Bag X) where
  add_assoc a b c := by
    obtain ⟨A,rfl⟩ := exists_rep a
    obtain ⟨B,rfl⟩ := exists_rep b
    obtain ⟨C,rfl⟩ := exists_rep c
    exact iso (assoc A B C)
  add_comm a b := by
    obtain ⟨A,rfl⟩ := exists_rep a
    obtain ⟨B,rfl⟩ := exists_rep b
    exact iso (comm A B)
  zero_add a := by
    obtain ⟨A,rfl⟩ := exists_rep a
    exact iso (zero_left A)
  add_zero a := by
    obtain ⟨A,rfl⟩ := exists_rep a
    exact iso ((comm A _).trans (zero_left A))
  nsmul := nsmulRec

lemma mk_isZero (h : A.IsZero) : mk A = 0 :=
  iso ⟨0,0, by simp [h.to], by simp [(isZero_zero X).to]⟩

lemma mk_pi_const (n : ℕ) (A : VB X) :
    mk (pi (fun _ : Fin n => A)) = n • mk A := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    refine mk_isZero (isZero_iff.mpr ?_)
    exact pi_ext (fun i => i.elim0)
  | succ n ih =>
    rw [iso (piSucc _), mk_prod, ih, succ_nsmul']

/-- SES on classes. -/
inductive Step : Bag X → Bag X → Bag X → Prop
  | ses {A B C : VB X} {i : A ⟶ᵥ B} {p : B ⟶ᵥ C} :
      SES i p → Step (mk A) (mk B) (mk C)

variable {a b c : Bag X}

lemma step_add (a b : Bag X) : Step a (a+b) b := by
  obtain ⟨A,rfl⟩ := exists_rep a
  obtain ⟨B,rfl⟩ := exists_rep b
  exact .ses (ses_inl_snd A B)

lemma Step.add {a' b' c' : Bag X} (h : Step a b c) (h' : Step a' b' c') :
    Step (a+a') (b+b') (c+c') := by
  cases h with | ses h =>
  cases h' with | ses h' =>
  exact .ses (h.prod h')

def market (X : Space) : C11.QuoteMarket (Bag X) where
  o := mk (0 : Line X).vb
  ses := Step
  split := step_add
  sum := Step.add

/-- Pullback along f and twist by a line. -/
def send (f : AG.Hom Y X) (L : Line Y) : Bag X →+ Bag Y where
  toFun := Quotient.lift (fun A => mk ((A.pull f).twist L)) (by
    rintro _ _ ⟨i⟩; exact iso ((i.pull f).twist L))
  map_zero' := mk_isZero (fun p => isZero_zero X (f.point p))
  map_add' a b := by
    obtain ⟨A,rfl⟩ := exists_rep a
    obtain ⟨B,rfl⟩ := exists_rep b
    exact iso (isoProdTwist (A.pull f) (B.pull f) L)

lemma send_line (f : AG.Hom Y X) (L : Line Y) (M : Line X) :
    send f L (mk M.vb) = mk (L + M.pull f).vb := by
  rw [add_comm]
  exact iso (isoLineTwist (M.pull f) L)

lemma Step.send (h : Step a b c) (f : AG.Hom Y X) (L : Line Y) :
    Step (send f L a) (send f L b) (send f L c) := by
  cases h with
  | ses h => exact .ses ((h.pull f).twist L)

variable {I J K D N : VB X}

private lemma ev {f : B ⟶ᵥ C} {g : A ⟶ᵥ B} {k : A ⟶ᵥ C}
    (h : f.comp g = k) (p) (x) :
    f.fiber p (g.fiber p x) = k.fiber p x :=
  congrArg (fun m => m.fiber p x) h

/-- Kernel of the composite, with its two-step filtration. -/
lemma chain_ker {i : I ⟶ᵥ B} {s : B ⟶ᵥ C}
    {j : J ⟶ᵥ C} {t : C ⟶ᵥ D} (hi : SES i s) (hj : SES j t) :
    ∃ (N : VB X) (n : N ⟶ᵥ B), SES n (t.comp s) ∧ Step (mk I) (mk N) (mk J) := by
  obtain ⟨N,n,h⟩ := (hj.surj.comp hi.surj).ker
  obtain ⟨l,hl⟩ := h.exists_lift i (by rw [Hom.assoc, hi.comp_zero, Hom.comp_zero])
  obtain ⟨r,hr⟩ := hj.exists_lift (s.comp n) (by rw [← Hom.assoc, h.comp_zero])
  have hr' p x : j.fiber p (r.fiber p x) = s.fiber p (n.fiber p x) := ev hr p x
  refine ⟨N,n,h,.ses (show SES l r from ⟨?_,?_,?_⟩)⟩
  · exact Hom.Inj.of_comp (g := n) (by rw [hl]; exact hi.inj)
  · intro p x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (hi.exact p _).mp (by rw [← hr' p x, hx, map_zero])
      exact ⟨y,h.inj p ((ev hl p y).trans hy)⟩
    · rintro ⟨y,rfl⟩
      apply hj.inj
      rw [hr', ev hl, map_zero]
      exact ev hi.comp_zero p y
  · intro p y
    obtain ⟨x,hx⟩ := hi.surj p (j.fiber p y)
    have hx' : t.fiber p (s.fiber p x) = 0 := by
      rw [hx]; exact ev hj.comp_zero p y
    obtain ⟨z,hz⟩ := (h.exact p x).mp hx'
    exact ⟨z, hj.inj p (by rw [hr', hz, hx])⟩

/-- Lift s along t. The pullback of the second sequence splits,
giving this SES. -/
lemma rotate {n : N ⟶ᵥ B} {s : B ⟶ᵥ D} {k : K ⟶ᵥ A} {t : A ⟶ᵥ D}
    (hn : SES n s) (hk : SES k t)
    (g : B ⟶ᵥ A) (hg : t.comp g = s) :
    Step (mk N) (mk B + mk K) (mk A) := by
  obtain ⟨h, hh⟩ := hk.exists_lift (g.comp n) (by rw [← Hom.assoc, hg, hn.comp_zero])
  have hh' p x : k.fiber p (h.fiber p x) = g.fiber p (n.fiber p x) := ev hh p x
  refine .ses (show SES (n.prod h) (g.coprod (-k)) from ⟨?_,?_,?_⟩)
  · exact Hom.Inj.of_comp (g := fst _ _) (by rw [fst_prod]; exact hn.inj)
  · intro p x
    constructor
    · let y := (prodFiber B K p x).1
      let z := (prodFiber B K p x).2
      intro hx
      have he : g.fiber p y = k.fiber p z := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hx)
      have hy : s.fiber p y = 0 := by
        rw [← ev hg, he]; exact ev hk.comp_zero p z
      obtain ⟨w, hw⟩ := (hn.exact p y).mp hy
      have hz : h.fiber p w = z := hk.inj p (by rw [hh', hw, he])
      exact ⟨w, by rw [Hom.prod_fiber, hw, hz]; exact (prodFiber B K p).symm_apply_apply x⟩
    · rintro ⟨w,rfl⟩
      rw [Hom.coprod_fiber, Hom.prod_fiber, LinearEquiv.apply_symm_apply]
      change g.fiber p (n.fiber p w) + - k.fiber p (h.fiber p w) = 0
      rw [← sub_eq_add_neg]
      exact sub_eq_zero.mpr (hh' p w).symm
  · intro p x
    obtain ⟨y,hy⟩ := hn.surj p (t.fiber p x)
    have hz : t.fiber p (g.fiber p y - x) = 0 := by rw [map_sub, ev hg, hy, sub_self]
    obtain ⟨z,hz⟩ := (hk.exact p _).mp hz
    refine ⟨(prodFiber B K p).symm (y,z), ?_⟩
    rw [Hom.coprod_fiber, LinearEquiv.apply_symm_apply]
    change g.fiber p y + - k.fiber p z = x
    rw [← sub_eq_add_neg, hz, sub_sub_cancel]

section Seed
variable {α : Type*} (stock : α → VB X)

/-- Iterated extension by stock on the list. -/
inductive Build : VB X → List α → Prop
  | nil : Build (zero X) []
  | unit (a : α) : Build (stock a) [a]
  | iso {A B : VB X} {l} : (A ≃ᵥ B) → Build A l → Build B l
  | append {A B C : VB X} {i : A ⟶ᵥ B} {p : B ⟶ᵥ C} {l r} :
      SES i p → Build A l → Build C r → Build B (l ++ r)

variable (cost : α → ℝ)

/-- No negative cost filtration of a trivial bundle. -/
def Fair : Prop :=
  ∀ (n : ℕ) (l : List α), Build stock (pi (fun _ : Fin n => (0 : Line X).vb)) l →
    0 ≤ (l.map cost).sum

variable {stock cost}

lemma Fair.prices (h : Fair stock cost) :
    ∃ p : (market X).Prices, ∀ u, p.q (mk (stock u)) (cost u) := by
  let q := fun x t => ∃ l : List α, t = (l.map cost).sum ∧
    ∀ A, mk A = x → Build stock A l
  have build (A : VB X) (l) (h : Build stock A l) :
      q (mk A) (l.map cost).sum := by
    refine ⟨l, rfl, fun B he => ?_⟩
    obtain ⟨i⟩ := eq_iff.mp he.symm
    exact .iso i h
  have hf : (market X).Feasible q := by
    refine ⟨?_, build (zero X) [] .nil, ?_⟩
    · rintro a b c x y hs ⟨l,rfl,hl⟩ ⟨r,rfl,hr⟩
      cases hs with
      | @ses A B C i p hs =>
        simpa only [List.map_append, List.sum_append] using
          build B (l++r) (.append hs (hl A rfl) (hr C rfl))
    · rintro n t ⟨l,rfl,hl⟩
      exact h n l (hl _ (mk_pi_const ..))
  obtain ⟨p,hp⟩ := hf.extend
  exact ⟨p, fun u => hp _ _ (by simpa using build _ [u] (.unit u))⟩

end Seed

end Bag
end OAI.NumberTheory.BSD.AG.VB

end

noncomputable section

namespace OAI.NumberTheory.BSD.C11.Tariff
open AG VB Bag AuxGeom
open Frame2 (std)
open scoped AuxFast Quaternion

section Geometry
variable {X Y : Space}

def asset (L : Line X) : Bag X := mk L.vb

lemma pencil_ses (W H : Line X) (h : H.Pencil) :
    ∃ (i : (W-H-H).vb ⟶ᵥ (W-H).vb.prod (W-H).vb)
      (p : (W-H).vb.prod (W-H).vb ⟶ᵥ W.vb), SES i p :=
  ⟨_, _, h.ses_link (isoLineTwist' (sub_add_cancel _ _))
    (isoLineTwist' (sub_add_cancel _ _))⟩

lemma pencil_step (L H : Line X) (h : H.Pencil) :
    Step (asset (L-H)) (asset L + asset L) (asset (L+H)) := by
  obtain ⟨i,p,h⟩ := pencil_ses (L+H) H h
  simpa only [add_sub_cancel_right, mk_prod, asset] using Step.ses h

/--
Three pencil rotation. To reverse the H-pencil move ending at W,
compare with the Q-pencil ending at W, preceded by two copies of
a P-pencil. The latter tower gives a bundle N as cumulative kernel.
We require replacing the last quotient W by two copies of W-H,
while adding W-H-H to the initial stock.
-/
def Bridge (W H P Q : Line X) : Prop :=
  let U := W-Q-P
  let d (L : Line X) := asset L + asset L
  ∃ N : Bag X, Step (d (U-P)) N (asset (W-Q-Q)) ∧
    Step N (d U + d U + asset (W-H-H)) (d (W-H))

lemma Bridge.send {W H P Q : Line X} (h : Bridge W H P Q)
    (f : AG.Hom Y X) (L : Line Y) :
    Bridge (L + W.pull f) (H.pull f) (P.pull f) (Q.pull f) := by
  obtain ⟨N,h₁,h₂⟩ := h
  refine ⟨Bag.send f L N, ?_⟩
  simpa only [asset, map_add, send_line, Line.sub_pull, add_sub_assoc] using
    And.intro (h₁.send f L) (h₂.send f L)

def four (L : Line X) : VB X :=
  let V := L.vb.prod L.vb
  V.prod V

lemma four_twist (L M : Line X) :
    (four L).twist M = four (L+M) := by
  simp only [four, prod_twist, line_twist]

/-- Serre lift gives a bridge with high powers. -/
lemma exists_bridge {S : Shape} (W H P Q : Line S.sp)
    (h : H.Pencil) (hp : P.Pencil) (hq : Q.Pencil) (hs : SerreOK (P+Q)) :
    ∃ n : ℕ, Bridge W H (n • P) (n • Q) := by
  obtain ⟨k,t,ht⟩ := pencil_ses W H h
  obtain ⟨n,hn⟩ := (hs.lift ht.surj (four W)).exists
  rw [four_twist, smul_add, add_comm (n • P), ← sub_eq_add_neg, ← sub_sub] at hn
  obtain ⟨i,p,hi⟩ := pencil_ses (W - n • Q) (n • P) (hp.pow n)
  obtain ⟨j,q,hj⟩ := pencil_ses W (n • Q) (hq.pow n)
  obtain ⟨N,_,hN,hstep⟩ := chain_ker (hi.prod hi) hj
  obtain ⟨g,hg⟩ := hn (q.comp (prodMap p p))
  exact ⟨n, mk N, hstep, Bag.rotate hN ht g hg⟩

lemma two_pencil {S : Shape} (x : Map S M) :
    Nonempty ((2:ℕ) • θ x).Pencil := by
  have h := (Curve.pencil _).pull x.raw
  rw [Line.nsmul_pull] at h
  exact ⟨h⟩

/-- Bridge on two channels via the surface. -/
lemma two_bridge [Serre] {S : Shape} (W : Line S.sp) (x y : Map S M) :
    ∃ n : ℕ, Bridge W (2 • θ (x+y)) (n • (2 • θ x)) (n • (2 • θ y)) := by
  let a : Map (pow (Fin 2)) M := Map.proj 0
  let b : Map (pow (Fin 2)) M := Map.proj 1
  have hs : SerreOK (2 • θ a + 2 • θ b) := by
    refine Serre.of_mat (n:=2) (f:=.id) (by decide) ?_ .id rfl rfl
    rw [mat_one, Fin.sum_univ_two, smul_add, Map.comp_id, Map.comp_id]
  obtain ⟨n,h⟩ := exists_bridge 0 (2 • θ (a+b)) _ _
    (two_pencil _).some (two_pencil _).some (two_pencil _).some hs
  use n
  simpa only [Line.zero_pull, add_zero, Line.nsmul_pull, θ_pull, Map.add_comp, a, b,
    Map.proj_pi, Matrix.cons_val_zero, Matrix.cons_val_one] using h.send (Map.pi ![x,y]).hom W

end Geometry

section Market
variable {κ : Type} [Fintype κ]

lemma pencil_letter (u : κ → ZI) : Nonempty (Double.line (.of u)).Pencil := by
  rw [Double.line_of]
  exact two_pencil _

lemma pencil_word (L H : Double κ) (h : H.line.Pencil) :
    (market _).ses (asset (L-H).line) (asset L.line + asset L.line) (asset (L+H).line) := by
  rw [map_sub, map_add]
  exact pencil_step _ _ h

variable (p : (market (pow κ).sp).Prices)

/-- Propagate existence of finite lower bounds in both directions
via pencil moves. -/
lemma word_price (c : Double κ → ℝ) (offer : ∀ L, p.q (asset L.line) (c L))
    (W : Double κ) : ∃ t, p.Price (asset W.line) t := by
  let low := fun L : Double κ => ∃ t, p.Lower (asset L.line) t
  suffices low W from this.elim fun _ ht => p.exists_price ht (offer W)
  have hz : low 0 := ⟨0, by rw [map_zero]; exact p.lower_o⟩
  suffices ∀ L, low L → low (L + W) by simpa only [zero_add] using this 0 hz
  induction W using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    rintro L ⟨t,ht⟩
    refine ⟨t + t - c (L - .of u), fun s hs => sub_le_iff_le_add'.mpr ?_⟩
    exact p.lower_add ht ht (p.step (pencil_word L _ (pencil_letter u).some) (offer _) hs)
  | neg u _ =>
    rintro L ⟨t,ht⟩
    rw [← sub_eq_add_neg]
    refine ⟨t + t - c (L + .of u), fun s hs => sub_le_iff_le_add.mpr ?_⟩
    exact p.lower_add ht ht (p.step (pencil_word L _ (pencil_letter u).some) hs (offer _))
  | add _ _ ih jh =>
    intro L h
    rw [← add_assoc]
    exact jh _ (ih _ h)

variable (q : Double κ → ℝ) (price : ∀ L, p.Price (asset L.line) (q L))
include price

lemma convex_price (H : Double κ) (h : H.line.Pencil) (L : Double κ) :
    2 * q L ≤ q (L+H) + q (L-H) := by
  rw [two_mul, add_comm (q (L+H))]
  exact (p.price_add (price L) (price L)).lower
    (p.step (pencil_word L H h) (price _).offer (price _).offer)

lemma pic_price (L K : Double κ) (h : L.pic = K.pic) : q L = q K := by
  obtain ⟨e⟩ := Pic.cl_eq.mp (show Pic.cl L.line = Pic.cl K.line from h)
  have ha : asset L.line = asset K.line := iso e.vb
  exact p.price_unique (price L) (by rw [ha]; exact price K)

lemma reverse_price (W H P Q : Double κ)
    (hp : ∀ L, 2 * q L = q (L+P) + q (L-P))
    (hq : ∀ L, 2 * q L = q (L+Q) + q (L-Q))
    (hb : Bridge W.line H.line P.line Q.line) :
    q W + q (W-H-H) ≤ 2 * q (W-H) := by
  obtain ⟨N,h₁,h₂⟩ := hb
  simp only [← map_sub] at h₁ h₂
  have d := fun L => p.price_add (price L) (price L)
  have pa := p.step h₁ (d _).offer (price _).offer
  have pb := p.step h₂ pa (d _).offer
  have bound := (p.price_add (p.price_add (d _) (d _)) (price _)).lower pb
  have hp' := hp (W-Q-P)
  have hq' := hq (W-Q)
  rw [sub_add_cancel] at hp' hq'
  linear_combination bound - 2 * hp' - hq'

end Market

variable {ι : Type} [Fintype ι]
local notation "Words" => Double (ι × Fin 2)

lemma pair_pen (u w : ι → ZI) (n : ℕ) :
    Nonempty (n • std.pair u w).line.Pencil := by
  rw [map_nsmul, Frame2.pair]
  exact ⟨(pencil_letter _).some.pow n⟩

lemma pair_bridge [Serre] (W : Words) (u w : ι → ZI) :
    ∃ n : ℕ, Bridge W.line (std.pair u w).line
      (n • std.pair u 0).line (n • std.pair 0 w).line := by
  simp only [map_nsmul, std.pair_zero, std.zero_pair]
  simp only [Frame2.pair, Double.col_of, Double.line_of, map_add]
  exact two_bridge ..

lemma pencil_eq [Serre] (v : Score ι) (z : ι → ℍ)
    (p : (market (pow (ι × Fin 2)).sp).Prices) (q : Words → ℝ)
    (price : ∀ L, p.Price (asset L.line) (q L))
    (hu : ∀ L, q L ≤ xy v z L)
    (L : Words) (letter) :
    2 * q L = q (L + .of letter) + q (L - .of letter) := by
  refine (convex_price p q price _ (pencil_letter _).some L).antisymm ?_
  obtain ⟨u,w,h⟩ : ∃ u w, std.pair u w = .of letter := ⟨_,_,std.pair_along letter⟩
  rw [← h]
  let H := std.pair u w
  obtain ⟨n,hb⟩ := pair_bridge (L+H) u w
  suffices q (L+H) + q (L+H-H-H) ≤ 2 * q (L+H-H) by
    rw [add_sub_cancel_right] at this
    exact this
  refine reverse_price p q price (L+H) H _ _ ?_ ?_ hb
  · refine affine v z q hu _ ?_ (convex_price p q price _ (pair_pen _ _ _).some)
    rw [xy, map_nsmul (y v z), y_pair, g_zero, smul_zero, mul_zero]
  · refine affine v z q hu _ ?_ (convex_price p q price _ (pair_pen _ _ _).some)
    rw [xy, map_nsmul (x v z), x_pair, g_zero, smul_zero, zero_mul]

public theorem exists_sound [Serre] (v : Score ι) (z : ι → ℍ) {β : ℝ} (hβ : 0 ≤ β)
    (h : Fair (fun L : Words => L.line.vb) (cost v z β)) :
    ∃ q, Sound v z q β := by
  obtain ⟨p,offer⟩ := h.prices
  choose q price using word_price p (cost v z β) offer
  have bound := fun L => (price L).lower (offer L)
  refine ⟨q, hβ, ?_, bound, pic_price p q price, pencil_eq v z p q price ?_⟩
  · refine ((bound 0).trans_eq (cost_zero ..)).antisymm ?_
    have h := (price 0).offer
    rw [map_zero] at h
    exact p.lower_o h
  · exact fun L => (bound L).trans (sub_le_self _ (mul_nonneg hβ (sq_nonneg _)))

end OAI.NumberTheory.BSD.C11.Tariff
