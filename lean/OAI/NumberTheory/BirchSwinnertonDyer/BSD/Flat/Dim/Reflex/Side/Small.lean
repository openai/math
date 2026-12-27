module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Sim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Precision
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
Tiny tables via trivalent tests, for proving SIMD realizability.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side

open Cir
open scoped Classical
open Fintype (card)

variable {L Ω : Type} [Fintype L] [Masks L] [AddMonoid L]

/-- A supply of tests ensuring fake oracles have some property.
`V` delineates the event in which tested signals are fully determined. -/
public def Paid (c : ℕ) (P : Oracle Ω L → Prop) (V : Oracle Ω L → Ω → Prop)
    (sign : Ω → ℚ) : Prop :=
  ∃ s : Sheet Ω L, s.size ≤ c ∧ s.sign = sign ∧
    ∀ f, s.pass f → P f ∧ ∀ ω, V f ω → f.agrees s.ports ω

namespace Paid

variable {c d : ℕ} {P Q : Oracle Ω L → Prop} {V W : Oracle Ω L → Ω → Prop}
  {sign weight : Ω → ℚ}

public theorem imp (h : Paid c P V sign) (le : c ≤ d) (sg : ∀ ω, sign ω = weight ω)
    (go : ∀ f, P f → Q f ∧ ∀ ω, W f ω → V f ω) : Paid d Q W weight := by
  obtain ⟨s,hc,hs,hf⟩ := h
  refine ⟨s,hc.trans le,hs.trans (funext sg), fun f hp ↦ ?_⟩
  obtain ⟨hP,hV⟩ := hf f hp
  obtain ⟨hQ,hW⟩ := go f hP
  exact ⟨hQ, fun ω h ↦ hV ω (hW ω h)⟩

public theorem pi {I : Type} [Fintype I]
    {cost : I → ℕ} {P : I → Oracle Ω L → Prop} {V : I → Oracle Ω L → Ω → Prop}
    {sg : I → Ω → ℚ}
    (h : ∀ i, Paid (cost i) (P i) (V i) (sg i)) :
    Paid (∑ i, cost i) (fun f ↦ ∀ i, P i f) (fun f ω ↦ ∀ i, V i f ω)
      (fun ω ↦ ∏ i, sg i ω) := by
  choose s hc hs hf using h
  let w : Sheet Ω L :=
    { T := Σ i, (s i).T
      gate := fun it ↦ (s it.1).gate it.2
      read := fun it ↦ (s it.1).read it.2
      actual := fun it ↦ (s it.1).actual it.2 }
  refine ⟨w, ?_, funext fun ω ↦ ?_, fun f hp ↦ ?_⟩
  · simpa [w, Sheet.size] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hc i)
  · simp [← hs,w,Sheet.sign,Fintype.prod_sigma]
  · have get (i) := hf i f (fun t ↦ hp ⟨i,t⟩)
    refine ⟨fun i ↦ (get i).1, fun ω hω ↦ ?_⟩
    rintro _ ⟨⟨i,t⟩,j,rfl⟩
    exact (get i).2 ω (hω i) _ ⟨t,j,rfl⟩

public theorem both (h : Paid c P V sign) (k : Paid d Q W weight) :
    Paid (c+d) (fun f ↦ P f ∧ Q f) (fun f ω ↦ V f ω ∧ W f ω)
      (fun ω ↦ sign ω * weight ω) := by
  have pair := pi (I := Bool) (cost := fun b ↦ cond b c d) (P := fun b ↦ cond b P Q)
    (V := fun b ↦ cond b V W) (sg := fun b ↦ cond b sign weight)
    (by rintro (_|_); exact k; exact h)
  simpa [and_comm] using pair

lemma one (g : Gate3 L) (read : Fin 3 → Ω → L → Bool)
    (nz : ∀ ω l, g.atLane (fun i ↦ read i ω) l ≠ 0) :
    Paid 1 (fun f ↦ ∀ l, g.atLane (fun i ↦ f.run (read i)) l ≠ 0)
      (fun f ω ↦ ∀ i, f.run (read i) = read i ω)
      (fun ω ↦ ∏ l, g.atLane (fun i ↦ read i ω) l) := by
  let s : Sheet Ω L :=
    { T := Unit
      gate := fun _ ↦ g
      read := fun _ ↦ read
      actual := fun _ ω ↦ Finset.prod_ne_zero_iff.mpr (fun l _ ↦ nz ω l)}
  refine ⟨s,by simp [s, Sheet.size],funext fun ω ↦ by simp [s, Sheet.sign, Gate3.eval],fun f hp ↦ ?_⟩
  refine ⟨fun l ↦ Finset.prod_ne_zero_iff.mp (hp ()) l (Finset.mem_univ l),fun ω h ↦ ?_⟩
  rintro _ ⟨_,i,rfl⟩
  exact h i

lemma trivial (h : ∀ f, P f) : Paid 0 P V (fun _ ↦ 1) := by
  let s : Sheet Ω L :=
    { T := Empty
      gate := Empty.elim
      read := Empty.elim
      actual := fun t ↦ t.elim }
  refine ⟨s,by simp [s, Sheet.size], funext fun ω ↦ by simp [s, Sheet.sign],
    fun f _ ↦ ⟨h f, fun ω _ ↦ ?_⟩⟩
  rintro _ ⟨t,_⟩
  exact Empty.elim t

lemma binary (op : Bool → Bool → Bool) (d : L) (x y z : Ω → L → Bool)
    (ok : ∀ ω l, z ω l = op (x ω (l+d)) (y ω l)) :
    Paid 1 (fun f ↦ ∀ l, f.run z l = op (f.run x (l+d)) (f.run y l))
      (fun f ω ↦ f.run x = x ω ∧ f.run y = y ω) (fun _ ↦ 1) := by
  let g : Gate3 L :=
    { table := fun _ r ↦ if r 2 = op (r 0) (r 1) then 1 else 0
      small := by intros; split <;> simp
      shift := fun i ↦ if i = 0 then d else 0
      mask := fun _ ↦ false
      allowed := Masks.no }
  let read (i : Fin 3) := if i = 0 then x else if i = 1 then y else z
  have act (ω) (l) : g.atLane (fun i ↦ read i ω) l = 1 := by
    simp [Gate3.atLane,g,read,ok]
  refine (one g read (by simp [act])).imp le_rfl (by simp [act]) fun f hf ↦ ?_

  simp [Gate3.atLane,g,read] at hf
  refine ⟨hf, fun ω h i ↦ ?_⟩
  unfold read
  split
  · exact h.1
  split
  · exact h.2
  funext l
  rw [hf,h.1,h.2,ok]

lemma uni (x : Ω → L → Bool) (v : ℚ) (dig : Dig v)
    (nz : ∀ ω l, x ω l = true → v ≠ 0) :
    Paid 1 (fun f ↦ ∀ l, f.run x l = true → v ≠ 0)
      (fun f ω ↦ f.run x = x ω) (fun ω ↦ ∏ l, if x ω l then v else 1) := by
  let g : Gate3 L :=
    { table := fun _ r ↦ if r 0 then v else 1
      small := by intros; split; exact dig; simp
      shift := fun _ ↦ 0
      mask := fun _ ↦ false
      allowed := Masks.no }
  refine (one g (fun _ ↦ x) ?_).imp le_rfl (by simp [Gate3.atLane,g]) fun f h ↦
    ⟨?_, fun _ k _ ↦ k⟩
  · intro ω l
    cases hx : x ω l
    · simp [Gate3.atLane,g,hx]
    · simpa [Gate3.atLane,g,hx] using nz _ _ hx

  · intro l hl
    simpa [Gate3.atLane,g,hl] using h l

variable {I : Type} (x : I → Ω → L → Bool) (d : I → L)

def matchS (b : I → Bool) (s : Finset I) (ω : Ω) (l : L) : Bool :=
  decide (∀ i ∈ s, x i ω (l + d i) = b i)

lemma matcher (b : I → Bool) (s : Finset I) :
    Paid s.card (fun f ↦ ∀ l, f.run (matchS x d b s) l = true ↔
      ∀ i ∈ s, f.run (x i) (l + d i) = b i)
      (fun f ω ↦ ∀ i, f.run (x i) = x i ω) (fun _ ↦ 1) := by
  induction s using Finset.induction_on with
  | empty =>
    apply trivial
    rw [show matchS x d b ∅ = fun _ _ ↦ true by ext; simp [matchS]]
    simp [Oracle.const]
  | @insert i s hi ih =>
    refine (ih.both (binary (fun p q ↦ p == b i && q) (d i) (x i)
      (matchS x d b s) (matchS x d b (insert i s)) ?_)).imp (by simp [hi]) (by simp) ?_
    · intros; apply Bool.eq_iff_iff.mpr; simp [matchS]
    · rintro f ⟨hf,h⟩
      refine ⟨by simp [h,hf], fun ω hx ↦ ⟨hx, hx i, ?_⟩⟩
      funext l
      apply Bool.eq_iff_iff.mpr
      rw [hf]
      simp [hx,matchS]

/-- Arbitrary ternary task LUT. -/
public theorem table [Fintype I] (t : (I → Bool) → ℚ) (dig : ∀ b, Dig (t b))
    (nz : ∀ ω l, t (fun i ↦ x i ω (l + d i)) ≠ 0) :
    Paid (2^card I * (card I + 1))
      (fun f ↦ ∀ l, t (fun i ↦ f.run (x i) (l + d i)) ≠ 0)
      (fun f ω ↦ ∀ i, f.run (x i) = x i ω)
      (fun ω ↦ ∏ l, t (fun i ↦ x i ω (l + d i))) := by
  refine (pi fun b ↦ (matcher x d b Finset.univ).both
    (uni (matchS x d b Finset.univ) (t b) (dig b) ?_)).imp ?_ ?_ ?_
  · intro ω l h
    have : (fun i ↦ x i ω (l + d i)) = b := by simpa [funext_iff,matchS] using h
    exact this ▸ nz ω l
  · simp
  · intro ω
    have match_iff (b) (l) : matchS x d b Finset.univ ω l = true ↔
          (fun i ↦ x i ω (l + d i)) = b := by simp [matchS,funext_iff]
    simp only [one_mul,match_iff]
    rw [Finset.prod_comm]
    simp
  · rintro f hf
    refine ⟨fun l ↦ ?_, fun ω hx b ↦ ⟨hx, ?_⟩⟩
    · exact (hf _).2 l (((hf _).1 l).mpr (fun _ _ ↦ rfl))
    · funext l
      apply Bool.eq_iff_iff.mpr
      rw [(hf b).1]
      simp [hx,matchS]

public theorem mux (δ : L) (c a b z : Ω → L → Bool)
    (ok : ∀ ω l, z ω l = if c ω l then b ω (l+δ) else a ω l) :
    Paid 80
      (fun f ↦ ∀ l, f.run z l = if f.run c l then f.run b (l+δ) else f.run a l)
      (fun f ω ↦ f.run c = c ω ∧ f.run a = a ω ∧ f.run b = b ω)
      (fun _ ↦ 1) := by
  let x (i : Fin 4) := if i = 0 then c else if i = 1 then a else if i = 2 then b else z
  let d (i : Fin 4) := if i = 2 then δ else 0
  let t (w : Fin 4 → Bool) : ℚ := if w 3 = (if w 0 then w 2 else w 1) then 1 else 0
  have val (ω l) : t (fun i ↦ x i ω (l + d i)) = 1 := by
    simp [t,x,d,ok]
  refine (table x d t (fun _ ↦ by unfold t; split_ifs <;> simp) (by simp [val])).imp
    (by simp) (by simp [val]) ?_
  intro f hf
  simp [t,x,d] at hf
  refine ⟨hf, ?_⟩
  rintro ω ⟨hc,ha,hb⟩ i
  unfold x; split; exact hc
  split; exact ha
  split; exact hb
  funext l
  rw [hf,hc,ha,hb,ok]

public theorem sim {d : ℕ} {A : Type} [Fintype Ω] [View A]
    {tensor : (L → A) → ℚ} (h : Paid c P V sign)
    (pins : Ports Ω L) (lab : Ω → L → A)
    (obs : ∀ s, Obs s → (fun ω l ↦ s (lab ω l)) ∈ pins)
    (sep : ∀ x y, (∀ s ∈ pins, s x = s y) → x = y)
    (extract : ∀ f, P f → ∃ x, f.agrees pins x ∧ V f x)
    (cost : c ≤ d) (entropy : card Ω ≤ 2 ^ (d * card L))
    (val : ∀ a, tensor a = ∑ ω, if lab ω = a then sign ω else 0) :
    Sim d tensor := by
  obtain ⟨s,cs,sg,spec⟩ := h
  rw [sim_iff]
  let film : Film Ω L :=
    { sheet := s
      ports := pins ∪ s.ports
      uses := fun _ hp ↦ Or.inr hp
      cert := by
        intro f hp
        obtain ⟨hf,hs⟩ := spec f hp
        obtain ⟨x,hx,hv⟩ := extract f hf
        exact ⟨x, fun z hz ↦ hz.elim (hx z) (hs x hv z),
          fun y hy ↦ sep y x (fun z hz ↦ (hy z (Or.inl hz)).symm.trans (hx z hz))⟩ }
  exact ⟨Ω, inferInstance, film, lab, cs.trans cost, entropy, fun s hs ↦ Or.inl (obs s hs),
    by simpa [film,sg] using val⟩

end Paid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Side
