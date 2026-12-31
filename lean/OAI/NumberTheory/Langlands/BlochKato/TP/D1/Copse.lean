module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Pass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Width recovery criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio DC

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
 {F G L : ∀ i, Fabric (src i).R D} {J K N : Set D} {a b c d e : D} {j : ℤ}

lemma grow_bij (h : ∀ i, (F i).Waive J a)
    (le : d ≤ e) (hi : e ≤ d+a) : Bijective (grow T F J le j) := by
  apply twice_bij
  intro i
  exact Hom.quasi_of_bijective _ ((h i).bij_of le hi) _

lemma grow_exact (h : ∀ i, (F i).Monic J a)
    (le : d ≤ e) (eq : d+a = e) :
    Exact (grow T F J le j) (inlay T F (Set.subset_insert a J) e j) := by
  obtain rfl : d = e - a := by rw [← eq, add_sub_cancel_right]
  apply twice_exact
  intro i
  exact ((h i).short _).exact_H _

lemma up_mono {R : Type} [Ring R] {B : Fabric R D} (h : B.Monic J a) (p : B.Pos)
    (le : d ≤ e) (eq : d+a = e) :
    Injective ((B.up J le).H 0) := by
  obtain rfl : d = e - a := by rw [← eq, add_sub_cancel_right]
  exact DC.inj_of_van ((h.short e).exact_δ_H (-1) 0 rfl)
    ((p.slot (insert a J) e).atLeast _ (by decide))

lemma grow_mono (h : ∀ i, (F i).Monic J a) (p : ∀ i, (F i).Pos)
    (le : d ≤ e) (eq : d+a = e) :
    Injective (grow T F J le 0) := by
  exact twice_inj T (fun i => up_mono (h i) (p i) le eq)

variable (F J) in
structure Copse (l : d ≤ a) (u : a ≤ c) (r : b ≤ c) : Prop where
  mono : Injective (grow T F J l 0)
  test (x) : x ∈ Set.range (grow T F J l 0) ↔ grow T F J u 0 x ∈ Set.range (grow T F J r 0)

lemma copse {p q : D} (h : ∀ i, (F i).Monic J p) (z : ∀ i, (F i).Pos)
    (apart : ∀ i, (F i).Waive (insert p J) q)
    (l : d ≤ a) (u' : a ≤ c) (r : b ≤ c)
    (da : d+p = a) (bc : b+p = c) (ac : c ≤ a+q) :
    Copse T F J l u' r where
  mono := grow_mono T h z l da
  test x := by
    rw [← (grow_exact T h l da x), ← (grow_exact T h r bc _), inlay_grow]
    exact ((grow_bij T apart u' ac).injective.eq_iff' (map_zero _)).symm

section
variable {R : Type} [Ring R] {X Y X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [Module R X] [Module R Y] [Module R X'] [Module R Y']
  {f : X →ₗ[R] X'} {g : Y →ₗ[R] Y'} {e : X' ≃ₗ[R] Y'}

lemma match_range (l : X ≃ₗ[R] Y)
    (h : ∀ x, g (l x) = e (f x)) (x) :
    x ∈ Set.range f ↔ e x ∈ Set.range g := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,h x⟩
  · rintro ⟨y,r⟩
    obtain ⟨a,rfl⟩ := l.surjective y
    exact ⟨a,e.injective ((h a).symm.trans r)⟩

lemma pair_range (a : Injective f) (b : Injective g)
    (h : ∀ x, x ∈ Set.range f ↔ e x ∈ Set.range g) :
    ∃ l : X ≃ₗ[R] Y, ∀ x, g (l x) = e (f x) := by
  choose k hk using fun x => (h _).mp ⟨x,rfl⟩
  let m : X →ₗ[R] Y :=
    { toFun := k
      map_add' := by intros; apply b; simp [hk]
      map_smul' := by intros; apply b; simp [hk] }
  refine ⟨.ofBijective m ?_,hk⟩
  change Bijective k
  constructor
  · exact fun x y eq => a (e.injective (by rw [← hk, ← hk, eq]))
  · intro y
    obtain ⟨z,hz⟩ := e.surjective (g y)
    obtain ⟨x,rfl⟩ := (h z).mpr ⟨y,hz.symm⟩
    exact ⟨x,b ((hk x).trans hz)⟩

end

variable (F G J) in
structure Thicket (H : D → Prop) where
  high {d : D} : H d → Case T F J d 0 ≃ₗ[T.target.R] Case T G J d 0
  transport {d e : D} (h : H d) (k : H e) (le : d ≤ e) (x) :
    grow T G J le 0 (high h x) = high k (grow T F J le 0 x)
  inj {d e : D} : H d → H e → ∀ le : d ≤ e, Injective (grow T G J le 0)
  join {d e : D} : H d → H e → ∃ c, H c ∧ d ≤ c ∧ e ≤ c

variable {T} {H : D → Prop} (t : Thicket T F G J H)

namespace Thicket

structure Twig (d : D) where
  low : Case T F J d 0 ≃ₗ[T.target.R] Case T G J d 0
  weld {a : D} (h : H a) (le : d ≤ a) (x) :
    grow T G J le 0 (low x) = t.high h (grow T F J le 0 x)
  rooted : ∃ a, H a ∧ ∃ le : d ≤ a, Injective (grow T G J le 0)

def self (h : H d) : t.Twig d :=
  ⟨t.high h,t.transport h,_,h,le_rfl,t.inj h h le_rfl⟩

lemma below {l : d ≤ a} {m : a ≤ c} {r : b ≤ c}
    (ha : H a) (hb : H b) (hc : H c)
    (f : Copse T F J l m r) (g : Copse T G J l m r) :
    Nonempty (t.Twig d) := by
  have pair : ∀ x, x ∈ Set.range (grow T F J l 0) ↔ t.high ha x ∈ Set.range (grow T G J l 0) := by
    intro x
    rw [f.test, g.test, t.transport ha hc m]
    exact match_range _ (t.transport hb hc r) _
  obtain ⟨low,k⟩ := pair_range f.mono g.mono pair
  refine ⟨low, ?_, _,ha,l,g.mono⟩
  intro z h le x
  obtain ⟨v,hv,n,p⟩ := t.join ha h
  apply t.inj h hv p
  rw [t.transport h hv, grow_grow, grow_grow]
  rw [← grow_grow T l n, k, t.transport ha hv, grow_grow]

variable {t}

lemma Twig.inj (v : t.Twig d) (h : H a) (le : d ≤ a) : Injective (grow T G J le 0) := by
  obtain ⟨b,k,r,g⟩ := v.rooted
  obtain ⟨c,p,l,m⟩ := t.join h k
  intro x y eq
  apply g
  apply t.inj k p m
  rw [grow_grow,grow_grow,← grow_grow T le l,← grow_grow T le l (x:=y),eq]

lemma Twig.transport (v : t.Twig d) (w : t.Twig e) (le : d ≤ e) (x) :
    grow T G J le 0 (v.low x) = w.low (grow T F J le 0 x) := by
  obtain ⟨a,h,l,g⟩ := w.rooted
  apply g
  rw [w.weld h,grow_grow,grow_grow,v.weld h]

end Thicket

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
