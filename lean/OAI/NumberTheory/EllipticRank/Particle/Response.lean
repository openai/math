module
public import OAI.NumberTheory.EllipticRank.Particle.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

abbrev Query (X : Type) := Finset X × Finset (X → Prop)

def Query.Below {X : Type} (q : Query X) (n : ℕ) :=
  q.1.card ≤ n ∧ q.2.card ≤ n

namespace Desk
variable {X : Type}

def Answer (D : Desk X) (c : Clock) (L : Ledger X) (m : X → Prop) :=
  ∃ a, m a ∧ ∀ f, m f → D.Ded L 1 (fun x => x a ≤ (1+c.e)*x f)

def Break (D : Desk X) (c : Clock) (L : Ledger X) (m : X → Prop) :=
  ∃ f, m f ∧ D.Ded L 1 (fun x => ¬(1 < x f ∧ x f < c.M))

/-- Response. No requirement on empty tasks. -/
def Response (D : Desk X) (c : Clock) (Base L : Ledger X) (n : ℕ)
    (q : Query X) :=
  ∃ v : Point X, D.Pins L q.1 v ∧
    ∀ m ∈ q.2, (∃ f, m f) →
      D.Answer c L m ∨
      ∃ B, Base ⊆ B ∧ D.Viable B (c.span n) ∧
        D.Pins B q.1 v ∧ D.Break c B m

variable {D : Desk X} {Base L M : Ledger X} {c : Clock} {n : ℕ}

theorem Pins.lift {s t : Finset X} {v}
    (h : D.Pins L s v) (l : L ⊆ M) (st : t ⊆ s) :
    D.Pins M t v :=
  (h.mono l).implies fun _ e f g => e f (st g)

theorem Response.lift {q r : Query X} {k}
    (h : D.Response c Base L n q) (ok : c.OK) (l : L ⊆ M) (kn : k ≤ n) (sub : r ≤ q) :
    D.Response c Base M k r :=
  let ⟨_,p,g⟩ := h
  ⟨_,p.lift l sub.1,fun m hm em => (g m (sub.2 hm) em).imp
    (fun ⟨_,a,h⟩ => ⟨_,a,fun f hf => (h f hf).mono l⟩)
    (fun ⟨_,b,v,p,h⟩ => ⟨_,b,v.weaken (ok.span_mono kn),p.lift (by rfl) sub.1,h⟩)⟩

private theorem safe {m : X → Prop}
    (h : ¬∃ B, L ⊆ B ∧ D.Viable B (c.span n) ∧ D.Break c B m)
    (f) (hf : m f) :
    D.Ded L (2*c.span n) (fun x => x f ∈ Set.Icc 1 c.M) := by
  have ded (u : Cell X) (bad : ∀ x ∈ u.zone, ¬(1 < x f ∧ x f < c.M)) :
      D.Ded L (c.span n) (fun x => x ∉ u.zone) :=
    fail_one fun v => h ⟨_,Set.subset_insert _ _,v,f,hf,
      (ax (Set.mem_insert u L)).implies bad⟩

  let lo : Cell X := ⟨{x | x f ≤ 1}, isClosed_le (continuous_apply _) continuous_const,
    (convex_Iic 1).linear_preimage (LinearMap.proj f : Point X →ₗ[ℝ] ℝ)⟩
  let hi : Cell X := ⟨{x | c.M ≤ x f}, isClosed_le continuous_const (continuous_apply _),
    (convex_Ici c.M).linear_preimage (LinearMap.proj f : Point X →ₗ[ℝ] ℝ)⟩
  rw [two_mul]
  exact ((ded lo (fun _ le e => e.1.not_ge le)).pair
    (ded hi (fun _ le e => e.2.not_ge le))).implies fun _ q =>
      ⟨le_of_not_ge q.1,le_of_not_ge q.2⟩

theorem respond [Nonempty X] (ok : c.OK) (b : Base ⊆ L)
    (v : D.Viable L (c.span (n+1)))
    {q : Query X} (hq : q.Below c.N) :
    ∃ Z, L ⊆ Z ∧ D.Viable Z (c.span n) ∧ D.Response c Base Z n q := by
  obtain ⟨M,l,v,z,p⟩ := pin (s := q.1) (v.weaken (ok.split hq.1 n))
  let bad m := ∃ B, M ⊆ B ∧ D.Viable B (c.span n) ∧ D.Break c B m
  let tasks := q.2.filter (fun m => (∃ f, m f) ∧ ¬ bad m)
  have good (i : tasks) := (mem_filter.mp i.property).2
  let key (i : tasks) (f : X) : X := if i.val f then f else (good i).1.choose
  have valid (i : tasks) f : i.val (key i f) := by
    unfold key; split
    · assumption
    · exact (good i).1.choose_spec

  have num : Fintype.card tasks ≤ c.N := by
    rw [Fintype.card_coe]
    exact (card_filter_le ..).trans hq.2
  obtain ⟨a,v⟩ := picks key c.T ok.2.2 (ok.budget num n) v
    (fun i f => safe (good i).2 _ (valid i f))
  refine ⟨_,l.trans Set.subset_union_left,v,z,p.lift Set.subset_union_left (by rfl),?_⟩
  intro m hm em
  by_cases h : bad m
  · obtain ⟨B,k,t,br⟩ := h
    exact .inr ⟨B,(b.trans l).trans k,t,p.lift k (by rfl),br⟩
  left
  let i : tasks := ⟨m,mem_filter.mpr ⟨hm,em,h⟩⟩
  refine ⟨_, valid i (a i),fun f hf => ?_⟩
  have e : key i f = f := ite_eq_left hf
  rw [← e]
  exact ax (c := compares c.e (key i (a i)) (key i f)) (.inr ⟨(i,f),rfl⟩)
