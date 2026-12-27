module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Blow

/-!
# Banks and their use on crops
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {M : Type} {τ : Tuning} {L : Levels} {W : Windows p (len : C → ℝ) L}
  [Length.Complete C] {S : Stack (Cp p) M W} {i : L.Index} {A : Actor p (W.V i)}

/-- Enough markers of arbitrary rational widths to play. -/
structure Bank (S : Stack (Cp p) M W) where
  atMark : Marker → M
  injective : Function.Injective atMark
  width (m) : S.width (atMark m) = m.width

def PlaysBank (B : Bank S) (i) (A : Actor p (W.V i)) :=
  Holds W i A ∧ ∀ μ ∈ Set.range B.atMark, Sings S.keys i A μ

namespace Bank
variable (B : Bank S)

lemma wide : Wide S.keys.width (Set.range B.atMark) := by
  intro x
  obtain ⟨d,h⟩ := exists_rat_gt (max 0 x)
  obtain ⟨hp,hx⟩ := max_lt_iff.mp h
  let m : Marker := ⟨d,by exact_mod_cast hp,0⟩
  refine ⟨_,⟨m,rfl⟩,?_⟩
  change x < S.width _
  rw [B.width]
  exact hx

/-- On cropping outside the bank to a rational width,
replace one bank marker by the crop. -/
lemma replace {μ} (fresh : μ ∉ Set.range B.atMark)
    {r} {d : ℚ} (hd : 0 < d) (q : S.Crop τ μ r d) :
    ∃ B' : Bank q.smaller, μ ∈ Set.range B'.atMark ∧
      Set.range B'.atMark ⊆ insert μ (Set.range B.atMark) := by
  let m : Marker := ⟨d,hd,0⟩
  have n a : μ ≠ B.atMark a := fun h => fresh ⟨a,h.symm⟩
  let b := fun a => if a = m then μ else B.atMark a
  have inj : Function.Injective b := by
    intro a c h
    unfold b at h
    split_ifs at h
    · exact Eq.trans ‹a = m› ‹c = m›.symm
    · exact (n c h).elim
    · exact (n a h.symm).elim
    · exact B.injective h
  have width a : q.smaller.width (b a) = a.width := by
    unfold b
    split
    · subst a; exact q.here
    · rw [q.other _ (n _), B.width]
  refine ⟨⟨b,inj,width⟩,⟨m,_root_.ite_eq_left rfl⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  change b a ∈ _
  unfold b
  split
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

lemma links (ha : PlaysBank B i A)
    {μ r d} (q : S.Crop τ μ r d)
    {B' : Bank q.smaller} (sub : Set.range B'.atMark ⊆ insert μ (Set.range B.atMark))
    {A'} (ha' : PlaysBank B' i A') (x) :
    Links (q.f i) (A'.eval x) (A.eval x) := by
  refine sound_link (k:=q.smaller.keys) (k':=S.keys) ?_ x
  intro cap
  obtain ⟨ν,hν,hw⟩ := B'.wide (max cap (q.smaller.keys.width μ))
  obtain ⟨hg,hn⟩ := max_lt_iff.mp hw
  have ne : μ ≠ ν := ne_of_apply_ne _ hn.ne
  have h := (Set.mem_insert_iff.mp (sub hν)).resolve_left (Ne.symm ne)
  exact ⟨ν,ν,false,false,(ha'.2 ν hν).heard ha'.1 _,(ha.2 ν h).heard ha.1 _,
    hg,q.other ν ne,fun _ => q.remote _ _ _ _ ne⟩

end Bank

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
