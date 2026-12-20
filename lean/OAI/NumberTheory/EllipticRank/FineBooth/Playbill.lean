module

public import OAI.NumberTheory.RankCircuits.Freeze.Fall
public import OAI.NumberTheory.RankCircuits.NSA.Saturation

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth ScaleSeq
open Set TopologicalSpace

private theorem bank {A : Type} [TopologicalSpace A] [SeparableSpace A] (a : A)
    (f : A → A) (g : A → A → A) :
    ∃ S : Set A, S.Countable ∧ Dense S ∧ a ∈ S ∧
      (∀ x ∈ S, f x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, g x y ∈ S) := by
  obtain ⟨T,c,d⟩ := exists_countable_dense A
  let S := Nat.rec (motive := fun _ => Set A) (insert a T) (fun _ s =>
    s ∪ (f '' s ∪ image2 g s s))
  have m : Monotone S := monotone_nat_of_le_succ fun _ => subset_union_left
  refine ⟨⋃ i, S i, countable_iUnion ?_, d.mono ((subset_insert a T).trans
    (subset_iUnion S 0)),subset_iUnion S 0 (mem_insert _ _),?_,?_⟩
  · intro i
    induction i with
    | zero => exact c.insert _
    | succ i h => exact h.union ((h.image f).union (h.image2 h g))
  · intro x h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    exact subset_iUnion S (i+1) (.inr (.inl ⟨_,h,rfl⟩))
  · intro x h y k
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    obtain ⟨j,k⟩ := mem_iUnion.mp k
    exact subset_iUnion S (max i j+1)
      (.inr (.inr ⟨_,m (le_max_left ..) h,_,m (le_max_right ..) k,rfl⟩))

abbrev Marquee := HFin UN

instance : Nonempty Marquee := by
  have p : 0 < UN := QN_pos 0
  obtain ⟨i,_⟩ : ∃ _ : Marquee, True := by
    standardize with p; exact ⟨⟨0,p⟩,trivial⟩
  exact ⟨i⟩

private theorem capture {I : Obj.{0}} {A : Type} [Countable A] [Nonempty A] (f : A → I) :
    ∃ F : Marquee ⟶ᵢ I, ∀ a, ∃ i, F i = f a := by
  obtain ⟨s,full⟩ := exists_surjective_nat A
  obtain ⟨g,h⟩ := extend_seq (f ∘ s)
  obtain ⟨F,e⟩ : ∃ F : Marquee ⟶ᵢ I, ∀ i, F i = g (hval i) := by
    standardize; exact ⟨fun i => g i,fun i => rfl⟩
  refine ⟨F, fun a => ?_⟩
  obtain ⟨n,rfl⟩ := full a
  have p : std (n:ℝ) < (UN:ℝˢ) := by trop only [UN_cast]
  obtain ⟨i,r⟩ : ∃ i : Marquee, hval i = std n := by
    standardize with p; exact ⟨⟨n, by exact_mod_cast p⟩,rfl⟩
  exact ⟨i, by rw [e,r]; exact h n⟩

variable (E : EC.Env)

def front : Chamber (Port E) := (0 : Panel _).chamber 0

structure Playbill where
  banks : Set (Chamber (Port E))
  dense : Dense banks
  front_mem : front E ∈ banks
  back {x} : x ∈ banks → x.chord (front E) 2 ∈ banks
  mid {x y} : x ∈ banks → y ∈ banks → x.chord y (1/2) ∈ banks
  pilots : Marquee ⟶ᵢ Pilot E
  chord {x} : x ∈ banks →
    ∃ d, 1 ≤ d ∧ ∃ y z, ∃ f : Fall E d y, ∃ g : Fall E d z, ∃ i j,
      pilots i = f.pilot ∧ pilots j = g.pilot ∧ y.chord z (1/2) = x

theorem playbill_nonempty : Nonempty (Playbill E) := by
  obtain ⟨S,c,d,b,r,m⟩ := bank (front E) (fun x => x.chord (front E) 2) (fun x y => x.chord y (1/2))
  have : Countable S := c
  have : Nonempty S := ⟨⟨_,b⟩⟩
  choose k y z f g e using (show ∀ x : S,
     ∃ n y z, ∃ _ : Fall E n y, ∃ _ : Fall E n z, 1 ≤ n ∧ y.chord z (1/2) = x from by
    intro x; obtain ⟨n,p,y,z,⟨f⟩,⟨g⟩,e⟩ := fall_chord E x; exact ⟨n,y,z,f,g,p,e⟩)
  obtain ⟨P,u⟩ := capture (Sum.elim (fun x => (f x).pilot) (fun x => (g x).pilot))
  refine ⟨S,d,b,fun hx => r _ hx,fun hx hy => m _ hx _ hy,P,?_⟩
  intro x hx
  let a : S := ⟨x,hx⟩
  obtain ⟨i,hi⟩ := u (.inl a)
  obtain ⟨j,hj⟩ := u (.inr a)
  exact ⟨_,(e a).1,_,_,f a,g a,i,j,hi,hj,(e a).2⟩

def playbill : Playbill E := Classical.choice (playbill_nonempty E)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
