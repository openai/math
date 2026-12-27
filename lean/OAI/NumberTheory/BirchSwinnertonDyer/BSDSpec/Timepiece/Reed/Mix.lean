module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Song

/-!
# Amplification protecting an arbitrary marker: gluing local plays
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
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

lemma Wide.split {w : M → ℝ} (h : Wide w Set.univ) :
    ∃ E, Wide w E ∧ Wide w Eᶜ := by
  choose g _ hg using h
  let f : ℕ → M := Nat.rec (g 0) (fun n x => g (max n (w x)))
  have hf (n : ℕ) : max (n : ℝ) (w (f n)) < w (f (n+1)) := hg _
  have sm : StrictMono (w ∘ f) := strictMono_nat_of_lt_succ
    (fun n => lt_of_le_of_lt (le_max_right ..) (hf n))
  have inj : Function.Injective f := sm.injective.of_comp
  have mono {n m} (h : n ≤ m) : w (f n) ≤ w (f m) := sm.monotone h
  refine ⟨Set.range (fun n => f (2*n)),fun b => ?_,fun b => ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt b
    refine ⟨_,⟨n+1,rfl⟩,?_⟩
    change b < w (f (2*(n+1)))
    exact hn.trans ((lt_of_le_of_lt (le_max_left ..) (hf n)).trans_le
      (mono (show n+1 ≤ 2*(n+1) by omega)))
  · obtain ⟨n,hn⟩ := exists_nat_gt b
    refine ⟨f (2*n+1),?_,hn.trans ((lt_of_le_of_lt (le_max_left ..) (hf n)).trans_le
      (mono (show n+1 ≤ 2*n+1 by omega)))⟩
    rintro ⟨m,e⟩
    have : 2*m = 2*n+1 := inj e
    omega

variable {E : Set M} {A A' : Actor p (W.V i)}

lemma Sings.eq (w : Wide k.width E)
    (h : Holds W i A) (h' : Holds W i A')
    (s : ∀ μ ∈ E, Sings k i A μ) (s' : ∀ μ ∈ E, Sings k i A' μ) : A = A' := by
  have l x : Links (𝟙 _) (A.eval x) (A'.eval x) := by
    refine sound_link (k:=k) (k':=k) ?_ x
    intro b
    obtain ⟨μ,hm,hb⟩ := w b
    exact ⟨μ,μ,false,false,(s μ hm).heard h _,(s' μ hm).heard h' _,hb,rfl,by simp [wire]⟩
  have e x : A.eval x = A'.eval x := by simpa using! links_square.mp (l x)
  exact Actor.ext (Events.ext fun S _ => e (.inl S)) (RingHom.ext fun x => e (.inr x))

lemma Sings.of_eq {k' : Keys (Cp p) M W}
    (width : k.width μ = k'.width μ) (op : k.op i μ = k'.op i μ)
    (s : Sings k i A μ) : Sings k' i A μ := by
  intro rev
  obtain ⟨u,c,h,g⟩ := s rev
  exact ⟨_,c,⟨width ▸ h.width,h.direction,op ▸ h.proj,op ▸ h.repl⟩,g⟩

lemma mix (w : Wide k.width Set.univ)
    (h : ∀ E, Wide k.width Eᶜ → ∃ A, Holds W i A ∧ ∀ μ ∈ E, Sings k i A μ) :
    Song k i := by
  obtain ⟨E,w,w'⟩ := w.split
  obtain ⟨A,a,s⟩ := h E w'
  refine ⟨A,a,fun μ => ?_⟩
  have hw : Wide k.width (insert μ E)ᶜ := by
    intro b
    obtain ⟨ν,hν,hw⟩ := w' (max b (k.width μ))
    obtain ⟨hb,hn⟩ := max_lt_iff.mp hw
    refine ⟨ν,?_,hb⟩
    rintro (rfl | e)
    · exact lt_irrefl _ hn
    · exact hν e
  obtain ⟨A',a',s'⟩ := h _ hw
  obtain rfl := Sings.eq w a a' s (fun ν h => s' ν (.inr h))
  exact s' μ (.inl rfl)

lemma Sings.centered {S : Stack (Cp p) M W} (hk : Elementary S k)
    (w : Wide k.width E) (h : Holds W i A) (s : ∀ μ ∈ E, Sings k i A μ)
    (hc : Sounds k i μ rev c) :
    A.Centered c := by
  have le x : c.Central (A.eval x) := by
    refine c.central_of fun y I => ?_
    rw [← hc.taylor]
    refine (links_comm.mp (sound_link (k:=k) (k':=k) ?_ x)).symm
    intro b
    obtain ⟨ν,hν,hw⟩ := w (max b (k.width μ))
    obtain ⟨hb,hn⟩ := max_lt_iff.mp hw
    have ne := ne_of_apply_ne _ hn.ne
    have g := (s ν hν).heard h false
    exact ⟨_,_,_,_,g,g,hb,rfl,fun _ => hk.commute _ _ _ _ _ _ _ ne⟩
  exact ⟨fun S => le (.inl S),fun x => le (.inr x)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
