module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Mask
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Seal

/-!
# Light: echo patching inside other kernels

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

namespace Lit
variable (l : p.Lit R)
include l

variable {c : Bool → Pole K} {q : Pins K} {e : Echo K}

lemma split_off (law : SealLaw R) {P : Profile K}
    (p' : Gentle P) (f : Gentle F) (g : Gentle G) (n : ¬Contact q.v F G) (d) :
    p.channel q P d ≤ p.channel q (P+F) d ⊔ p.channel q (P+G) d := by
  obtain ⟨_,s,_,t⟩ := law p' f g n
  refine sup_le ?_ (base_le_channel.trans le_sup_left)
  exact (l.guard_away p' (p'.add f) (p'.add g) (s.single true) t d).trans
    (sup_le_sup le_sup_left le_sup_left)

lemma epic_channels (law : SealLaw R)
    {I : Type} [Finite I] {H : I → Profile K}
    (f : Gentle F) (g : ∀ i, Gentle (H i)) (n : Pairwise fun i j => ¬Contact q.v (H i) (H j))
    (d) :
    Epic (p.channel q F d) (fun i => p.channel q (H i) d) := by
  intro i
  obtain ⟨G,h,k,_,s,_,t⟩ := law.against f g n i
  have u := f.add (g i)
  have v := f.add h
  refine sup_le ((l.guard_away f u v (s.single true) t d).trans (sup_le_sup ?_ ?_))
    (base_le_channel.trans le_sup_left)
  · exact le_sup_left.trans (l.channel_anti (g i) u (by simp) _ _)
  refine le_trans (b := p.channel q (F+G) d) le_sup_left
    (le_rest (l.channel_anti f v (by simp) q d) (fun j m =>
      l.channel_anti (g j) v ((k j m).trans (by simp)) q d))

variable [R.Valid]

lemma epic_limit (law : SealLaw R) (g : e.Chamber R q.v)
    {H : ℕ → Profile K} (h : ∀ n, Gentle (H n)) (m : Monotone H) (d) :
    Epic (⨅ n, p.channel q (H n) d) (p.tooth q d e) := by
  have := l.clear
  obtain ⟨s,_,b⟩ := l.sheet q d
  exact Sheet.limit_epic
    (fun _ _ i => l.channel_anti (h _) (h _) (m i) _ _)
    (fun n => b _ (h n)) (l.deep_anti g d)
    (fun i n => b _ (g.gentle i n))
    (fun n => l.epic_channels law (h n) (fun i => g.gentle i n) (g.apart n) d)

lemma epic_pool (law : SealLaw R) (g : e.Chamber R q.v) (d) :
    Epic (p.pool q d) (p.tooth q d e) := by
  simpa [l.channel_zero] using l.epic_limit law g (fun _ => Gentle.zero) monotone_const d

lemma epic_tooth (law : SealLaw R) {e' : Echo K}
    (g : e.Chamber R q.v) (h : e'.Chamber R q.v) (d i) :
    Epic (p.tooth q d e' i) (p.tooth q d e) :=
  l.epic_limit law g (h.gentle i) (h.mono i) d

lemma channel_contact (law : SealLaw R) (f : Gentle F) (g : Gentle G)
    (h : ¬(p.pool q d ≤ p.channel q F d ⊔ p.channel q G d)) :
    Contact q.v F G := by
  by_contra n
  apply h
  simpa [l.channel_zero] using l.split_off law Gentle.zero f g n d

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
