module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig

/-!
# Extension of maps on trails

For a natural family on a high part, commuting with transitions
along high arrows, extend it to the whole trail by going up to a
high point at which the target hasn't changed.

Used for extending the local maps through boosts at an arch marker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail
open _root_.CategoryTheory CategoryTheory

variable {I C : Type*} [Preorder I] [Category* C]
    {A B : Trail I C} (h : I → Prop) (f : ∀ i, h i → (A i ⟶ B i))

/-- Some boosts can serve any point and can also be applied harmlessly on the high part. -/
structure Brace (B : Trail I C) (i : I) where
  up : I →o I
  le (j) : j ≤ up j
  high : h (up i)
  above (j) : h j → h (up j)
  iso (j) : IsIso (B.hop (le j))

def Outside (i : I) (g : A i ⟶ B i) : Prop :=
  ∀ j (q : h j) (l : i ≤ j),
    g ≫ B.hop l = A.hop l ≫ f j q

lemma outside (i : I) (w : Brace h B i)
    (nf : ∀ i j p q (l : i ≤ j), f i p ≫ B.hop l = A.hop l ≫ f j q) :
    ∃ g, Outside h f i g := by
  have := w.iso i
  let g := (A.hop (w.le i) ≫ f _ w.high) ≫ inv (B.hop (w.le i))
  have a : g ≫ B.hop (w.le i) = A.hop (w.le i) ≫ f _ w.high := by simp [g]
  refine ⟨g, ?_⟩
  clear_value g
  intro j q l
  have := w.iso j
  rw [← cancel_mono (B.hop (w.le j)), Category.assoc, Category.assoc, nf _ _ q (w.above j q),
    hop_hop_assoc, hop_hop, ← B.hop_hop (w.le i) (w.up.monotone l),
    ← Category.assoc, a, Category.assoc, nf _ _ w.high (w.above j q), hop_hop_assoc]

lemma extend (w : ∀ i, Nonempty (Brace h B i))
    (nf : ∀ i j p q (l : i ≤ j), f i p ≫ B.hop l = A.hop l ≫ f j q) :
    ∃ u : A.Hom B, ∀ i (p : h i), u.app i = f i p := by
  choose u a using fun i => outside h f i (w i).some nf
  refine ⟨⟨u,fun {i j} l => ?_⟩, fun i p => by simpa using a i i p le_rfl⟩
  obtain ⟨z⟩ := w j
  have := z.iso j
  rw [← cancel_mono (B.hop (z.le j)), Category.assoc, Category.assoc, a j _ z.high,
    hop_hop_assoc, hop_hop, a i _ z.high]

variable {T : Type*} [Category* T] (S : T ⥤ C)

structure Table (A : Trail I C) where
  rig (i) : Rig S (A i)

variable {S} (x : Table S A) (y : Table S B)

def Table.Go {i k : I} (l : i ≤ k) : Prop :=
  ∃ p, (x.rig i).LIso (x.rig k) p ∧ p.hom = A.hop l

variable {x y}

lemma Table.Go.iso {i k : I} {l : i ≤ k} (t : x.Go l) : IsIso (A.hop l) := by
  obtain ⟨_,_,e⟩ := t
  rw [← e]
  infer_instance

lemma Hom.restore {i k : I} {l : i ≤ k} (u : A.Hom B) (a : x.Go l) (b : y.Go l)
    (g : (x.rig k).Lift (y.rig k) (u.app k)) :
    (x.rig i).Lift (y.rig i) (u.app i) := by
  obtain ⟨p,hp,ep⟩ := a
  obtain ⟨q,hq,eq⟩ := b
  exact ((hp.hom.comp g).comp hq.inv).congr
    (by rw [ep,u.nat, ← eq]; simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail
