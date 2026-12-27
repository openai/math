module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps

/-!
# Augmenting a cubical diagram to a pair

Think of `u : A ⟶ Y` as the inclusion of the union of a finite family
into an ambient space Y. The cube would record Y and all intersections.
Here, we construct the canonical diagram morphism from cube to pair.
Only compatibility data are used; later on, in the geometric setting,
this morphism gives a cohomology comparison isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace DCube

open Dia Finset

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {I J : Type} {P Q R : DCube C I}
  {A Y A' Y' : C} {u : A ⟶ Y} {u' : A' ⟶ Y'}

/-- Compatibility of a cube and a pair. -/
structure Aug (P : DCube C I) (u : A ⟶ Y) where
  main : P.X ∅ ⟶ Y
  sub (s : Finset I) : s.Nonempty → (P.X s ⟶ A)
  comm (s : Finset I) (hs : s.Nonempty) :
    sub s hs ≫ u = P.face (empty_subset s) ≫ main
  natural {s t : Finset I} (h : t ⊆ s) (ht : t.Nonempty) :
    P.face h ≫ sub t ht = sub s (ht.mono h)

namespace Aug

attribute [reassoc (attr := simp)] natural
attribute [reassoc] comm

@[ext] lemma ext {a b : P.Aug u} (h : a.main = b.main)
    (g : ∀ s hs, a.sub s hs = b.sub s hs) : a = b := by
  cases a; cases b; congr
  exact funext fun s => funext (g s)

lemma ext_of_mono [Mono u] {a b : P.Aug u} (h : a.main = b.main) : a = b :=
  ext h fun s hs => by rw [← cancel_mono u, comm, comm, h]

@[instance_reducible] def ofMono [Mono u] (main : P.X ∅ ⟶ Y)
    (sub : ∀ s : Finset I, s.Nonempty → (P.X s ⟶ A))
    (h : ∀ s hs, sub s hs ≫ u = P.face (empty_subset s) ≫ main) : P.Aug u where
  main := main
  sub := sub
  comm := h
  natural _ _ := by rw [← cancel_mono u]; simp [h]

@[instance_reducible] def map (a : P.Aug u) (F : C ⥤ C') :
    (P.map F).Aug (F.map u) where
  main := F.map a.main
  sub s hs := F.map (a.sub s hs)
  comm s hs := by simpa only [F.map_comp] using! congrArg F.map (a.comm s hs)
  natural h ht := by simpa only [F.map_comp] using! congrArg F.map (a.natural h ht)

@[instance_reducible] def pre (a : Q.Aug u) (f : P.Hom Q) : P.Aug u where
  main := f.app ∅ ≫ a.main
  sub s hs := f.app s ≫ a.sub s hs
  comm _ _ := by simp [a.comm]
  natural _ _ := by simp

@[instance_reducible] def post (a : P.Aug u)
    (x : A ⟶ A') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') : P.Aug u' where
  main := a.main ≫ y
  sub s hs := a.sub s hs ≫ x
  comm _ _ := by rw [Category.assoc, ← sq, comm_assoc]
  natural _ _ := by simp

end Aug

@[elab_as_elim] lemma lowCases {motive : Finset I → Prop} (s : Finset I)
    (empty : motive ∅) (single : ∀ i, motive {i})
    (large : ∀ s, 1 < s.card → motive s) : motive s := by
  by_cases e : s.card = 0
  · rwa [Finset.card_eq_zero.mp e]
  by_cases e₁ : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e₁
    exact single i
  exact large s (by omega)

namespace Aug

variable (a : P.Aug u)

def mat : DMat P.X (pair u).X :=
  fun s => if h : s.card = 0 then
      Word.single ⟨.inr (), (Finset.card_eq_zero.mp h).symm ▸ a.main⟩
    else if h : s.card = 1 then
      Word.single ⟨.inl (), a.sub s (card_pos.mp (by omega))⟩
    else 0

lemma mat_empty : a.mat ∅ = Word.single ⟨.inr (), a.main⟩ := rfl

lemma mat_single (i : I) : a.mat {i} = Word.single ⟨.inl (), a.sub {i} (by simp)⟩ := by
  simp [mat]

lemma mat_large {s : Finset I} (h : 1 < s.card) : a.mat s = 0 := by
  unfold mat; split <;> [omega; split <;> [omega; rfl]]

lemma mat_deg : a.mat.Deg (fun s => s.card) (pair u).deg 0 := by
  intro s
  cases s using lowCases with
  | empty => rw [mat_empty]; exact .single rfl
  | single i => rw [mat_single]; exact .single rfl
  | large s h => rw [mat_large _ h]; exact .zero

variable [LinearOrder I]

lemma closed : P.δ ≫ₘ a.mat = a.mat ≫ₘ (pair u).δ := by
  funext s
  rw [DMat.seq_apply, DMat.seq_apply]
  cases s using smallCases with
  | empty => simp [mat_empty, pair_δ_right]
  | single i => simp [δ_singleton, mat_empty, mat_single, pair_δ_left, a.comm]
  | pair i j h =>
    have h₂ : 1 < ({i,j} : Finset I).card := by simp [h.ne]
    simp [P.δ_pair h, mat_single, a.mat_large h₂]
  | large s h =>
    rw [mat_large _ (by omega), Word.zero_bind]
    refine (P.δ_deg s).bind_zero fun c hc => ?_
    dsimp at hc
    rw [mat_large _ (by omega), Word.map_zero]

variable [Finite I]

/-- Canonical morphism. -/
def toPair (a : P.Aug u) : P.dia ⟶ᵈ pair u :=
  .quick₀ a.mat a.mat_deg a.closed

lemma toPair_empty : a.toPair.mat (∅ : Finset I) = Word.single ⟨.inr (), a.main⟩ := rfl

lemma toPair_single (i : I) :
    a.toPair.mat ({i} : Finset I) = Word.single ⟨.inl (), a.sub {i} (by simp)⟩ :=
  a.mat_single i

end Aug

lemma homPair_large {D : Dia C} (f : D ⟶ᵈ pair u) {i} (h : 1 < D.deg i) :
    f.mat i = 0 := by
  refine (f.deg i).eq_zero ?_
  rintro ⟨(_|_), _⟩ h'
  · change D.deg i = 1 at h'; omega
  · change D.deg i = 0 at h'; omega

variable [LinearOrder I] [Finite I]

lemma toPair_ext {f g : P.dia ⟶ᵈ pair u}
    (h : f.mat (∅ : Finset I) = g.mat (∅ : Finset I))
    (h' : ∀ i, f.mat ({i} : Finset I) = g.mat ({i} : Finset I)) : f = g := by
  apply Dia.Hom.ext
  funext s
  cases s using lowCases with
  | empty => exact h
  | single i => exact h' i
  | large s hs =>
    have : 1 < P.dia.deg s := by rw [deg_dia]; exact_mod_cast hs
    exact (homPair_large f this).trans (homPair_large g this).symm

namespace Aug

lemma ι_toPair (a : P.Aug u) :
    P.ι ≫ᵈ a.toPair = ofHom a.main ≫ᵈ pairι u := by
  apply Dia.Hom.ext
  funext i
  simp [DMat.seq_apply, mat_ι, toPair_empty, mat_ofHom, pairι, Dia.Hom.ι, Dia.Hom.view_inr]
  rfl

lemma toPair_pre (a : Q.Aug u) (f : P.Hom Q) :
    (a.pre f).toPair = f.dia ≫ᵈ a.toPair := by
  apply toPair_ext
  · simp [DMat.seq_apply, Hom.mat_dia, toPair_empty]; rfl
  · intro i
    simp [DMat.seq_apply, Hom.mat_dia, toPair_single]; rfl

lemma toPair_post (a : P.Aug u) (x : A ⟶ A') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u') :
    (a.post x y sq).toPair = a.toPair ≫ᵈ pairMap x y sq := by
  apply toPair_ext
  · simp [DMat.seq_apply, toPair_empty, pairMap_right]; rfl
  · intro i
    simp [DMat.seq_apply, toPair_single, pairMap_left]; rfl

lemma map_toPair (a : P.Aug u) (F : C ⥤ C') :
    a.toPair.map F ≫ᵈ ((ofHom u).mapConeIso F).hom = (a.map F).toPair := by
  symm
  apply toPair_ext
  · simp [DMat.seq_apply, DMat.map_apply, toPair_empty, Dia.Hom.mapConeIso_hom_inr]
    rfl
  · intro i
    simp [DMat.seq_apply, DMat.map_apply, toPair_single, Dia.Hom.mapConeIso_hom_inl]
    rfl

lemma naturality (a : P.Aug u) (b : Q.Aug u') (f : P.Hom Q)
    (x : A ⟶ A') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u')
    (h : a.main ≫ y = f.app ∅ ≫ b.main)
    (h' : ∀ s hs, a.sub s hs ≫ x = f.app s ≫ b.sub s hs) :
    a.toPair ≫ᵈ pairMap x y sq = f.dia ≫ᵈ b.toPair := by
  rw [← toPair_post, ← toPair_pre]
  apply congrArg (fun c : P.Aug u' => c.toPair)
  exact ext h h'

lemma naturality_of_mono (a : P.Aug u) (b : Q.Aug u') [Mono u'] (f : P.Hom Q)
    (x : A ⟶ A') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u')
    (h : a.main ≫ y = f.app ∅ ≫ b.main) :
    a.toPair ≫ᵈ pairMap x y sq = f.dia ≫ᵈ b.toPair := by
  rw [← toPair_post, ← toPair_pre]
  apply congrArg (fun c : P.Aug u' => c.toPair)
  exact ext_of_mono h

end Aug
end DCube
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
