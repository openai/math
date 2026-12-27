module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.AlgCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr

/-!
# Covers tracking characters

For use also in the scalar curve trace. `IsCoat ℓ u`: connected cover
with ℓ-group monodromy. Here we express the condition by requiring,
at one sheet, the stabilizer to contain all ℓⁿ-th powers for some n.
This of course implies it at all sheets over any base point.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate Function
open BSD.Plate.Sing

namespace BSD.Plate.Sing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]

lemma evalLoop_loopPush {f : Y → X} (hf : Continuous f)
    {y : Y} {x : X} (hy : f y = x) (γ) (a : Betti X M) :
    evalLoop (loopPush hf hy γ) a = evalLoop γ (bPull hf M a) := by
  subst x; rw [loopPush_rfl, evalLoop_bPull]

/-- Joint character. -/
def jointLoopHom (s : Set (Betti X M)) (x : X) :
    FundamentalGroup X x →* (s → Multiplicative M) :=
  MonoidHom.pi (fun a ↦ loopHom x a.val)

lemma mem_jointKer_iff (s : Set (Betti X M)) (x : X) (γ) :
    γ ∈ (jointLoopHom s x).ker ↔ ∀ a ∈ s, evalLoop γ a = 0 :=
  ⟨fun h a ha ↦ congrFun h ⟨a,ha⟩, fun h ↦ funext fun a ↦ h a a.2⟩


lemma jointKer_singleton (x) (a : Betti X M) :
    (jointLoopHom {a} x).ker = (loopHom x a).ker := by
  ext γ; rw [mem_jointKer_iff]
  refine ⟨fun h ↦ h a rfl, fun h b hb ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hb
  subst b; exact h

lemma jointKer_index_eq [PathConnectedSpace X] (s : Set (Betti X M)) (x x' : X) :
    (jointLoopHom s x).ker.index = (jointLoopHom s x').ker.index := by
  have h (x x') : (jointLoopHom s x).range ≤ (jointLoopHom s x').range := by
    rintro _ ⟨γ,rfl⟩
    let p := PathQ.some x' x
    exact ⟨_, funext fun a ↦ (show evalLoop ((p.trans γ).trans p.symm) a.val = _
      from evalLoop_conjugate p γ a.val)⟩
  rw [Subgroup.index_ker, Subgroup.index_ker, (h x x').antisymm (h x' x)]

lemma loopHom_index_of_surjective (x) (a : Betti X M)
    (h : Surjective (loopHom x a)) :
    (loopHom x a).ker.index = Nat.card M := by
  rw [Subgroup.index_ker]
  have hu : ∀ g, g ∈ (loopHom x a).range := h
  exact Nat.card_congr ((Equiv.subtypeUnivEquiv hu).trans Multiplicative.toAdd)


lemma loopSub_le_all [PathConnectedSpace Y] {f : Y → X} (hf : Continuous f)
    (s : Set (Betti X M))
    {y y' : Y} {x x' : X} (hy : f y = x) (hy' : f y' = x')
    (h : loopSub hf hy ≤ (jointLoopHom s x).ker) :
    loopSub hf hy' ≤ (jointLoopHom s x').ker := by
  rintro _ ⟨γ,rfl⟩
  rw [mem_jointKer_iff]
  intro a ha
  let p := PathQ.some y y'
  rw [evalLoop_loopPush, ← evalLoop_conjugate p, ← evalLoop_loopPush hf hy]
  exact (mem_jointKer_iff ..).mp (h ⟨_,rfl⟩) a ha

end BSD.Plate.Sing

namespace BSD.Weight
open scoped Common.Analytic
attribute [local instance] PathConnectedSpace.of_locallyPathConnectedSpace

variable {X E : QP K}

/-- Connected cover with ℓ-group monodromy. -/
structure IsCoat (ℓ : ℕ) (u : E ⟶ X) : Prop where
  cover : u.hom.IsEtCover
  connected : ConnectedSpace (E.space.pt cx)
  pow : ∃ (x : X.space.pt cx) (e : E.space.pt cx) (he : u.hom.app cx e = x)
    (n : ℕ), ∀ γ : FundamentalGroup _ x, γ^(ℓ^n) ∈ u.sheetGroup he

variable {u : E ⟶ X} {M : Type} [AddCommGroup M]


/-- Connected kernel cover of a family of classes. -/
structure TracksAll (u : E ⟶ X) (s : Set (Betti (X.space.pt cx) M)) : Prop where
  cover : u.hom.IsEtCover
  connected : ConnectedSpace (E.space.pt cx)
  sheetGroup {x e} (he : u.hom.app cx e = x) :
    u.sheetGroup he = (jointLoopHom s x).ker

/-- Single class version. -/
abbrev Tracks (u : E ⟶ X) (a : Betti (X.space.pt cx) M) := TracksAll u {a}

variable {s : Set (Betti (X.space.pt cx) M)} {a : Betti (X.space.pt cx) M}

lemma Tracks.sheetGroup₁ (h : Tracks u a) {x e}
    (he : u.hom.app cx e = x) :
    u.sheetGroup he = (loopHom x a).ker :=
  (TracksAll.sheetGroup h he).trans (jointKer_singleton ..)

lemma TracksAll.monodromy (h : TracksAll u s) {x} (e) (γ : PathQ x x) :
    (h.cover.top cx).isCoveringMap.monodromy γ e = e ↔
      ∀ a ∈ s, evalLoop γ a = 0 := by
  rcases e with ⟨e,he⟩
  exact (QP.mem_sheetGroup_iff h.cover he γ).symm.trans
    (by rw [h.sheetGroup]; exact mem_jointKer_iff ..)

lemma Tracks.monodromy₁ (h : Tracks u a) {x} (e) (γ : PathQ x x) :
    (h.cover.top cx).isCoveringMap.monodromy γ e = e ↔ evalLoop γ a = 0 := by
  rcases e with ⟨e,he⟩
  exact (QP.mem_sheetGroup_iff h.cover he γ).symm.trans
    (by rw [h.sheetGroup₁]; rfl)


lemma TracksAll.pull_zero (h : TracksAll u s) (ha : a ∈ s)
    (hd : (Betti _ M).Deg 1 a) :
    bPull (u.hom.continuous_app cx) M a = 0 := by
  have := h.connected
  obtain ⟨e⟩ : Nonempty (E.space.pt cx) := inferInstance
  exact (cover_killing_iff (h.cover.top cx).isCoveringMap ⟨e,rfl⟩ hd).mpr
    fun γ he ↦ (h.monodromy ..).mp he a ha

lemma TracksAll.isCoat (h : TracksAll u s)
    {ℓ : ℕ} (n : ℕ) (hn : ∀ m : M, ℓ^n • m = 0) :
    IsCoat ℓ u := by
  refine ⟨h.cover,h.connected,?_⟩
  have := h.connected
  obtain ⟨e⟩ : Nonempty (E.space.pt cx) := inferInstance
  refine ⟨_,e,rfl,n,fun γ ↦ ?_⟩
  rw [h.sheetGroup, mem_jointKer_iff]
  intro a ha
  rw [evalLoop_pow, hn]

variable [ConnectedSpace (X.space.pt cx)]

lemma TracksAll.numSheets (h : TracksAll u s) (x) :
    Nat.card (u.hom.app cx ⁻¹' {x}) = (jointLoopHom s x).ker.index := by
  have := h.connected
  obtain ⟨e,he⟩ := (h.cover.top cx).isCoveringMap.surjective_of_pathConnected x
  rw [← QP.sheetGroup_index h.cover he, h.sheetGroup]


lemma Tracks.numSheets₁ (h : Tracks u a)
    {x} (hs : Surjective (loopHom x a)) (x') :
    Nat.card (u.hom.app cx ⁻¹' {x'}) = Nat.card M := by
  rw [TracksAll.numSheets h, jointKer_index_eq _ x' x,
    jointKer_singleton, loopHom_index_of_surjective x a hs]

lemma tracksAll_of_size (hu : u.hom.IsEtCover) {x e}
    (he : u.hom.app cx e = x)
    (le : u.sheetGroup he ≤ (jointLoopHom s x).ker)
    (hs : Nat.card (u.hom.app cx ⁻¹' {x}) ≤ (jointLoopHom s x).ker.index) :
    TracksAll u s := by
  obtain ⟨c,_⟩ := QP.sheetGroup_eq_of_index hu he _ le hs
  refine ⟨hu,c,fun {x' e'} he' ↦ ?_⟩
  refine (QP.sheetGroup_eq_of_index hu he' _
    (loopSub_le_all (u.hom.continuous_app cx) s he he' le) ?_).2
  rw [jointKer_index_eq s x' x,
    Nat.card_congr ((hu.top cx).isCoveringMap.pathSys.equiv (PathQ.some x' x))]
  exact hs

lemma tracks_of_size (hu : u.hom.IsEtCover) {x e}
    (he : u.hom.app cx e = x)
    (le : u.sheetGroup he ≤ (loopHom x a).ker)
    (hs : Nat.card (u.hom.app cx ⁻¹' {x}) ≤ (loopHom x a).ker.index) :
    Tracks u a :=
  tracksAll_of_size hu he (by rw [jointKer_singleton]; exact le)
    (by rw [jointKer_singleton]; exact hs)


lemma tracksAll_of_sheetGroup [ConnectedSpace (E.space.pt cx)]
    (hu : u.hom.IsEtCover) {x e} (he : u.hom.app cx e = x)
    (h : u.sheetGroup he = (jointLoopHom s x).ker) :
    TracksAll u s :=
  tracksAll_of_size hu he h.le (by rw [← h, QP.sheetGroup_index hu])

lemma tracks_of_sheetGroup [ConnectedSpace (E.space.pt cx)]
    (hu : u.hom.IsEtCover) {x e} (he : u.hom.app cx e = x)
    (h : u.sheetGroup he = (loopHom x a).ker) :
    Tracks u a :=
  tracksAll_of_sheetGroup hu he (h.trans (jointKer_singleton ..).symm)

lemma exists_trackingAll [Finite M] (hs : s.Finite) :
    ∃ (E : QP K) (u : E ⟶ X), TracksAll u s := by
  have : Finite s := hs
  have : Finite (Multiplicative M) := Finite.of_equiv _ Multiplicative.ofAdd
  obtain ⟨x⟩ : Nonempty (X.space.pt cx) := inferInstance
  obtain ⟨E,u,hu,c,e,he,h⟩ := QP.realizeSheet (jointLoopHom s x).ker
  exact ⟨E,u,tracksAll_of_sheetGroup hu he h⟩

lemma exists_tracking [Finite M] (a : Betti (X.space.pt cx) M) :
    ∃ (E : QP K) (u : E ⟶ X), Tracks u a :=
  exists_trackingAll (Set.finite_singleton _)

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
