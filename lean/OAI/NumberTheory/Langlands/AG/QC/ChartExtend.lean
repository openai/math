module

public import OAI.NumberTheory.Langlands.AG.QC.ChartValues

/-!
# Eventual extension by chart values
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {j : Y ⟶ X}
variable {A B : CommAlgCat.{0} k} {x : X A} {z : X B} {ι : Type*} {c : ι → Chart X}

section

variable {M N : QC X}

/-- The local value agrees with a given section on restriction. -/
def Matches (s : ((pull j).obj M).Sec) (u : M.obj x) : Prop :=
  ∀ ⦃B⦄ (φ : A ⟶ B) (y : Y B) (h : X.map φ x = j.app y),
    M.map φ h u = s.eval y

variable {s : ((pull j).obj M).Sec} {u : M.obj x}

lemma Matches.map (hu : Matches s u) (φ : A ⟶ B) (h : X.map φ x = z) :
    Matches s (M.map φ h u) :=
  fun _ ψ y e ↦ by rw [M.map_map]; exact hu _ _ _

lemma Matches.app (hu : Matches s u) (f : M ⟶ N) :
    Matches (s.map ((pull j).map f)) (f.app x u) := by
  intro B φ y h
  rw [← f.naturality, hu φ y h]
  rfl

lemma matches_eval (t : M.Sec) (x : X A) : Matches (t.pull j) (t.eval x) :=
  fun _ φ _ h ↦ t.naturality φ h

lemma pull_eq_of_matches (hc : ∀ p, ∃ i, p ∈ (c i).range) {t : M.Sec}
    (h : ∀ i, Matches s (t.eval (c i).x)) :
    t.pull j = s := by
  refine Sec.ext fun A y ↦ eq_of_map_local _ _ fun B _ φ ↦ ?_
  rw [(t.pull j).naturality, s.naturality]
  let z := j.app (Y.map φ y)
  obtain ⟨i, hi⟩ := hc (point z (IsLocalRing.closedPoint B))
  rw [← (c i).range_ptMap] at hi
  obtain ⟨ψ, hψ⟩ := (c i).openImm.exists_lift_localRing z hi
  exact (t.naturality ψ hψ).symm.trans (h i ψ _ hψ)

lemma Matches.sub {s' : ((pull j).obj M).Sec} {v : M.obj x}
    (hu : Matches s u) (hv : Matches s' v) : Matches (s - s') (u - v) := by
  intro B φ y h
  rw [M.map_sub', hu φ y h, hv φ y h]
  rfl

end

/-- QC overlap hypothesis. -/
def CompactOverlaps (X : Space k) : Prop :=
  ∀ a b : Chart X, IsCompact (a.range ∩ b.range)

lemma eventually_extend_chart [IsScheme X] (hq : CompactOverlaps X)
    [Finite ι] (hc : ∀ p, ∃ i, p ∈ (c i).range)
    {M : QC X} {s : ((pull j).obj M).Sec}
    (hlift : ∀ i, ∃ u : M.obj (c i).x, Matches s u)
    {β : Type*} {l : Filter β} {N : β → QC X} (f : ∀ n, M ⟶ N n)
    (hkill : ∀ i (a : Chart X), (∃ φ, X.map φ (c i).x = a.x) →
      ∀ u : M.obj a.x, Matches (j := j) 0 u → ∀ᶠ n in l, (f n).app a.x u = 0) :
    ∀ᶠ n in l, ∃ t : (N n).Sec, t.pull j = s.map ((pull j).map (f n)) := by
  choose u hu using hlift
  have he : ∀ᶠ n in l, ∀ i i', Agree (c i) ((f n).app _ (u i))
      (c i') ((f n).app _ (u i')) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun i' ↦
      eventually_agree (hq _ _) ?_
    intro a φ ψ hφ hψ
    have hm := ((hu i).map φ hφ).sub ((hu i').map ψ hψ)
    rw [sub_self] at hm
    refine (hkill i a ⟨φ, hφ⟩ _ hm).mono fun n hn ↦ ?_
    rw [Hom.app_sub, Hom.naturality, Hom.naturality] at hn
    exact sub_eq_zero.mp hn
  refine he.mono fun n hn ↦ ?_
  obtain ⟨t, ht⟩ := glue_chart hc _ hn
  refine ⟨t, pull_eq_of_matches hc fun i ↦ ?_⟩
  rw [ht]
  exact (hu i).app _

end OAI.NumberTheory.Langlands.AG.QC
