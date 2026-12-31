module

public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.QC.LocalTest
public import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Sections by chart values
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG.QC

open Space

variable {k : Type} [CommRing k] {X : Space k} {M : QC X}
variable {ι : Type*} {c : ι → Chart X}

lemma joint_chart (hc : ∀ p, ∃ i, p ∈ (c i).range) :
    FpqcJoint (fun i ↦ (c i).ι) :=
  (ZarJoint.of_open (fun i ↦ (c i).openImm)
    (fun p ↦ by simpa only [Chart.range_ptMap] using hc p)).fpqc

lemma sec_ext_chart (hc : ∀ p, ∃ i, p ∈ (c i).range) {s t : M.Sec}
    (h : ∀ i, s.eval (c i).x = t.eval (c i).x) : s = t := by
  refine (joint_chart hc).sec_ext fun i ↦ Sec.ext fun _ φ ↦ ?_
  change s.eval (X.map φ (c i).x) = t.eval _
  erw [← s.naturality φ rfl, h, t.naturality]

/-- Agreement of values on overlap of charts. -/
def Agree (a : Chart X) (u : M.obj a.x) (b : Chart X) (v : M.obj b.x) : Prop :=
  ∀ {B} (y : X B) (φ : a.A ⟶ B) (ψ : b.A ⟶ B)
    (hφ : X.map φ a.x = y) (hψ : X.map ψ b.x = y),
    M.map φ hφ u = M.map ψ hψ v

lemma agree_eval (s : M.Sec) (a b : Chart X) : Agree a (s.eval a.x) b (s.eval b.x) :=
  fun _ _ _ _ _ ↦ by rw [s.naturality, s.naturality]

lemma glue_chart (hc : ∀ p, ∃ i, p ∈ (c i).range)
    (m : ∀ i, M.obj (c i).x)
    (hm : ∀ i j, Agree (c i) (m i) (c j) (m j)) :
    ∃ s : M.Sec, ∀ i, s.eval (c i).x = m i := by
  refine Exists.imp ?_ (exists_sec
    (fun y u ↦ ∃ i φ h, M.map φ h (m i) = u) ?_ ?_ ?_)
  · exact fun _ hs i ↦ hs _ ⟨i, 𝟙 _, X.map_id _, M.map_id _ _⟩
  · rintro A B x y φ e _ ⟨i, ψ, h, rfl⟩
    rw [M.map_map]
    exact ⟨_, _, _, rfl⟩
  · rintro _ _ _ _ ⟨i, _, _, rfl⟩ ⟨j, _, _, rfl⟩
    exact hm i j _ _ _ _ _
  · intro _ x
    refine ((joint_chart hc) x).mono ?_
    rintro _ _ ⟨i, φ, h⟩
    exact ⟨_, i, φ, h, rfl⟩

variable {a b : Chart X} {u : M.obj a.x} {v : M.obj b.x}

/-- Agreement tested at all local points centered at `p`. -/
def AgreeAt (a : Chart X) (u : M.obj a.x) (b : Chart X) (v : M.obj b.x) (p : X.Pt) : Prop :=
  ∀ {B : CommAlgCat.{0} k} [IsLocalRing B] (y : X B), point y (IsLocalRing.closedPoint B) = p →
    ∀ (φ : a.A ⟶ B) (ψ : b.A ⟶ B)
      (hφ : X.map φ a.x = y) (hψ : X.map ψ b.x = y),
      M.map φ hφ u = M.map ψ hψ v

lemma agree_of_local (h : ∀ p ∈ a.range ∩ b.range, AgreeAt a u b v p) :
    Agree a u b v := by
  intro B y φ ψ hφ hψ
  refine eq_of_map_local _ _ fun C _ g ↦ ?_
  let q := primeMap g (IsLocalRing.closedPoint C)
  have ha : point y q ∈ a.range := by rw [← hφ, point_map]; exact ⟨_, rfl⟩
  have hb : point y q ∈ b.range := by rw [← hψ, point_map]; exact ⟨_, rfl⟩
  rw [M.map_map, M.map_map]
  exact h _ ⟨ha, hb⟩ _ (point_map ..) _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma agreeAt_of_chart {c : Chart X} {φ : a.A ⟶ c.A} {ψ : b.A ⟶ c.A}
    {hφ : X.map φ a.x = c.x} {hψ : X.map ψ b.x = c.x}
    (h : M.map φ hφ u = M.map ψ hψ v) {p : X.Pt} (hp : p ∈ c.range) :
    AgreeAt a u b v p := by
  intro B _ y hy f g hf hg
  rw [← c.range_ptMap, ← hy] at hp
  obtain ⟨t, ht⟩ := c.openImm.exists_lift_localRing y hp
  obtain rfl : φ ≫ t = f := a.isChart.map_injective
    (show X.map _ _ = X.map _ _ by rw [X.map_comp, hφ, hf]; exact ht)
  obtain rfl : ψ ≫ t = g := b.isChart.map_injective
    (show X.map _ _ = X.map _ _ by rw [X.map_comp, hψ, hg]; exact ht)
  have := congrArg (M.map t ht) h
  rwa [M.map_map, M.map_map] at this

/-- Eventual agreement can be tested chart-by-chart for quasi-compact overlaps. -/
lemma eventually_agree [IsScheme X] (hab : IsCompact (a.range ∩ b.range))
    {l : Filter ι} {M : ι → QC X} {u : ∀ i, (M i).obj a.x} {v : ∀ i, (M i).obj b.x}
    (h : ∀ (c : Chart X) (φ : a.A ⟶ c.A) (ψ : b.A ⟶ c.A)
      (hφ : X.map φ a.x = c.x) (hψ : X.map ψ b.x = c.x),
      ∀ᶠ i in l, (M i).map φ hφ (u i) = (M i).map ψ hψ (v i)) :
    ∀ᶠ i in l, Agree a (u i) b (v i) := by
  let S := {c : Chart X // c.range ⊆ a.range ∩ b.range}
  have cover : a.range ∩ b.range ⊆ ⋃ c : S, c.val.range := by
    intro p hp
    obtain ⟨A, x, hx, hp, hsub⟩ := IsScheme.exists_chart_subset
      (a.isOpen_range.inter b.isOpen_range) hp
    exact Set.mem_iUnion.mpr ⟨⟨⟨A, x, hx⟩, hsub⟩, hp⟩
  obtain ⟨s, hs⟩ := hab.elim_finite_subcover _ (fun c ↦ c.val.isOpen_range) cover
  have he : ∀ᶠ i in l, ∀ (c : s), ∀ p ∈ c.val.val.range, AgreeAt a (u i) b (v i) p := by
    refine eventually_all.mpr ?_
    rintro ⟨⟨c, hc⟩, -⟩
    obtain ⟨φ, hφ⟩ := a.isChart.factor c.x (hc.trans Set.inter_subset_left)
    obtain ⟨ψ, hψ⟩ := b.isChart.factor c.x (hc.trans Set.inter_subset_right)
    exact (h c φ ψ hφ hψ).mono fun _ hi _ hp ↦ agreeAt_of_chart hi hp
  refine he.mono fun i hi ↦ agree_of_local fun p hp ↦ ?_
  obtain ⟨c, hc, hp⟩ := Set.mem_iUnion₂.mp (hs hp)
  exact hi ⟨c, hc⟩ p hp

end OAI.NumberTheory.Langlands.AG.QC
