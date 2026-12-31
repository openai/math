module

public import OAI.NumberTheory.Langlands.AG.Action
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.PointEq

/-! # The support locus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space CategoryTheory

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

namespace Coloring

variable {Y W : Space k} {g : W ⟶ Y}

def Occurs (c : Coloring f α A) (p : PrimeSpectrum A) (a : α) : Prop :=
  ∃ (B : _) (φ : A ⟶ B) (q : PrimeSpectrum B), primeMap φ q = p ∧ ∃ z h, c.color φ z h q = a

lemma Relay.occurs_send {x : X A} {y : Y A} (r : Relay f g x y)
    (c : Coloring f α A) hc p a :
    (r.send c hc).Occurs p a ↔ c.Occurs p a := by
  constructor
  · rintro ⟨B,φ,q,hp,w,h,ha⟩
    obtain ⟨z, hz, rfl⟩ := r.surj φ w h
    rw [r.color_send] at ha
    exact ⟨B,φ,q,hp,z,_,ha⟩
  · rintro ⟨B,φ,q,hp,z,h,ha⟩
    refine ⟨B,φ,q,hp, r.fw φ z (by rwa [← hc]), r.compat .., ?_⟩
    erw [r.color_send]
    exact ha

lemma occurs_of_map (c : Coloring f α A) (φ : A ⟶ B) (p) (a) :
    (c.map φ).Occurs p a → c.Occurs (primeMap φ p) a := by
  rintro ⟨C,ψ,q,rfl,z,h,ha⟩
  exact ⟨C, φ ≫ ψ,q,rfl,z,(by rw [X.map_comp]; exact h),ha⟩


lemma Single.unique {c : Coloring f (Option α) A} (hc : c.Single)
    {p} {a b : α} (ha : c.Occurs p (some a)) (hb : c.Occurs p (some b)) :
    a = b := by
  obtain ⟨B,φ,q,rfl,z,h,ha⟩ := ha
  obtain ⟨C,ψ,r,hp,w,h',hb⟩ := hb
  have he : point (X:=Spec A) φ q = point ψ r := (ptSpec A).injective hp.symm
  obtain ⟨D,f₁,f₂,s,rfl,rfl,e⟩ := (point_eq_iff ..).mp he
  rw [c.naturality] at ha hb
  have aux (l : A ⟶ D) (z w : Z D) hz hw
      (h₁ : c.color l z hz s = some a) (h₂ : c.color l w hw s = some b) : a = b := by
    have hzw := hc l s z w hz hw (by simp [h₁]) (by simp [h₂])
    apply Option.some.inj
    rw [← h₁,← h₂, ← primeMap_toResidue s ⊥, c.naturality,c.naturality]
    exact congrFun (Coloring.congr rfl rfl hzw) _
  refine aux _ _ (Z.map f₂ w) _ ?_ ha ?_
  · rw [show φ ≫ f₁ = ψ ≫ f₂ from e,X.map_comp,h',f.naturality]
  · exact (congrFun (Coloring.congr rfl e rfl) _).trans hb

end Coloring

namespace palette

lemma point_mem_support (x : palette f α A) p a :
    point x p ∈ support f a ↔ (read x).Occurs p (some a) := by
  constructor
  · rintro ⟨B,y,q,e,z,h,ha⟩
    obtain ⟨C,φ,ψ,t,rfl,rfl,e'⟩ := (point_eq_iff ..).mp e
    apply Coloring.occurs_of_map
    rw [← read_map, ← e', read_map]
    rw [Coloring.naturality] at ha
    exact ⟨C,𝟙 _,t,rfl, Z.map φ z, (by
      rw [X.map_id,f.naturality,← h,X.map_id]
      rfl), ha⟩
  · rintro ⟨B,φ,q,rfl,z,h,ha⟩
    refine ⟨B, (palette f α).map φ x,q,point_map ..,z,?_⟩
    rw [read_map]
    exact ⟨by rw [X.map_id]; exact h,ha⟩

lemma stable_support {G : GD X} (P : G.Action f) (a : α) :
    (action P α).gd.Stable (support f a) := by
  intro b
  cases b with | point B b p =>
  rw [ptMap_point,ptMap_point,point_mem_support,point_mem_support]
  change _ ↔ (read ((action P α).act b.val.1 b.val.2 b.2)).Occurs _ _
  rw [read_act]
  exact (Coloring.Relay.occurs_send ..).symm

lemma disjoint_support (f : Z ⟶ X) {a b : α} (h : a ≠ b) :
    Disjoint (support f a) (support f b) := by
  rw [Set.disjoint_left]
  intro p
  cases p with | point _ x _ =>
  rw [point_mem_support,point_mem_support]
  exact fun h₁ h₂ => h ((single x).unique h₁ h₂)

end palette

lemma envelope.stable_support {G : GD X} (P : G.Action f) :
    (action P).gd.Stable (support f) :=
  palette.stable_support P ()

end OAI.NumberTheory.Langlands.AG
