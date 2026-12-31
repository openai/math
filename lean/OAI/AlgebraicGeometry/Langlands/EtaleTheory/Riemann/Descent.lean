module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Compact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Colimit

/-! # Descending cocycles -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open Deck Place

variable {L M : Type} [Field L] [Field M] {S : Subring L} {A : Deck M} {n : ℕ}

/-- Extract patches downstairs trapping a given patch upstairs. -/
def Traps (f : L →+* M) (D : Subring L) (B : Subring M) : Prop :=
  ∀ v : ValuationSubring M, D ≤ (v.comap f).toSubring → B ≤ v.toSubring

def Trappable (f : L →+* M) (S : Subring L) (A : Deck M) : Prop :=
  ∀ v : ValuationSubring L, S ≤ v.toSubring →
    ∃ D ≤ v.toSubring, FG S D ∧ ∃ i, Traps f D (A i)

lemma trap_selection {f : L →+* M} (t : Trappable f S A)
    (y : W A.I n → L) (hy : (fun w => f (y w)) ∈ A.good (S.map f) n) :
    ∃ B : Deck L, B.Covers S ∧ ∃ g : B.I → A.I,
      (∀ i, Traps f (B i) (A (g i))) ∧
      (fun w => y (w.map g)) ∈ B.good S n := by
  obtain ⟨B,h,k⟩ := selection (R := S)
    (fun D => (∃ i, Traps f D (A i)) ∧ ∀ w, y w ∈ D ∨ (y w)⁻¹ ∈ D)
    (fun v m => by
      obtain ⟨D,g,d,i,a⟩ := t v m
      obtain ⟨E,e,b,l,r⟩ := orient d g y
      exact ⟨E,e,b,⟨i,fun _ j => a _ (l.trans j)⟩,r⟩)
  choose g hg using fun i => (k i).1
  refine ⟨B,h,g,hg,fun w => ?_⟩
  dsimp only
  cases n with
  | zero =>
    obtain ⟨x,m,e⟩ := hy (w.map g)
    exact f.injective e ▸ m
  | succ n =>
    apply loc_global
    intro v hv
    refine loc_orient hv (((k (w 0)).2 _).imp (fun h => patch_le w 0 h) (fun h => patch_le w 0 h)) ?_
    obtain ⟨u,rfl⟩ := prolong f v
    exact join_le (Subring.map_le_iff_le_comap.mpr (base.trans hv))
      (fun i => hg _ u ((patch_le w i).trans hv)) (hy (w.map g))

lemma descend {f : L →+* M} (t : Trappable f S A) (h : A.Covers (S.map f))
    (x : (A.cech (S.map f)).cycles n) (e : ∀ w, x.val.val w ∈ Set.range f) :
    h.germ ((A.cech _).π n x) ∈ (act (full_mem f S)).range := by
  choose y hy using e
  obtain ⟨B,k,g,hg,m⟩ := trap_selection t y (by rw [funext hy]; exact x.val.property)
  let E : Deck M := ⟨B.I,fun i => (B i).map f ⊔ A (g i)⟩
  have l : E.Covers (S.map f) := by
    refine ⟨fun i => ((k.fg i).map f).sup (h.fg _), fun v hv => ?_⟩
    obtain ⟨i,b⟩ := (k.image f).hit v hv
    exact ⟨i,sup_le b (hg i v (Subring.map_le_iff_le_comap.mp b))⟩
  have s : A.Sub E g := fun _ => le_sup_right
  have b : B.Reads E (.full f) S (S.map f) id :=
    (B.image_reads f S).before (show (B.image f).Sub E _ from fun _ => le_sup_left)
  let z : (B.cech S).X n := ⟨_,m⟩
  have hz : b.pull.f n z = (s.res _).f n x.val :=
    Subtype.ext (funext (fun w => hy (w.map g)))
  have dz : (B.cech S).d n z = 0 := by
    have inj : Function.Injective (b.pull.f (n+1)) := fun _ _ a =>
      Subtype.ext (funext fun w => f.injective (congrFun (congrArg Subtype.val a) w))
    exact inj (by rw [← b.pull.comm,hz,(s.res _).cocycle x.property,map_zero])
  refine ⟨k.germ ((B.cech S).cls z dz),?_⟩
  rw [act_reads _ b k l, ← s.germ h l]
  apply congrArg
  exact (E.cech _).cls_congr hz

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

