module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Torus

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Die
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Grid
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Origin
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Residue

/-! Individual word charts and their toric restrictions. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Forms Laurent Laurent.Grid

variable {K : Type} [Field K] {d p m n : ℕ}

variable {X Y : Over (spec K)} {w : W d n} {i : Y ⟶ X}

abbrev Item (X : Over (spec K)) (p : ℕ) := ((forms (spot p) K).val X.hom).X p

lemma got (a : Die X) {x} (hx : x ∈ grade a.f p) :
    ∃ y : Item X p, a.see y = x := a.realize (I:=spot p) le_rfl (Nat.lt_succ_self _) hx

abbrev itemMap (i : Y ⟶ X) (p) : Item X p →+ Item Y p :=
  (shift (forms (spot p) K) i).f p

structure Ticket (w : W d n) (i : Y ⟶ X) where
  a : Die X
  b : Die Y
  ρ : a.A →+* Laurent K (Fin d)
  reads : Reads a.f ρ (support w)
  inject : Function.Injective (Forms.map _ reads.allows)

namespace Ticket

variable (t : Ticket w i)

abbrev q := t.a.res t.b i

def ray (p : ℕ) : Item X p →+ Ω K d :=
  (Forms.map _ t.reads.allows).toAddMonoidHom.comp t.a.see

lemma inj (p) : Function.Injective (t.ray p) := t.inject.comp t.a.see_inj

lemma lands (x : Item X p) : t.ray p x ∈ log K (support w) p :=
  t.reads.lands_log (t.a.grade x)

lemma ray_zero {x} (hx : x ∈ log K (support w) 0) : ∃ y, t.ray 0 y = x := by
  obtain ⟨r,rfl⟩ := range_C (grade_of_box hx)
  rw [log,boxWeight,box_zero,Nat.cast_zero,neg_zero] at hx
  obtain ⟨r,rfl⟩ := t.reads.lifts _ (mem_chart.mpr hx)
  obtain ⟨y,e⟩ := got t.a (C_mem t.a.f r)
  exact ⟨y,(congrArg (Forms.map _ t.reads.allows) e).trans (map_C ..)⟩

lemma natural {X' Y' : Over (spec K)} {w' : W d m} {i' : Y' ⟶ X'}
    (s : Ticket w' i') (r : X' ⟶ X)
    (g : ∀ x, s.ρ (t.a.res s.a r x) = t.ρ x) (x : Item X p) :
    s.ray p (itemMap r p x) = t.ray p x := by
  refine (congrArg (Forms.map _ s.reads.allows) (t.a.see_shift s.a r x)).trans ?_
  unfold Die.bar; rw [← Forms.map_comp]
  change _ = Forms.map _ t.reads.allows _
  congr 2
  exact RingHom.ext g

lemma surj (h : Function.Surjective t.q) (p) : Function.Surjective (itemMap i p) := by
  intro y
  obtain ⟨x,hx,e⟩ := surj_grade (t.a.allows t.b i) h (t.b.grade y)
  obtain ⟨x,rfl⟩ := got _ hx
  exact ⟨x,t.b.see_inj ((t.a.see_shift t.b i x).trans e)⟩

lemma cut_zero (x : Item X p) :
    itemMap i p x = 0 ↔ t.a.bar t.b i (t.a.see x) = 0 := by
  rw [← t.a.see_shift]; exact (map_eq_zero_iff _ t.b.see_inj).symm

/-- For relative calculation. -/
structure Bright : Prop where
  surj (p:ℕ) : Function.Surjective (itemMap i p)
  restrict {p:ℕ} (x : Item X p) : itemMap i p x = 0 → t.ray p x ∈ rel K (support w) p
  lift {p:ℕ} {x} : x ∈ rel K (support w) p → ∃ y, t.ray p y = x ∧ itemMap i p y = 0

lemma Bright.restrict_iff {t : Ticket w i} (h : t.Bright) (x : Item X p) :
    itemMap i p x = 0 ↔ t.ray p x ∈ rel K (support w) p :=
  ⟨h.restrict _, fun g => by
    obtain ⟨y,e,z⟩ := h.lift g
    rwa [← t.inj p e]⟩

structure Base : Prop where
  bij : Function.Bijective t.b.f
  vanish (k : Fin d) : ∃ a, t.ρ a = Laurent.x K k ∧ t.q a = 0

lemma bright_origin (h : t.Base) (e : support w = ∅) : t.Bright := by
  let o : Origin t.a.f t.b.f (Fin d) :=
    ⟨t.ρ,e ▸ t.reads,t.inject,t.q,t.a.over t.b i,h.bij,h.vanish⟩
  have u : Function.Surjective t.q := fun b =>
    let ⟨k,s⟩ := h.bij.2 b
    ⟨_,(o.comm k).trans s⟩
  have a {p:ℕ} (x : Item X p) :
      itemMap i p x = 0 ↔ t.ray p x ∈ rel K (support w) p := by
    rw [t.cut_zero,e]
    exact (o.rel_iff (t.a.grade _)).symm
  refine ⟨t.surj u,fun x => (a x).mp,?_⟩
  intro p x hx
  have l : x ∈ log K ∅ p := by
    rw [← e]
    exact box_mono (pouch_mono subset_rfl (show -(p:ℤ) ≤ 1-p by omega)) hx
  obtain ⟨y,hy,rfl⟩ := o.reads.lift_empty l
  obtain ⟨y,rfl⟩ := got _ hy
  exact ⟨y,rfl,(a y).mpr hx⟩

variable {w : W d (n+1)} (s : Ticket w i)

structure Lens where
  t : s.a.A
  tor : s.ρ t = Laurent.x K (w 0).down
  cut : Forms.Cut s.a.f s.b.f s.q t
  regular : ∃ V : VectorField s.a.f, V.v t = 1

namespace Lens

variable {s} (l : s.Lens)

abbrev window : Window s.a.f s.b.f (support w) :=
  ⟨_,⟨0,rfl⟩,s.ρ,s.reads,s.inject,s.q,l.t,l.tor,l.cut,l.regular⟩

include l

lemma bright : s.Bright := by
  refine ⟨s.surj l.cut.surj,?_,?_⟩
  · intro p x h
    exact s.reads.lands_rel l.cut _ l.tor (s.a.grade x) ((s.cut_zero x).mp h)
  · intro p x hx
    obtain ⟨y,hy,e,rfl⟩ := s.reads.lift_rel l.cut ⟨0,rfl⟩ l.tor hx
    obtain ⟨y,rfl⟩ := got _ hy
    exact ⟨y,rfl,(s.cut_zero y).mpr e⟩

lemma high (h : d ≤ p) (y : Item Y p) : y = 0 := by
  obtain ⟨x,hx,e⟩ := l.window.surj (zero_mem _) (s.b.grade y)
  have z := grade_of_box hx
  rw [cubic.coords.vanish (by simpa)] at z
  obtain rfl : x = 0 := z
  exact s.b.see_inj (e.zero.2.trans (map_zero _).symm)

end Lens
end Ticket
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
