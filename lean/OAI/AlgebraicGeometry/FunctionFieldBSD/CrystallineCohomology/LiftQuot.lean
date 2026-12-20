module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LogCoord
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Shell
/-!
# The enlarged lift torsor in the lifted case

Pairs (UVE point, vector) with vector points and faint points identified
with vectors. Faint points are sent to vectors via the logarithm.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

structure Lifting (p : ℕ) where
  prime : p.Prime
  R : Type
  [instRing : CommRing R]
  A : AGp (Sp R)
  U : A.UVE
  coord : Coord U
  univ {T : Type} [CommRing T] (g : WTest p T) (s : R →+* T) :
    U.toUVBase.IsUniversal (WTest p) s

attribute [instance] Lifting.instRing

namespace Lifting

variable (X : Lifting p) {s : X.R →+* T}

abbrev base : Base p where
  R := X.R
  K := X.R
  π := .id _
  surj := surjective_id
  lifts s _ := ⟨s,rfl⟩
  A := X.A
  U := X.U
  coord := X.coord

abbrev M (T : Type) := Fin X.U.n ⊕ Fin X.U.n → T

abbrev Log (x : X.U.E.atPt s) (v : X.M T) := X.coord.eBasis.HasLog p x v

lemma exists_log (g : WTest p T) {x : X.U.E.atPt s} (h : Faint (p : T) x) :
    ∃ v, X.Log x v :=
  X.coord.eBasis.exists_log X.prime (arcLiftable X.U) g h

lemma neg_log {x : X.U.E.atPt s} {v : X.M T} (h : X.Log x v) : X.Log (-x) (-v) := by
  refine ⟨fun i => dvd_neg.mpr (h.dvd i), ?_⟩
  intro n S _ t φ e hd
  rw [smul_neg,map_neg,h.first n φ e hd,
    show φ ∘ (-v) = -(φ ∘ v) from funext fun _ => map_neg φ _,map_neg]

def relations (s : X.R →+* T) : AddSubgroup (X.U.E.atPt s × X.M T) where
  carrier := {z | ∃ u x v, Faint (p : T) x ∧ X.Log x v ∧
    z = (X.U.i _ u + x, -(rightV u + v))}
  zero_mem' := ⟨0,0,0,faint_zero _,.zero _,by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,x,v,h,l,rfl⟩ ⟨u',x',v',h',l',rfl⟩
    refine ⟨u+u',x+x',v+v',h.add h',l.add l',?_⟩
    rw [map_add,map_add]
    apply Prod.ext <;> dsimp <;> abel
  neg_mem' := by
    rintro _ ⟨u,x,v,h,l,rfl⟩
    refine ⟨-u,-x,-v,h.neg,X.neg_log l,?_⟩
    rw [map_neg,map_neg]
    apply Prod.ext <;> dsimp <;> abel

def Group (s : X.R →+* T) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (_ ⧸ X.relations s)

def pair (s : X.R →+* T) : (X.U.E.atPt s × X.M T) →+ X.Group s :=
  QuotientAddGroup.mk' (X.relations s)

def fromE (s : X.R →+* T) : X.U.E.atPt s →+ X.Group s :=
  (X.pair s).comp (.inl _ _)

def vec (s : X.R →+* T) : X.M T →+ X.Group s :=
  (X.pair s).comp (.inr _ _)

lemma pair_eq (s : X.R →+* T) (x : X.U.E.atPt s) (v : X.M T) :
    X.pair s (x,v) = X.fromE s x + X.vec s v := by
  change _ = X.pair s (x,0) + X.pair s (0,v)
  rw [← map_add]
  simp

lemma decomp (y : X.Group s) : ∃ x v, y = X.fromE s x + X.vec s v := by
  obtain ⟨⟨x,v⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (X.relations s) y
  exact ⟨x,v,X.pair_eq _ _ _⟩

lemma fromE_eq_vec {y : X.U.E.atPt s} {w : X.M T} :
    X.fromE s y = X.vec s w ↔ ∃ u x v, Faint (p : T) x ∧ X.Log x v ∧
      y = X.U.i _ u + x ∧ w = rightV u + v := by
  rw [← sub_eq_zero,sub_eq_add_neg,← map_neg,← pair_eq]
  have e : X.pair s (y,-w) = 0 ↔ (y,-w) ∈ X.relations s :=
    QuotientAddGroup.eq_zero_iff _
  rw [e]
  simp [relations,-neg_add_rev]

lemma fromE_i (s : X.R →+* T) (u : Fin X.U.n → T) :
    X.fromE s (X.U.i _ u) = X.vec s (rightV u) :=
  X.fromE_eq_vec.mpr ⟨u,0,0,faint_zero _,.zero _,by simp⟩

lemma fromE_log {x : X.U.E.atPt s} {v : X.M T}
    (h : Faint (p : T) x) (l : X.Log x v) :
    X.fromE s x = X.vec s v :=
  X.fromE_eq_vec.mpr ⟨0,x,v,h,l,by simp⟩

lemma vec_inj (g : WTest p T) (s : X.R →+* T) : Injective (X.vec s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  rw [← map_zero (X.fromE s)] at hw
  obtain ⟨u,x,v,h,l,e,rfl⟩ := X.fromE_eq_vec.mp hw.symm
  have ex : x = X.U.i _ (-u) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_right e.symm
  subst x
  have hd := (faint_i_iff p s (-u)).mp h
  have ev : v = rightV (-u) := l.unique (X.coord.hasLog_snd p s _ hd) g
  rw [ev,map_neg,add_neg_cancel]

lemma fromE_special (z : (p : T) = 0) {y : X.U.E.atPt s} {w : X.M T}
    (e : X.fromE s y = X.vec s w) : X.U.p.pt _ y = 0 := by
  obtain ⟨u,x,v,h,_,rfl,_⟩ := X.fromE_eq_vec.mp e
  rw [h.eq_zero z,add_zero,UVBase.p_i]

section
variable {C : Type} [AddCommGroup C]

structure Respects (f : X.U.E.atPt s →+ C) (g : X.M T →+ C) : Prop where
  i (u : Fin X.U.n → T) : f (X.U.i _ u) = g (rightV u)
  log (x : X.U.E.atPt s) (v : X.M T) (h : Faint (p : T) x) (l : X.Log x v) :
    f x = g v

variable {X} {f : X.U.E.atPt s →+ C} {g : X.M T →+ C}

def Respects.desc (h : X.Respects f g) : X.Group s →+ C :=
  QuotientAddGroup.lift (X.relations s) (f.coprod g) (by
    rintro _ ⟨u,x,v,hx,l,rfl⟩
    change f (X.U.i _ u + x) + g (-(rightV u + v)) = 0
    rw [map_add,h.i,h.log x v hx l,map_neg,map_add,add_neg_cancel])

lemma Respects.desc_fromE (h : X.Respects f g) (y : X.U.E.atPt s) :
    h.desc (X.fromE s y) = f y := by
  change f y + g 0 = _
  simp

lemma Respects.desc_vec (h : X.Respects f g) (v : X.M T) :
    h.desc (X.vec s v) = g v := by
  change f 0 + g v = _
  simp

end
end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
