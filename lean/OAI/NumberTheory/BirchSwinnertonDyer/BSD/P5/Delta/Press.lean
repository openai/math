module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flight.Takeoff

/-!
# The tower test

One fixed Visa, testing arithmetic matrices with rational denominator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat

@[instance_reducible] def vertical : Flight :=
  ⟨ℕ,Filter.atTop,inferInstance,id,Filter.tendsto_id⟩

namespace Setting

variable (s : Setting)

/-- Our tower test (via concrete length ultralimit). -/
def lab : vertical.TrialSpace s.p s.R := vertical.chamber s.p s.R

abbrev E := s.lab.E
abbrev H : s.A ⥤ s.E := s.lab.H
abbrev visa : Visa s.p vertical s.H := s.lab.visa

section

variable {X Y Z : s.Raw}

/-- Value in the tower test. -/
abbrev vault (X : s.Raw) := s.H.obj (s.cash.obj X)

/-- Integral test. -/
def peek (f : X ⟶ Y) : s.vault X ⟶ s.vault Y :=
  s.H.map (s.cash.map f)

lemma peek_injective : Function.Injective (s.peek (X := X) (Y := Y)) :=
  (s.cash ⋙ s.H).map_injective

@[simp] lemma peek_id (X : s.Raw) : s.peek (𝟙 X) = 𝟙 _ := (s.cash ⋙ s.H).map_id X

lemma peek_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    s.peek (f ≫ g) = s.peek f ≫ s.peek g :=
  (s.cash ⋙ s.H).map_comp ..

lemma peek_add (f g : X ⟶ Y) : s.peek (f + g) = s.peek f + s.peek g :=
  (s.cash ⋙ s.H).map_add ..

lemma peek_sub (f g : X ⟶ Y) : s.peek (f - g) = s.peek f - s.peek g :=
  (s.cash ⋙ s.H).map_sub ..

@[simp] lemma peek_zero (X Y : s.Raw) : s.peek (0 : X ⟶ Y) = 0 :=
  (s.cash ⋙ s.H).map_zero ..

lemma peek_sum {T : Type*} (t : Finset T) (g : T → (X ⟶ Y)) :
    s.peek (∑ i ∈ t, g i) = ∑ i ∈ t, s.peek (g i) :=
  (s.cash ⋙ s.H).map_sum ..

instance (f : X ⟶ Y) [IsSplitEpi f] : IsSplitEpi (s.peek f) :=
  inferInstanceAs (IsSplitEpi ((s.cash ⋙ s.H).map f))

instance (f : X ⟶ Y) [IsIso f] : IsIso (s.peek f) :=
  inferInstanceAs (IsIso ((s.cash ⋙ s.H).map f))

lemma peek_inv (f : X ⟶ Y) [IsIso f] : s.peek (inv f) = inv (s.peek f) :=
  (s.cash ⋙ s.H).map_inv _

lemma peek_lift (f : X ⟶ Y) : s.peek f = s.visa.lift (fun i => (press _ _ i).map f) :=
  s.visa.const _

end

/-- Test at a single precision. -/
abbrev chip := press s.R s.p

open Common.Hodge

abbrev spin (w : ℤ) : s.Endo := (Cris.phiEquiv _ _ ^ w).toLinearMap

lemma spin_zero : s.spin 0 = 1 := by rw [spin,zpow_zero]; rfl
lemma spin_one : s.spin 1 = s.φ := by rw [spin,zpow_one]; rfl

lemma spin_add (w v : ℤ) : s.spin (w+v) = s.spin v * s.spin w := by
  rw [add_comm, spin, zpow_add]; rfl

lemma spin_comm (w : ℤ) (a : s.J) : s.spin w * s.ψ a = s.ψ a * s.spin w := by
  refine LinearMap.ext fun x => ?_
  change s.spin w (s.ψ a x) = s.ψ a ((s.spin w) x)
  exact Cris.phiEquiv_zpow_map (base s.p) (P4.Coeff.Hom.localV s.p a) w x

section Integral

/-- A test arrow earned arithmetically. -/
def Earns (I : Finset ℝ) {X Y : s.Raw} (f : s.vault X ⟶ s.vault Y) : Prop :=
  ∃ g : X ⟶ Y, s.Over I g ∧ s.peek g = f

variable {s} {I J : Finset ℝ} {X Y Z : s.Raw}

lemma Over.earns {g : X ⟶ Y} (u : s.Over I g) : s.Earns I (s.peek g) :=
  ⟨_,u,rfl⟩

namespace Earns

variable {f f' : s.vault X ⟶ s.vault Y} (e : s.Earns I f)

lemma zero : s.Earns I (0 : s.vault X ⟶ s.vault Y) :=
  ⟨0,.zero,s.peek_zero _ _⟩

lemma id (h : s.Over I (𝟙 X)) : s.Earns I (𝟙 (s.vault X)) :=
  ⟨_,h,s.peek_id _⟩

def get (e : s.Earns I f) : X ⟶ Y := e.choose

include e

lemma over : s.Over I e.get := e.choose_spec.1

lemma paid : s.peek e.get = f := e.choose_spec.2

lemma verified {g : X ⟶ Y} (h : s.peek g = f) : s.Over I g := by
  rw [s.peek_injective (h.trans e.paid.symm)]
  exact e.over

lemma mono (l : I ⊆ J) : s.Earns J f :=
  ⟨_,e.over.mono l,e.paid⟩

lemma add (e' : s.Earns I f') : s.Earns I (f + f') :=
  ⟨_,e.over.add e'.over,by rw [peek_add,e.paid,e'.paid]⟩

lemma sub (e' : s.Earns I f') : s.Earns I (f - f') :=
  ⟨_,e.over.sub e'.over,by rw [peek_sub,e.paid,e'.paid]⟩

lemma comp {g : s.vault Y ⟶ s.vault Z} (e' : s.Earns I g) :
    s.Earns I (f ≫ g) :=
  ⟨_,e.over.comp e'.over,by rw [peek_comp,e.paid,e'.paid]⟩

omit e

lemma sum {T : Type*} {t : Finset T} {g : T → (s.vault X ⟶ s.vault Y)}
    (h : ∀ i ∈ t, s.Earns I (g i)) :
    s.Earns I (∑ i ∈ t, g i) :=
  Finset.sum_induction _ _ (fun _ _ => Earns.add) Earns.zero h

end Earns
end Integral

section Rational

/-- A test arrow earned arithmetically. -/
def QEarns (I : Finset ℝ) {X Y : s.A} (f : s.H.obj X ⟶ s.H.obj Y) : Prop :=
  ∃ g : X ⟶ Y, s.QOver I g ∧ s.H.map g = f

variable {s} {I J : Finset ℝ} {X Y Z : s.A}

lemma QOver.earns {g : X ⟶ Y} (u : s.QOver I g) : s.QEarns I (s.H.map g) :=
  ⟨_,u,rfl⟩

namespace QEarns

variable {f f' : s.H.obj X ⟶ s.H.obj Y} (e : s.QEarns I f)

lemma zero : s.QEarns I (0 : s.H.obj X ⟶ s.H.obj Y) :=
  ⟨0,.zero,s.H.map_zero _ _⟩

lemma id (h : s.QOver I (𝟙 X)) : s.QEarns I (𝟙 (s.H.obj X)) :=
  ⟨_,h,s.H.map_id _⟩

def get (e : s.QEarns I f) : X ⟶ Y := e.choose

include e

lemma over : s.QOver I e.get := e.choose_spec.1

lemma paid : s.H.map e.get = f := e.choose_spec.2

lemma verified {g : X ⟶ Y} (h : s.H.map g = f) : s.QOver I g := by
  rw [s.H.map_injective (h.trans e.paid.symm)]
  exact e.over

lemma mono (l : I ⊆ J) : s.QEarns J f :=
  ⟨_,e.over.mono l,e.paid⟩

lemma add (e' : s.QEarns I f') : s.QEarns I (f + f') :=
  ⟨_,e.over.add e'.over,by rw [Functor.map_add,e.paid,e'.paid]⟩

lemma sub (e' : s.QEarns I f') : s.QEarns I (f - f') :=
  ⟨_,e.over.sub e'.over,by rw [Functor.map_sub,e.paid,e'.paid]⟩

lemma comp {g : s.H.obj Y ⟶ s.H.obj Z} (e' : s.QEarns I g) :
    s.QEarns I (f ≫ g) :=
  ⟨_,e.over.comp e'.over,by rw [Functor.map_comp,e.paid,e'.paid]⟩

omit e

lemma sum {T : Type*} {t : Finset T} {g : T → (s.H.obj X ⟶ s.H.obj Y)}
    (h : ∀ i ∈ t, s.QEarns I (g i)) :
    s.QEarns I (∑ i ∈ t, g i) :=
  Finset.sum_induction _ _ (fun _ _ => QEarns.add) QEarns.zero h

end QEarns
end Rational

variable {s} {I : Finset ℝ} {X Y : s.Raw} {f : s.vault X ⟶ s.vault Y}

lemma Earns.q (e : s.Earns I f) : s.QEarns I f :=
  ⟨_,e.over.q,e.paid⟩

lemma Over.qEarns {g : X ⟶ Y} (u : s.Over I g) :
    s.QEarns I (s.peek g) := u.earns.q

lemma HasLift.ofEarns {Z : s.Raw} {g : Z ⟶ X} (l : s.HasLift I g)
    (e : s.Earns I (s.peek g ≫ f)) : s.Earns I f := by
  obtain ⟨a,u,h⟩ := l
  have c := u.earns.comp e
  rwa [← Category.assoc, ← peek_comp, h, s.peek_id, Category.id_comp] at c

lemma HasLift.ofQEarns {Z : s.Raw} {g : Z ⟶ X} (l : s.HasLift I g)
    (e : s.QEarns I (s.peek g ≫ f)) : s.QEarns I f := by
  obtain ⟨a,u,h⟩ := l
  have c := u.qEarns.comp e
  rwa [← Category.assoc, ← peek_comp, h, s.peek_id, Category.id_comp] at c

lemma HasLift.epi {g : X ⟶ Y} (l : s.HasLift I g) :
    Epi (s.peek g) :=
  have := l.split; inferInstance

lemma UnitOver.iso {g : X ⟶ Y} (u : s.UnitOver I g) :
    IsIso (s.peek g) :=
  have := u.1; inferInstance

lemma UnitOver.earns {g : X ⟶ Y} (u : s.UnitOver I g) [IsIso (s.peek g)] :
    s.Earns I (CategoryTheory.inv (s.peek g)) :=
  have := u.1
  ⟨_,u.inv,s.peek_inv _⟩

end Setting

namespace Blank
variable {s : Setting} {X Y : Scene s} {q : Motif} (A : Blank X q) (B : Blank Y q)

/-- Value in the tower test. -/
abbrev metal := s.vault A.raw

abbrev give : A.metal ⟶ B.metal := s.peek (A.res B)

end Blank

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
