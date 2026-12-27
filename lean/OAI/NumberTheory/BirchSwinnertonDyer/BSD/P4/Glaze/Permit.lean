module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Flag

/-!
# Prescribed relative class

We are given λ (prescribed Betti lift) and γ (prescribed boundary
lift) in the middle coefficient E of a flag SES Y → E → U.
On the five-target presentation L we want
the relative class with these prescribed lifts
(and the prescribed zeros). Since the unit-coefficient arrow is
monic in our application, this target already determines
what to put in the source.

The permit is for **O**, defined by yielding this
prescribed relative class on **L**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {C V : Type*} [Category* C] [Category* V] [Abelian C] [Abelian V]
variable (F : C ⥤ V) {W : V} {Y E U : Flag C}

/-- Evaluate a complex and apply the realization. -/
abbrev term (n : ℤ) : CochainComplex C ℤ ⥤ V :=
  eval _ _ n ⋙ F

local notation "F₀" => term F 0

variable (A : Flag C)

namespace Flag
def left : A.B ⟶ A.O.right := biprod.inl ≫ biprod.inl
def right : A.N ⟶ A.O.right := biprod.inr

lemma Hom.left (f : Hom Y E) :
    Y.left ≫ f.O.right = f.B ≫ E.left := by
  simp [Flag.left, Hom.O]

lemma left_forget : A.left ≫ A.enter.right ≫ A.forget.right = 𝟙 _ := by
  simp [left, enter, forget]

lemma right_forget : A.right ≫ A.enter.right ≫ A.forget.right = 0 := by
  simp [right, enter, forget]

def lifts (l : W ⟶ (F₀).obj A.B) (γ : W ⟶ (F₀).obj A.N) : W ⟶ (F₀).obj A.O.right :=
  (l ≫ (F₀).map A.left) + (γ ≫ (F₀).map A.right)

lemma lifts_forget [F.Additive] (l : W ⟶ (F₀).obj A.B) (γ : W ⟶ (F₀).obj A.N) :
    A.lifts F l γ ≫ (F₀).map A.enter.right ≫ (F₀).map A.forget.right = l := by
  simp only [lifts, add_comp, assoc, ← Functor.map_comp, left_forget, right_forget,
    Functor.map_zero, comp_zero, add_zero]
  erw [(F₀).map_id A.B,comp_id]

section
variable (i : Hom Y E) (p : Hom E U)

def Permit (l : W ⟶ (F₀).obj E.B) (γ : W ⟶ (F₀).obj E.N)
    (a : W ⟶ center F Y.O) : Prop :=
  Relative F i.L p.L (E.lifts F l γ ≫ (F₀).map E.enter.right)
    (a ≫ centerMap F Y.enter)

/-- Input for existence of the permit and computation of its representative.
The Betti slot (in Y) of the output representative is also specified.
Its residue slot is zero — appropriate for the cutoff used here. -/
structure Match (l : W ⟶ (F₀).obj E.B) (γ : W ⟶ (F₀).obj E.N)
    (b : W ⟶ (F₀).obj Y.B) : Prop where
  l_closed : l ≫ F.map (E.B.d 0 1) = 0
  γ_closed : γ ≫ F.map (E.N.d 0 1) = 0
  fits : ∃ x : W ⟶ (F₀).obj E.G, ∃ y : W ⟶ (F₀).obj E.T,
    b ≫ (F₀).map i.B = (x ≫ (F₀).map E.arch) - l ∧
    y ≫ (F₀).map E.residue = 0 ∧
    (x ≫ (F₀).map (biprod.inl ≫ E.g)) + (y ≫ (F₀).map (biprod.inr ≫ E.g)) =
      γ ≫ (F₀).map E.n

end

instance : IsIso (centerMap F A.enter) := by
  unfold centerMap
  infer_instance

variable {F} {i : Hom Y E} {p : Hom E U}
variable {l : W ⟶ (term F 0).obj E.B} {γ : W ⟶ (term F 0).obj E.N}
  {b : W ⟶ (term F 0).obj Y.B} {a a' : W ⟶ center F Y.O}

lemma Permit.forget [F.Additive] (h : Permit F i p l γ a) :
    Relative F i.D p.D l (a ≫ centerMap F (Y.enter ≫ Y.forget)) := by
  have d := Relative.map h _ _ _ i.forget p.forget
  erw [assoc, lifts_forget, assoc, ← centerMap_comp] at d
  exact d

lemma Match.closed (h : Match F i l γ b) :
    E.lifts F l γ ≫ F.map (E.O.right.d 0 1) = 0 := by
  change ((l ≫ F.map (E.left.f 0)) + (γ ≫ F.map (E.right.f 0))) ≫ _ = _
  erw [add_comp, assoc, assoc, ← F.map_comp, ← F.map_comp,
    E.left.comm, E.right.comm, F.map_comp, F.map_comp (E.N.d 0 1), ← assoc l, ← assoc γ,
    h.l_closed, h.γ_closed, zero_comp, zero_comp, add_zero]

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma to_X' (z : W ⟶ (F₀).obj (E.G ⊞ E.T))
    (hz : z ≫ (F₀).map E.g = γ ≫ (F₀).map E.n) :
    ∃ x : W ⟶ (F₀).obj E.X', x ≫ (F₀).map E.pair = z ∧ x ≫ (F₀).map E.readN = γ := by
  have hz' : ((z ≫ (F₀).map biprod.inl) + (γ ≫ (F₀).map biprod.inr)) ≫ (F₀).map E.k = 0 := by
    simp [-Functor.comp_map, ← Functor.map_comp, k, hz]
  let s : IsSES ((F₀).map (kernel.ι E.k)) ((F₀).map E.k) := ((E.kernel_series).f 0).map F
  exact ⟨s.lift _ hz',
    by rw [pair, Functor.map_comp, s.lift_f_assoc]; simp [-Functor.comp_map, ← Functor.map_comp],
    by rw [readN, Functor.map_comp, s.lift_f_assoc]; simp [-Functor.comp_map, ← Functor.map_comp]⟩

private lemma row (A : Flag C) :
    A.O.hom =
      ((A.pair ≫ biprod.fst ≫ A.arch ≫ A.left) +
      (show A.X' ⟶ A.O.right from
        A.pair ≫ biprod.snd ≫ A.residue ≫ biprod.inr ≫ biprod.inl)) +
      (A.readN ≫ A.right) := by
  apply biprod.hom_ext
  · apply biprod.hom_ext <;> simp [O, left, right, h]
  · simp [O, left, right]

lemma Match.inside (h : Match F i l γ b) :
    ∃ x : W ⟶ (F₀).obj E.O.left,
      (b ≫ (F₀).map Y.left) ≫ (F₀).map i.O.right =
        (x ≫ (F₀).map E.O.hom) - E.lifts F l γ := by
  obtain ⟨g, t, hg, ht, he⟩ := h.fits
  rw [Functor.map_comp, Functor.map_comp, ← assoc g, ← assoc t, ← add_comp] at he
  obtain ⟨x, hx, m⟩ := to_X' _ he
  refine ⟨x, ?_⟩
  have fg : (x ≫ (F₀).map E.pair) ≫ (F₀).map biprod.fst = g := by
    rw [hx]; simp [-Functor.comp_map, ← Functor.map_comp]
  have ft : (x ≫ (F₀).map E.pair) ≫ (F₀).map biprod.snd = t := by
    rw [hx]; simp [-Functor.comp_map, ← Functor.map_comp]
  rw [assoc, ← Functor.map_comp, i.left, row]
  simp only [Functor.map_add, Functor.map_comp, comp_add, ← assoc, fg, ft, ht, m, hg, zero_comp, add_zero, lifts]
  rw [add_sub_add_right_eq_sub, sub_comp]

variable (s : SES i p) (m : Mono U.L.hom)
include s m

lemma Permit.unique (h : Permit F i p l γ a) (h' : Permit F i p l γ a') :
    a = a' :=
  (cancel_mono _).mp (Relative.unique s.L h h')

lemma Match.printed (h : Match F i l γ b) : ∃ w, Printed F p.O w (E.lifts F l γ) := by
  obtain ⟨x, hx⟩ := h.inside
  have := U.mono_open m
  exact ⟨_, printed_of_match s.O h.closed _ hx⟩

lemma exists_permit (h : Match F i l γ b) : ∃ a, Permit F i p l γ a := by
  obtain ⟨w, hw⟩ := h.printed s m
  obtain ⟨v, hv⟩ := exists_relative s.L (hw.map _ _ p.enter)
  refine ⟨v ≫ inv (centerMap F Y.enter), ?_⟩
  rw [Permit, assoc, IsIso.inv_hom_id, comp_id]
  exact hv

/-- Identification in the open presentation via naturality. -/
lemma Permit.in_open (g : Permit F i p l γ a) (h : Match F i l γ b) :
    Relative F i.O p.O (E.lifts F l γ) a := by
  obtain ⟨w, hw⟩ := h.printed s m
  obtain ⟨a', ha'⟩ := exists_relative s.O hw
  have g' : Permit F i p l γ a' := ha'.map _ _ _ i.enter p.enter
  rwa [g.unique s m g']

end Flag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
