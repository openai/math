module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Permit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMore

/-!
# Assembling the flag

Here is the construction from localization data (the wedge).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Splice SharedCat
set_option maxHeartbeats 30000

variable {C V : Type*} [Category* C] [Abelian C] [Category* V] [Abelian V]
variable {I : Type} [Finite I] {v : I} {A A' A'' : Lines I C}
variable (Y : Wedge v A)

@[instance_reducible]
def flag : Flag C where
  G := A.plumb.G
  B := A.plumb.B
  T := Y.T
  R := down.obj Y.R
  N := Y.N
  J := Y.J
  arch := A.plumb.arch
  residue := down.map Y.residue
  n := Y.n
  g := Y.g
  mono := inferInstance
  epi := inferInstance

lemma mono_L (h : Mono A.plumb.arch) : Mono Y.flag.L.hom := by
  change Mono (biprod.lift (biprod.map A.plumb.arch (down.map Y.residue)) Y.g)
  constructor
  intro Z a b e
  have fst : a ≫ biprod.fst = b ≫ biprod.fst := by
    rw [← cancel_mono A.plumb.arch]
    simpa using e =≫ biprod.fst ≫ biprod.fst
  refine biprod.hom_ext _ _ fst ?_
  have w := e =≫ biprod.snd ≫ biprod.fst
  simp [g, -Functor.comp_map] at w
  erw [← assoc, fst, assoc, sub_right_inj] at w
  rw [← cancel_mono (Y.o v).emb, assoc, assoc]
  exact w

variable {Y} {E : Wedge v A'} {U : Wedge v A''}

namespace Hom
variable (i : Hom Y E)

abbrev N : Y.N ⟶ E.N := Limits.Pi.map i.head

abbrev J : Y.J ⟶ E.J :=
  biprod.map ((air C).map (i.L v)) (biprod.map (i.head v) (Limits.Pi.map fun q => i.strip q.val))

lemma air_fin (q : I) :
    (air C).map i.G ≫ A'.plumb.fin q = A.plumb.fin q ≫ (air C).map (i.L q) := by
  dsimp only [Lines.plumb]
  rw [← (air C).map_comp, i.fin, (air C).map_comp]

lemma corner (q : I) :
    (air C).map i.G ≫ E.corner q = Y.corner q ≫ i.strip q := by
  rw [Wedge.corner, Wedge.corner, ← assoc, i.air_fin, assoc, assoc, i.width_strip]

lemma n : i.N ≫ E.n = Y.n ≫ i.J := by
  apply biprod.hom_ext
  · simp [J, Wedge.n]
  apply biprod.hom_ext
  · simp [J, Wedge.n, N]
  apply Pi.hom_ext
  intro q
  simp [J, Wedge.n, N, i.head_view]

lemma g :
    biprod.map ((air C).map i.G) (i.wide v).cx ≫ E.g = Y.g ≫ i.J := by
  apply biprod.hom_ext
  · simp [Wedge.g, J, i.air_fin, (i.wide v).square, -Functor.comp_map]
  apply biprod.hom_ext
  · simp [Wedge.g, J, i.printHead_head]
  apply Pi.hom_ext
  intro q
  simp [Wedge.g, J, i.corner, -Functor.comp_map]

@[instance_reducible]
def flag : Flag.Hom Y.flag E.flag where
  G := (air C).map i.G
  B := (air C).map i.B
  T := (i.wide v).cx
  R := down.map i.R
  N := i.N
  J := i.J
  arch := by
    change (air C).map _ ≫ (air C).map _ = (air C).map _ ≫ (air C).map _
    rw [← (air C).map_comp, i.arch, (air C).map_comp]
  residue := by
    change down.map _ ≫ down.map _ = down.map _ ≫ down.map _
    rw [← down.map_comp, i.residue, down.map_comp]
  n := i.n
  g := i.g

end Hom

lemma SES.flag {i : Hom Y E} {p : Hom E U} (h : SES i p) : Flag.SES i.flag p.flag where
  G := h.G.map (air C)
  B := h.B.map (air C)
  T := h.wide _
  R := h.R.map down
  N := Parts.isSES_piMap _ _ fun q => h.head q
  J := ((h.L v).map (air C)).biprod_map
    ((h.head v).biprod_map (Parts.isSES_piMap _ _ fun q => h.strip q.val))

variable (F : C ⥤ V) {W : V}
local notation "F₀" => term F 0
local notation "F₁" => term F 1

section
variable (i : Hom Y E)
  (l : W ⟶ (term F 0).obj A'.plumb.B)
  (γ : ∀ q, W ⟶ (term F 0).obj (E.head q))
  (b : W ⟶ (term F 0).obj A.plumb.B)
  (x : W ⟶ (term F 0).obj A'.plumb.G)
  (y : ∀ q, W ⟶ (term F 0).obj (E.o q).cx)

/-- Verification package for a vector of prescribed lifts
together with a global and compatible local section. -/
structure Fits : Prop where
  closed : l ≫ F.map (A'.plumb.B.d 0 1) = 0
  difference : b ≫ (F₀).map ((air C).map i.B) = (x ≫ (F₀).map A'.plumb.arch) - l
  short (q : I) : x ≫ F.map (A'.plumb.G.d 0 1) ≫ (F₁).map (E.corner q) = 0
  loc (q : I) : x ≫ (F₀).map (A'.plumb.fin q) = y q ≫ (F₀).map (E.o q).emb
  lift (q : I) : y q ≫ (F₀).map (E.printHead q) = γ q
  residue : y v ≫ (F₀).map (down.map E.residue) = 0

variable [F.Additive]

def chorus : W ⟶ (F₀).obj E.N :=
  ((Parts.pi E.head).map F₀).lift γ

lemma chorus_π (q : I) : chorus F γ ≫ (F₀).map (Pi.π _ q) = γ q :=
  ((Parts.pi E.head).map F₀).lift_π ..

omit [F.Additive] [Abelian V] in
private lemma term_comm {A B : CochainComplex C ℤ} (r : A ⟶ B) :
    (F₀).map r ≫ F.map (B.d 0 1) = F.map (A.d 0 1) ≫ (F₁).map r := by
  change F.map (r.f 0) ≫ _ = F.map _ ≫ F.map (r.f 1)
  rw [← F.map_comp, ← F.map_comp, r.comm]

variable {F i l γ b x y}

namespace Fits
variable (h : Fits F i l γ b x y)
include h

omit [F.Additive] in
lemma row (q : I) : x ≫ (F₀).map (E.corner q) = γ q ≫ (F₀).map (E.view q) := by
  rw [corner, (F₀).map_comp, ← assoc, h.loc, ← h.lift, assoc, assoc,
    ← (F₀).map_comp, ← (F₀).map_comp, E.printHead_view]

lemma chorus_closed [PreservesFiniteLimits F] :
    chorus F γ ≫ F.map (E.N.d 0 1) = 0 := by
  apply ((Parts.pi E.head).map F₁).π_ext
  intro q
  rw [Parts.map_π, Parts.pi_π, assoc, ← term_comm, ← assoc, chorus_π, zero_comp,
    ← cancel_mono ((F₁).map (E.view q)), assoc, ← term_comm, ← assoc, ← h.row, assoc,
    term_comm, h.short, zero_comp]

omit h in
private lemma ext {A B : CochainComplex C ℤ} {r s : W ⟶ (F₀).obj (A ⊞ B)}
    (fst : r ≫ (F₀).map biprod.fst = s ≫ (F₀).map biprod.fst)
    (snd : r ≫ (F₀).map biprod.snd = s ≫ (F₀).map biprod.snd) : r = s :=
  ((BinSum.std A B).image F₀).hom_ext fst snd

lemma combine :
    (x ≫ (F₀).map (biprod.inl ≫ E.g)) + (y v ≫ (F₀).map (biprod.inr ≫ E.g)) =
      chorus F γ ≫ (F₀).map E.n := by
  apply ext
  · simp [g, n, -Functor.comp_map, ← Functor.map_comp]
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact h.loc v
  apply ext
  · simp [g, n, -Functor.comp_map, ← Functor.map_comp, chorus_π]
    exact h.lift v
  apply ((Parts.pi _).map F₀).π_ext
  intro q
  rw [Parts.map_π, Parts.pi_π]
  simp [g, n, -Functor.comp_map, ← Functor.map_comp]
  rw [h.row, (F₀).map_comp, ← assoc, chorus_π]

lemma matching [PreservesFiniteLimits F] : Flag.Match F i.flag l (chorus F γ) b where
  l_closed := h.closed
  γ_closed := h.chorus_closed
  fits := ⟨_,_,h.difference,h.residue,h.combine⟩

end Fits
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Wedge
