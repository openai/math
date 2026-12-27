module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone

/-!
# Slot bar diagrams

This is the finite bar construction for two-point paths, entirely syntactic.
Given a stage D in the bar construction, write Z for D after
inserting a fresh variable (making that the new endpoint). There are
D → Z by naturally feeding in the old endpoint (f), and point → Z (g)
via setting the fresh variable to the start point and evaluating D at the
constant path. Thus we have the normalized face D → Z,
subtracting from f the map via g.

Cochain-wise picture: M the fiber of g^* : Z → point. Arrow
M → D via Z then the normalized face. The successor stage is the
cofiber of this last arrow. At syntax level this is
a shifted cone. We use a mild normalization: instead of making
M → D simply pull back via f, we subtract the map via g; this allows the
evaluation at constant path to be defined strictly via
the vanishing of a composition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open Dia Ar

abbrev point : Dia Ar := Dia.of Ar.empty

/-- A context diagram with unit, retracted after endpoint reset. -/
structure Span where
  D : Dia Ar
  u : D ⟶ᵈ point
  e : point ⟶ᵈ D.map reset
  reset_e : e.map reset = e
  split : e ≫ᵈ u.map reset = point.id

namespace Span

@[instance_reducible] def zero : Span :=
  ⟨point, point.id, point.id, Hom.map_id .., by erw [Hom.map_id, Hom.id_post]; rfl⟩

variable (s : Span)

abbrev Z := s.D.map fresh

/-- Feed the variable endpoint into the fresh slot. -/
def f : s.D ⟶ᵈ s.Z := s.D.nat η

/-- Marked point, insensitive to the variable endpoint. -/
def g : point ⟶ᵈ s.Z := s.e ≫ᵈ s.f.map reset

def leav : s.Z ⟶ᵈ point := s.u.map fresh ≫ᵈ ofHom (drop Ar.empty)

lemma f_leav : s.f ≫ᵈ s.leav = s.u := by
  have h : point.nat η ≫ᵈ ofHom (drop Ar.empty) = point.id :=
    congrArg ofHom (Subsingleton.elim (η.app Ar.empty ≫ drop Ar.empty) (𝟙 Ar.empty))
  unfold f leav
  erw [← Hom.post_assoc, ← naturality₀, Hom.post_assoc, h, Hom.post_id]
  rfl

lemma reset_leav : s.leav.map reset = s.leav := Hom.map_post ..

lemma g_leav : s.g ≫ᵈ s.leav = point.id := by
  unfold g
  erw [← s.reset_leav, Hom.post_assoc, ← Hom.map_post, s.f_leav, s.split]

lemma reset_g : s.g.map reset = s.g := by
  unfold g
  erw [Hom.map_post, s.reset_e]
  rfl

/-- Kill the summand through the marked point. -/
def red : s.Z ⟶ᵈ s.Z := s.Z.id - s.leav ≫ᵈ s.g

lemma g_red : s.g ≫ᵈ s.red = 0 := by simp [red, ← Hom.post_assoc, s.g_leav]

lemma red_red : s.red ≫ᵈ s.red = s.red := by
  change (_ - _) ≫ᵈ s.red = _
  simp [s.g_red]

lemma reset_red : s.red.map reset = s.red := by
  unfold red
  erw [Hom.map_sub, Hom.map_id, Hom.map_post, s.reset_leav, s.reset_g]
  rfl

/-- The normalized face: variable-slot map less its value at the base point. -/
def face : s.D ⟶ᵈ s.Z := s.f ≫ᵈ s.red

lemma face_red : s.face ≫ᵈ s.red = s.face := by simp [face, s.red_red]

lemma face_id : s.face = s.f - s.u ≫ᵈ s.g := by simp [face, red, ← Hom.post_assoc, s.f_leav]

lemma e_face : s.e ≫ᵈ s.face.map reset = 0 := by
  unfold face
  erw [Hom.map_post, s.reset_red, ← Hom.post_assoc]
  exact s.g_red

/-- The reduced object associated to Z; realizes the kernel of g^*. -/
def M : Dia Ar := s.g.cone

def incl : s.Z ⟶ᵈ s.M := s.g.ι

def proj : s.M ⟶ᵈ s.Z := s.g.view.desc 0 s.red .zero (by
  have h : s.g.mat ≫ₘ s.red.mat = 0 := congrArg Hom.mat s.g_red
  simp [h])

lemma incl_proj : s.incl ≫ᵈ s.proj = s.red := Hom.ext (s.g.view.inr_desc ..)

/-- Arrow whose shifted cone gives the new context diagram. -/
def arm : s.D ⟶ᵈ s.M := -(s.face ≫ᵈ s.incl)

lemma arm_proj : s.arm ≫ᵈ s.proj = -s.face := by simp [arm, s.incl_proj, s.face_red]

lemma e_arm : s.e ≫ᵈ s.arm.map reset = 0 := by
  simp [arm, ← Hom.post_assoc, s.e_face]

section Lift

variable {C : Type*} [Category C] {D M K : Dia C} {p : D ⟶ᵈ M} (b : ConeView p K)

def shiftPi : K.raise (-1) ⟶ᵈ D := (K.up (-1)).seq b.π

lemma shiftPi_mat : (shiftPi b).mat = b.fst := DMat.id_seq _

lemma shiftPi_lift {L : Dia C} (x : L ⟶ᵈ D) (h : x ≫ᵈ p = 0) :
    ∃ y, y ≫ᵈ shiftPi b = x := by
  have h' : x.mat ≫ₘ p.mat = 0 := congrArg Hom.mat h
  let y' := b.into (k := -1) x 0 .zero (by simp [h'])
  refine ⟨y'.seq (K.down (-1)), Hom.ext ?_⟩
  change (y'.mat ≫ₘ DMat.id _) ≫ₘ (shiftPi b).mat = _
  erw [DMat.seq_id, shiftPi_mat]
  exact b.into_fst ..

end Lift

def nextD : Dia Ar := s.arm.cone.raise (-1)
def nextI : s.nextD ⟶ᵈ s.D := shiftPi s.arm.view
def nextJ : s.Z.Hom s.nextD 1 := (s.arm.cone.down (-1)).pre (s.incl ≫ᵈ s.arm.ι)
def nextK : DMat s.nextD.X s.Z.X := s.arm.view.snd ≫ₘ s.proj.mat

lemma nextI_lift : ∃ y, y ≫ᵈ s.nextI.map reset = s.e := by
  have h : s.nextI.map reset = shiftPi (s.arm.view.map reset) := by
    apply Hom.ext
    unfold nextI
    erw [Hom.mat_map, shiftPi_mat, shiftPi_mat]
    rfl
  rw [h]
  exact shiftPi_lift (s.arm.view.map reset) _ s.e_arm

def nextE : point ⟶ᵈ s.nextD.map reset := s.nextI_lift.choose.map reset

lemma nextEI : s.nextE ≫ᵈ s.nextI.map reset = s.e := by
  have h := congrArg (fun x => Hom.map x reset) s.nextI_lift.choose_spec
  erw [Hom.map_post, s.reset_e] at h
  exact h

def next : Span :=
  ⟨s.nextD, s.nextI ≫ᵈ s.u, s.nextE, rfl, by
    rw [Hom.map_post, ← Hom.post_assoc, s.nextEI, s.split]⟩

/-- Bar differential identities. The auxiliary k is the map splitting j^*
on the kernel of g^*. -/
structure Step where
  tip : Span
  i : tip.D ⟶ᵈ s.D
  j : s.Z.Hom tip.D 1
  k : DMat tip.D.X s.Z.X
  step_u : tip.u = i ≫ᵈ s.u
  step_e : tip.e ≫ᵈ i.map reset = s.e
  ji : j ≫ᵈ i = 0
  jk : j.mat ≫ₘ k = s.red.mat
  kdeg : k.Deg tip.D.deg s.Z.deg (-1)
  δk : tip.D.δ ≫ₘ k = i.mat ≫ₘ s.face.mat - k ≫ₘ s.Z.δ

section Mat

variable {C : Type*} [Category C] {D Z M K : Dia C} {p : D ⟶ᵈ M} (b : ConeView p K)
  (ι : Z ⟶ᵈ M) (r : M ⟶ᵈ Z)

def shiftJ : Z.Hom (K.raise (-1)) 1 := (K.down (-1)).pre (ι ≫ᵈ b.ι)

lemma shiftJ_mat : (shiftJ b ι).mat = ι.mat ≫ₘ b.inr := DMat.seq_id _

lemma shiftJI : shiftJ b ι ≫ᵈ shiftPi b = 0 := by
  apply Hom.ext
  erw [Hom.mat_post, shiftJ_mat, shiftPi_mat, DMat.seq_assoc, b.inr_fst, DMat.seq_zero]
  rfl

lemma shiftJK : (shiftJ b ι).mat ≫ₘ (b.snd ≫ₘ r.mat) = (ι ≫ᵈ r).mat := by
  erw [shiftJ_mat, DMat.seq_assoc, b.toBiprod.inr_snd_assoc]
  rfl

lemma shiftK_deg : (b.snd ≫ₘ r.mat).Deg (K.raise (-1)).deg Z.deg (-1) :=
  (b.snd_deg.seq r.deg).adjust (fun _ _ h => by rw [deg_raise, h]; simp)

lemma shiftK_d (f : D ⟶ᵈ Z) (h : p ≫ᵈ r = -f) :
    (K.raise (-1)).δ ≫ₘ b.snd ≫ₘ r.mat =
      (shiftPi b).mat ≫ₘ f.mat - (b.snd ≫ₘ r.mat) ≫ₘ Z.δ := by
  have h' : p.mat ≫ₘ r.mat = -f.mat := congrArg Hom.mat h
  erw [δ_raise, shiftPi_mat]
  change (sg (-1) • K.δ) ≫ₘ b.snd ≫ₘ r.mat =
    b.fst ≫ₘ f.mat - (b.snd ≫ₘ r.mat) ≫ₘ Z.δ
  rw [DMat.zsmul_seq, DMat.after b.δ_snd]
  simp [h', r.closed₀, sub_eq_add_neg, add_comm]

end Mat

def rawStep : Step s where
  tip := s.next
  i := s.nextI
  j := s.nextJ
  k := s.nextK
  step_u := rfl
  step_e := s.nextEI
  ji := shiftJI s.arm.view s.incl
  jk := (shiftJK s.arm.view s.incl s.proj).trans (congrArg Hom.mat s.incl_proj)
  kdeg := shiftK_deg s.arm.view s.proj
  δk := shiftK_d s.arm.view s.proj s.face s.arm_proj

/-- Seal the step; only the above identities are needed for most uses.
When proving LES we also use equality with the cone. -/
noncomputable opaque package : {t : Step s // t = s.rawStep} := ⟨_, rfl⟩

@[instance_reducible] def step : Step s := s.package.1

lemma step_eq : s.step = s.rawStep := s.package.2

end Span

/-- The bar context diagrams. -/
@[instance_reducible] def spans (d : ℕ) : Span :=
  Nat.rec Span.zero (fun _ s => s.step.tip) d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
