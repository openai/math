module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlongDia

/-!
# Thom cone diagram attached to an integral cycle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate

open Dia CategoryTheory

section Point

variable {C : Type} [Category C] {D : Dia C}

/-- Unique degree-zero cell, and an augmentation.
Positive cells allowed. -/
structure Tip (D : Dia C) where
  coda : D.Coda 0
  pos : ∀ i, 0 ≤ D.deg i
  cell : D.I
  deg : D.deg cell = 0
  unique : ∀ i, D.deg i = 0 → i = cell
  val : coda.val cell = 1

namespace Tip

variable (p : Tip D)

@[instance_reducible]
def map {C' : Type} [Category C'] (f : C ⥤ C') : Tip (D.map f) :=
  ⟨p.coda.tag _,p.pos,p.cell,p.deg,p.unique,p.val⟩

lemma cycle : D.δ p.cell = 0 :=
  (D.δ_deg _).eq_zero fun e h => by
    change D.deg p.cell = D.deg e.1 + 1 at h
    have := p.pos e.1; have := p.deg; omega

@[instance_reducible]
def into : of (D.X p.cell) ⟶ᵈ D :=
  .quick₀ (fun _ => Word.single ⟨p.cell,𝟙 _⟩)
    (fun _ => .single ((add_zero _).trans p.deg).symm)
    (by
      funext _
      rw [DMat.seq_apply (n := D.δ),Word.single_bind,p.cycle]
      rfl)

variable {C' : Type*} [Category* C']

lemma into_mat (f : C ⥤ C') :
    (p.into.map f).mat () = Word.single ⟨p.cell,𝟙 _⟩ := by
  change Word.single
    (⟨p.cell,f.map (𝟙 (D.X p.cell))⟩ : Σ i, _ ⟶ (D.map f).X i) = _
  rw [f.map_id]; rfl

lemma into_coda (X : C') :
    p.into.map ((Functor.const _).obj X) ≫ᵈ p.coda.atObj X = (of X).id := by
  apply Hom.ext
  funext i
  rcases i with ⟨⟩
  rw [Hom.mat_post,DMat.seq_apply,p.into_mat,Word.single_bind,p.coda.atObj_mat,p.val,one_smul,
    Word.map_single,Category.id_comp]
  rfl

end Tip
end Point

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {D : Dia (VI R)} {d : ℤ}

abbrev pair (D : Dia (VI R)) := D.nat (hyp k a ha)
abbrev space (D : Dia (VI R)) := (pair k a ha D).cone
abbrev base (d : ℤ) := (of (B k a)).raise d

variable (z : D.Intro (-d))

abbrev launch : base k a d ⟶ᵈ D.map (Q k a ha) :=
  (((of (B k a)).up d).seq (z.atObj (B k a))).rez 0 (by simp)
    ≫ᵈ D.nat (sec k a ha)

abbrev arrow : base k a d ⟶ᵈ space k a ha D :=
  launch k a ha z ≫ᵈ (pair k a ha D).ι

/-- Family diagram. -/
abbrev family := (arrow k a ha z).cone

/-- Its total space, viewed absolutely. -/
abbrev flight := (family k a ha z).restrict a ha

abbrev pin : (family k a ha z).Hom (of (B k a)) (1+d) :=
  (arrow k a ha z).π.seq ((of (B k a)).up d)

abbrev pinT : (flight k a ha z).Hom (of (B' k a ha)) (1+d) :=
  (pin k a ha z).restrict a ha

/-! Flight indices: Unit ⊕ D.I ⊕ D.I.
Degrees: (0+d)+1, D.deg i + 1, D.deg i. Below `putB`, `putH`, `putQ`. -/

abbrev putB : (flight k a ha z).I := .inl ()
abbrev putH (i : D.I) : (flight k a ha z).I := .inr (.inl i)
abbrev putQ (i : D.I) : (flight k a ha z).I := .inr (.inr i)

lemma pinT_matB :
    (pinT k a ha z).mat (.inl ()) = Word.single ⟨(),𝟙 _⟩ := rfl

lemma pinT_matOther (j) :
    (pinT k a ha z).mat (.inr j) = 0 := rfl

abbrev enter : D.map (Q k a ha) ⟶ᵈ family k a ha z :=
  (pair k a ha D).ι ≫ᵈ (arrow k a ha z).ι

abbrev enterT := (enter k a ha z).restrict a ha

lemma enterT_mat (i : D.I) :
    (enterT k a ha z).mat i = Word.single ⟨putQ k a ha z i,𝟙 _⟩ := rfl

lemma rowQ (i : D.I) :
    (flight k a ha z).δ (putQ k a ha z i) =
      (D.δ i).map (fun e => ⟨putQ k a ha z e.1, ((Q k a ha).map e.2).restrict a ha⟩) := rfl

lemma rowH (i : D.I) :
    (flight k a ha z).δ (putH k a ha z i) =
      -((D.δ i).map (fun e => ⟨putH k a ha z e.1, ((H k a ha).map e.2).restrict a ha⟩)) +
        Word.single ⟨putQ k a ha z i, ((hyp k a ha).app _).restrict a ha⟩ :=
  congrArg (fun w => w.map (fun e =>
    (⟨.inr e.1,e.2.restrict a ha⟩ :
      Σ j, (flight k a ha z).X (putH k a ha z i) ⟶ (flight k a ha z).X j)))
    ((pair k a ha D).cone_δ_inl i)

lemma rowB :
    (flight k a ha z).δ (putB k a ha z) =
      z.word.map (fun i => ⟨putQ k a ha z i, ((sec k a ha).app _).restrict a ha⟩) := by
  have h := (arrow k a ha z).cone_δ_inl ()
  rw [show (base k a d).δ () = 0 by
    change sg d • (0 : Word _) = _
    rw [smul_zero],
    Word.map_zero, neg_zero, zero_add] at h
  exact congrArg (fun w => w.map (fun e =>
    (⟨e.1,e.2.restrict a ha⟩ :
      Σ j, (flight k a ha z).X (putB k a ha z) ⟶ (flight k a ha z).X j))) h

/-! ### Fixed rank -/

section

variable {r : ℕ} {T : Dia (Bfun R r)} (y : T.Intro (-d))

/-- Total diagram for a fixed-rank cycle. -/
abbrev air := flight k a ha (y.tag (VI.gl R r))
abbrev pinAir : (air k a ha y).Hom (of (B' k a ha)) (1+d) :=
  pinT k a ha _

/-- Degree-zero projective bundle inserted at the vertex. -/
abbrev bow (p : Tip T) : of (Q' k a ha r) ⟶ᵈ air k a ha y :=
  p.into.map (QT k a ha r) ≫ᵈ enterT k a ha (y.tag (VI.gl R r))

lemma bow_mat (p : Tip T) :
    (bow k a ha y p).mat () = Word.single ⟨.inr (.inr p.cell),𝟙 _⟩ := by
  rw [bow,Hom.mat_post,DMat.seq_apply,p.into_mat]
  rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
