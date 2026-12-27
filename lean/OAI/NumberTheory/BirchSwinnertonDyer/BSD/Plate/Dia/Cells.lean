module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Stable
import Mathlib.Data.Finset.Max

/-!
# Short exact sequences and cellular induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

open DMat

variable {D E K L : Dia C} {k l m n : ℤ}
variable {A B A' B' : Dia C}
  {i : A ⟶ᵈ B} {p : B ⟶ᵈ D}

/-- Short exact sequence: split on underlying graded formal objects. -/
structure SES (i : A ⟶ᵈ B) (p : B ⟶ᵈ D) : Prop where
  zero : i ≫ᵈ p = 0
  split : ∃ r : DMat B.X A.X, ∃ s : DMat D.X B.X,
    r.Deg B.deg A.deg 0 ∧ s.Deg D.deg B.deg 0 ∧
    i.mat ≫ₘ r = DMat.id _ ∧ s ≫ₘ p.mat = DMat.id _ ∧
    p.mat ≫ₘ s + r ≫ₘ i.mat = DMat.id _

namespace SES

lemma zero_mat (h : SES i p) : i.mat ≫ₘ p.mat = 0 :=
  congrArg Hom.mat h.zero

lemma of_biprod (b : Biprod D.X A.X B.X) (hi : i.mat = b.inr) (hp : p.mat = b.fst)
    (hr : b.snd.Deg B.deg A.deg 0) (hs : b.inl.Deg D.deg B.deg 0) :
    SES i p where
  zero := Hom.ext (by simp [hi,hp])
  split := by rw [hi,hp]; exact ⟨b.snd,b.inl,hr,hs,b.inr_snd,b.inl_fst,b.total⟩

lemma map (h : SES i p) (F : C ⥤ C') : SES (i.map F) (p.map F) where
  zero := by rw [← Hom.map_post, h.zero, Hom.map_zero]
  split := by
    obtain ⟨r,s,dr,ds,ir,sp,t⟩ := h.split
    rw [Hom.mat_map, Hom.mat_map]
    refine ⟨r.map F, s.map F, dr.map F, ds.map F, ?_, ?_, ?_⟩
    · rw [← DMat.map_seq, ir, DMat.map_id]; rfl
    · rw [← DMat.map_seq, sp, DMat.map_id]; rfl
    · rw [← DMat.map_seq, ← DMat.map_seq, ← DMat.map_add, t, DMat.map_id]; rfl

lemma post (h : SES i p) (e : D.Iso E) : SES i (p ≫ᵈ e.hom) where
  zero := by rw [← Hom.post_assoc, h.zero, Hom.zero_post]
  split := by
    obtain ⟨r,s,dr,ds,ir,sp,t⟩ := h.split
    have a : e.hom.mat ≫ₘ e.inv.mat = DMat.id _ := congrArg Hom.mat e.hom_inv
    have b : e.inv.mat ≫ₘ e.hom.mat = DMat.id _ := congrArg Hom.mat e.inv_hom
    rw [Hom.mat_post]
    exact ⟨r, e.inv.mat ≫ₘ s, dr, e.inv.deg.seq ds,
      ir, by simp [after sp, b], by simpa [after a] using t⟩

lemma pre (h : SES i p) (e : A'.Iso A) : SES (e.hom ≫ᵈ i) p where
  zero := by rw [Hom.post_assoc, h.zero, Hom.post_zero]
  split := by
    obtain ⟨r,s,dr,ds,ir,sp,t⟩ := h.split
    have a : e.hom.mat ≫ₘ e.inv.mat = DMat.id _ := congrArg Hom.mat e.hom_inv
    have b : e.inv.mat ≫ₘ e.hom.mat = DMat.id _ := congrArg Hom.mat e.inv_hom
    rw [Hom.mat_post]
    exact ⟨r ≫ₘ e.inv.mat, s, dr.seq e.inv.deg, ds,
      by simp [after ir, a], sp, by simpa [after b] using t⟩

lemma raise (h : SES i p) (n : ℤ) : SES (i.raise n) (p.raise n) where
  zero := Hom.ext h.zero_mat
  split := by
    obtain ⟨r,s,dr,ds,t⟩ := h.split
    refine ⟨r,s,dr.adjust ?_,ds.adjust ?_,t⟩ <;>
      intro i j h <;> rw [deg_raise, deg_raise, h] <;> simp

end SES

lemma Stable.ses {p : D.I → Prop} (hp : D.Stable p) : SES hp.ι hp.π :=
  SES.of_biprod (subBiprod _ _) rfl rfl hp.view.snd_deg
    (Deg.subIn fun _ => (add_zero _).symm)

@[instance_reducible] def ConeView.π₀ {f : D ⟶ᵈ E} (b : ConeView f K) :
    K ⟶ᵈ D.raise 1 :=
  .quick₀ b.fst (b.fst_deg.adjust fun i j h => by rw [deg_raise, h, add_zero]) (by
    rw [δ_raise, seq_zsmul, sg_one, neg_one_smul, b.δ_fst])

lemma ConeView.ses {f : D ⟶ᵈ E} (b : ConeView f K) : SES b.ι b.π₀ :=
  SES.of_biprod b.toBiprod rfl rfl b.snd_deg
    (b.inl_deg.adjust fun i j h => by rw [deg_raise, h]; simp)

section Cell

lemma δ_of_subsingleton (D : Dia C) [Subsingleton D.I] : D.δ = 0 := by
  funext i
  exact (D.δ_deg i).eq_zero fun a => by
    rw [Subsingleton.elim a.1 i]; simp

namespace Cell

variable (D : Dia C) [Subsingleton D.I] (i : D.I)

omit [Subsingleton D.I] in
lemma deg (D : Dia C) (i : D.I) (u) :
    ((of (D.X i)).raise (D.deg i)).deg u = D.deg i := zero_add _

@[instance_reducible] def hom : (of (D.X i)).raise (D.deg i) ⟶ᵈ D :=
  .quick₀ (single (fun _ => i) fun _ => 𝟙 _) (.single fun _ => by rw [deg, add_zero]) (by
    let : Subsingleton ((of (D.X i)).raise (D.deg i)).I := inferInstanceAs (Subsingleton Unit)
    rw [δ_of_subsingleton, δ_of_subsingleton, seq_zero, zero_seq])

def inv : DMat D.X ((of (D.X i)).raise (D.deg i)).X :=
  single (fun _ => ()) fun j =>
    (Subsingleton.elim j i).symm.rec (motive := fun j _ => D.X j ⟶ D.X i) (𝟙 _)

lemma deg_inv : (inv D i).Deg D.deg ((of (D.X i)).raise (D.deg i)).deg 0 :=
  .single fun j => by rw [deg, add_zero, Subsingleton.elim j i]

lemma hom_apply (u) : (hom D i).mat u = Word.single ⟨i, 𝟙 _⟩ := rfl

lemma inv_apply : inv D i i = Word.single ⟨(), 𝟙 _⟩ := rfl

lemma hom_inv : (hom D i).mat ≫ₘ inv D i = DMat.id _ := by
  funext u
  rw [seq_apply, hom_apply, Word.single_bind, inv_apply, Word.map_single]
  simp only [Category.id_comp]
  rfl

lemma inv_hom : inv D i ≫ₘ (hom D i).mat = DMat.id _ := by
  funext j
  rw [Subsingleton.elim j i, seq_apply, inv_apply, Word.single_bind, hom_apply, Word.map_single]
  simp only [Category.id_comp]
  rfl

end Cell

def cellIso (D : Dia C) [Subsingleton D.I] (i : D.I) :
    ((of (D.X i)).raise (D.deg i)).Iso D :=
  .ofMat (Cell.hom D i) (Cell.inv D i) (Cell.deg_inv D i) (Cell.hom_inv ..) (Cell.inv_hom ..)

end Cell

private def count (D : Dia C) : ℕ := @Fintype.card D.I (Fintype.ofFinite _)

private lemma count_low {p : D.I → Prop} (hp : D.Stable p) {i} (h : ¬ p i) :
    count hp.low < count D :=
  @Fintype.card_subtype_lt _ (Fintype.ofFinite D.I) p (Fintype.ofFinite hp.low.I) i h

/-- Induct by peeling a vertex of maximum degree. -/
@[elab_as_elim] theorem peel {P : Dia C → Prop} (D : Dia C)
    (empty : ∀ D [IsEmpty D.I], P D)
    (step : ∀ (D : Dia C) (i : D.I), (∀ j, D.deg j ≤ D.deg i) →
      ∀ hp : D.Stable (· ≠ i), P hp.low → P D) : P D := by
  induction hn : count D using Nat.strong_induction_on generalizing D with
  | h n ih =>
    cases isEmpty_or_nonempty D.I with
    | inl _ => exact empty D
    | inr _ =>
      let := Fintype.ofFinite D.I
      obtain ⟨i,-,hi⟩ := Finset.exists_max_image Finset.univ D.deg Finset.univ_nonempty
      have hp : D.Stable (· ≠ i) := stable_of_deg (by
        rintro j k _ e rfl
        have := hi j (Finset.mem_univ _)
        omega)
      have h := count_low hp (i := i) (fun h => h rfl)
      rw [hn] at h
      exact step D i (fun j => hi j (Finset.mem_univ _)) hp (ih _ h _ rfl)

lemma Stable.peel_ses {i : D.I} (hp : D.Stable (· ≠ i)) :
    ∃ p : D ⟶ᵈ (of (D.X i)).raise (D.deg i), SES hp.ι p := by
  let j : hp.high.I := ⟨i, fun h => h rfl⟩
  have hj (k : hp.high.I) : k = j := Subtype.ext (not_not.mp k.property)
  let : Subsingleton hp.high.I := ⟨fun a b => (hj a).trans (hj b).symm⟩
  exact ⟨_, hp.ses.post (hp.high.cellIso j).symm⟩

def Every (D : Dia C) (V : C → ℤ → Prop) := ∀ i, V (D.X i) (D.deg i)

/-- SES induction with vertex condition available throughout. -/
theorem cellular' (D : Dia C) (P : Dia C → Prop) (V : C → ℤ → Prop)
    (h : D.Every V)
    (empty : ∀ D [IsEmpty D.I], P D)
    (cell : ∀ X n, V X n → P ((of X).raise n))
    (ses : ∀ {A B D : Dia C} {i : A ⟶ᵈ B} {p : B ⟶ᵈ D}, SES i p →
      A.Every V → B.Every V → D.Every V → P A → P D → P B) : P D := by
  induction D using peel with
  | empty D => exact empty D
  | step D i hi hp ih =>
    have hlow : hp.low.Every V := fun j => h j.1
    obtain ⟨_,s⟩ := hp.peel_ses
    exact ses s hlow h (fun _ => by rw [Cell.deg]; exact h i)
      (ih hlow) (cell _ _ (h i))

/-- Diagrams are built using SES out of shifted cells attached to their vertices. -/
theorem cellular (D : Dia C) (P : Dia C → Prop) (V : C → ℤ → Prop)
    (h : D.Every V)
    (empty : ∀ D [IsEmpty D.I], P D)
    (cell : ∀ X n, V X n → P ((of X).raise n))
    (ses : ∀ {A B D : Dia C} {i : A ⟶ᵈ B} {p : B ⟶ᵈ D},
      SES i p → P A → P D → P B) : P D :=
  D.cellular' P V h empty cell (fun s _ _ _ => ses s)

@[elab_as_elim] theorem cell_induction {P : Dia C → Prop} (D : Dia C)
    (empty : ∀ D [IsEmpty D.I], P D)
    (cell : ∀ i, P ((of (D.X i)).raise (D.deg i)))
    (ses : ∀ {A B D : Dia C} {i : A ⟶ᵈ B} {p : B ⟶ᵈ D},
      SES i p → P A → P D → P B) : P D :=
  D.cellular P (fun X n => P ((of X).raise n)) cell empty (fun _ _ h => h) ses

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
