module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeView

/-!
# Cutting diagrams in two

Given a predicate stable under the differential, we have a subobject, quotient,
and cone decomposition.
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
variable {p : D.I → Prop} {q : E.I → Prop} {r : K.I → Prop}

/-- Predicate closed under the differential. -/
def Stable (D : Dia C) (p : D.I → Prop) : Prop := D.δ.Sends p p

lemma stable_of_arrows (h : ∀ i j, p i → (D.X i ⟶ D.X j) → p j) :
    D.Stable p :=
  fun i hi => .of_forall fun a => h i _ hi a.2

lemma stable_of_deg (h : ∀ i j, p i → D.deg i = D.deg j + 1 → p j) :
    D.Stable p :=
  fun i hi => (D.δ_deg i).mono fun _ => h i _ hi

lemma stable_le (D : Dia C) (n : ℤ) : D.Stable (fun i => D.deg i ≤ n) :=
  stable_of_deg fun _ _ hi h => by omega

lemma stable_lt (D : Dia C) (n : ℤ) : D.Stable (fun i => D.deg i < n) :=
  stable_of_deg fun _ _ hi h => by omega

namespace Stable

lemma sends (hp : D.Stable p) : D.δ.Sends p p := hp

lemma map (hp : D.Stable p) (F : C ⥤ C') : (D.map F).Stable p :=
  hp.sends.map F

/-- Subdiagram, restricting indices to the predicate. -/
@[instance_reducible] def low (hp : D.Stable p) : Dia C :=
  quick (.many (Subtype p) (fun i => D.deg i.1)) (subfam D.X p)
    (D.δ.cut p p) (D.δ_deg.cut p p) (by
      rw [← hp.sends.cut_seq, D.δδ, cut_zero])

lemma X_low (hp : D.Stable p) (i : Subtype p) : hp.low.X i = D.X i.1 := rfl

lemma deg_low (hp : D.Stable p) (i : Subtype p) : hp.low.deg i = D.deg i.1 := rfl

lemma δ_low (hp : D.Stable p) : hp.low.δ = D.δ.cut p p := rfl

lemma map_low (hp : D.Stable p) (F : C ⥤ C') :
    hp.low.map F = (hp.map F).low := rfl

/-- Quotient diagram, restricting indices to the complement. -/
@[instance_reducible] def high (hp : D.Stable p) : Dia C :=
  quick (.many (Subtype (no p)) (fun i => D.deg i.1)) (subfam D.X (no p))
    (D.δ.cut (no p) (no p)) (D.δ_deg.cut (no p) (no p)) (by
      rw [← hp.sends.seq_cut, D.δδ, cut_zero])

lemma X_high (hp : D.Stable p) (i : Subtype (no p)) : hp.high.X i = D.X i.1 := rfl

lemma deg_high (hp : D.Stable p) (i : Subtype (no p)) : hp.high.deg i = D.deg i.1 := rfl

lemma δ_high (hp : D.Stable p) : hp.high.δ = D.δ.cut (no p) (no p) := rfl

lemma map_high (hp : D.Stable p) (F : C ⥤ C') :
    hp.high.map F = (hp.map F).high := rfl

variable (hp : D.Stable p)

@[instance_reducible] def ι : hp.low ⟶ᵈ D :=
  .quick₀ (subIn D.X p) (.subIn fun i => by rw [deg_low, add_zero]) hp.sends.subIn_seq.symm

@[instance_reducible] def π : D ⟶ᵈ hp.high :=
  .quick₀ (subOut D.X (no p)) (.subOut fun i => by rw [deg_high, add_zero]) hp.sends.seq_subOut

lemma mat_ι : hp.ι.mat = subIn D.X p := rfl
lemma mat_π : hp.π.mat = subOut D.X (no p) := rfl

@[simp] lemma ι_π : hp.ι ≫ᵈ hp.π = 0 :=
  Hom.ext (subBiprod D.X p).inr_fst

lemma map_ι (F : C ⥤ C') : hp.ι.map F = (hp.map F).ι :=
  Hom.ext (map_subIn ..)

lemma map_π (F : C ⥤ C') : hp.π.map F = (hp.map F).π :=
  Hom.ext (map_subOut ..)

/-- Attaching arrow from the (shifted) complement to the subdiagram. -/
@[instance_reducible] def edge : hp.high.raise (-1) ⟶ᵈ hp.low :=
  .quick₀ (D.δ.cut (no p) p)
    ((D.δ_deg.cut (no p) p).adjust fun i j h => by
      change D.deg i.1 = D.deg j.1 + 1 at h
      rw [deg_raise, deg_high, deg_low, h]; simp)
    (by
      have h := cut_seq (no p) p p D.δ D.δ
      rw [D.δδ, cut_zero] at h
      rw [δ_raise, δ_high, δ_low, sg_neg, sg_one, neg_one_smul, neg_seq]
      exact neg_eq_of_add_eq_zero_right h.symm)

lemma mat_edge : hp.edge.mat = D.δ.cut (no p) p := rfl

lemma map_edge (F : C ⥤ C') : hp.edge.map F = (hp.map F).edge := rfl

/-- The original diagram is the cone on the attaching arrow. -/
@[instance_reducible] def view : ConeView hp.edge D where
  toBiprod := subBiprod D.X p
  inl_deg := Deg.subIn fun _ => rfl
  inr_deg := hp.ι.deg
  fst_deg := Deg.subOut fun i => by rw [deg_raise, deg_high]; simp
  snd_deg := Deg.subOut fun i => by rw [deg_low, add_zero]
  inl_δ := by
    rw [δ_raise, δ_high, sg_neg, sg_one, neg_one_smul, neg_seq, neg_neg]
    exact in_split D.δ (no p) p
  inr_δ := hp.sends.subIn_seq

lemma view_ι : hp.view.ι = hp.ι := rfl

lemma view_π :
    hp.view.π = ((hp.high.down (-1)).pre hp.π).rez 1 (by decide) :=
  Hom.ext (seq_id _).symm

end Stable

/-- Preserve two predicates on indices. -/
abbrev Hom.Sends (f : D.Hom E k) (p : D.I → Prop) (q : E.I → Prop) : Prop :=
  f.mat.Sends p q

namespace Hom

variable (hp : D.Stable p) (hq : E.Stable q) (hr : K.Stable r)

lemma sends_id (D : Dia C) (p : D.I → Prop) : D.id.Sends p p := DMat.Sends.id

lemma sends_seq {f : D.Hom E k} {g : E.Hom K l} (hf : f.Sends p q) (hg : g.Sends q r) :
    (f.seq g).Sends p r :=
  hf.seq hg

lemma sends_post {f : D.Hom E k} {g : E ⟶ᵈ K} (hf : f.Sends p q) (hg : g.Sends q r) :
    (f ≫ᵈ g).Sends p r :=
  hf.seq hg

@[instance_reducible] def low (f : D.Hom E k) (hp : D.Stable p) (hq : E.Stable q)
    (hf : f.Sends p q) : hp.low.Hom hq.low k :=
  .quick (f.mat.cut p q) (f.deg.cut p q) (by
    rw [hp.δ_low, hq.δ_low, ← hp.sends.cut_seq,
      ← hf.cut_seq, f.closed, cut_zsmul])

lemma mat_low (f : D.Hom E k) (hf : f.Sends p q) :
    (f.low hp hq hf).mat = f.mat.cut p q := rfl

lemma low_id : D.id.low hp hp (sends_id D p) = hp.low.id :=
  ext (cut_id ..)

@[instance_reducible] def high (f : D.Hom E k) (hp : D.Stable p) (hq : E.Stable q)
    (hf : f.Sends p q) : hp.high.Hom hq.high k :=
  .quick (f.mat.cut (no p) (no q)) (f.deg.cut (no p) (no q)) (by
    rw [hp.δ_high, hq.δ_high, ← hf.seq_cut,
      ← hq.sends.seq_cut, f.closed, cut_zsmul])

lemma mat_high (f : D.Hom E k) (hf : f.Sends p q) :
    (f.high hp hq hf).mat = f.mat.cut (no p) (no q) := rfl

lemma high_id : D.id.high hp hp (sends_id D p) = hp.high.id :=
  ext (cut_id ..)

lemma low_ι (f : D.Hom E k) (hf : f.Sends p q) :
    f.low hp hq hf ≫ᵈ hq.ι = f.pre hp.ι :=
  ext hf.subIn_seq.symm

lemma π_high (f : D.Hom E k) (hf : f.Sends p q) :
    (f.high hp hq hf).pre hp.π = f ≫ᵈ hq.π :=
  ext hf.seq_subOut.symm

lemma low_seq (f : D.Hom E k) (g : E.Hom K l) (hf : f.Sends p q) (hg : g.Sends q r) :
    (f.seq g).low hp hr (sends_seq hf hg) = (f.low hp hq hf).seq (g.low hq hr hg) :=
  ext (hf.cut_seq ..)

lemma low_post (f : D.Hom E k) (g : E ⟶ᵈ K) (hf : f.Sends p q) (hg : g.Sends q r) :
    (f ≫ᵈ g).low hp hr (sends_post hf hg) = f.low hp hq hf ≫ᵈ g.low hq hr hg :=
  ext (hf.cut_seq ..)

lemma map_low (f : D.Hom E k) (hf : f.Sends p q) (F : C ⥤ C') :
    (f.low hp hq hf).map F = (f.map F).low (hp.map F) (hq.map F) (hf.map F) := rfl

lemma high_seq (f : D.Hom E k) (g : E.Hom K l) (hf : f.Sends p q) (hg : g.Sends q r) :
    (f.seq g).high hp hr (sends_seq hf hg) = (f.high hp hq hf).seq (g.high hq hr hg) :=
  ext (hg.seq_cut ..)

lemma high_post (f : D.Hom E k) (g : E ⟶ᵈ K) (hf : f.Sends p q) (hg : g.Sends q r) :
    (f ≫ᵈ g).high hp hr (sends_post hf hg) = f.high hp hq hf ≫ᵈ g.high hq hr hg :=
  ext (hg.seq_cut ..)

lemma map_high (f : D.Hom E k) (hf : f.Sends p q) (F : C ⥤ C') :
    (f.high hp hq hf).map F = (f.map F).high (hp.map F) (hq.map F) (hf.map F) := rfl

end Hom
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
