module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.HC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Skein
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-! # The pairing

Construct and record naturality. The connecting morphisms themselves
are additive in the extension parameter: we compute the one for the
sum using the common refinement by the product extension along the
diagonal.
-/

public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel Limits Depot

variable {p : ℕ} [Fact p.Prime] {A D A' D' : AGp (Sp (G p))}
  {B : Biext A D} {B' : Biext A' D'} {f : A ⟶ A'} {g : D' ⟶ D}
  {i j : ℤ}


section
variable {P : Biext D A} {P' : Biext D' A'}

lemma row_nat (σ : SBend P' P g f)
    {y : D.ratPt} {z : D'.ratPt} (e : g.pt _ z = y)
    (E : Skein P y) (F : Skein P' z) (eq : i + 1 = j) (x : HC A i) :
    F.seq.pocket.C.δ eq (HCmap f i x) = E.seq.pocket.C.δ eq x := by
  obtain ⟨l,h⟩ := F.exists_back E σ e
  rw [HCnat E.seq F.seq (𝟙 _) l f (by rw [h.i, Category.id_comp]) h.comm, HCmap_id]
  rfl

lemma row_independent {y : D.ratPt} (E F : Skein P y) (eq : i + 1 = j) (x : HC A i) :
    E.seq.pocket.C.δ eq x = F.seq.pocket.C.δ eq x := by
  simpa only [HCmap_id, AddMonoidHom.id_apply] using row_nat (.refl P) rfl F E eq x

private lemma row_pull {y : D.ratPt} (E : Skein P y)
    {X Y : AGp (Sp (G p))} {s : X ⟶ Y} {t : Y ⟶ A} (h : Extension s t)
    (a : X ⟶ GM p) (b : Y ⟶ E.G) (hi : s ≫ b = a ≫ E.i) (ht : b ≫ E.p = t)
    (eq : i + 1 = j) (x : HC A i) :
    E.seq.pocket.C.δ eq x = HCmap a j (h.pocket.C.δ eq x) := by
  rw [← HCnat h E.seq a b (𝟙 _) hi (by rw [ht,Category.comp_id]), HCmap_id]; rfl


lemma row_add {y z : D.ratPt} (E : Skein P y) (F : Skein P z) (H : Skein P (y + z))
    (eq : i + 1 = j) (x : HC A i) :
    H.seq.pocket.C.δ eq x = E.seq.pocket.C.δ eq x + F.seq.pocket.C.δ eq x := by
  have h := E.seq.prod F.seq
  let d := AGp.pair (𝟙 A) (𝟙 A)
  let q := prodMap E.p F.p
  let u := pullback.snd d q ≫ fst _ _
  let v := pullback.snd d q ≫ snd _ _
  have iu : h.pullIn d ≫ u = fst _ _ ≫ E.i := by simp [u,q]
  have iv : h.pullIn d ≫ v = snd _ _ ≫ F.i := by simp [v,q]
  have pu : u ≫ E.p = pullback.fst d q := by
    simpa [u,q,d] using (pullback.condition_assoc (f := d) (g := q) (fst _ _)).symm
  have pv : v ≫ F.p = pullback.fst d q := by
    simpa [v,q,d] using (pullback.condition_assoc (f := d) (g := q) (snd _ _)).symm
  obtain ⟨l,hl⟩ := E.exists_join F H u v rfl (pu.trans pv.symm)
  rw [row_pull E (h.pull d) _ u iu pu, row_pull F (h.pull d) _ v iv pv,
    row_pull H (h.pull d) _ l (hl.i _ _ _ iu iv) (hl.one.trans pu), HCmap_add]
  rfl

end


variable (tr : Trace p)

private theorem exists_pairing (B : Biext A D) :
    ∃ d, Compatible tr B d := by
  let E y := Classical.choice (skein_exists B.flip y)
  let d : D.ratPt →+ HC A 2 →+ Circ :=
    .mk' (fun y => tr.comp ((E y).seq.pocket.C.δ rfl))
      (fun y z => AddMonoidHom.ext fun x =>
        (congrArg tr (row_add (E y) (E z) (E (y+z)) rfl x)).trans (map_add _ _ _))
  exact ⟨d.flip, fun y F x => congrArg tr (row_independent (E y) F rfl x)⟩

def cap (B : Biext A D) : Pair A D := (exists_pairing tr B).choose

theorem cap_row (B : Biext A D) :
    Compatible tr B (cap tr B) :=
  (exists_pairing tr B).choose_spec

theorem cap_nat (σ : SBend B B' f g)
    (x : HC A 2) (z : D'.ratPt) :
    cap tr B' (HCmap f 2 x) z = cap tr B x (g.pt _ z) := by
  obtain ⟨E⟩ := skein_exists B.flip (g.pt _ z)
  obtain ⟨F⟩ := skein_exists B'.flip z
  rw [cap_row tr B' z F, cap_row tr B _ E, row_nat σ.flip rfl E F]


theorem cap_eq (B : Biext A D) (y : D.ratPt) (E : Skein B.flip y) (x : HC A 2) :
    cap tr B x y = tr (E.seq.pocket.C.δ (j := 3) rfl x) :=
  cap_row tr B y E x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
