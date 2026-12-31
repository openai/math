module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.TrayPair
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Meter.StitchPrice

/-!
# Charges and price from a bank full of remote cups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable [Fintype B.Bad]

namespace Goblets

open Analysis.Langlands

variable (z : Goblets F) (a : Age G)

def account : Width :=
  fun i => Surface.moment a i + (z i).weight

def value : B.D :=
  B.rel a + ∑ p, (z.atBank p).piece

theorem deg : B.D.deg (z.value a) = z.account a := by
  funext i
  rw [value, map_add, B.deg_rel, Fintype.sum_prod_type, Fintype.sum_bool]
  have d : ∀ j p, B.D.deg (z j p).piece (!j) = 0 := fun _ _ => Cup.deg_other _
  have dt := d true
  have df := d false
  simp only [Bool.not_true, Bool.not_false] at dt df
  cases i <;> simp [map_sum, Finset.sum_apply, atBank, account, Trayful.weight, dt,df]

theorem form :
    B.form (z.value a) =
      z.account a false * z.account a true - B.score.Q a := by
  have x : ∀ p, B.cls (z.atBank p).piece = 0 := fun p => by
    simp [Cup.piece, B.far_eq, B.cls_eq]
  rw [B.form_eq, deg, value, map_add, map_sum, Finset.sum_eq_zero (fun p _ => x p),
    add_zero, B.cls_rel, Age.Score.Q]
  rfl

end Goblets

variable [Scene F] [Gates F] {C : Cart F} (A : C.Meter)
variable {ι : Type} [Fintype ι]

def Cloth.bill (C : Cart F) (x : Cloth G C.Ext ι) :=
  C.price (fun j => B.rel (x.age j)) x.temp

def Cloth.Backed {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
    (B : Surface G) (x : Cloth G E ι) :=
  x.stitches.Valid ∧ Tray (fun j => B.rel (x.age j)) ∧ ∀ j, (x.temp j).mean = 0

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]

theorem Cloth.ledger {x : Cloth G C.Ext ι} (b : x.Backed B)
    (z : Goblets F) {w}
    (glb : ∀ m, m ≤ w ↔ m ≤ x.stitches.model C.ext A.std ∧ ∀ j p, m ≤ (z j p).model)
    (i : Bool) :
    let a := x.stitches.mean
    w.Admissible ∧ w.charges = -z.account a ∧
      w.chi.toReal =
        x.bill C (post (z i).notes (z (!i)).notes) +
          z.account a i * z.account a (!i) - B.score.Q a := by
  have h := A.stitch_meet b.1 b.2.1 x.lift x.val b.2.2 (fun _ _ => rfl) (z.coin A.affine)
    (fun p => (z.atBank p).rk_note) _ (fun p => (z.atBank p).low)
    (fun p => (z.atBank p).twist_back.symm)
    (w := w) (fun m => by rw [glb, Prod.forall])
  change _ ∧ w.charges = -B.D.deg (z.value _) ∧
    x.bill C (cash z.m) = w.chi.toReal - B.form (z.value _) at h
  rw [z.deg, z.form, z.cash_eq i] at h
  intro a
  refine ⟨h.1,h.2.1,?_⟩
  rw [h.2.2]
  dsimp only [a]
  cases i <;> norm_num <;> ring

end Descent
end OAI.NumberTheory.Langlands.BlochKato
