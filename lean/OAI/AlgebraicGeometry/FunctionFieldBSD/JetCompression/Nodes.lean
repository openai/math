module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.PanelCorner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.BC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Extraction.Taper
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Code
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist

/-!
 # Geometric codes on panels and jets
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Coding Carrier

variable {k : Type} [Field k] {d : ℕ}

lemma Coding.Setup.mpos (q : Setup d) : 0 < q.m := q.Ppos.trans_le q.Pm
lemma Coding.Setup.Bpos (q : Setup d) : 0 < q.B := q.Ppos.trans_le q.PB

def Carrier.siteMark : Coding.Site d ≃ BFlag.Mark d :=
  Equiv.prodCongr
    { toFun := fun b => if b then .W else .Y
      invFun := fun | .W => true | .Y => false
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro b; cases b <;> rfl }
    (Equiv.refl _)

namespace BFlag

variable {X : Scheme.{0}} (F : BFlag X)

abbrev carrierX (m : ℕ) := (F.ι m).rawMap F.x

lemma carrierX_pow (m : ℕ) : F.carrierX m ^ m = 0 := by
  rw [carrierX, ← map_pow]
  exact (F.reg_x.thick m).eq_zero

def node (π : X ⟶ Sp k) (m : ℕ) (p : Mark d → F.D m) : Node k d (F.D m) where
  π := F.ι m ≫ π
  point i := p (siteMark i)
  x := F.carrierX m
  t i := F.axisD (siteMark i).1 m

variable {Y : Scheme.{0}} {F} {G : BFlag Y} {u : X ⟶ Y} (h : G.pull u = F)

lemma carrier_HD (m : ℕ) : (mapD h m).lineMap (G.HD m) = F.HD m := by
  subst F
  rw [HD, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, mapD_ι,
    Scheme.Hom.comp_lineMap]
  rfl

lemma map_carrierX (m : ℕ) : (mapD h m).rawMap (G.carrierX m) = F.carrierX m := by
  subst F
  rw [carrierX, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, mapD_ι,
    Scheme.Hom.comp_rawMap]
  rfl

lemma change_node {m : ℕ} {π : X ⟶ Sp k} {ρ : Y ⟶ Sp k}
    {p : Mark d → F.D m} {r : Mark d → G.D m}
    (w : u ≫ ρ = π) (hp : ∀ b, mapD h m (p b) = r b) :
    (G.node ρ m r).Change (F.node π m p) (mapD h m) where
  π := by
    change _ ≫ G.ι m ≫ _ = F.ι m ≫ _
    rw [mapD_ι_assoc, w]
  x := map_carrierX h m
  t _ := mapD_axisD ..
  point _ := hp _

end BFlag

namespace Panel

variable (P : Panel k d)

abbrev node (q : Setup d) := P.F.node P.π q.m (P.pointD q.mpos)
abbrev code (q : Setup d) (M : (P.D q.m).Mod) :=
  (P.node q).code q (M.twist (P.HD q.m ^ q.s))

namespace Path
variable {P} (R : P.Path) {j : ℕ}

abbrev node (q : Setup d) (hj : 0 < j) :=
  (R.jetF j).node (R.jetSp j) q.m (R.pointD hj q.mpos)

abbrev code (q : Setup d) (hj : 0 < j) (M : ((R.jetF j).D q.m).Mod) :=
  (R.node q hj).code q (M.twist ((R.jetF j).HD q.m ^ q.s))

lemma change_node (q : Setup d) (hj : 0 < j) :
    (R.node q hj).Change (P.node q) (R.closedD hj q.m) :=
  BFlag.change_node _ (R.closed_jetSp _) (fun _ => rfl)

end Path

lemma change_node (q : Setup d) {A : Panel k d} {f : P.X ⟶ A.X}
    (h : A.F.pull f = P.F) (w : f ≫ A.π = P.π) :
    (A.node q).Change (P.node q) (BFlag.mapD h q.m) := by
  refine BFlag.change_node h w (fun b => ?_)
  apply (A.ι q.m).isClosedEmbedding.injective
  rw [A.ι_pointD, ← Scheme.Hom.comp_apply, BFlag.mapD_ι, Scheme.Hom.comp_apply,
    P.ι_pointD, P.point_map h]

end Panel

end OAI.AlgebraicGeometry.FunctionFieldBSD
