module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PushQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Routing over clean fibers

Grid routes Betti classes locally as restriction then transfer.
Compatibility with the global pour, and vanishing variant for a
pencil target. `clear_labels` records the enumeration of a clear fiber.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray

namespace Cross
open Pin Sing
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k} {Y Z : QP k}

abbrev Spot (Y : QP k) := Y.space.pt (.id k)
abbrev sendSpot (f : Y ⟶ Z) : Spot Y → Spot Z := f.hom.app _
abbrev Spots (f : Y ⟶ Z) (b : Spot Z) := {y // sendSpot f y = b}
abbrev glow (B : Vista k) {Y : QP k} : Spot Y → B.pt Y := Y.space.map B.emb rfl

lemma glow_inj : Injective (glow B (Y := Y)) :=
  Y.space.map_injective_ff (ff_field _) _

lemma map_glow (f : Y ⟶ Z) (x : Spot Y) : B.map f (glow B x) = glow B (sendSpot f x) :=
  f.hom.naturality _ _ _

abbrev Feed (B : Vista k) (f : Y ⟶ Z) (e : B.pt Z) : Prop :=
  (Y.scene B.emb).Feeds (Z.scene B.emb) 0 e (f.pt B.emb)

structure Route (B : Vista k) (f : Y ⟶ Z) (e : Spot Z)
    extends Grid B.emb f (glow B e)

variable {f : Y ⟶ Z} {e b : Spot Z}

lemma flat_feed (dy : Y.Dim 1) (h : FlatTarget B.emb f e) :
    Feed B f (glow B e) where
  source := dy.cdim
  target := h.dim.cdim
  compact := h.compact
  connected := h.connected
  continuous := f.hom.continuous_app _
  tends := h.tends

lemma exists_route (dy : Y.Dim 1) (dz : Z.Dim 1) {c : B.pt Z}
    (he : glow B e = c) (hf : Feed B f c) : Nonempty (Route B f e) := by
  subst c
  obtain ⟨g⟩ := exists_grid f dy dz hf.connected e hf.tends
  exact ⟨⟨g⟩⟩

lemma clear_labels (h : Clear f B.emb b) :
    Vet.Labels B f (glow B b) (fun y : Spots f b => glow B y.val) where
  inj := glow_inj.comp Subtype.val_injective
  all x := by
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := h.2 x hx
      exact ⟨⟨y, glow_inj (B := B) ((map_glow f y).symm.trans hx)⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      rw [map_glow,y.prop]

namespace Route
variable (R : Route B f e)

lemma et : R.g.IsEtCover := ⟨R.finite,R.etale⟩

/-! ### Compatibility with pour -/

variable {A : Type} [AddCommGroup A]

def slip : Betti (B.pt Y) A → Betti (B.pt R.V) A :=
  fun z => (R.et.top B.emb).bTransfer A (bPull (R.i.hom.continuous_app _) A z)

lemma slip_eq {c : B.pt Z} (he : glow B e = c) (hf : Feed B f c)
    {z : Betti (B.pt Y) A} (hz : (Betti (B.pt Y) A).Deg 1 z) :
    R.slip z = bPull (R.j.hom.continuous_app _) A (hf.pour A z) := by
  subst c
  exact (Scene.Feeds.bPull_pour_et hf R.pb R.open_j
    (fun h => ((R.range _).mp h).1 rfl) R.et hz).symm

lemma restrict_flat (h : FlatTarget B.emb f e)
    {z : Betti (B.pt Z) A} (hz : (Betti (B.pt Z) A).Deg 1 z) :
    bPull (R.j.hom.continuous_app _) A z = 0 := by
  let U := ({glow B e}ᶜ : Set (B.pt Z))
  let j (x : B.pt R.V) : U := ⟨B.map R.j x, ((R.range _).mp ⟨_,rfl⟩).1⟩
  have hj : Continuous j := (R.j.hom.continuous_app _).subtype_mk _
  have hi : Continuous (Subtype.val : U → _) := continuous_subtype_val
  have : ContractibleSpace U := h.homeo.some.contractibleSpace
  have zero : bPull hi A z = 0 :=
    (Betti_single_contractible U A).vanishes (by decide) ((bPull hi A).graded hz)
  change bPull (hi.comp hj) A z = 0
  rw [← bPull_bPull hj hi, zero, map_zero]

lemma slip_flat (h : FlatTarget B.emb f e) (dy : Y.Dim 1)
    {z : Betti (B.pt Y) A} (hz : (Betti (B.pt Y) A).Deg 1 z) :
    R.slip z = 0 :=
  (R.slip_eq rfl (flat_feed dy h) hz).trans (R.restrict_flat h
    (Scene.Feeds.deg_pour _ z))

end Route

end Cross
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
