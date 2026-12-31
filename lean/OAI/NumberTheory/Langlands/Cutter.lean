module
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock
public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Gimbal
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Stored.Active

/-! Diagonal mooring setup. The squall property is a freshness statement. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory Reservoir

variable (A : Cloud) [QLinear A.C]


abbrev river (I : Type) : River I := { A := fun _ => A }

variable {I : Type} (U : UFrame I)

abbrev moored (X : A.N) : (A.river I).thread U :=
  ⟨fun _ => X, ⟨A.W.rank X, .of_forall fun _ => le_rfl⟩⟩

abbrev fleet (X Y : A.N) (f : I → A.W.Mat X Y) :
    Arr (A.moored U X) (A.moored U Y) := f

lemma wt_moored (X : A.N) : wt (A.moored U X) = A.W.rank X :=
  tendsto_nhds_unique
    (U.tendsto_spoolMass (fun _ => A.bench.spoolData) (A.moored U X))
    tendsto_const_nhds

variable {U}

lemma supported_fleet {X Y : A.N} {f : I → A.W.Mat X Y} {r : I → A.S.Region}
    (h : ∀ᶠ i in U.f, A.R.stored.Supports (r i) (f i)) :
    Supported r (A.fleet U X Y f) := h

/-- Dropping an auxiliary wire by pairing it with a through map to the unit. -/
abbrev castOff (X V : A.N) (f : A.W.Mat V (tUnit _)) :
    A.W.Mat (X ⊗ₒ V) X :=
  A.R.active.wl X f ≫ₐ A.W.wire.map (tRUnit _).hom

lemma supported_castOff (X V : A.N) (f : I → A.W.Mat V (tUnit _)) {r : I → A.S.Region}
    (h : ∀ᶠ i in U.f, A.R.stored.Supports (r i) (f i)) :
    Supported r (A.fleet U (X ⊗ₒ V) X (fun i => A.castOff X V (f i))) :=
  A.supported_fleet (h.mono fun _ hi => (hi.wl X).seq (Stored.supports_passive ..))

end OAI.NumberTheory.Langlands.Cloud
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)


open Depths

/-- An edge on a moored vertex, shifted into the seed bank. -/
abbrev floodLine (X Y : A.N) (f : A.W.Mat X Y) :
    x.beam y [X]ₘ ⟶ x.beam y [Y]ₘ :=
  x.ply k.clear y _ _ (k.move (A.fleet U X Y (fun _ => f))) (k.secure _)

structure Cutter (t : ℝ) (Q : Price C) (K : ℝ) where
  L : AF (Win A.C t) C.ac
  short {X Y Z} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    C.tri (L.map f).untri (L.map g).untri
  narrow (X) : Q.Icc (-1/8) (1/8) (C.unpack (L X))
  mass (X) : Q.mass (C.unpack (L X)) ≤ K / t * len _ X
  seat (X) : C.unpack (L (A.W.panel t X)) ≅ x.beam y [X]ₘ
  line (X Y) (f : A.W.Mat X Y) :
    (L.map (A.W.paneCoeff le_rfl f)).untri ≫ (seat Y).hom =
      (seat X).hom ≫ floodLine A x k y X Y f

end OAI.NumberTheory.Langlands.Reservoir
end
end

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)


/-- After enlarging an exceptional region, **every** fresh annual through
isomorphism V→1 trivializes the lifted arrow back to the given arrow.
The fresh region is allowed to depend on the target, the arrow, and V. -/
@[expose]
def Squall (X V : A.N) {Z S : C} (t : x.beam y [X]ₘ ⟶ Z) (s : x.beam y [X ⊗ₒ V]ₘ ⟶ S) :=
  ∃ r : I → A.S.Region, (∀ᶠ i in (U).f, A.S.Tiny (r i)) ∧
    ∀ (f : I → A.W.Mat V (tUnit _)) (_ : ∀ᶠ i in (U).f, (f i).IsIso)
      (hf : ∀ᶠ i in (U).f, A.R.stored.Supports (H.region i \ r i) (f i)),
      ∃ u : S ≅ Z, s ≫ u.hom =
        x.ply k.clear y [X ⊗ₒ V]ₘ [X]ₘ
          (A.fleet U _ _ (fun i => A.castOff X V (f i)))
          (A.supported_castOff X V f (hf.mono fun _ h => h.mono sdiff_le)) ≫ t

set_option backward.isDefEq.respectTransparency.types false in
theorem helm_squall {T : H.thread → C ⥤ C} (g : x.Gimbal k.clear y T)
    (X V : A.N) {Z : C} (t : x.beam y [X]ₘ ⟶ Z) :
    Squall A x k y X V t ((g.lift [X]ₘ [V]ₘ).hom ≫ (T [V]ₘ).map t) := by
  obtain ⟨r, hr, s⟩ := g.fresh [X]ₘ [V]ₘ t
  refine ⟨r, hr, fun f hi hf => ?_⟩
  choose! inv hinv using show ∀ i, (f i).IsIso → ∃ z,
      f i ≫ₐ z = aid _ ∧ z ≫ₐ f i = aid _ from fun _ h => h
  have z : ∀ᶠ i in (U).f, A.R.stored.Supports (H.region i \ r i) (inv i) := by
    filter_upwards [hi, hf] with i hi hf
    exact Stored.Supports.inv (e := ⟨_, _, (hinv i hi).1, (hinv i hi).2⟩) hf
  simp only [Category.assoc]
  exact s (A.fleet U _ _ f) (A.fleet U _ _ inv)
    (A.supported_fleet hf) (A.supported_fleet z) (hi.mono hinv)
    (A.supported_castOff X V f (hf.mono fun _ h => h.mono sdiff_le))

end OAI.NumberTheory.Langlands.Reservoir
end
end
