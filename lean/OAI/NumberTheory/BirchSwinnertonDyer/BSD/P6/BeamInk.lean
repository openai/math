module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Shiny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Loft

/-!
# Motion-equivariance ink

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Ray

open _root_.CategoryTheory CategoryTheory Gear P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {W : C}
variable (R : Ray W) (s : Region W)
variable {I G : Type} [Group G] {p : P3.Stars.Aster I G → Prop}

theorem beam_gleam (X : Subtype p ⥤ PCat s.stage)
    (a : ∀ A, R.Beam s (X.obj A)) :
    Gleam X (fun A B f => (a A).Inter (a B) f) := by
  refine (Gleam.iff fun A B f =>
    Beam.inter_iff.trans (forall_congr' fun _ => eq_comm)).mpr ?_
  apply Gleam.iAll
  intro T
  exact Gleam.of_triangle (R.view _ T) (R.view _ T) (fun A => (a A).act T)

end BSD.P6.Motion.Ray

namespace BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Motion Gear

variable {s t z : Finset ℝ} (e : Epoch)

/-- Motion Beam at any pure-placement star. -/
abbrev beam (R : Ray e.R.W.arch) (h : e.Covers R.G s) (q : ℝ → ℝ) (A : Short s) :
    R.Beam (e.region s) ((e.plasma h.zone q).obj A) :=
  e.pulse R h (q A.val.root) A

variable (hs : e.Zone s) (q : ℝ → ℝ)

/-- Through all rays covering the zone. -/
def pal : Ink (e.plasma hs q) :=
  fun A B f => ∀ (R : Ray e.R.W.arch) (h : e.Covers R.G s),
    (e.beam R h q A).Inter (e.beam R h q B) f


theorem gleam : Gleam (e.plasma hs q) (e.pal hs q) := by
  unfold pal
  apply Gleam.iAll
  intro R
  apply Gleam.iAll
  intro h
  exact R.beam_gleam (e.region s) (e.plasma hs q) (e.beam R h q)

theorem safe {A B : Short s} {f : (e.plasma hs q).obj A ⟶ (e.plasma hs q).obj B}
    (H : e.pal hs q A B f) (hf : Forward f)
    (R : Ray e.R.W.arch) (h : e.Covers R.G s) :
    R.Safe (e.region s) (e.beam R h q A).on (e.beam R h q B).on ((e.region s).read hf) :=
  by exact e.loft hs q H hf R h

end BSD.P6.Epoch


namespace BSD.P6.Motion

open _root_.CategoryTheory CategoryTheory P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


namespace Ray

variable {s : Region W} {R : Ray W}

omit [CostLinear ℝ C] in
theorem Inside.ext_wire {V : s.Vacuum Place.cost} {a b : R.Wire V}
    (ha : R.Inside a) (hb : R.Inside b) : a = b := by
  have : IsSplitMono V.plainD.inclusion := ⟨⟨⟨_,V.plainD.inclusion_projection⟩⟩⟩
  exact ha.unique_source hb

variable {X Y : PCat s.stage} {a : R.On s X} {b : R.On s Y}

theorem safe_iso_inv (i : s.soft X ≅ s.soft Y) (h : R.Safe s a b i.hom) :
    R.Safe s b a i.inv :=
  Bimod.Square.inv' (f := i) (g := i) h

theorem safe_read_inv (i : X ≅ Y) (hi : Forward i.hom) (hj : Forward i.inv)
    (h : R.Safe s a b (s.read hi)) :
    R.Safe s b a (s.read hj) := by
  let u : FCat.of X ≅ FCat.of Y :=
    ⟨⟨_,hi⟩, ⟨_,hj⟩, FCat.Hom.ext i.hom_inv_id, FCat.Hom.ext i.inv_hom_id⟩
  exact safe_iso_inv (s.stage.Dcut.mapIso u) h

end Ray
end BSD.P6.Motion

end OAI.NumberTheory.BirchSwinnertonDyer
