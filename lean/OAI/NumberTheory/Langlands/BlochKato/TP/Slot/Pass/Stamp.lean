module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Board.Lift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall.Ground.Backshift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Plates

import OAI.NumberTheory.Langlands.BlochKato.TP.Point.TidyMeet

/-!
# Deriving ground laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass

open scoped NNReal
open Pad ED ED.Torsion ED.Code

variable {R D P V : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] [Phases]
variable [AddCommMonoid D] [Module ℝ≥0 D]
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {m : Mix D V} {h : V → ℝ} {g : Turn V} {wall : Wall R}

variable (k : Pass A w B E c m h g wall)
variable {I : Band} {s : Cost P}

open Aspect
include k

theorem board (hf : A.Flat w g.axes s) :
    wall.Board (B.shift k.excellent.radial.closed s) E
      (fun I => (ribbon A w I s).rim g h) where
  closed := B.shift_closed ..
  sheet hi p := by
    rw [B.shift_wire]
    exact ⟨_,k.sheet hi hf p⟩
  zoom I p := g.zoom_stretch A w h I s p
  split {I J K} hi hs p t := by
    have vol {I : Band} (hi : I.Pos) :
        E.dime (B.ribbon I s p) = ((ribbon A w I s).rim g h p).vol :=
      let v := k.excellent.solid_ribbon hi s
      (v.length p).trans (v.toValid.vol_rim h hf p)
    let frac :=
      max (1 - t * (h g.u / A.gw (.inl g.x) p +
        h g.v / A.gw (.inl g.y) p + h g.w / A.gw (.inl g.z) p)) 0
    have ret {I : Band} (hi : I.Pos) :
        ((ribbon A w I s).rim g h p).retained t = E.dime (B.ribbon I s p) * frac :=
      congrArg (· * frac) (vol hi).symm
    have e : E.dime (B.ribbon I s p) = E.dime (B.ribbon J s p) + E.dime (B.ribbon K s p) :=
      (B.measured E).dime_family_split hi (I.lip_affine ..) hs
    rw [ret hi, ret (hi.mono hs.left), ret (hi.mono hs.right), e, add_mul]

variable [RadAPI] [IsReduced R] [Edges.IntegralAPI]

theorem ground : wall.Ground B E := by
  obtain ⟨s,hf,-⟩ := A.exists_flat w g.axes 0
  have r := k.excellent.radial
  exact Wall.Ground.backshift r
    ((k.board hf).ground (Edges.IntegralAPI.raw _) (r.shift s) k.slice)

theorem whole (hi : I.Pos) (hf : A.Flat w g.axes s) (p : Cost P) :
    Whole c m h g E.dime ((ribbon A w I s).rim g h p)
      (fun d => c.seam (B.ribbon I s) g.x g.y d p)
      (fun η => (wall.shape B η).strip I s p 0) where
  sectors he n := by
    simp_rw [k.ground.strip _ hi]
    exact (k.sheet hi hf p).sectors he n
  joint {d ρ} hr η n ha := by
    rw [k.ground.strip _ hi]
    conv => rhs; rw [← total_single η n]
    apply (k.sheet hi hf p).joint ⟨d,hr,rfl⟩
    rwa [total_single]

theorem prices_ribbon (hi : I.Pos) (hf : A.Flat w g.axes s) (p : Cost P) :
    Prices c m h g E.dime ((ribbon A w I s).rim g h p)
      (fun d => c.seam (B.ribbon I s) g.x g.y d p)
      (fun η => (wall.shape B η).strip I s p 0) := by
  have ws := k.ground.sound
  have anti (η) : Antitone ((wall.shape B η).strip I s p 0) :=
    fun _ _ le => (ws η).family_mono le_rfl (fun _ _ => le_rfl)
      (fun _ _ => add_le_add le_rfl le)
  apply Prices.squeeze k.triangular
  · intro ι _ η t t' le
    exact (Point.tidy_iInf (fun i => (ws (η i)).tidy_strip hi s p 0 (t i))).dime_le
      (iInf_mono fun i => anti _ (le i))
  · intro d hd η t u le
    simp only [← k.gallery.strip_one _ _ hd]
    exact (((ws η).tidy_strip hi s p 0 t).inf
      ((k.gallery.sound g.x g.y hd).tidy_strip hi s p 0 1)).dime_le
        (inf_le_inf (anti _ le) le_rfl)
  intro n hn
  refine ⟨_,_,_,g.zoom_stretch A w h I s p n hn, ?_, k.whole (hi.stretch n hn) hf _⟩
  have r := k.excellent.radial
  have pair (η t) := (ws η).strip_pair r hi s p 0 t n hn
  simp only [nsmul_eq_mul] at pair
  constructor
  · intro ι _ e t
    exact congrArg ENNReal.toReal
      ((Budget.PowerPair.iInf fun i => pair (e i) (t i)).size_eq r hi).symm
  intro d hd η t
  have seam := (k.gallery.sound g.x g.y hd).strip_pair r hi s p 0 1 n hn
  rw [k.gallery.strip_one _ _ hd, k.gallery.strip _ _ hd, nsmul_eq_mul,mul_one,
      Real.toNNReal_natCast] at seam
  exact congrArg ENNReal.toReal (((pair η t).inf seam).size_eq r hi).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Pass
