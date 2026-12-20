module

public import OAI.NumberTheory.EllipticRank.FineBooth.Pause
public import OAI.NumberTheory.EllipticRank.FineBooth.Broadcast

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

open NSA Growth ScaleSeq Arena Square HX HX.Obj VF Film Tunnel

set_option synthInstance.maxSize 4096
variable {z : Archive} [PlaceAPI]

def Oiled (x : z.High.Pt) (cost : ℝ) :=
  ∃ X y, z.High.Projects X y ∧ X.box amplitude ∧
    highCost z X ≤ₐ[2] z.main.G.ofReal cost ∧ (y.d x).val ≺ (Q 2100)⁻¹

def Reserves (x : z.High.Pt) (X : Slate z) : Prop :=
  ∀ cost, 0 ≤ cost → Oiled x cost →
    highCost z X ≤ₐ[2] z.main.G.ofReal cost ∧ VF.Ready z X ∧
      ∃ y, z.High.Projects X y ∧ (y.d x).val ≺ (Q 2050)⁻¹

namespace Film

variable {x : (V z).Pt} {y : z.High.Pt}

omit [PlaceAPI] in
private theorem projected {X : Slate z} {u} (p : (V z).Projects X u)
    (b : X.box amplitude) (f : Cover x y) :
    z.High.Projects X (below u) ∧ Arena.Tracks (x.d u) ((below u).d y) := by
  have t : X.Fits gS := b.fits (by trop)
  refine ⟨z.High.drop_rep (h := S) (by trop) p t,?_⟩
  rw [Pt.d_comm _ y,← f.thin]
  exact below.d (f.box.fits (by rtrop)) (z.High.fits_refine (h := S) (by trop) p t)

theorem Minimizes.reserves {X} (h : Minimizes x X) (f : Cover x y) : Reserves y X := by
  have k := h.fixed f.held
  obtain ⟨b,u,p,m⟩ := h
  obtain ⟨bp,tp⟩ := projected p b f
  intro cost n g
  have a : stake x X u ≤ₐ[2] S.ofReal cost := by
    obtain ⟨Y,v,q,c,hc,d⟩ := g
    have vy := (V z).projects_project Y (c.fits (by trop))
    obtain ⟨e,t⟩ := projected vy c f
    rw [e.uniq q] at t
    refine (AlmostLE.of_le (m _ c _ vy)).trans ?_
    unfold stake
    rtrop only [t,d,(toll_paid Y n).mpr hc]
  unfold stake at a
  have e : highCost z X ≤ₐ[2] z.main.G.ofReal cost :=
    (toll_paid X n).mp ((AlmostLE.of_le (le_add_of_nonneg_right (by unfold weight; positivity))).trans a)
  exact ⟨e,k.ready b (by rtrop only [e]),_,bp,by rtrop only [tp,a]⟩

open Dynamo Harp Hearth

theorem stocking [Rails] [z.Ukulele] {base : z.Z.Pt} (h : z.Gobo (Archive.actorTag z.E) base)
    {I : NSA.Obj.{0}} [Testable I] (t : Hist) (C : Course z)
    (f : I → Fuel) (v : I → Move) (lf : Legal f) (lv : Legal v) :
    ∃ X : I → Slate z, Legal X ∧ ∀ i,
      Reserves (C.high (z.Zdrop ((z.motion (v i)
        (z.harp.activate base t (f i))).clip (topS.res amplitude)))) (X i) := by
  obtain ⟨u,p,rfl,r⟩ := start_hold h
  obtain ⟨X,l,m⟩ := reserve_exists (fun i => broadcast u t C (f i) (v i)) (by legal)
  exact ⟨X,l,fun i => (m i).reserves (coverage p r ..)⟩
