module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Symbols
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Principal

/-! Scalar/vector interchange for principal parts. -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry BFlag Surf Scheme

variable {k : Type} [Field k] [IsAlgClosed k] {d n n' : ℕ} (P : Panel k d)

lemma mem_zeroLine {L : (P.D n).Line} {z} :
    z ∈ P.zeroLine n L ↔
      (fun _ : Unit => z) ∈ P.mer ((1 : (P.D n).TB Unit).twist L) ⊔ vertical := by
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,v,hv,rfl⟩
    exact ⟨_,P.mem_merLine.mp hx,fun _ => v,fun _ => hv,rfl⟩
  · rintro ⟨x,hx,v,hv,e⟩
    exact ⟨x (),P.mem_merLine.mpr hx,v (),hv (),congrFun e ()⟩

lemma mem_merLine_one {z} :
    z ∈ P.merLine n 1 ↔ (fun _ : Unit => z) ∈ P.mer (1 : (P.D n).TB Unit) := by
  rw [P.mem_merLine, TB.twist_one]

lemma mem_zeroLine_one {z} :
    z ∈ P.zeroLine n 1 ↔
      (fun _ : Unit => z) ∈ P.mer (1 : (P.D n).TB Unit) ⊔ vertical := by
  rw [P.mem_zeroLine, TB.twist_one]

variable [ExpansionLaw] [PrincipalLaw]

lemma map_merLine_cut (h : n' ≤ n) (L : (P.D n).Line) :
    (P.merLine n L).map (Jet.cut h).toLinearMap =
      P.merLine n' ((P.X.thickIncl P.F.x h).lineMap L) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact P.merLine_cut h hx
  · intro hz
    rw [mem_merLine] at hz
    have e := P.map_mer_cutVec ((TB.neutral_one (i := Unit)).twist L) h
    rw [TB.pull_twist, TB.pull_one] at e
    rw [← e] at hz
    obtain ⟨x,hx,e⟩ := hz
    exact ⟨x (), P.mem_merLine.mpr hx, congrFun e ()⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
