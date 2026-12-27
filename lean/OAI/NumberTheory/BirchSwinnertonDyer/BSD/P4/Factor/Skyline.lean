module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Mantle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected

/-!
# Frame conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Job

variable (j)

/-- The sensor diagrams collected. -/
@[instance_reducible]
def day : Sh I (OTb b I) (Seen R b j.B) where
  obj D := Functor.pi' fun a => (j.onTw a).obj D
  map l :=
    { app := fun _ a => ((j.onTw a).map l).app _
      naturality := fun _ _ f => funext fun a => ((j.onTw a).map l).naturality f }
  map_id D := by ext1; funext c a; exact congr_app ((j.onTw a).map_id D) c
  map_comp l k := by ext1; funext c a; exact congr_app ((j.onTw a).map_comp l k) c

lemma day_frame : IsFrame j.margin j.margin FrameRule (RΓ j.day) := by
  refine .of_components (fun a => Pi.eval _ a) (fun _ => funext) (fun a => ?_)
  exact (Sends.iso (Sh.RΓpush (Pi.eval _ a) j.day).symm).frame (j.sheen a)

abbrev panels : j.Wides ⥤ Seen R b j.B where
  obj d := j.p (wire d.val)
  map l := j.p.hop (wi l.le)
  map_id _ := by simp
  map_comp _ _ := by simp

lemma panels_eval (a : Sonde R b j.B) {d e : j.Wides} (l : d ⟶ e) :
    j.panels.map l a = (Γ (j.onTw a)).map (homOfLE (show d.val ≤ e.val from l.le)) :=
  congrFun (j.wire_hop l.le).symm a

lemma day_panels : Outputs j.panels (RΓ j.day) :=
  Outputs.of_Γ (fun _ d => j.day_frame.toInertia.inZero d.wideWith)
    (NatIso.ofComponents
      (fun d => Pi.isoMk fun a => (Sh.Γpush (Pi.eval _ a) j.day).app d.val)
      (fun l => funext fun a => by
        change _ ≫ _ = _ ≫ j.panels.map l a
        rw [panels_eval]
        exact (Sh.Γpush (Pi.eval _ a) j.day).hom.naturality _))

omit [LinearOrder I] in
lemma tail : (Dial.ord b I).rays.Tail j.Wide :=
  (atlas _).tail _

end Job

namespace Kit

variable {X C} (z : Kit X C j)

def canvasIso : z.canvas ⋙ j.lim X ≅ j.panels ⋙ S.mist b j.B :=
  NatIso.ofComponents (fun d => (z.voice.dot d).iso)
    (fun l => (Rig.ap_eq_iff ..).mp (z.p_hop l))

abbrev day := (Sh.push (S.mist b j.B)).obj j.day

lemma day_frame : IsFrame j.margin j.margin FrameRule (RΓ (day (j := j))) :=
  j.day_frame.push _

lemma day_hop : Outputs (z.canvas ⋙ j.lim X) (RΓ (day (j := j))) :=
  (j.day_panels.push _).of_iso z.canvasIso.symm

open scoped Cut

abbrev Sky := Sh I (OTb b I) (Obj (X.K b j.B))

lemma ceiling :
    ∃ T : Sky (X := X) (j := j),
      (Dial.ord b I).rays.IsSheaf T ∧
      Outputs (z.canvas ⋙ reps _) (RΓ T) ∧
      IsFrame j.margin j.margin FrameRule (RΓ T) := by
  obtain ⟨T,h,o⟩ := z.shadow.squares.exists_outputs j.tail
  have : HasFiniteBiproducts (X.K b j.B) :=
    Liminal.biproducts _ _ _ X.measures
  have bdr := z.shadow.bordered j.tail.high h o
  refine ⟨_,h,o,bdr.frame fun g nn => ?_⟩
  have d := day_frame (j := j)
  exact o.test_guard j.tail.high (bdr.cr.recovers (atlas _)) nn (fun _ => j.lim X)
    (.single _) (fun _ => ⟨_,z.day_hop,d.cr.recovers (atlas _),d.guard g⟩)

lemma frame : IsProjectiveFrame j.margin j.margin FrameRule z.canvas :=
  let ⟨_,_,o,h⟩ := z.ceiling
  ⟨_,h,o.iso⟩

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
