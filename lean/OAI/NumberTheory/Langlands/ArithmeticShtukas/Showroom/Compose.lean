module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
public import OAI.NumberTheory.Langlands.Low.Door.Restrict

/-! # Frame operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]
  {A B D : Cloud} [A.Central] [B.Central] [D.Central]
  {R : Stage A} {S : Stage B} {T : Stage D}
  {I J : Type} {U : UFrame I} {V : UFrame J}

@[instance_reducible] def Stage.restrict (S : Stage B) {e : A.Emb B} (he : e.Clear) :
    Stage A :=
  { S with F := _, door := S.door.restrict he }

namespace Frame

variable {f : I → TFun A.N B.N} {g : J → TFun B.N D.N}

def restrict (G : Frame S T V g) {e : A.Emb B} (he : e.Clear) :
    Frame (S.restrict he) T V (fun j => e.F.seq (g j)) where
  stitch := G.stitch
  onto := G.onto
  length := G.length
  top d _ := G.top d _
  bot d _ := G.bot d _
  sup := G.sup
  inf := G.inf
  push k := G.push (e.F.map k)
  pull k := G.pull (e.F.map k)
  down_push := G.down_push
  down_pull := G.down_pull
  up_push := G.up_push
  up_pull := G.up_pull
  rectangle {d X Y} hd p q := by
    change _ = (gadget (e.F.seq S.F) hd).rectangle ..
    rw [Door.rect_seq, ← G.rectangle hd p q, ← G.push]
    refine congrArg G.stitch (funext fun j => ?_)
    rw [← Mor.seq_push, ← AF.map_seq]
    rfl


omit [Wires.ExtensionKit] in
lemma seq_len {x : ℝ} {s : I → ℝ} {t : I × J → ℝ}
    (h : Tendsto s U.f (𝓝 x)) (k : ∀ i, Tendsto (fun j => t (i,j)) V.f (𝓝 (s i))) :
    Tendsto t (U.prod V).f (𝓝 x) := by
  intro _ hm
  exact (h.eventually (eventually_eventually_nhds.mpr hm)).mono fun i hi => k i hi

def seq (F : Frame R S U f) (G : Frame S T V g) :
    Frame R T (U.prod V) (fun ij => (f ij.1).seq (g ij.2)) where
  stitch p := F.stitch fun i => G.stitch fun j => p (i,j)
  onto u := by
    obtain ⟨p,rfl⟩ := F.onto u
    choose q h using fun i => G.onto (p i)
    exact ⟨fun ij => q ij.1 ij.2, congrArg F.stitch (funext h)⟩
  length p := seq_len (F.length _) fun _ => G.length _
  top d X := Eq.trans (congrArg F.stitch (funext fun _ => G.top ..)) (F.top d X)
  bot d X := Eq.trans (congrArg F.stitch (funext fun _ => G.bot ..)) (F.bot d X)
  sup x y := Eq.trans (congrArg F.stitch (funext fun _ => G.sup ..)) (F.sup ..)
  inf x y := Eq.trans (congrArg F.stitch (funext fun _ => G.inf ..)) (F.inf ..)
  push x y := Eq.trans (congrArg F.stitch (funext fun i => G.push ((f i).map x) (fun j => y (i,j)))) (F.push x _)
  pull x y := Eq.trans (congrArg F.stitch (funext fun i => G.pull ((f i).map x) (fun j => y (i,j)))) (F.pull x _)
  down_push x y := Eq.trans (congrArg F.stitch (funext fun _ => G.down_push ..)) (F.down_push x _)
  down_pull x y := Eq.trans (congrArg F.stitch (funext fun _ => G.down_pull ..)) (F.down_pull x _)
  up_push x y := Eq.trans (congrArg F.stitch (funext fun _ => G.up_push ..)) (F.up_push x _)
  up_pull x y := Eq.trans (congrArg F.stitch (funext fun _ => G.up_pull ..)) (F.up_pull x _)
  rectangle hd _ _ := by
    refine Eq.trans ?_ (F.rectangle hd ..)
    refine congrArg F.stitch (funext fun i => ?_)
    rw [← G.rectangle, ← G.push]
    refine congrArg G.stitch (funext fun j => ?_)
    rw [← Mor.seq_push, ← AF.map_seq]
    rfl

end Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
