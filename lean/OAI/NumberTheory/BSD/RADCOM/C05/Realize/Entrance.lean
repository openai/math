module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Chi
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Call
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support

/-!
# Ready for saturation

One Lab gives grids of orchard intervals ready for the saturation
construction. The limiting kernel lengths on curves are actual calls.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

variable {a b : G.Terms W}

namespace Experiment
variable (E : Experiment W G)

lemma mirror_spin [T.BasicLaws] [C.Ab] [C.Linear KB] [C.Compatible KB] [C.Biexact]
    [W.Good] (p : P.Valid i.axes) (w : E.D.Valid A) (n) :
    (E.spin i A n).Mirror i.axes P
      (Sat.spin (E.canvas i P) E.F A E.dir n) := by
  dsimp only [spin, Drum.pencil]
  rw [jump, jump]
  have f : E.D.Node E.F := E.curve.node
  have u : E.D.Valid ((E.drum n).w + A) := Shape.Valid.add (E.valid_shift n) w
  exact (E.beam p { active := .wall f u (Kinds.step_coord.mpr (E.valid_drum n).q)
                    tgtA := add_comm _ (E.drum n).w }).spin
    (E.beam p { active := .wall f u (Kinds.step_coord.mpr (E.valid_drum n).p)
                tgtA := add_comm _ (E.drum n).w })

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW
variable [Variation]

lemma kernel_limit {z : Probe v} (hz : G.coords.col z.idx z.vec = E.q)
    (p : (G.orchard W).Interval i a b) (w : E.D.Valid A) :
    Tendsto (fun n => i.border.μ * len (Sat.spin (E.canvas i (frame a b)) E.F A E.dir n).ker)
      atTop (𝓝 (E.factor E.F * (G.orchard W).call i a b z (A.quad E.x))) := by
  refine ((E.hit_call hz p (Shape.Valid.coord w)).2.const_mul _).congr ?_
  intro n
  rw [h,(E.mirror_spin (frame_valid p) w n).ker (frame_valid p),← mul_assoc,
    norm, Lab.scale,mul_div_cancel₀ _ (E.fac_pos E.curve.face).ne']

lemma kernel_converges (p : (G.orchard W).Interval i a b) (w : E.D.Valid A) :
    ∃ x, Tendsto (fun n => len (Sat.spin (E.canvas i (frame a b)) E.F A E.dir n).ker)
      atTop (𝓝 x) := by
  let z : Probe v := ⟨E.color,G.coords.read E.color E.q⟩
  have h := E.kernel_limit (z := z) (E.ok.coords.col_read E.pin_q) p w
  refine ⟨_,(h.div_const i.border.μ).congr ?_⟩
  exact fun n => mul_div_cancel_left₀ _ (E.positive i).ne'

end Experiment

namespace Lab

variable (L : Lab W G) {F : Face} {c : Bool} {x : QCol ℕ} {d : Sat.Dial W.k}

def experiment (h : Transverse d) (t : Tangent W.k L.r F c x) : Experiment W G :=
  ⟨L,F,c,x,t.curve,t.pin,t.ker,t.unit,d.v L.r F,(d.ray t.curve).coord,h t⟩

include L in
lemma grove (i : G.Tree W) : G.carrier.Valid W i.axes :=
  L.ok.carrier.mono (L.above (G.first_le W i))

section
variable [T.BasicLaws] [C.Ab] [C.Linear KB] [C.Compatible KB] [C.Biexact] [hW : W.Good]
include hW

lemma left (p : (G.orchard W).Interval i a b) :
    Sat.Left L.D (L.canvas i (frame ⊥ a)) (L.canvas i (frame ⊥ b))
      (L.canvas i (frame a b)) := by
  have q : (G.orchard W).Interval i ⊥ a :=
    ⟨bot_le,Term.bot (L.grove i),p.lower⟩
  exact (L.frame_ok (frame_valid q)).left (L.frame_ok (frame_valid p))

lemma total (i : G.Tree W) :
    ∃ f, (L.canvas i (frame (G := G) ⊥ ⊤)).Iso L.D
      (Grid.stack G.carrier.shape (fun x => L.lane i (G.carrier.lane x))) f := by
  rw [← L.stack]
  have p : (G.orchard W).Interval i ⊥ ⊤ :=
    ⟨bot_le,Term.bot (L.grove i),Term.full (L.grove i)⟩
  exact (L.frame_ok (frame_valid p)).total rfl rfl

end

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW
variable [Variation]

lemma ready (h : Transverse d) (p : (G.orchard W).Interval i a b) :
    Sat.Ready d L.r (L.canvas i (frame a b)) where
  toSmooth := L.smooth (frame_valid p)
  point f t := L.lex_point f (frame_valid p) t
  defect f t := by
    obtain ⟨_,_,g⟩ := tangent_exists f
    exact (L.experiment h g).trial (frame_valid p) t
  spin f w := by
    obtain ⟨_,_,g⟩ := tangent_exists f
    exact (L.experiment h g).kernel_converges p w

lemma curve_call (h : Transverse d) (p : (G.orchard W).Interval i a b)
    (t : Tangent W.k L.r F c x) (w : L.D.Valid A)
    {z : Probe v} (hz : G.coords.col z.idx z.vec = L.Z * x) :
    Tendsto (fun n => i.border.μ * len
      (Sat.spin (L.canvas i (frame a b)) F A (d.v L.r F) n).ker)
      atTop (𝓝 (L.factor F * (G.orchard W).call i a b z (A.quad x))) :=
  (L.experiment h t).kernel_limit hz p w

end Lab
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
