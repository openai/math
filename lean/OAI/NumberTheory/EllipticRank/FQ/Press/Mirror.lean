module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Sink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} {ω : Oracle.Eye}

abbrev Bed.rate' (ω : Oracle.Eye) (x : Bed z) (_ : x.Ready) := x.rate ω

@[legal] theorem Bed.legal_rate' (ω : Oracle.Eye) : Legal (@Bed.rate' z ω) := by
  legal_intro P x hx h hh
  exact plot_reads (r := fun i => (x i).stage.rateRead) (by legal)
    fun i => (h i).sound.rate_reads ω

namespace Link

variable {x : Bed z} {I : Obj.{0}} [HFinite I]

@[internal] def proj (y : I ⟶ᵢ beds z) (i : I) : Link (Bed.pi y) (y i) :=
  ★(Pi.evalAddMonoidHom _ i)

theorem face_proj (y : I ⟶ᵢ beds z) (i : I) : (proj y i).Face := by
  standardize
  let := Fintype.ofFinite I
  refine ⟨fun p => ?_, _, .proj .., fun _ => rfl⟩
  rw [Slab.dawn_pi]
  exact Test.le_total (fun j => (y j).dawn.pull (fun t : (Slab.pi y).A => t j)) i

variable {y : I ⟶ᵢ beds z} [z.G.Small I]

/-- Into small product check sink componentwise. Entropy subadditivity and marginal. -/
theorem sink_pi (hx : x.Ready) {f : Link x (Bed.pi y)}
    (h : ∀ i, ((proj y i).comp f).Sink ω) : f.Sink ω := by
  have t := Bed.Ready.pi fun i => (h i).target
  refine ⟨hx,t,?_,?_⟩
  · have a := fun i => (h i).timely
    standardize with a
    intro p
    let := Fintype.ofFinite I
    rw [Slab.dawn_pi,Test.sum_pull]
    apply Test.sum_le.mpr
    intro i _
    rw [Test.pull_pull]; exact a i p
  · rw [Bed.rate_pi _ (fun i => (h i).target)]
    let g := opack fun i => aspect f (proj y i)
    refine (Scan.many_le ω _ g (hx.prod t).sound ?_).trans ?_
    · standardize; exact fun _ _ => funext
    refine Scale.sum_mono ?_ ?_ ?_
    · change Legal fun i => Scan.hs ω (g i) (hx.prod t).sound
      legal
    · change Legal fun i => Bed.rate' ω (y i) (h i).target
      legal
    · intro i
      rw [show g i = aspect f (proj y i) from by standardize; rfl,
        aspect_price f hx t (face_proj ..)]
      exact (h i).bound

end Link

namespace Bed

/-- Identity is sink (so fresh self-subtraction costs no entropy increase). -/
def Mirror (ω : Oracle.Eye) (x : Bed z) := (Link.refl x).Sink ω

variable {x y : Bed z}

theorem Mirror.ready (h : x.Mirror ω) : x.Ready := h.source

theorem Mirror.face (h : y.Mirror ω) (hx : x.Ready) {f : Link x y}
    (e : f.Face) : f.Sink ω := by
  have a := h.pre e hx
  rwa [show (Link.refl y).comp f = f from by standardize; rfl] at a

theorem Mirror.prod (hx : x.Mirror ω) (hy : y.Mirror ω) :
    (x.prod y).Mirror ω := by
  apply Link.sink_prod
  · rw [show (Link.fst _ _).comp (Link.refl (x.prod y)) = Link.fst _ _ from by standardize; rfl]
    exact hx.face (hx.ready.prod hy.ready) (Link.face_fst ..)
  · rw [show (Link.snd _ _).comp (Link.refl (x.prod y)) = Link.snd _ _ from by standardize; rfl]
    exact hy.face (hx.ready.prod hy.ready) (Link.face_snd ..)

theorem Mirror.pi {I : Obj.{0}} [HFinite I] [z.G.Small I] {x : I ⟶ᵢ beds z}
    (h : ∀ i, Mirror ω (x i)) : (pi x).Mirror ω := by
  have a := Ready.pi (fun i => (h i).ready)
  refine Link.sink_pi a (fun i => ?_)
  rw [show (Link.proj x i).comp (Link.refl (Bed.pi x)) = Link.proj x i from by standardize; rfl]
  exact (h i).face a (Link.face_proj ..)
