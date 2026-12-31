module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Can

/-! Assembling film and Packet. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I}
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {J₀ : PrimePlaces R} {n : PrimeMotion J₀ H} {v : Place R}
    {r : Track l} {p : House l n.D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet n.D M X}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}
variable {q : TimeMode H} {π : q.Mat →ₗ[ℝ] M.Mat} {d : ℕ} [NeZero d]
    {i : Atlas.Index (Fin d)} {f : Gram.Frames d (a.data π)}
    {O : Corner a i f.good} {b : r.Visit O.B}
namespace Backstage

variable (h : Backstage (f := f) p s c k O b)

open FrameBridge

variable {h} {F : Ref b.obj d} {g : r.Spot (F.A 0) O.B}

theorem films [EchoAPI] (hf : h.PrintRef false F g)
    {e} (P : Corner a i e) :
    ∃ W : Rod n _ _ _,
      Film (a.cube π i).raw s r.trace O.ι b.lens.i f F g h.spectator.idle v e W := by
  let x := Tap.day k false
  have hx := Tap.lit_day k (π ∘ q.S) false
  have lit : (Panel.const (N := Fin d) x).Lit _ _ := fun _ => hx
  have fac := h.factory P.ok P.pos (lit.offer i)
  choose S hS using fun j => fac.seats (slot j)
  let K := extract (P.pair O h.woven).ok h.frames.meas_Y
  have shoot (j) (ζ) (hz : Paced U ζ) (t) (y : Tap n.D X M)
      (hy : y.Lit k (π ∘ q.S)) (force : y.knob.force = π (q.S t))
      (slide : y.port = x.port.run ζ) :
      ∃ d : (S j).Slide p s b K ζ,
        Shot (a.cube π i).raw s r.trace O.ι b.lens.i f F g e j t d.A ∧
        r.Exposed p ((Panel.const y).set i).root P.j ((S j).base d.z) := by
    have hl : (Panel.const (N := Fin d) y).Lit _ _ := fun _ => hy
    obtain ⟨A,z,seated,view⟩ := hS j ζ hz _ (fun _ => slide) (hl.offer i)
    obtain ⟨m,pr⟩ := h.stamp P h.frames.meas_Y hy force view
    exact ⟨⟨⟨A,m⟩,z,seated,pr.proj,pr.paints,pr.full.horiz⟩, shot hf pr, view.exposed⟩
  have force : x.knob.force = π (q.S 1) := by rw [map_one,h.one]; exact Knob.force_one
  choose D hD using fun j => shoot j none trivial 1 x hx force rfl
  let c : FilmCan S s h.spectator K :=
    fun j => (Seats.can h.valid h.venue h.spectator (D j)).some
  refine ⟨c.rod, ⟨fun j => c.pin (D j),fun j => (hD j).1,?_⟩, ?_⟩
  · intro i j
    exact c.same h.venue _ _ (fac.unique (hD i).2 (hD j).2)
  · intro j z t ht hc
    obtain ⟨y,hy,fy,sy⟩ := Tap.sunset k π h.unit false ht hc
    have hz : Paced U (some z) :=
      ⟨_, t.scale_pos, (TimeGroup.continuous_scale.tendsto _).comp ht⟩
    obtain ⟨d,hs,-⟩ := shoot j _ hz t y hy fy sy
    exact ⟨c.move hz d,hs⟩

end Backstage

theorem Panorama.issue [Finite Λ] [EchoAPI] [Gram.FrameAPI]
    (pan : Panorama r p s c k (π ∘ q.S) a)
    (cash : ∃ τ, Measurable τ ∧ a.Flush τ)
    (one : π 1 = 1)
    (unit : ∀ t, π (q.ρ t) ∈ unitary M.Mat)
    (dim : 4 * M.a = d) :
    Issue l s n v q d := by
  obtain ⟨τ,hτ,flush⟩ := cash
  have pt : Atlas.Pointed π q.ρ := ⟨by rw [map_one,one],unit⟩
  have inp := pan.woven.input pt dim hτ flush
  obtain ⟨f,hf⟩ := Gram.FrameAPI.exists_frames inp
  let i := Atlas.index (Fin d)
  obtain ⟨O⟩ := pan.woven.corner_exists i hf.good hf.pos
  obtain ⟨b,hb⟩ := pan.venue.has _ (pan.idle O.B)
  have h : Backstage (f := f) p s c k O b := ⟨pan,one,unit,hf,hb⟩
  obtain ⟨m,seen,lift⟩ := h.edge
  obtain ⟨F,g,hF⟩ := h.ref false
  obtain ⟨F',g',hF'⟩ := h.ref true
  exact ⟨_,_,hb.idle,_,_,_,a.cube π i,r.trace,O.j,b.lens.i,f,m,F,g,
    pan.woven.valid π i,inp.toLaws,pan.valid,hf,seen,lift,
    Backstage.partner hF hF, ⟨F',g',Backstage.partner hF hF',Backstage.vis hF hF'⟩,
    fun _ he _ hp => Backstage.films hF (pan.woven.corner_exists i he hp).some⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
