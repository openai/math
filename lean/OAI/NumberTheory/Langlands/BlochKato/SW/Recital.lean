module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Visit
public import OAI.NumberTheory.Langlands.BlochKato.SW.Ticket.Concert
public import OAI.NumberTheory.Langlands.BlochKato.SW.Play
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Physical ticket realization

Given a ticket, choose the tuned visors (recorded in a Recital).
Everything else is now deterministic until calling the clearing
desk for reactions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}
  {p : Nat.Primes} {w : W.Dot p} {P : Type} {k : Ticket H W p P} [NeZero n] {L : Leak H W}

namespace Ticket

structure Recital (k : Ticket H W p P) (L : Leak H W) (w : W.Dot p) where
  hall : H.Sound
  ok : k.Valid L w
  duet : P → Duet n
  visor : P → Badge.Glass W p
  bright (j) : (k.b j).Bright w (k.key j) (k.u j) (duet j) (visor j)

lemma Valid.can_play (e : k.Valid L w) (s : H.Sound) (hm : B.SW)
    (u : W.Unit) : Nonempty (k.Recital L w) := by
  choose d v h using fun j => Badge.brighten s hm u (e.wired j) (e.slate.isProj j)
    (e.present j) (e.slate.u_pos j) (e.weight j)
  exact ⟨s,e,d,v,h⟩

namespace Recital

variable (r : k.Recital L w)

lemma proper : k.Proper r.duet := fun j => (r.bright j).proper

lemma ne (_r : k.Recital L w) : k.cable k.a ≠ k.cable k.c :=
  _r.ok.cables.ne k.ne

def valves (z : W.Ω p) (s : T) : Valve (DrumVec B (W.k z.1)) :=
  if h : ∃ j, (k.b j).index = s then (r.visor h.choose z).valve else .id _

variable [Fintype T]

def head : Scan W p T :=
  fun z => H.sweep (H.mark W z) (r.valves z)

def relay : Scan W p T :=
  fun z => (r.head z).toggle r.ne (k.b k.c).m
    (W.pick z.1 (latch (k.u k.a) (k.u k.c) (k.b k.c).m))

def strike (i) (z : W.Ray p i) : Strike (Tape B T (W.k i)) (tracks B T (W.k i)) where
  first := (r.head ⟨i,z⟩).parts
  second := (r.relay ⟨i,z⟩).parts
  origin := H.source W ⟨i,z⟩
  mul b := W.contact b i z

def play : Play (fun i => Tape B T (W.k i)) (fun i => tracks B T (W.k i)) (W.Ray p) P where
  N := block n
  r := ⟨k.toHammer,k.lane,r.ok.lanes⟩
  active := k.active
  S := r.strike

abbrev U := k.row r.duet

lemma port (j) :
    Port H w r.head (k.cable j) (k.b j).right (k.song j) (k.b j).m (k.u j) (r.U j) := by
  refine (r.bright j).port r.hall (r.ok.slate.u_pos j)
    _ _ (fun z => ?_) ((r.ok.present j).mark r.hall)
  have h : ∃ x, (k.b x).index = (k.b j).index := ⟨j,rfl⟩
  rw [valves,dite_eq_left h,r.ok.injective h.choose_spec]

lemma relay_port :
    Port H w r.relay (k.cable k.a) (k.b k.a).right
      ((k.b k.c).m • k.song k.a - k.song k.c) (k.b k.c).m
      (fuse (k.u k.a) (k.u k.c)) (r.U k.a - r.U k.c) := by
  apply Port.toggle r.ne
  · rw [← show (k.b k.a).m = 1 by rw [Badge.m,r.ok.relay.rel]; rfl]
    exact r.port k.a
  · rw [r.ok.relay.right]
    exact r.port k.c

lemma crisp_head (i) :
    Crisp (Y:=Head B T (W.k i)) (fun z => r.head ⟨i,z⟩) := by
  have t : Crisp (Y:=T → Valve (DrumVec B (W.k i))) (fun z => r.valves ⟨i,z⟩) := by
    refine Crisp.pi (Y:=fun _ : T => Valve (DrumVec B (W.k i))) ?_
    intro s
    unfold valves
    split
    · exact ((r.bright _).crisp i).comp Visor.valve
    · exact Crisp.const (X:=W.Ray p i) (Valve.id (DrumVec B (W.k i)))
  exact ((r.hall.crisp_mark i).pair t).comp (fun x => H.sweep x.1 x.2)

lemma uniform : Strike.Uniform r.strike where
  first i := (r.crisp_head i).comp Head.parts
  second i := (r.crisp_head i).comp (fun h => (h.toggle r.ne (k.b k.c).m
    (W.pick i (latch (k.u k.a) (k.u k.c) (k.b k.c).m))).parts)
  depth i z _ := by
    cases i with
    | none => exact Calm.const 0
    | some c => exact r.hall.calm_depth c.1 z

lemma fit {z : W.Ω p} (hz : z.2 ∈ k.active z.1) :
    r.play.r.Valid (r.strike z.1 z.2) where
  swap x y := by
    have t : Pipe.pair (k.cable k.a) (k.cable k.c) ((r.head z).get x) =
          Pipe.pair _ _ ((r.head z).get y) ↔
        Pipe.pair (k.cable k.a) (k.cable k.c) ((r.relay z).get x) =
          Pipe.pair _ _ ((r.relay z).get y) := (r.head z).toggle_swap r.ne _ _ x y
    simp only [Pipe.pair, Prod.mk.injEq] at t
    exact t
  same i := (r.head z).toggle_same r.ne _ _ i
  shift b := (patch p b).shift _
  temp i := r.hall.source_temp z i
  linear := r.ok.linear r.hall hz

lemma requests {x} (hx : 0 < x) (i z) : Requests (r.play.target x i z) := by
  unfold Play.target
  split
  · rename_i e
    refine ⟨r.play.r.good _ _,(r.fit (z:=⟨i,z⟩) e).tone_nonneg hx, ?_⟩
    have a : (r.head ⟨i,z⟩).Level := H.level_sweep _ _
    have b : (r.relay ⟨i,z⟩).Level := Head.toggle_level _ _ _ _ a
    unfold Press.tone
    split
    · exact b.shift _
    · exact a.shift _
  · exact ⟨Tone.good_zero, fun _ _ => le_rfl, fun _ _ _ => rfl⟩

lemma valid {D : Till W p T} {S : Shadow H W} (h : D.Valid S) :
    r.play.Valid (D.desk S) where
  active := k.measurable_active r.hall
  uniform := r.uniform
  rate := h.rate.mono fun _ e _ => e
  fit i z := r.fit (z:=⟨i,z⟩)
  base i z _ := funext (fun b => r.hall.base ⟨i,z⟩ _ b)
  mul _ _ _ := rfl

abbrev noise (j : Bool) : RayNoise W p (ReelIx n T) :=
  fun z => r.play.target (k.f.ray j) z.1 z.2

lemma noise_of {z : W.Ω p} (hz : z.2 ∈ k.active z.1) (j) :
    r.noise j z = r.play.r.tone (r.strike z.1 z.2) (k.f.ray j) :=
  ite_eq_left (show z.2 ∈ r.play.active z.1 from hz)

lemma mics : k.Mics H.panel w r.noise r.U where
  player j := by
    apply (r.port j).mic
    · filter_upwards [r.ok.active] with z hz x y ne
      rw [r.noise_of hz]
      exact (r.fit hz).hot j ne
    · filter_upwards [r.ok.active] with z hz x y e
      rw [r.noise_of hz]
      exact (r.fit hz).cold j e
  relay := by
    apply r.relay_port.mic
    · filter_upwards [r.ok.active] with z hz x y ne
      rw [r.noise_of hz]
      exact (r.fit hz).hot_relay ne
    · filter_upwards [r.ok.active] with z hz x y e
      rw [r.noise_of hz]
      exact (r.fit hz).cold_relay e

lemma bump_limit (j) :
    Tendsto (fun z => r.play.r.bump (r.play.S z.1 z.2) j) w.f
      (𝓝 ((k.slate L w).bump j)) :=
  tendsto_const_nhds.sub ((r.ok.present j).depth_limit r.hall k.f (k.f.z (k.hit j)))

lemma cost_limit [Fintype P] :
    Tendsto (fun z => r.play.cost z.1 z.2) w.f (𝓝 (k.slate L w).twice) := by
  have e : (Fintype.card (Sq n) : ℝ) = r.play.N := by simp [Sq,play,block]
  unfold Play.cost Press.twice
  rw [Slate.twice,e]
  exact (tendsto_const_nhds.mul
    (tendsto_finsetSum _ (fun j _ => ((r.bump_limit j).pow 2).div_const _))).add
      tendsto_const_nhds

end Recital
end Ticket

variable [Fintype T] [Fintype P] {S : Shadow H W} {D : Till W p T}

/-- Choose responses to the recital; microphones give an award;
the wager hits. -/
lemma Ticket.Recital.hits (r : k.Recital S.leak w) {v} (b : k.Backs S.leak w v)
    (s : S.Valid) (d : D.Valid S) :
    (D.desk S).Hits w v := by
  have h := r.valid d
  choose! R c rated mon using fun (x : ℝ) (hx : 0 < x) =>
    d.respond hx _ (h.soft hx) (r.requests hx)
  have answers : r.play.Answers (D.desk S) R :=
    fun x hx => ⟨c x hx,rated x hx⟩
  have tri (j) : SoftTriangle w.f (r.noise j) :=
    .of_forall fun z => tone_triangle (r.requests (k.f.ray_pos j) z.1 z.2).good
  obtain ⟨_,good,pay⟩ := k.award r.ok b r.mics (r.proper.rows r.ok)
    (r.proper.paid r.ok r.hall s) tri (R:=fun j => w.eval (R (k.f.ray j)))
    (fun j => mon _ (k.f.ray_pos j) w)
  exact h.hits good answers w r.ok.active r.cost_limit
    (fun j => tendsto_const_nhds.smul ((c _ (k.f.ray_pos j)).tendsto w))
    (s.back w k.f) pay

theorem ticketLaw : TicketLaw := by
  intro K _ _ _ n B _ T _ H W S p D hm s u hs _ d w v hv
  rcases hv with e|⟨P,_,k,h,b⟩
  · exact d.good.off w e
  · obtain ⟨r⟩ := h.can_play s hm u
    exact r.hits b hs d

end OAI.NumberTheory.Langlands.BlochKato.SW
