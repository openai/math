module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Setlist
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Radio.Frequency

/-! Lab-to-disk adapter. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

private lemma via_pow_range {R X Y : Type} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X ≃ₗ[R] Y) {z : Module.End R X} {w : Module.End R Y}
    (h : ∀ x, f (z x) = w (f x)) {n : ℕ} {x}
    (j : f x ∈ LinearMap.range (w^n)) : x ∈ LinearMap.range (z^n) := by
  obtain ⟨y,e⟩ := j
  obtain ⟨y,rfl⟩ := f.surjective y
  refine ⟨y,f.injective (Eq.trans ?_ e)⟩
  rw [Module.End.pow_apply, Module.End.pow_apply]
  exact Function.Semiconj.iterate_right h n y

open Studio Local CMP

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
open BKF Lab Gauge

namespace Bench

variable {Q : Bench A p I} {ok : Holes → Holes → Prop}
  {k : Kit p I}

open Filter
namespace Setlist

variable {g : Q.Cool ok} {G : Pilot A.E.R k Q.J}
  {d : Panel p} {s : Setlist g G} {a : G.Iris}

structure ShowtimeProof (d : Panel p) (s : Setlist g G) (a : G.Iris) : Prop
    extends s.Active d, s.Matches d where
  reads : Pilot.Reads d a

namespace ShowtimeProof
variable (b : ShowtimeProof d s a)
include b


lemma entry (e) {y} (hy : y ∈ (s.showtime a).near.edge e) :
    y ∈ LinearMap.range (Q.entry g.near e) :=
  (b.enter e y).mpr (b.reads.crossed e hy)

lemma hosts : Hosts g (s.showtime a).near where
  crosses e n y hy h := by
    obtain ⟨x,rfl⟩ := b.entry e hy
    exact ⟨x,b.reflect e n x h,rfl⟩
  root e z hz := by
    have j := b.reads.valid e (s.sing _ z) hz (s.sing e.y 0) (by simp)
    change s.play e _ ∈ a.O e
    rw [← b.diff,map_zero,zero_sub,map_neg] at j
    exact neg_mem_iff.mp j
  leaf e z hz := by
    have j := b.reads.valid e (s.sing _ 0) (by simp) (s.sing _ z) hz
    rw [← b.diff,map_zero,sub_zero] at j
    exact j

lemma strict (t : k.Tate) : (s.showtime a).Strict where
  vertex x y hy := (b.restore x y).mpr (b.reads.tate_vertex t x hy)
  edge e y hy := (b.span e y).mpr (b.reads.tate_edge t e hy)

omit b in
def waves (b : ShowtimeProof d s a) (P : Q.Principal) (r : ∀ v, Q.Antenna v) :
    (station P g r s.voice).Waves where
  l := d.bass k.w
  h := d.treble k.w
  z' := s.back
  σ := s.σ
  high_ok := b.high_ok
  low_ok := b.low_ok

variable {P : Q.Principal} {h : ℝ} {r : ∀ v, Q.Antenna v}
  (hr : r g.near = (s.showtime a).near)
include hr


lemma harmonic (c : P.Complete g h) :
    (station P g r s.voice).Harmonic (b.waves P r) where
  toWired := c.wired (hr.symm ▸ b.hosts) _
  x := b.vertex
  y := b.edge
  c := b.tip
  dual := b.dual
  dual_left e z := by
    rw [Principal.Complete.leg_eq]; exact b.left e z
  dual_right e z := by
    rw [Principal.Complete.leg_eq]; exact b.right e z
  comm_σ := b.comm_σ
  comm_r := b.comm_r
  comm_π := b.comm_π
  comm_t := b.comm_t
  comm_z := b.comm_z
  gain := b.gain
  speed := b.speed
  shut i := by
    change (Q.staffGauge g.near _).Shut ((r g.near).vertex i)
    rw [hr]
    intro x hx
    apply b.reads.shut
    intro k
    obtain ⟨y,hy,j⟩ := hx k
    exact ⟨_,hy,by rw [← map_sub]; exact ((b.gauge i).ball _).mpr j⟩
  low_mem i z := by
    change low p (s.voice.x i) (d.bass k.w) z ∈ (r g.near).vertex i
    rw [hr]
    change (s.sing i).toLinearMap _ ∈ a.N i
    rw [low_comm _ _ (b.x i)]
    exact b.reads.low i _
  crossed e y hy := by
    rw [Principal.Complete.leg_eq]
    change y ∈ (r g.near).edge _ at hy
    rw [hr] at hy
    obtain ⟨x,rfl⟩ := b.entry e hy
    change g.project _ _ _ ∈ _
    rw [g.project_entry]
    obtain ⟨z,hz⟩ := (g.beta_bij g.near e).2 ((g.atC e).shear p Q.cold g.near.u x)
    rw [← hz]
    exact ⟨_,rfl⟩

omit b hr in
abbrev backSong (s : Setlist g G) (a : G.Iris) (t : G.T) (n) (i) :=
  (s.sing i).symm (a.u i t n)

lemma notes :
    (station P g r s.voice).Notes (b.waves P r)
      (fun t e => (s.showtime a).period e t)
      (backSong s a) where
  period t e := by
    change (s.showtime a).period e t ∈ (r g.near).edge e
    rw [hr]
    change s.play e _ ∈ a.O e
    rw [play_period]
    exact b.reads.obs e t
  growth t i k := by
    filter_upwards [b.reads.growth i t k] with n j
    refine ⟨via_pow_range (s.sing i) (b.x i) ?_,((b.gauge i).ball _).mp ?_⟩
    · simpa [backSong] using b.reads.deep i t n
    · simpa [backSong] using j
  jets t e n := by
    obtain ⟨k,tk⟩ := (b.edge e).pow_deep n
    filter_upwards [b.reads.jets e t k] with m j
    let y := g.sendY g.near e (backSong s a t m _) -
      Q.sendX g.near e (backSong s a t m _) - (s.showtime a).period e t
    have hy : y ∈ LinearMap.range (s.voice.y e ^ k) := by
      apply via_pow_range _ (b.y e)
      unfold y
      rw [map_sub,b.diff,play_period]
      simpa [backSong] using j
    obtain ⟨z,hz⟩ := hy
    change y ∈ _
    rw [← hz]
    exact tk z

  nominal t m i := by
    change backSong s a t m i - backSong s a t 0 i ∈ (r g.near).vertex i
    rw [hr]
    change s.sing i _ ∈ a.N i
    simpa [backSong] using b.reads.nominal i t m
  separate t t' j := by
    refine b.reads.separate t t' fun i => ?_
    have w : backSong s a t 0 i - backSong s a t' 0 i ∈ (r g.near).vertex i := j i
    rw [hr] at w
    change s.sing i _ ∈ a.N i at w
    simpa [backSong] using w
  horizontal x j := by
    choose y z hj using j
    have t := b.reads.horizontal (fun i => s.sing i (x i))
      (fun e => s.play e (y e)) (fun e => s.play e (z e)) (by
        intro e
        have w : g.sendY g.near e (x _) - Q.sendX g.near e (x _) +
            (low p (s.voice.y e) (d.bass k.w) (y e) +
              low p (s.back e) (d.bass k.w) (z e)) ∈ (r g.near).edge e := hj e
        rw [hr] at w
        change (s.play e).toLinearMap _ ∈ a.O e at w
        rw [map_add,map_add,low_comm _ _ (b.y e),low_comm _ _ (b.z e)] at w
        rw [← b.diff]
        exact w)
    obtain ⟨t,ht⟩ := t
    refine ⟨t,fun i => ?_⟩
    change x i - backSong s a t 0 i ∈ (r g.near).vertex i
    rw [hr]
    change s.sing i _ ∈ a.N i
    simpa [backSong] using ht i

omit hr in
lemma works : (s.showtime a).Works where
  host := b.hosts
  unread i t ht := by
    change s.sing i _ ∈ a.N i
    obtain ⟨x,hx⟩ := (b.restore i t).mp ht
    rw [← hx]
    exact b.reads.vertex i x
  unveils e := by
    have v : LinearMap.range (G.r0 d e) ⊔ LinearMap.range (G.t0 d e) ≤ a.O e := by
      apply sup_le
      · rintro _ ⟨x,rfl⟩; exact b.reads.root e x
      · rintro _ ⟨x,rfl⟩; exact b.reads.leaf e x
    exact fun t ht => v ((b.span e t).mp ht)
  solution c f :=
    (b.harmonic (s.showtime a).here c).works (b.notes (s.showtime a).here) f

end ShowtimeProof
end Setlist
end Bench

public theorem showtime : Showtime :=
  fun w y r =>
    let b := Bench.Setlist.ShowtimeProof.mk w y r
    ⟨b.works,b.strict⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
