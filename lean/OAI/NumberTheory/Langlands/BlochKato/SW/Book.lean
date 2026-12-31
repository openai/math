module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Playback

/-!
# Booking

A live move can book rails on any requested shifted bands, and
poles on axes. Temperature is valid even in the limit at a
discontinuity of the bin index: keep the eventually constant seat.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p}

abbrev Badge.temp (b : Badge H) := b.seat.temp H.gear b.y

variable (p) (w)

structure Rail (b : Badge H) (i : Bool) (j : ℤ) (S : ℝ) : Prop where
  present : b.Present w
  low : b.seat.low = i
  beam : b.beam = .leg j
  pitch : Real.exp (if i then -b.y else b.y) = S

structure Pole (b : Badge H) (i : Bool) : Prop where
  present : b.Present w
  low : b.seat.low = i
  beam : b.beam = axisBeam i
variable {p w} {b : Badge H} {i : Bool} {j : ℤ} {S : ℝ}
  {f : Fork} {x : ℝ}

lemma axis_patch (p : Nat.Primes) (i : Bool) : patch p (axisBeam i) = .axis i p := by
  cases i <;> rfl

namespace Pole
variable (h : Pole p w b i)
include h

lemma patch : b.seat.patch = .axis i p := by rw [← h.present.atPatch,h.beam,axis_patch]

lemma m : b.m = H.gear.den p := by rw [Badge.m,h.patch]; rfl

lemma factor (hx : 0 < x) :
    b.factor f x = if f.low = i then x else 1 :=
  b.factor_axis f h.patch (h.present.axis_zero h.patch) hx

end Pole
namespace Rail
variable (h : Rail p w b i j S)
include h

lemma patch : b.seat.patch = .rel := by rw [← h.present.atPatch,h.beam]

lemma m : b.m = 1 := by rw [Badge.m,h.patch]; rfl

lemma pos : 0 < S := h.pitch ▸ Real.exp_pos _

lemma factor (hx : 0 < x) :
    b.factor f x = if f.low = i then min x S else min 1 (x*S) := by
  simpa only [h.low,h.pitch] using b.factor_rel f h.patch hx

lemma tandem {c : Badge H} (u : Pole p w c i)
    (e : f.low = i) (r : f.y < S) : Tandem p f b c where
  right := by simp [Badge.right,Seat.right,h.low,u.low]
  rel := h.patch
  axis := by rw [e,u.patch]
  room := by rwa [e,h.pitch]

end Rail
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A} {j : ℤ} {w : W.Dot p}

lemma bit_swap (s : Side) : bit s.swap = !bit s := by cases s <;> rfl

def Wave.note {q : Nat.Primes} (W : Wave B) (w : W.Dot q) (j : ℤ) :=
  w.eval (W.pitch (.leg j))

def baseX (g : Layout d.input R A) (p : B.C.split) (c : Clip R A)
    (w : W.Dot p) (j : ℤ) :=
  coord g.s c.move.side (W.note w j)

lemma Wave.note_lim {q : Nat.Primes} (W : Wave B) (w : W.Dot q) (j : ℤ) :
    Tendsto (fun z => W.pitch (.leg j) z.1 z.2) w.f (𝓝 (W.note w j)) :=
  (W.calm_pitch q _).tendsto w

lemma Wave.note_add (W : Wave B) (p : B.C.split) (w : W.Dot p) (j k : ℤ) :
    W.note w (j+k) = W.note w j + k * logPrime p :=
  tendsto_nhds_unique (W.note_lim _ _) (((W.note_lim w j).add_const _).congr
    fun _ => (W.pitch_add (p:=p) ..).symm)

namespace Manifest.Valid
variable (v : M.Valid) (l : L.Nice)
include v l

lemma playback_eq {b : Badge H} (present : b.Present w) :
    M.playback L p w (M.tag b.index) b.beam = b.d L w :=
  tendsto_nhds_unique (v.playback_lim l ..)
    ((b.d_lim l w).congr' (present.life.mono fun _ hz => (v.track_eq l rfl hz).symm))

lemma book_axis (hp : p ∈ g.primes) (w : W.Dot p) (a : A)
    {e} (side : (g.axis a).side = e) :
    ∃ b : Badge H, Pole p w b (bit e) ∧ b.temp = (g.axis a).temp p ∧
      M.node L p w a = b.d L w ∧ M.tag b.index = .inr (a,p) := by
  subst e
  obtain ⟨s,t⟩ := (v.assign a hp).exists
  let b : Badge H := ⟨s,deskBeam g a,0⟩
  have e := v.axis t
  obtain ⟨low,arc⟩ := (v.hall.seat s).axis e.patch
  have pitch (z : W.Ω p) : W.pitch b.beam z.1 z.2 = 0 := by
    change W.pitch (axisBeam _) _ _ = 0
    cases bit (g.axis a).side <;> rfl
  have present : b.Present w := by
    refine ⟨.of_forall fun z => ?_, tendsto_const_nhds.congr (fun z => (pitch z).symm)⟩
    refine ⟨(axis_patch ..).trans e.patch.symm, ?_, ?_⟩
    · change W.pitch _ _ _ ∈ _
      rw [pitch]; exact arc
    · unfold b deskBeam
      cases bit (g.axis a).side <;> trivial
  refine ⟨b,⟨present,low,rfl⟩,e.temp,?_,t⟩
  rw [← v.playback_eq l (p:=p) present,show M.tag b.index = _ from t]; rfl

lemma book (active : Live g c p j w)
    {r e m} (side : (g.band r).side = e)
    (k : ℤ) (F : ℝ → ℝ)
    (eq : ∀ x, e.pitch (F x) = c.move.side.pitch x + k * g.q p)
    (req : ∀ x ∈ c.region, g.Req r m (F x)) :
    ∃ b : Badge H,
      Rail p w b (bit e) (j+k) (g.s.S (F (baseX g p c w j))) ∧
      g.Valid r m (F (baseX g p c w j)) b.temp ∧
      M.sensor L p w r (j+k) = b.d L w ∧ M.tag b.index = .inl r := by
  have reach (y) :
      loc g r (y + k * logPrime p) = F (coord g.s c.move.side y) := by
    have : Function.Injective e.pitch := Function.LeftInverse.injective (pitch_pitch e)
    apply this
    rw [loc,side,pitch_coord,eq,pitch_coord,add_div,mul_div_assoc]; rfl
  let y := fun z : W.Ω p => W.pitch (.leg (j+k)) z.1 z.2
  have reqs : ∀ᶠ z in w.f, g.Req r m (loc g r (y z)) := by
    filter_upwards [active] with z hz
    unfold y
    rw [W.pitch_add (p:=p),reach]
    exact req _ hz.2
  have covers : ∀ᶠ z in w.f, ∃ s, M.tag s = .inl r ∧ y z ∈ (H.seat s).arc :=
    reqs.mono fun _ bz => (v.cover bz.1).exists
  obtain ⟨s,o⟩ := frequently_exists.mp covers.frequently
  have hit := Ultrafilter.frequently_iff_eventually.mp o
  have t := hit.exists.choose_spec.1
  have a := v.band t
  let b : Badge H := ⟨s,.leg (j+k),W.note w (j+k)⟩
  have present : b.Present w := by
    refine ⟨?_, W.note_lim ..⟩
    filter_upwards [active,hit] with z hz bz
    exact ⟨a.patch.symm,bz.2,(W.mask_add (p:=p) ..).mpr hz.1⟩
  rw [baseX,← reach, ← W.note_add p]
  refine ⟨b,⟨present,a.low.trans (congrArg bit side),rfl,?_⟩, ?_, ?_,t⟩
  · rw [loc,S_coord v.layout.scale.X_pos,side]
    cases e <;> rfl
  · exact a.valid m (mem_closure_of_tendsto present.pitch
      ((reqs.and hit).mono fun _ hz => ⟨hz.2.2,hz.1⟩))
  · rw [← v.playback_eq l (p:=p) present,show M.tag b.index = _ from t]; rfl

end Manifest.Valid

end OAI.NumberTheory.Langlands.BlochKato.SW
