module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Vertical

/-!
# Playback at a dot

Posting fees, axis requests and band requests with resulting local
values computed by playback.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

def axisBeam (i : Bool) : Beam := if i then .v else .h

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A}

def deskBeam (g : Layout d.input R A) (a : A) := axisBeam (bit (g.axis a).side)

namespace Manifest
variable (M L)
variable (p)

def playback (w : W.Dot p) (t : Tag g) (b : Beam) :=
  w.eval (W.atBeam (M.track L t) b)

def node (w : W.Dot p) (a : A) :=
  M.playback L p w (.inr (a,p)) (deskBeam g a)

def sensor (w : W.Dot p) (r : R) (j : ℤ) :=
  M.playback L p w (.inl r) (.leg j)

variable {M L p}

lemma earn_single {b : Receivable g} {f : Verse W p}
    (h : Window c) (hx : 0 < g.s.X) (z : b.1 = 0)
    (calm : ∀ j, Calm (f j)) (tight : H.Tight (M.current L b))
    {a} (mem : a ∈ H.patches)
    (off : ∀ u, u ≠ a → ∀ i x, M.current L b u i x = 0)
    (int : ∀ i, (logPrime p * g.s.L)⁻¹ * (∫ z, sing g c f i z ∂W.leg p i) =
      ∫ x, M.current L b a i x ∂W.μ a i) :
    M.Earns L c b f := by
  have s := h.calm hx calm
  refine ⟨calm,s,tight,?_⟩
  rw [z,mul_zero,sub_zero]
  refine tendsto_nhds_unique (s.leg.const_mul _) (tight.value.congr fun i => ?_)
  rw [int]
  exact H.total_single mem (fun u ne => funext (off u ne i))

lemma axis_point (t : W.Air (Box n)) (b i) (z : W.Ray p i) :
    W.atBeam t (axisBeam b) i z = t (.axis b p) i (W.retain b i z) := by
  cases b <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma seek_point (c : Clip R A) (r k u a i z) :
    M.current L (Bill.seek g p c r k u) a i z =
      if jump g p c k (a.y z) ∈ c.region then
        u / g.s.L * tr (M.track L (.inl r) a i z) else 0 := by
  simp [Bill.seek,current_band,loc,pitch_coord,jump,Set.indicator]
  split
  · rfl
  · simp

namespace Valid
variable (v : M.Valid) (l : L.Nice)
include v l

lemma at_calm (p : B.C.split) (t b) :
    Calm (W.atBeam (p:=p.val) (M.track L t) b) :=
  W.calm_beam _ (v.track l t).calm _

lemma playback_lim (w : W.Dot p) (t b) :
    Tendsto (fun z => W.atBeam (M.track L t) b z.1 z.2)
      w.f (𝓝 (M.playback L p w t b)) :=
  (v.at_calm l ..).tendsto w

lemma applies_plant (h : Window c) (hp : p ∈ g.primes) (a : A) (u : ℝ) :
    M.Applies L p c (Bill.plant p c a u) (fun _ w => u * tr (M.node L p w a)) := by
  let b := bit (g.axis a).side
  let x := Patch.axis b p
  let t : Tag g := .inr (a,p)
  have trk := (v.track l t).comp continuous_tr tr_zero
  let F := fun i z => u * tr (M.track L t x i z)
  have calm : Calm F := (trk.mul_left u).calm x
  have sc := v.layout.scale
  refine ⟨fun _ i z => F i (W.retain b i z), ?_, fun j w => ?_⟩
  · rw [Bill.plant]
    apply earn_single h sc.X_pos rfl
      (fun _ => calm.pull (W.measurable_retain _ _)) (a:=x)
    · rw [current_axis]
      exact trk.mul_left _
    · rw [show x = Patch.axis b p from rfl, H.axis_mem,v.primes,shown_mem]
      exact hp
    · intro y ne i z
      simp only [current_axis,v.track_axis l ne,tr_zero,mul_zero]
    · intro i
      rw [current_axis,h.open_side sc b calm,← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      have := logPrime_pos p
      have := sc.L_pos
      exact .of_forall fun z => by dsimp only [F,t]; field_simp
  · refine (((continuous_tr.tendsto _).comp
      (v.playback_lim l w t (axisBeam b))).const_mul u).congr fun z => ?_
    exact congrArg (fun d => u * tr d) (axis_point (p:=p) ..)

lemma seek_tight (h : Window c) (r k u) :
    H.Tight (M.current L (Bill.seek g p c r k u)) := by
  let s := fun a i => {z : W.X a i | jump g p c k (a.y z) ∈ c.region}
  refine ((((v.track l (.inl r)).comp continuous_tr tr_zero).mul_left (u / g.s.L)).indicator
    (s:=s) (fun a _ => ((continuous_jump ..).measurable.comp a.measurable_y) h.measurable)).congr
    (fun a i z => (seek_point ..).symm)

set_option backward.isDefEq.respectTransparency.types false in
omit v in
lemma seek_gate (r k u i z) :
    M.current L (Bill.seek g p c r k u) .rel i z =
      if z ∈ gate g W p c k i then
        u / g.s.L * tr (M.track L (.inl r) .rel i z) else 0 := by
  rw [seek_point]
  by_cases m : Patch.rel.Mask z
  · simp [gate,m]
  · simp [track_mask l m]

lemma applies_bright (p : B.C.split) (h : Window c) (r k)
    {X : B.C.base.G → Box n} {u} (hx : Bright X u) :
    M.Applies L p c (Bill.seek g p c r k u)
      (fun j w => tr (X (W.spindle w) * M.sensor L p w r (j+k))) := by
  let G := fun i (z : W.X .rel i × W.Stage p i) =>
    tr (X (W.hem i z.2) * M.track L (.inl r) .rel i z.1)
  have calm : Calm G :=
    (((((W.hem_calm p).comp hx.continuous).pull (fun _ => measurable_snd)).comp₂
      (((v.track l (.inl r)).calm _).pull (fun _ => measurable_fst)) continuous_mul).comp
      continuous_tr)
  let f : Verse W p := fun j i z => G i (W.pull (.leg (j+k)) i z,z.2)
  have sc := v.layout.scale
  refine ⟨f, ?_, fun j w => ?_⟩
  · refine earn_single h sc.X_pos rfl
      (fun _ => calm.pull (fun i =>
        (W.measurable_pull _ i).prodMk measurable_snd))
      (v.seek_tight l h ..) H.rel_mem ?_ ?_
    · intro a ne i z
      simp [seek_point,v.track_band l ne]
    intro i
    rw [h.open_gate sc.X_pos f k true calm (by intros; rfl), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only [G]
    rw [seek_gate l]
    split
    · rename_i hz
      rw [Set.indicator_of_mem hz,hx.avg]
      have := logPrime_pos p
      have := sc.L_pos
      field_simp
    · rename_i hz
      rw [Set.indicator_of_notMem hz,mul_zero]
  · exact (continuous_tr.tendsto _).comp
      (((hx.continuous.tendsto _).comp (W.spindle_lim w)).mul
        (v.playback_lim l w (.inl r) (.leg (j+k))))

lemma applies_seek (p : B.C.split) (h : Window c) (r k u) :
    M.Applies L p c (Bill.seek g p c r k u)
      (fun j w => u * tr (M.sensor L p w r (j+k))) := by
  simpa only [smul_mul_assoc,one_mul,tr_smul] using v.applies_bright l p h r k (Bright.const u)

end Valid
end Manifest

end OAI.NumberTheory.Langlands.BlochKato.SW
