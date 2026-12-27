module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanSES

/-!
# Local leaf criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

variable {d g : Form} {σ : State T s}

def State.off (σ : State T s) (x : ℝ) : Prop :=
  match σ with
  | .vac => True
  | .pos hx => x ≠ hx.axis
  | .neg ha => x ≠ ha.axis
  | .ba hi ha => x ≠ hi.axis ∧ x ≠ ha.axis
  | .al ha hx => x ≠ ha.axis ∧ x ≠ hx.axis
  | .tri hi ha hx => x ≠ hi.axis ∧ x ≠ ha.axis ∧ x ≠ hx.axis

lemma Song.bias_off (Y : Song C T v) {x : ↥s} (h : σ.off x) :
    (Y.bias σ).pole x = 0 := by
  cases σ <;> simp only [State.off] at h <;>
    simp [bias, extra_eq, Subtype.ext_iff, h]

lemma Perf.axes_off (X : Perf C T v u) {x : ↥s} (h : σ.off x) (j) :
    x ∉ (X.word σ j).axes := by
  cases σ <;> simp only [State.off] at h <;>
    simp [word_vac,word_pos,word_neg,word_ba,word_al,word_tri,
      mark, Subtype.ext_iff, eq_comm (b := x.val), h]

def Theme.tilt (T : Theme) (x : ℝ) := if x ∈ T.A then -T.b else T.b

lemma Theme.yield (T : Theme) (p) : mass (T.stop p) = T.b := by
  change (T.stop p).width = T.b
  simp [stop]

lemma Theme.width_ground (T : Theme) (x : ↥s) :
    (T.ground v s).width x = Ctrl.const v (T.tilt x) := by
  rw [ground,Twist.width_rectangle]
  ext i
  change (if x.val ∈ T.A then T.dark else T.light).width = T.tilt x
  rw [tilt]
  split <;> simp [dark,light]

lemma Perf.width_pitch (X : Perf C T v u) {x : ↥s} (h : σ.off x) (d) :
    (X.pitch σ d).twist.width x =
      X.S.sc (.const v (T.tilt x + (d.restrict (enter s)).width x)) := by
  have a : (X.song.bias σ).width x = 0 := by
    rw [Twist.width_def,X.song.bias_off h,X.song.bias_seam]
    simp
  change (X.S.tau C.R s (X.song.pitch σ d)).width x = _
  rw [Scale.width_tau,Song.pitch_eq,Twist.width_add,Twist.width_add,
    Pi.add_apply,Pi.add_apply,a,add_zero,Theme.width_ground,level_def,Twist.width_const,← map_add]

lemma Perf.seam_pitch (X : Perf C T v u) (σ : State T s) (d) (x y) :
    (X.pitch σ d).twist.seam x y = X.S.sc (.const v (d.seam x y)) := by
  change (X.S.tau C.R s (X.song.pitch σ d)).seam x y = _
  simp [Song.pitch_eq,Theme.ground_seam,Song.bias_seam, level_seam]

/-- Local twist absent. -/
structure Mute (d : Form) (x : ℝ) : Prop where
  pole : d.pole x = 0
  seam (y : ℝ) : d.seam x y = 0

namespace Mute

lemma zero : Mute 0 x := ⟨rfl,fun _ => rfl⟩

lemma add (h : Mute d x) (k : Mute g x) : Mute (d + g) x := by
  constructor <;> simp [h.pole,h.seam,k.pole,k.seam]

lemma neg (h : Mute d x) : Mute (-d) x := by
  constructor <;> simp [h.pole,h.seam]

lemma cut (T : Theme) (h : x ≠ e.1) (k : x ≠ e.2) :
    Mute (T.scene.cut e) x := by
  by_cases l : Live T.all e
  · rw [Theme.cut_live l]
    constructor <;> simp [SeamTuple.pair_apply,h,k]
  · rw [Theme.cut_dead l]
    exact zero

lemma raise (T : Theme) (h : x ∉ s) : Mute (T.raise s) x := by
  constructor <;> simp [Theme.raise_pole,h,Theme.raise_seam]

lemma unary (h : x ≠ y) (p) : Mute (Twist.unary y p) x := by
  constructor <;> simp [h]

end Mute

/-- Local criterion: x isolated except a possible seam to y; critical width. -/
structure Leaf (σ : State T s) (d : Form) (x y : ℝ) : Prop where
  off : σ.off x
  xmem : x ∈ s
  ymem : y ∈ s
  sparse (z : ℝ) : z ≠ y → d.seam x z = 0
  balance : mass (d.pole x) + mass (d.seam x y) + T.tilt x = 0

namespace Leaf

lemma add (h : Leaf σ d x y) (m : Mute g x) : Leaf σ (d + g) x y :=
  ⟨h.off,h.xmem,h.ymem,fun z k => by simp [m.seam,h.sparse z k],
    by simpa [m.pole,m.seam] using h.balance⟩

lemma add_left (h : Leaf σ d x y) (m : Mute g x) : Leaf σ (g + d) x y := by
  rw [add_comm]; exact h.add m

lemma pin (off : σ.off x) (hx : x ∈ s) (xa : x ∈ T.A) (p) :
    Leaf σ (T.pin x p) x x := by
  refine ⟨off,hx,hx,fun _ _ => rfl,?_⟩
  simp only [Theme.coe_pin,Twist.pole_unary_eq,Theme.yield,Theme.tilt,ite_eq_left xa]
  simp

variable (X : Perf C T v u) (h : Leaf σ d x y)

lemma width : (X.pitch σ d).twist.width ⟨x,h.xmem⟩ = 0 := by
  rw [X.width_pitch h.off,Twist.width_def,SeamTuple.offset]
  rw [finsum_eq_single _ ⟨y,h.ymem⟩]
  · change X.S.sc (.const v (T.tilt x + (mass (d.pole x) + mass (d.seam x y)))) = _
    rw [add_comm,h.balance,map_zero,map_zero]
  · intro z ne
    change mass (d.seam x z) = _
    rw [h.sparse _ (fun e => ne (Subtype.ext e)),map_zero]

lemma margin (j) :
    (X.word σ j).margin C.model.cost ⟨x,h.xmem⟩ = 0 :=
  WW.margin_of_notMem _ _ _ (X.axes_off h.off j)

lemma seam (z : ↥s) (n : z.val = y → d.seam x y ∈ nulls Seam) :
    (X.pitch σ d).twist.seam ⟨x,h.xmem⟩ z ∈ nulls _ := by
  rw [Perf.seam_pitch]
  have a : d.seam x z ∈ nulls Seam := by
    by_cases e : z.val = y
    · rw [e]; exact n e
    · rw [h.sparse _ e]
      exact (nulls _).zero_mem
  exact fun j => smul_mem_nulls _ a

end Leaf

namespace Mute
variable (T : Theme)

lemma div {K : Finset ℝ} (h : x ∉ K) (ne : x ≠ y) :
    Mute (T.scene.div K y) x := by
  induction K using Finset.induction with
  | empty =>
    rw [Scene.div_empty]
    exact zero
  | insert _ _ hx ih =>
    rw [Finset.mem_insert,not_or] at h
    rw [Scene.div_insert _ hx]
    exact (cut T h.1 ne).add (ih h.2)

lemma prev {K : Finset ℝ} (h : x ∉ K) (hy : y ∈ K) :
    Mute (T.scene.prev K y) x :=
  div T (fun k => h (Finset.mem_filter.mp k).1) (by rintro rfl; contradiction)

lemma prev_lt (K : Finset ℝ) (lt : y < x) :
    Mute (T.scene.prev K y) x :=
  div T (fun k => lt.not_gt (Finset.mem_filter.mp k).2) lt.ne'

end Mute

variable {K : Finset ℝ}

lemma Theme.div_peel (T : Theme) (hx : x ∈ K) (l : Live T.all (x,y)) :
    (T.scene.div K y : Form) =
      Twist.pair x y (T.clock (x,y)).seam + (T.scene.div (K.erase x) y : Form) := by
  nth_rw 1 [← Finset.insert_erase hx]
  rw [Scene.div_insert _ (Finset.notMem_erase _ _), ← Theme.cut_live l]
  rfl

lemma Theme.mass_clock (T : Theme) (x y) :
    mass (T.clock (x,y)).seam = (T.W x y).mass :=
  T.clock_mass _

lemma Leaf.div_neg (xk : x ∈ K) (xa : x ∉ T.A) (l : Live T.all (x,y))
    (m : (T.W x y).mass = T.b) (off : σ.off x) (hx : x ∈ s) (hy : y ∈ s) :
    Leaf σ (-(T.scene.div K y : Form)) x y := by
  have ne : x ≠ y := l.lt.ne
  rw [T.div_peel xk l , neg_add]
  refine Leaf.add ?_ (Mute.div T (Finset.notMem_erase _ _) ne).neg
  refine ⟨off,hx,hy,fun z n => ?_,?_⟩
  · simp [SeamTuple.pair_apply,ne,n]
  · simp [ne,Theme.mass_clock,m,Theme.tilt,xa]

lemma Leaf.div_pos (xk : x ∈ K) (xa : x ∈ T.A) (l : Live T.all (x,y))
    (m : (T.W x y).mass = T.b) (off : σ.off x) (hx : x ∈ s) (hy : y ∈ s) :
    Leaf σ ((T.scene.div K y : Form)) x y := by
  have ne : x ≠ y := l.lt.ne
  rw [T.div_peel xk l]
  refine Leaf.add ?_ (Mute.div T (Finset.notMem_erase _ _) ne)
  refine ⟨off,hx,hy,fun z n => ?_,?_⟩
  · simp [SeamTuple.pair_apply,ne,n]
  · simp [ne,Theme.mass_clock,m,Theme.tilt,xa]

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
