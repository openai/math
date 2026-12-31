module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Brace

/-!
# Positive conditions to certify apartment support

Given X, split literally into three vertical bands. Require the
central piece to have specified apartment support via countably
many raw reading conditions. Repeat at increasing bands.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}

section

def frame (C : Cell Plane) : Frame C := (frame_exists C).some

/-- Countable wall checks, rational steps from anticipated vertical price. -/
def Walls (w : World D) (a : Apt N) (C : Cell Plane) (t b : ℝ) (Y : Raw p Ls) : Prop :=
  ∀ f ∈ (frame C).walls, ∀ q : ℚ, 0 ≤ q →
    D.rawData.Secured w a Y (vert t b + (q : ℝ) • f)

/-- Three literal pieces at vertical radius `radius n`. -/
structure Three (w : World D) (t b : ℝ) (n : ℕ) (X Y Z : Raw p Ls) : Prop where
  low : Low w t b (-radius n) Y
  rest : High w t b (-radius n) (X-Y)
  center : Low w t b (radius n) Z
  tail : High w t b (radius n) (X-Y-Z)

def Panel (w : World D) (a : Apt N) (C : Cell Plane) (t b : ℝ) (X : Raw p Ls) (n : ℕ) : Prop :=
  ∃ Y Z, Three w t b n X Y Z ∧ Walls w a C t b Z

structure Display (w : World D) (a : Apt N) (C : Cell Plane) (t b : ℝ) (X : Raw p Ls) : Prop where
  val : w.Val t X b
  panels : ∀ n, Panel w a C t b X n

variable {n : ℕ}
variable [Engine] [Nontrivial N] [Good M]

lemma walls_iff (hk : w.Compact Y) (hy : w.Val t Y b) :
    Walls w a C t b Y ↔ (M.cuts w t a).On C (M.val w t Y) := by
  let F := frame C
  rw [Good.on_val hk t a C F.walls F.normal F.region_eq F.gap]
  refine forall₂_congr fun f hf => ?_
  rw [(hy.secured a).ray_iff hy.1]
  refine ⟨fun h r hr => ?_,fun h q hq => h q (by exact_mod_cast hq)⟩
  let S := {r : ℝ | D.rawData.Secured w a Y (vert t b + r • f)}
  have hc : IsClosed S :=
    (BaseLaw.isClosed_secured hy.1 a).preimage (by fun_prop)
  by_contra hr'
  obtain ⟨ε,hε,k⟩ := Metric.mem_nhds_iff.mp
    (hc.isOpen_compl.mem_nhds (show r ∈ Sᶜ from hr'))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r < r+ε by linarith)
  exact k (a := q) (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
    (h q (by exact_mod_cast hr.trans hq.le))

lemma Three.compact (h : Three w t b n X Y Z) : w.Compact Z := by
  refine ⟨_,_, -radius n,_, ?_,h.center.1⟩
  simpa using h.rest.1.sub (h.tail.1.mono le_rfl (by linarith [radius_pos n]))

lemma Three.eq (h : Three w t b n X Y Z) (a) :
    (M.cuts w t a).proj (band n) (M.val w t X) = M.val w t Z := by
  let p := (radius_pos n).ne'
  let l := neg_ne_zero.mpr p
  have e : band n = below p ⊓ above l := by ext; simp [band]; intro; constructor <;> intro <;> linarith
  rw [e,← CellCuts.proj_proj,
    (identify_half a h.low.1 h.rest.1 l).2,(identify_half a h.center.1 h.tail.1 p).1]

lemma Display.on (k : Display w a C t b X) :
    (M.cuts w t a).On C (M.val w t X) := by
  rw [Good.on_band]
  intro n
  obtain ⟨_,_,h,g⟩ := k.panels n
  rw [h.eq]
  exact (walls_iff h.compact h.center.1.val).mp g

end

/-!
# Persistent positive certificates
-/

section

variable {L' : Type} [Finite L']
variable {Ls' : Ω → Type} {κ' : Casting Ls' L'} [∀ n, Finite (Ls' n)]
variable {E : Stage p N κ'} {w' : World E}
variable {φ : Raw p Ls →+* Raw p Ls'}

/-- Preservation of basic raw conditions. -/
structure Relay (w : World D) (w' : World E) (φ : Raw p Ls →+* Raw p Ls') : Prop where
  live : ∀ ⦃s U⦄, w.Live s U → w'.Live s (φ U)
  read : ∀ ⦃s U r⦄, w.Read s U r → w'.Read s (φ U) r
  sight : ∀ ⦃I U⦄, w.Sight I U → w'.Sight I (φ U)

namespace Relay

lemma extend (h : w ≤ v) : Relay w v (RingHom.id _) :=
  ⟨fun _ _ k => k.extend h,fun _ _ _ k => k.extend h,fun _ _ k => k.extend h⟩

lemma val (h : Relay w w' φ) (k : w.Val t X b) : w'.Val t (φ X) b :=
  ⟨h.live k.1,h.read k.2⟩

lemma null (h : Relay w w' φ) (k : w.Null t X) : w'.Null t (φ X) :=
  fun _ => h.val (k _)

lemma low (h : Relay w w' φ) (k : Low w t b s X) : Low w' t b s (φ X) :=
  ⟨fun _ hr => h.val (k.1 _ hr),h.sight k.2⟩

lemma high (h : Relay w w' φ) (k : High w t b s X) : High w' t b s (φ X) :=
  ⟨fun _ hr => h.val (k.1 _ hr),h.sight k.2⟩

lemma panel (h : Relay w w' φ) {n} (k : Panel w a C t b X n) :
    Panel w' a C t b (φ X) n := by
  obtain ⟨_,_,g,k⟩ := k
  exact ⟨_,_,⟨h.low g.low,by simpa using h.high g.rest,
    h.low g.center,by simpa using h.high g.tail⟩,fun _ hf _ hq => h.read (k _ hf _ hq)⟩

lemma display (h : Relay w w' φ) (k : Display w a C t b X) :
    Display w' a C t b (φ X) :=
  ⟨h.val k.val,fun _ => h.panel (k.panels _)⟩

end Relay

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
