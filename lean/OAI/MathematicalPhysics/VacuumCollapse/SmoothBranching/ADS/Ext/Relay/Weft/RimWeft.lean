module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Rounding weft

For mesh chirps and masks (cf. ADS bchirp).
Works with a linear lattice in launch labels, as when an angular
coordinate is unwrapped and the deck shifts are translations.

`Knitting.weft` takes the raw parameters and rounds mesh frequency
and mask coefficients. `woven` gives the corresponding choice
on the symbolic side given the same raw parameters; see `woven_link`
and `woven_laces`.

In use, one fixes this choice even as spectator parameters vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc
open scoped Matrix

/-- Input, including the mesh spacing. -/
structure Knitting (A : Type) where
  /-- Lattice coordinates: jumps will be integral in these coordinates. -/
  frame : Matrix (Fin 3) (Fin 3) A
  /-- Mask coefficients in those coordinates. -/
  mask : Launch A
  mesh : A

/-- Output. -/
@[ext] structure Pattern (A : Type) where
  frame : Matrix (Fin 3) (Fin 3) A
  freq : A
  tweak : Launch A

instance {A : Type} [Zero A] : Nonempty (Pattern A) := ⟨⟨0,0,0⟩⟩

namespace Pattern
variable {A : Type} [Field A] (p : Pattern A)

def matrix : Matrix (Fin 3) (Fin 3) A :=
  p.freq • p.frame

/-- Knitting frequencies. -/
def knit (l : Launch A) : Launch A := p.matrix *ᵥ l

/-- Fine correction of mask. -/
def fine (l : Launch A) : A := p.tweak ⬝ᵥ (p.frame *ᵥ l)

end Pattern

/-- Raw choice by rounding. -/
def Knitting.weft (a : Knitting ℝ) : Pattern ℝ where
  frame := a.frame
  freq := (⌊a.mesh⁻¹⌋ : ℝ) + 1
  tweak i := (⌊a.mask i⌋ : ℝ) - a.mask i

variable [Zoom]

structure Knitting.Link (a : Knitting K) (r : Hy (Knitting ℝ)) : Prop where
  frame : Reads a.frame r.frame
  mask : Reads a.mask r.mask
  mesh : Reads a.mesh r.mesh

structure Pattern.Link (p : Pattern K) (r : Hy (Pattern ℝ)) : Prop where
  frame : Reads p.frame r.frame
  freq : Reads p.freq r.freq
  tweak : Reads p.tweak r.tweak

variable {p : Pattern K} {a : Knitting K}

theorem Pattern.Link.knit {r : Hy (Pattern ℝ)} (h : p.Link r) :
    Models p.knit r.knit :=
  fun _ _ _ hl => (h.freq.smul h.frame).mulVec hl

theorem Pattern.Link.fine {r : Hy (Pattern ℝ)} (h : p.Link r) :
    Models p.fine r.fine :=
  fun _ _ _ hl => Reads.sum (s := Finset.univ) fun i _ => (h.tweak i).mul (h.frame.mulVec hl i)

/-- Correctness of rounding. -/
structure Laces (p : Pattern K) (a : Knitting K) : Prop where
  frame : p.frame = a.frame
  int : IntK p.freq
  lo : a.mesh⁻¹ ≤ p.freq
  hi : p.freq ≤ a.mesh⁻¹ + 1
  tweak (i) : IntK (a.mask i + p.tweak i)
  bound (i) : p.tweak i ∈ Set.Icc (-1) 0

/-- Choice after reading raw parameters. -/
@[no_expose] def woven (r : Hy (Knitting ℝ)) : Pattern K :=
  Classical.epsilon fun p => p.Link r.weft

-- As in IntK.exists_floor.

private theorem floor_read {x : Hy ℝ} {v : K} (hx : Reads v x) :
    ∃ m : K, Reads m ↑⌊x⌋ ∧ IntK m ∧ m ≤ v ∧ v ≤ m+1 := by
  have d : Moderate (x - ↑⌊x⌋) :=
    (Moderate.const 1).of_bound (.of_le
      (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
      (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
  have e : Moderate ↑⌊x⌋ := by simpa only [sub_sub_cancel] using hx.moderate.sub d
  obtain ⟨m,hm⟩ := e.exists_value
  exact ⟨_, hm, ⟨_,hm⟩, hm.le hx (.of_forall (Int.floor_le _)),
    hx.le (hm.add .one) (.of_forall (Int.lt_floor_add_one _).le)⟩

variable {r : Hy (Knitting ℝ)}

private theorem match_pattern (h : a.Link r) (hn : a.mesh ≠ 0) :
    (woven r).Link r.weft ∧ Laces (woven r) a := by
  obtain ⟨m,em,im,m₁,m₂⟩ := floor_read (h.mesh.inv hn)
  choose t e i u v using fun i => floor_read (h.mask i)
  let p : Pattern K := ⟨a.frame, m+1, t - a.mask⟩
  have b : p.Link r.weft := ⟨h.frame, em.add .one, fun j => (e j).sub (h.mask j)⟩
  have g : (woven r).Link r.weft := Classical.epsilon_spec
    (show ∃ p : Pattern K, p.Link r.weft from ⟨_,b⟩)
  have : woven r = p :=
    Pattern.ext (g.frame.eq b.frame (.of_forall rfl)) (g.freq.eq b.freq (.of_forall rfl))
      (g.tweak.eq b.tweak (.of_forall rfl))
  rw [this]
  refine ⟨b, rfl, im.add .one, m₂, add_le_add_left m₁ _, ?_, ?_⟩
  · intro j
    change IntK (_ + (t j - a.mask j))
    rw [add_sub_cancel]
    exact i _
  · intro j
    exact ⟨neg_le_sub_iff_le_add.mpr (v j), sub_nonpos.mpr (u j)⟩

theorem woven_link (h : a.Link r) (hn : a.mesh ≠ 0) :
    (woven r).Link r.weft := (match_pattern h hn).1

theorem woven_laces (h : a.Link r) (hn : a.mesh ≠ 0) :
    Laces (woven r) a := (match_pattern h hn).2

/-! ## Integral jumps -/

theorem Pattern.knit_add (p : Pattern K) (l d : Launch K) :
    p.knit (l+d) = p.knit l + p.knit d :=
  Matrix.mulVec_add ..

theorem Pattern.fine_add (p : Pattern K) (l d : Launch K) :
    p.fine (l+d) = p.fine l + p.fine d := by
  unfold fine
  rw [Matrix.mulVec_add, dotProduct_add]

namespace Laces

theorem knit (h : Laces p a) {l k : Launch K}
    (d : ∀ i, IntK ((a.frame *ᵥ (l-k)) i)) (i) :
    IntK (p.knit l i - p.knit k i) := by
  change IntK ((p.knit l - p.knit k) i)
  unfold Pattern.knit Pattern.matrix
  rw [← Matrix.mulVec_sub, h.frame, Matrix.smul_mulVec]
  exact h.int.mul (d i)

theorem fine (h : Laces p a) {l k : Launch K} {v w : K}
    (d : ∀ i, IntK ((a.frame *ᵥ (l-k)) i))
    (e : v - w = a.mask ⬝ᵥ (a.frame *ᵥ (l-k))) :
    IntK ((v + p.fine l) - (w + p.fine k)) := by
  unfold Pattern.fine
  rw [add_sub_add_comm, ← dotProduct_sub, ← Matrix.mulVec_sub,
    e, h.frame, ← add_dotProduct, dotProduct, Fin.sum_univ_three]
  exact (((h.tweak 0).mul (d 0)).add ((h.tweak 1).mul (d 1))).add ((h.tweak 2).mul (d 2))

/-! ## Prices -/

end Laces

/-- Thread prices. -/
structure Pattern.Paid (p : Pattern K) (stitch fee : ℝ) : Prop where
  price : Price (-stitch - fee) p.matrix
  det : Low (fee - 3 * stitch) p.matrix.det
  fine {l} : Price 0 l → Price (-fee) (p.fine l)

variable {s w : ℝ}

theorem Laces.paid (h : Laces p a) (hs : 0 ≤ s)
    (hm : 0 < a.mesh) (he : ExactPrice s a.mesh)
    (hp : Price (-w) a.frame) (hd : Low w a.frame.det) : p.Paid s w := by
  have h₁ := (inv_pos.mpr hm).le
  have g := he.inv
  have f : ExactPrice (-s) p.freq :=
    ⟨(g.price.add (.mono .one (neg_nonpos.mpr hs))).of_le (h₁.trans h.lo) h.hi,
      fun ⟨_,e,c⟩ => g.low ⟨_,e,c.of_le h₁ h.lo⟩⟩
  have t : Price 0 p.tweak :=
    fun i => Price.one.of_abs_le (by
      rw [abs_one]
      exact abs_le.mpr ⟨(h.bound i).1,(h.bound i).2.trans zero_le_one⟩)
  rw [← h.frame] at hp hd
  constructor
  · exact f.price.smul hp
  · rw [Pattern.matrix, Matrix.det_smul, Fintype.card_fin]
    simpa only [sub_eq_add_neg, Nat.cast_ofNat, mul_neg, add_comm _ w] using (f.low.pow 3).mul hd
  · intro l hl
    simpa only [Pattern.fine, zero_add, add_zero] using t.dotZ (hp.mulVec hl)

namespace Pattern

theorem uniform_knit (p : Pattern K) :
    UniformZ w (fun z : K × Launch K => p.knit z.2) :=
  ⟨(LiftsOn.const _).mulVec (.snd .id), fun _ => (Hol.const _).mulVecZ (.snd .id)⟩

theorem uniform_fine (p : Pattern K) :
    UniformZ w (fun z : K × Launch K => p.fine z.2) :=
  ⟨LiftsOn.sum (s := Finset.univ) fun i _ =>
    (LiftsOn.const (p.tweak i)).mul (((LiftsOn.const p.frame).mulVec (.snd .id)).apply i),
   fun _ => (Hol.const _).dotZ ((Hol.const _).mulVecZ (.snd .id))⟩

private theorem dif_mat {X : Type} [Add X] [SMul K X] {x v : X} {g : X → Launch K} {a}
    (m : Matrix (Fin 3) (Fin 3) K) (h : HasDifZ g x v a) :
    HasDifZ (fun z => m *ᵥ g z) x v (m *ᵥ a) := by
  simpa only [Matrix.zero_mulVec, zero_add] using (HasDifZ.const m).mulVecZ h

theorem mesh (p : Pattern K) (l : Launch K) :
    Matrix.of (fun i j => difZ p.knit l (Pi.single j 1) i) = p.matrix := by
  ext i j
  have h : difZ p.knit l (Pi.single j 1) = _ := (dif_mat _ .id).difZ
  rw [Matrix.of_apply, h, Matrix.mulVec_single_one]
  rfl

theorem Paid.knit_dif (h : p.Paid s w) (z : K × Launch K) {d} (hd : Price 0 d) :
    Price (-s - w) (difZ (fun u : K × Launch K => p.knit u.2) z d) := by
  unfold knit
  rw [(dif_mat _ (.snd .id)).difZ]
  simpa only [add_zero] using h.price.mulVec hd.2

theorem Paid.fine_dif (h : p.Paid s w) (z : K × Launch K) {d} (hd : Price 0 d) :
    Price (-w) (difZ (fun u : K × Launch K => p.fine u.2) z d) := by
  unfold Pattern.fine
  rw [((HasDifZ.const _).dotZ (dif_mat _ (.snd .id))).difZ, zero_dotProduct, zero_add]
  exact h.fine hd.2

end Pattern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft
