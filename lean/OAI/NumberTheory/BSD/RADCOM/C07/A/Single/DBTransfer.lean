module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.DB
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Compact
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank

/-!
# Transferring diagonal bounds

The diagonal bound is required in every subbox of a root. This file
lets us supply it at the roots themselves, transferring to larger
roots by restriction maps. Only weak compatibility with packets is
necessary.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single.Frame
open Set DiagBound

variable {Λ L M : Type*} [Lattice L] [Lattice M]

/-- DB at the indicated subbox. -/
def DBAt (F : Frame Λ L) (A : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃u t : ℝ⦄ ⦃s : Finset Λ⦄ ⦃d : Λ → ℝ⦄, Valid A a c u t s d →
    ∃ x, F.box A ≤ x ∧ x ≤ F.box (A.box u) ∧
      (∀ R, Allowed A (fun _ => True) u t s d R →
        x ≤ F.rect R.g R.y R.z (A.box R.h)) ∧
      r F.hi - r x ≤ m * A.mass * frac A a c u t s d

variable [SupSet L] [InfSet L] [SupSet M] [InfSet M]

/-- Weak map of frames from a smaller root to a larger one.
Only one-sided bounds on generators. -/
structure Pull (F : Frame Λ L) (G : Frame Λ M)
    (B B' : Box) (r : L → ℝ) (r' : M → ℝ) (m m' a c : ℝ)
    (f : L → M) (k : ℝ) : Prop where
  src : F.Regular B r m a c
  tgt : G.Regular B' r' m' a c
  root : B ≤ B'
  mult : m' = k * m
  nonneg : 0 ≤ k
  mapsTo : MapsTo f (Icc F.lo F.hi) (Icc G.lo G.hi)
  mono : MonotoneOn f (Icc F.lo F.hi)
  coscale {x} : x ∈ Icc F.lo F.hi → r' G.hi - r' (f x) = k * (r F.hi - r x)
  box_le ⦃A : Box⦄ : A ≤ B → G.box A ≤ f (F.box A)
  y_le (g x) : G.y g x ≤ f (F.y g x)
  z_le (g x) : G.z g x ≤ f (F.z g x)

variable {F : Frame Λ L} {G : Frame Λ M}
  {A B B' : Box} {r : L → ℝ} {r' : M → ℝ} {m m' a c : ℝ}
  {f : L → M} {k : ℝ}

theorem Regular.corank_rect [Infinite Λ] (h : F.Regular B r m a c)
    (ha : A ≤ B) (g y z) :
    r F.hi - r (F.rect g y z A) =
      m * A.mass * (min (max y 0) a / a) * (min (max z 0) c / c) := by
  rw [rect, h.fans.right.rank_sup h.val
      ((h.stable_z ha).sup (h.fans.stable_left ..)),
    h.fans.left.rank_sup h.val (h.stable_y ha), h.mass.mass ha]

namespace Pull
variable (h : F.Pull G B B' r r' m m' a c f k)
include h

theorem box (ha : A ≤ B) : f (F.box A) = G.box A := by
  have hb := h.src.grid.bound ha
  symm
  apply h.tgt.isRank.eq_of_le (h.tgt.grid.bound (ha.trans h.root))
    (h.mapsTo hb) (h.box_le ha)
  rw [← sub_le_sub_iff_left (r' G.hi), h.coscale hb, h.src.mass.mass ha,
    h.tgt.mass.mass (ha.trans h.root), h.mult, mul_assoc]

variable [Infinite Λ]

theorem map_rect (ha : A ≤ B) (g y z) : f (F.rect g y z A) = G.rect g y z A := by
  have hb : F.rect g y z A ∈ Icc F.lo F.hi := h.src.nested_rect.mem h.src.grid ha
  symm
  apply h.tgt.isRank.eq_of_le (h.tgt.nested_rect.mem h.tgt.grid (ha.trans h.root))
    (h.mapsTo hb)
  · exact sup_le (sup_le
      ((h.box_le ha).trans (h.mono (h.src.grid.bound ha) hb
        (le_sup_left.trans le_sup_left)))
      ((h.y_le ..).trans (h.mono (h.src.fans.left.mem ..) hb
        (le_sup_right.trans le_sup_left))))
      ((h.z_le ..).trans (h.mono (h.src.fans.right.mem ..) hb le_sup_right))
  · rw [← sub_le_sub_iff_left (r' G.hi), h.coscale hb, h.src.corank_rect ha,
      h.tgt.corank_rect (ha.trans h.root), h.mult]
    simp only [mul_assoc, le_refl]

theorem dbAt (ha : A ≤ B) (db : F.DBAt A r m a c) : G.DBAt A r' m' a c := by
  intro u t s d v
  obtain ⟨x,ax,xu,test,cost⟩ := db v
  have ub : A.box u ≤ B := (Box.box_le.mpr ⟨le_rfl,v.u_le⟩).trans ha
  have xm : x ∈ Icc F.lo F.hi :=
    ⟨(h.src.grid.bound ha).1.trans ax,xu.trans (h.src.grid.bound ub).2⟩
  refine ⟨f x,(h.box_le ha).trans (h.mono (h.src.grid.bound ha) xm ax),
    (h.mono xm (h.src.grid.bound ub) xu).trans (h.box ub).le, ?_, ?_⟩
  · intro R hv
    have hb : A.box R.h ≤ B := (Box.box_le.mpr ⟨le_rfl,hv.h_le⟩).trans ha
    rw [← h.map_rect hb]
    exact h.mono xm (h.src.nested_rect.mem h.src.grid hb) (test _ hv)
  · rw [h.coscale xm,h.mult,mul_assoc k m,mul_assoc k]
    exact mul_le_mul_of_nonneg_left cost h.nonneg

end Pull

theorem Pull.db [Infinite Λ] (h : F.Pull G B B r r' m m' a c f k)
    (db : F.DB B r m a c) : G.DB B r' m' a c :=
  fun _ ha => h.dbAt ha (db ha)

def Diag (F : Frame Λ L) (B : Box) (r : L → ℝ) (a c : ℝ) : Prop :=
  DiagBound B a c (fun _ => True) r F.hi (fun u => F.box (B.box u))
    (fun h g y z => F.rect g y z (B.box h))

theorem Regular.dbAt [OrderBot L] (h : F.Regular B r m a c)
    (lo : F.lo = ⊥) (zero : r ⊥ = 0) (diag : F.Diag B r a c) :
    F.DBAt B r m a c := by
  classical
  intro u t s d v
  rw [h.grid.root,lo]
  have eq := h.mass.mass le_rfl
  rw [h.grid.root,lo,zero,sub_zero] at eq
  rw [← eq]
  let ok := Allowed B (fun _ => True) u t s d
  let f (T : Finset (Test Λ)) := T.filter ok
  choose x xm xu xt xc using (fun T => diag v (tests := f T)
    (fun _ h => (Finset.mem_filter.mp h).2))
  obtain ⟨y,_,lim,ge⟩ := h.isRank.exists_upper_limit (f := x)
    (fun T => ⟨by rw [lo]; exact bot_le,xm T⟩)
  refine ⟨y,bot_le,lim _ (.of_forall xu), ?_, ?_⟩
  · intro R hv
    exact lim _ ((Filter.eventually_ge_atTop ({R} : Finset (Test Λ))).mono fun T hT =>
      xt T R (Finset.mem_filter.mpr ⟨hT (by simp), hv⟩))
  · rw [sub_le_comm]
    exact ge _ (.of_forall fun T => sub_le_comm.mp (xc T))

end OAI.NumberTheory.BSD.RADCOM.Cones.Single.Frame
