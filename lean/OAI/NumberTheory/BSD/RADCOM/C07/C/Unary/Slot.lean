module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rotate.Geo
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Rank
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Dyadic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Multi

/-!
# Comparison slots

For a given width d with x coefficient c, we have three points
`hi` (the shifted point), `lo` (on same ray), `sep` (separated).
And two families of sections `rho` from lo to hi and `tau` from lo
to sep. These families depend only on c and the approximation level n.
This is important for carrying comparison through tensoring with
a passive factor.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter LinkRay

set_option maxHeartbeats 60000

structure Slot where
  g : Geo
  c : ℚ
  n : ℕ

namespace Slot
open Geo

variable (s : Slot)

def plan := s.g.plan s.c s.n
def L := s.g.ray s.c s.n
def start := s.plan.start s.c s.n
def count := s.plan.count

def old (d) := s.g.old d s.c s.n
def hi (d) := s.g.move d s.c s.n
def lo (d) := s.L.point (s.old d) s.start
def part := s.L.test s.plan.price
def sep (d) := d + s.part
def dir := s.start • s.L.dir

theorem hi_add (u d) : s.hi (u + d) = u + s.hi d := by
  simp only [hi, move, add_sub_assoc, add_assoc]

theorem lo_add (u d) : s.lo (u + d) = u + s.lo d := by
  simp only [lo, point, base, old, Geo.old, add_assoc]

theorem sep_add (u d) : s.sep (u + d) = u + s.sep d :=
  add_assoc ..

def rho (T : Tower) : Fin s.count → T.A :=
  Classical.epsilon (Dyadic T s.dir s.plan.depth)

def tau (T : Tower) : Fin s.count → T.A :=
  Classical.epsilon fun f => (∀ i, f i ∈ T.H s.plan.delta) ∧
    Pairwise (fun i j => T.Pencil s.plan.delta (f i) (f j))

structure Good : Prop extends s.g.Plans s.c s.n s.plan where
  pos : 0 < s.c

theorem good (g : Geo) {c} (hc : 0 < c) : ∀ᶠ n in atTop, Good ⟨g,c,n⟩ :=
  (g.plans hc).mono fun _ hp => ⟨hp, hc⟩

theorem count_tendsto (g : Geo) {c} (hc : 0 < c) :
    Tendsto (fun n => count ⟨g,c,n⟩) atTop atTop :=
  tendsto_atTop_mono' _ ((good g hc).mono fun _ h => h.large) tendsto_id

namespace Good
variable {s} (hs : s.Good)
include hs

theorem start_pos : 0 < s.start := s.plan.start_pos hs.pos _

theorem hi_ray (d) : s.hi d = s.L.point (s.old d) (fee s.c s.n) :=
  (s.g.atRay_fee hs.pos d _).symm

theorem hi_eq (d) : s.hi d = s.L.base (s.old d) + (2^s.plan.depth:ℚ) • s.dir := by
  rw [hs.hi_ray, point, Slot.dir, smul_smul, Slot.start, Plan.start,
    mul_div_cancel₀ _ (by positivity)]

theorem sep_sub_lo (d) : s.sep d - s.lo d = s.plan.delta :=
  sub_eq_of_eq_add' (hs.compare d).symm

theorem sep_step (d) : (s.sep d - s.lo d).Step := by
  rw [hs.sep_sub_lo]
  exact hs.step

variable (T : Tower) [T.Laws]

private theorem tau_spec :
    (∀ i, s.tau T i ∈ T.H s.plan.delta) ∧
    Pairwise (fun i j => T.Pencil s.plan.delta (s.tau T i) (s.tau T j)) := by
  refine Classical.epsilon_spec (p := fun f : Fin s.count → T.A =>
    (∀ i, f i ∈ T.H s.plan.delta) ∧ Pairwise (fun i j => T.Pencil s.plan.delta (f i) (f j))) ?_
  obtain ⟨f,hf,hp⟩ := T.exists_pencil_seq hs.step
  exact ⟨fun i => f i, fun i => hf i, fun _ _ ne => hp (Fin.val_injective.ne ne)⟩

theorem tau_mem (d i) : s.tau T i ∈ T.H (s.sep d - s.lo d) := by
  rw [hs.sep_sub_lo]
  exact (hs.tau_spec T).1 i

theorem tau_pairwise (d) : Pairwise
    (fun i j => T.Pencil (s.sep d - s.lo d) (s.tau T i) (s.tau T j)) := by
  rw [hs.sep_sub_lo]
  exact (hs.tau_spec T).2

variable [Steps]

private theorem rho_spec : Dyadic T s.dir s.plan.depth (s.rho T) :=
  Classical.epsilon_spec (exists_dyadic ((s.L.dir_step s.g.color).rat_smul hs.start_pos.le) _)

theorem rho_mem (d i) : s.rho T i ∈ T.H (s.hi d - s.lo d) := by
  rw [hs.hi_eq, lo, point, add_sub_add_left_eq_sub]
  exact (hs.rho_spec T).mem i

variable {T} {C : Sheet} {ℓ : C.LocLen} {F H : Pen T C} {d : HMat ℕ}
  (hp : s.L.Pair F H ℓ) (hd : s.old d ∈ F.dom)
include hp hd

omit [T.Laws] [Steps] in
theorem hi_mem : s.hi d ∈ H.dom := by
  rw [hs.hi_ray]
  exact hp.mem hd (fee_pos hs.pos _)

omit [T.Laws] [Steps] in
theorem lo_mem : s.lo d ∈ H.dom := hp.mem hd hs.start_pos

theorem rho_row [ℓ.Strict] : StackRow (H.obj (s.lo d)) (H.obj (s.hi d))
    (fun i => H.map (s.lo d) (s.hi d) (s.rho T i)) := by
  rw [hs.hi_eq]
  exact (hs.rho_spec T).row ((hp.zeroRay hd).rescale hs.start_pos) hp.ex'.toLex hp.loc'

end Good
end Slot
end OAI.NumberTheory.BSD.RADCOM.Rot
