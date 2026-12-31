module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Heating
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Arts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Pitch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Sustain
import OAI.NumberTheory.Langlands.VocalLantern

/-! # Pitch of the posted row velocity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open CategoryTheory.Langlands

open Cyc Treble Jensen BLine
open LatticeModifications ArithmeticIntersections Meters EN

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [GenericKit.{0}] [LMS.CompletionTheory.{0}]
variable {p : Nat.Primes}

variable [VelocityKit.{0}]
variable {r : KitRep finiteKit (FB C)} {G : Geo finiteKit} {A : Lab finiteKit}
  {m : ℕ}

def post (V : Vocal r G) (ξ : Tits (State G A)) : Treble (r.wire A) :=
  (r.base A).velocity.symm (carry V.draw ξ)

/-- Posted score. -/
def note (V : Vocal r G) (M : PhysicalModel p G) (b : Tone p m) (z : K p) :=
  post V (b.dir M z)

variable [Subsingleton (Eval C)]
variable {V : Vocal r G} (hv : V.Good)
include hv

lemma post_iso : Isometry (post (A:=A) V) := by
  have : CAT0 (r.base A).Cell := (LForm.baseCoord (hv.lantern_active A).row).cat
  exact (r.base A).velocity.symm.isometry.comp (carry_iso (hv.isometry A))

lemma post_zero : post (A:=A) V 0 = 0 := by
  have : CAT0 (r.base A).Cell := (LForm.baseCoord (hv.lantern_active A).row).cat
  rw [post, carry_zero (hv.isometry A)]
  apply (r.base A).velocity.injective
  rw [IsometryEquiv.apply_symm_apply, LForm.velocity_zero]

lemma sing_post (ξ : Tits (State G A)) {T : ℝ} (ht : 0 ≤ T) :
    sing (post V ξ) T = V.draw (ξ.ray 0 T) := by
  have : CAT0 (r.base A).Cell := (LForm.baseCoord (hv.lantern_active A).row).cat
  rw [sing, post, ← ray_scale, IsometryEquiv.apply_symm_apply]
  exact (hv.cold A ▸ carry_ray (hv.isometry A) ξ 0 ht)

variable {M : PhysicalModel p G} {w : ℝ} (hp : Player M w)
variable [Fr.Observation]
include hp

lemma sing_note (b : Tone p m) {z} (hz : Good z) {T : ℝ} (ht : 0 ≤ T) :
    sing (note V M b z) T = V.draw (b.Z M z T) := by
  rw [note, sing_post hv _ ht, b.ray hp hz ht]

variable [Fr.API p] [Digit.ShellAPI]
  [Rack.DeleteAPI.{0,0}] [Rack.MarkGeoAPI.{0,0}]

theorem pitch {u : Tour p C} (hm : Motion u M V) (b : Tone p m) :
    Pitch u (note V M b) where
  law {y z T} hy hz ht := by
    rw [note, note, sing_post hv _ ht.le, sing_post hv _ ht.le,
      ← hv.cold (leaf p m), hv.disp, hv.disp]
    rw [dist_comm, Tits.dist_ray_base _ _ ht.le, mul_pow, b.norm_dir hp hy,
      dist_comm, Tits.dist_ray_base _ _ ht.le, mul_pow, b.norm_dir hp hz]
  sustain T ht := by
    obtain ⟨R,hR,k⟩ := b.sustain hp ht
    refine ⟨R,hR,fun hz hy => ?_⟩
    have ht' := mul_nonneg ht.le hz.vpos.le
    rw [sing_note hv hp b (hy.good hz (lt_mul_of_one_lt_left hz.vpos hR)) ht',
      sing_note hv hp b hz ht', k hz hy ht' le_rfl]
  mark {S U} g ann a {T} ht := by
    obtain ⟨c,_,hc,_,bd⟩ := id ann
    have good {z} (hz : pt z ∈ U) := pt_mem_punct.mp (g.punct_sub hz)
    obtain ⟨D,_,f,tap,moves,heard⟩ := b.audition hp g.isOpen g.sub g.coord hc
      (fun z hz => ⟨good hz,(bd z hz).1⟩) a ht
    have h := mark_heard hv.lantern g.isOpen tap ht.le
      (x:=fun z => M.read D (f z)) (y:=fun z => b.Z M (pow a z) T)
      (hm g ann D f moves (hv.lantern_active _)) heard
    refine h.asCell.congr g.isOpen (fun z hz => ?_)
    rw [sing_note hv hp b ((good hz).pow _) ht.le]
    exact (hv.lantern_active _).row.asCell.apply_symm_apply _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
