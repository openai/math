module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData

/-!
Lefschetz action on forms, symplectic commutator.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Bruhat Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  (s : KData X n)
  {e : Patch X n} {z : V n}

def L : Module.End ℂ (Form X) := LinearMap.mulLeft ℂ s.Ω
lemma L_apply (a) : s.L a = s.Ω * a := rfl

lemma L_pow (k : ℕ) (a) : (s.L^k) a = s.Ω^k * a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, L_apply, pow_succ', mul_assoc]

lemma ev_L (hz : Normal s.Ω e z) (a) :
    (s.L a).ev e z = Blade.L (a.ev e z) := by
  rw [L_apply, ev_mul, hz.eq, Blade.L_apply]

lemma ev_up (hz : Normal s.Ω e z) (a t) :
    (run n s.L t a).ev e z = Blade.up t (a.ev e z) := by
  rw [Blade.up, run_apply, ev_sum, run_apply]
  simp only [L_pow, ev_smul, ev_mul, ev_pow, hz.eq, Blade.L_pow_apply]

/-- Bruhat action. -/
def action : Action n (Form X) where
  gr i := band X fun p q => (p : ℤ) + q = i
  proj i := paint fun p q => if (p : ℤ) + q = i then 1 else 0
  spot k i x hx := by
    rw [paint_eq_of_mem_band (r := if i=k then 1 else 0) hx]
    · split <;> simp
    · intro p q h; rw [h]
  ext_gr {A B} h := by
    apply LinearMap.ext
    intro a
    rw [← proj_sum n a, map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => h k _ (band_mono (by intros; omega)
      (proj_mem_grade ..))
  L := s.L
  W := s.W
  I := s.Wi
  raise hx := mul_mem_band s.K.mixed hx (by intros; omega)
  turn hx := s.band_normal fun _ _ hz => by
    rw [s.ev_W hz]
    exact Blade.W_grade (hx hz.plot)
  back hx := s.band_normal fun _ _ hz => by
    rw [s.ev_Wi hz]
    exact Blade.Wi_grade (hx hz.plot)
  WI := s.W_Wi
  IW := s.Wi_W
  cancel _ _ := s.ext_normal fun _ _ hz => by
    rw [s.ev_up hz, s.ev_up hz, Blade.up_cancel]
  braid _ := s.ext_normal fun _ _ hz => by
    simp only [s.ev_up hz, s.ev_W hz, Blade.up_braid]

lemma diff_shift : s.action.Shift d 1 := by
  intro i x hx
  change x ∈ band X (fun p q => (p : ℤ) + q = i) at hx
  change d x ∈ band X (fun p q => (p : ℤ) + q = i + 1)
  refine mem_band'.mpr fun f hf => ?_
  rw [d_split, map_add, paint_dp, paint_dq,
    mem_band'.mp hx _ (fun _ _ h => hf (by omega)),
    mem_band'.mp hx _ (fun _ _ h => hf (by omega)), map_zero, map_zero, add_zero]

/-- Λ operator. -/
def down := -s.action.D
lemma down_apply (a) : s.down a = -s.Wi (s.L (s.W a)) := rfl

lemma L_d (a) : s.L (d a) = d (s.L a) := (s.K.d_mul a).symm

lemma turn_d (a) : s.W (d (s.Wi a)) = d (s.down a) - s.down (d a) := by
  have h : Commute d s.action.L := LinearMap.ext fun x => (s.L_d x).symm
  simpa [down, sub_eq_add_neg, add_comm] using! s.action.turn_diff h s.diff_shift a

/-- Modulo any submodule stable by L, Λ, Weyl on a primitive input. -/
lemma primitive (S : Submodule ℂ (Form X))
    (hl : ∀ x ∈ S, s.L x ∈ S) (hd : ∀ x ∈ S, s.down x ∈ S)
    {k r : ℕ} (hk : k+r=n) {a} (ha : a ∈ grade X k)
    (hp : s.Ω^(r+1) * a ∈ S) :
    s.Ω^r * a - (r.factorial : ℂ) • s.W a ∈ S := by
  rw [← L_pow] at hp ⊢
  exact s.action.primitive S hl (fun x hx =>
    S.neg_mem_iff.mp (hd x hx)) hk (band_mono (by intros; omega) ha) hp

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
