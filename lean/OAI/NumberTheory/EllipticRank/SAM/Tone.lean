module
public import OAI.NumberTheory.EllipticRank.SAM.Rig
public import OAI.NumberTheory.EllipticRank.SAM.Balance
public import OAI.NumberTheory.EllipticRank.HX.HSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Clock

variable (c : Clock G)

abbrev Time := HFin c.N

instance : Nonempty c.Time := by
  have pos : 0 < c.N := by xrtrop +cash [c.N_trigger]
  unfold Time
  generalize c.N = n at pos ⊢
  standardize with pos; exact ⟨⟨0,pos⟩⟩

instance small_Time : G.Small c.Time := Scale.small_hFin c.N_mod

end Clock

namespace Std

def jump (n : ℕ) (a : ℤ) (z : Fin n) : Fin n :=
  ⟨((z.val+a) % n).toNat, by
    have hz := z.isLt
    have := Int.emod_lt_of_pos (z.val+a) (show 0 < (n : ℤ) by omega)
    omega⟩

theorem jump_val (n : ℕ) (a : ℤ) (z : Fin n) :
    ((jump n a z).val : ℤ) = (z.val+a)%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := z.isLt; omega))

theorem jump_inv (n : ℕ) (a : ℤ) (z : Fin n) :
    jump n (-a) (jump n a z) = z := by
  ext; apply Int.ofNat_inj.mp
  rw [jump_val,jump_val,Int.emod_add_emod]
  simp
  exact Int.emod_eq_of_lt (by omega) (by omega)

def jumpPerm (n : ℕ) (a : ℤ) : Fin n ≃ Fin n :=
  ⟨jump n a, jump n (-a), jump_inv n a, fun z => by simpa using jump_inv n (-a) z⟩

theorem hit (b : ℕ) (a : ℤ) (h : ¬(2:ℤ)^b ∣ a) :
    ∃ s k : ℤ, 2*s*a = 2^b * (1+2*k) := by
  induction b with
  | zero => simp at h
  | succ b ih =>
    by_cases g : (2:ℤ)^b ∣ a
    · obtain ⟨k,rfl⟩ := g
      have : k % 2 = 1 := by
        by_contra hh
        have : k = 2*(k/2) := by omega
        exact h ⟨k/2, by rw [pow_succ,mul_assoc,←this]⟩
      refine ⟨1,k/2, ?_⟩
      rw [show 1+2*(k/2) = k by omega, pow_succ]; ring
    · obtain ⟨s,k,e⟩ := ih g
      refine ⟨2*s,k,?_⟩
      rw [pow_succ',mul_assoc, e]; ring

theorem hit' (b : ℕ) (a : ℤ) (lt : |a| < (2^b : ℕ)) (h : a ≠ 0) :
    ∃ s k : ℤ, s*a = ((2^b/2 : ℕ):ℤ) + ((2^b : ℕ):ℤ)*k := by
  have g : ¬(2:ℤ)^b ∣ a := by
    intro ha; push_cast at lt
    exact lt.not_ge (Int.le_of_dvd (abs_pos.mpr h) (by rcases abs_choice a with e|e <;> simpa [e]))
  cases b with
  | zero => simp at g
  | succ b =>
    obtain ⟨s,k,e⟩ := hit _ _ g
    refine ⟨s,k,?_⟩
    rw [pow_succ,Nat.mul_div_left _ (by decide)]
    rw [pow_succ] at e
    push_cast; linarith only [e]

end Std

@[internal] def jump (n : ℕˢ) (a : ℤˢ) : HPerm (HFin n) :=
  ★(Std.jumpPerm n a)

@[internal] def zval {n : ℕˢ} (z : HFin n) : ℤˢ := hval z

theorem zval_jump {n : ℕˢ} (z : HFin n) (a : ℤˢ) :
    ∃ k : ℤˢ, zval (jump n a z) = zval z + a + n*k := by
  standardize
  refine ⟨-((z.val+a)/n),?_⟩
  change ((Std.jump n a z).val : ℤ) = _
  rw [Std.jump_val,mul_neg]
  linarith only [Int.emod_add_mul_ediv (z.val+a) (n:ℤ)]

variable {c : Clock G} {X : C.Obj}
namespace Beat
variable (u : Beat c X)
attribute [legal] legal_w

theorem add_period (a k : ℤˢ) : u.w (a+c.N*k) = u.w a := by
  rw [u.add, u.period]; ext; simp

theorem add_half (a : ℤˢ) : u.w (a+((c.N/2 : ℕˢ):ℤˢ)) = -u.w a := by
  rw [u.add, u.half]; ext; simp

include u
theorem eq_zero_of_neg (f : X ⟶ₕ X) (h : f = -f) : f = 0 := by
  have hh : f + f = 0 := (congrArg (f + ·) h).trans (add_neg_cancel f)
  ext x
  have : f x ∈ₕ (Hom.id X + Hom.id X).ker := by
    simpa using HX.Hom.congr hh x
  rw [u.two_ker] at this; simpa using this

theorem orthogonal (a : ℤˢ) (h : -(c.N:ℤˢ) < a) (h' : a < c.N) (ne : a ≠ 0) :
    (∑ₕ z : c.Time, u.w (zval z * a)) = 0 := by
  have hit (b : ℕˢ) (l : -((2^b : ℕˢ):ℤˢ) < a) (r : a < ((2^b : ℕˢ):ℤˢ)) :
      ∃ s k : ℤˢ, s*a = ((2^b/2 : ℕˢ):ℤˢ) + ((2^b : ℕˢ):ℤˢ)*k := by
    standardize with ne l r
    exact Std.hit' _ _ (abs_lt.mpr ⟨l,r⟩) ne
  obtain ⟨s,k,e⟩ : ∃ s k : ℤˢ, s*a = ((c.N/2 : ℕˢ):ℤˢ) + c.N*k := hit _ h h'
  apply u.eq_zero_of_neg
  rw [← Hom.sum_neg (by legal)]
  refine (Hom.sum_reindex (jump _ s) _).symm.trans (Hom.sum_congr fun z => ?_)
  obtain ⟨j,hj⟩ := zval_jump z s
  have : zval (jump c.N s z) * a = zval z*a + ((c.N/2 : ℕˢ):ℤˢ) + c.N*(k+j*a) := by
    standardize with hj e
    rw [hj, add_mul, add_mul, e]; ring
  rw [this,u.add_period,u.add_half]

end Beat
end OAI.NumberTheory.EllipticRank.SAM
