module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Knob.SelectorBoost

@[expose] public section
noncomputable section

/-!
# Binary power

x²−2·selector(x,x) at threshold 1/2. Unbalanced frequencies cancel
because one orientation of the kernel is zero, the other full.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Knob

variable (k : Knob)
variable {R : Type} [CommRing R] [Spectra R]

/-- Symmetrized residual. -/
def duo (I : Band) (c : Cue) (x y : R) :=
  x*y - k.kernel I c x y - k.kernel I c y x

lemma duo_comm (I c) (x y : R) : k.duo I c x y = k.duo I c y x := by
  unfold duo; ring

lemma duo_add (I c) (x y z : R) :
    k.duo I c (x+y) z = k.duo I c x z + k.duo I c y z := by
  rw [duo,duo,duo,(k.lace I c).add_left,(k.lace I c).add_right,add_mul]
  abel

variable [Spectral R] {I J : Band}

lemma duo_high (ht : k.t = 1/2) (hi : Thin k.h I)
    (hj : Spans 2 k.h I J) (c) (x y : R) :
    listen I (k.duo I c (upper J.b x) y) = 0 := by
  refine listen_eq_zero compat_empty ?_
  intro z hz r
  have h := hj.2
  norm_num at h
  rcases live_sub hz with a | b
  · obtain ⟨u,w,hu,-,-,p⟩ := k.sub_kernel_live free_empty a
    dsimp [mid] at p
    rw [ht] at p
    linarith [mul_pos k.pos I.pos, (Spectral.live_upper hu).2]
  · obtain ⟨u,w,-,hw,s,p⟩ := k.kernel_live free_empty b
    dsimp [mid] at p
    rw [ht] at p
    linarith [mul_pos k.pos I.pos, (Spectral.live_upper hw).2, s.r_eq, r.2.trans hi]

lemma duo_low (ht : k.t = 1/2)
    (hj : Spans 2 k.h I J) (c) (x y : R) :
    listen I (k.duo I c (lo J.a x) y) = 0 := by
  rw [k.duo_comm]
  refine listen_eq_zero compat_empty ?_
  intro z hz r
  have h := hj.1
  norm_num at h
  rcases live_sub hz with a | b
  · obtain ⟨u,w,-,hw,s,p⟩ := k.sub_kernel_live free_empty a
    dsimp [mid] at p
    rw [ht] at p
    linarith [mul_pos k.pos I.pos, (Spectral.live_lo hw).2, s.r_eq, r.1]
  · obtain ⟨u,w,hu,-,-,p⟩ := k.kernel_live free_empty b
    dsimp [mid] at p
    rw [ht] at p
    linarith [mul_pos k.pos I.pos, (Spectral.live_lo hu).2]

lemma duo_local (ht : k.t = 1/2) (hi : Thin k.h I)
    (hj : Spans 2 k.h I J) (c) (x y : R) :
    listen I (k.duo I c x y) = listen I (k.duo I c (listen J x) y) := by
  nth_rw 1 [show x = listen J x + lo J.a x + upper J.b x by
    rw [listen_apply,upper_apply]; abel]
  rw [duo_add,duo_add,map_add,map_add,k.duo_high ht hi hj,k.duo_low ht hj,add_zero,add_zero]

lemma square (ht : k.t = 1/2) {x y : R} (q : k.Selects x x y) :
    Power 2 k.h x (x*x-y-y) := by
  intro I hi J hj g hx
  obtain ⟨c,e⟩ := (q I hi).exists
  refine ⟨_, (g 2).neg ((k.lace I c).mix (g.mix 1 1) hx hx), ?_⟩
  calc
    _ = listen I (k.duo I c x x) := by simp [duo,e]
    _ = listen I (k.duo I c (listen J x) (listen J x)) := by
      rw [k.duo_local ht hi hj,k.duo_comm,k.duo_local ht hi hj]
    _ = _ := by rw [duo]; congr 1; push_cast; ring

end Knob

variable {W : Type} [CommRing W] [Shop W] [Digits W]

theorem offer_square {N h} (hN : base W ≤ N) (hh : Fine h) (hmin : 1/N ≤ h)
    {B} {x : W} (hB : 1 ≤ B) (hx : Small x B) :
    Offers N (B^2*N^(Knob.exponent+1)) (fun t z => Power 2 h (t x) (t z)) := by
  let k : Knob := ⟨1/2,h,by norm_num,by norm_num,hh.1, hh.2.trans (by norm_num)⟩
  refine Ticket.Buys.map (k.offer hN hmin hB hx hB hx) ?_
  rintro u ⟨y,hy,c⟩
  refine ⟨x*x-y-y, (((hx.mul hx).sub hy).sub hy).mono ?_, ?_⟩
  · have big := Shop.base_ge.trans hN
    rw [pow_succ N, ← sq]
    generalize Knob.exponent = n
    have a : 1 ≤ N^n := one_le_pow₀ (by linarith)
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg B),
      mul_le_mul_of_nonneg_left (show 3 ≤ N by linarith)
        (show 0 ≤ B^2*N^n by positivity)]
  · intro t ht
    rw [map_sub,map_sub,map_mul]
    exact k.square rfl (c t ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
