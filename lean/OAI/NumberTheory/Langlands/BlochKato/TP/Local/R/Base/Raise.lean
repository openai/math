module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Fired
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Digit

/-!
# Input on high-testing joint support and image relations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


variable {B}

def Raises (P : B.Firing) : Prop :=
  ∀ (a : Angle) {e : Seam K} (he : Fray e) (n) {t} (ht : 0 ≤ t)
      (u v : Duet p),
    (∀ d, P.high a d → LinearMap.range (B.op a he n d ht u) ≤
      LinearMap.range (B.op a he n d ht v)) →
    ∀ d, LinearMap.range (B.act a he n d ht u).f ≤
      LinearMap.range (B.act a he n d ht v).f

def Boundaries (P : B.Firing) : Prop :=
  ∀ (a : Angle) {e : Seam K} {l h b} (he : e.Sash l h b), 0 < b →
    ∀ (I J : Gap p), (∀ i, ¬ Could l h I J i) →
    ∀ {d}, P.high a d → ∀ {t} (ht : 0 ≤ t),
      B.op a he.fray 1 d ht (Duet.gap I J) = 0

variable {P : B.Firing}

lemma Raises.zero (hr : Raises P) (he : Fray e) (n) (ht : 0 ≤ t) (u : Duet p)
    (h : ∀ d, P.high a d → B.op a he n d ht u = 0) (d) :
    B.act a he n d ht u = 0 := by
  have h := hr a he n ht u 0 (fun d hd => by rw [h d hd,map_zero]) d
  rw [map_zero,Hom.zero_f,LinearMap.range_zero] at h
  ext x
  exact h (LinearMap.mem_range_self _ x)

lemma Raises.idem (hr : Raises P) (he : Fray e) (n) (ht : 0 ≤ t)
    {u : Duet p} (hu : u*u = u) (h : ∀ d, P.high a d → B.op a he 1 d ht u = 0)
    (d) : B.act a he n d ht u = 0 := by
  refine hr.zero a he n ht u (fun c hc => ?_) d
  induction n with
  | zero =>
    have h := B.kill_op a (e:=e) 0 t c
    rw [pow_zero] at h
    rw [← one_mul (B.op _ _ _ _ _ _),h,zero_mul]
  | succ n ih =>
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := ((B.digit_ses a he n ht (P.hot hc)).ex
      (B.op a he (n+1) c ht u x)).mp (by rw [lower,op_coeff,h c hc]; rfl)
    rw [← hu, map_mul, Module.End.mul_apply, ← hy, higher, ← op_coeff, ih,
      LinearMap.zero_apply, map_zero]; rfl

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
