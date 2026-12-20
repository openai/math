module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Seat
public import OAI.NumberTheory.EllipticRank.XTR.Sigma

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {I : NSA.Obj.{0}}

@[internal] def bucket (x : ℝˢ) : ℤˢ :=
  ★[d := δz](min (d*d) (max (-(d*d)) ⌊d*x⌋))

@[internal] def quant (v : Temp I) : IV I :=
  ★[d := δz](fun i => min (d*d) (max (-(d*d)) ⌊d*v i⌋))

@[internal] def point (v : IV I) : Temp I :=
  ★[q := δ](fun i => v i / q)

@[internal] def changeBy (v w : IV I) : IV I :=
  ★(fun i => v i - w i)

@[simp] theorem quant_apply (v : Temp I) (i) : quant v i = bucket (v i) := by standardize; rfl
@[simp] theorem point_apply (v : IV I) (i) : point v i = v i / δ := by standardize; rfl
@[simp] theorem change_apply (v w : IV I) (i) : changeBy v w i = v i - w i := by standardize; rfl

theorem bucket_formula (x) :
    bucket x = min (δz*δz) (max (-(δz*δz)) (hfloor (δ*x))) := by
  rw [show δ = (δz : ℝˢ) by xtrop +cash]
  standardize; rfl

theorem bucket_bound (x) : |bucket x| ≤ δz*δz := by rw [bucket_formula]; xtrop +cash

theorem bucket_close {x} (m : accuracy.Mod x) :
    x =ₐ[accuracy.v] bucket x / δ := by rw [bucket_formula]; xtrop +cash

@[simp] theorem bucket_zero : bucket 0 = 0 := by rw [bucket_formula]; xtrop +cash
@[simp] theorem bucket_one : bucket 1 = δz := by rw [bucket_formula]; xtrop +cash
@[simp] theorem bucket_neg : bucket (-1) = -δz := by rw [bucket_formula]; xtrop +cash

theorem point_near {v : Temp I} (m : ∀ i, accuracy.Mod (v i)) (i) :
    v i =ₐ[accuracy.v] point (quant v) i := by
  rw [point_apply,quant_apply]; exact bucket_close (m i)

variable (e : Seats I)

theorem stamp_valid (v : Temp I) : Valid (stamp e (quant v)) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp; xtrop +cash only [bucket_bound (v i)]
  · rw [stamp_miss e _ _ k]; xtrop +cash

theorem stamp_change_valid (v w : Temp I) :
    Valid (stamp e (changeBy (quant v) (quant w))) := by
  intro b
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp; xtrop +cash only [bucket_bound (v i),bucket_bound (w i)]
  · rw [stamp_miss e _ _ k]; xtrop +cash

theorem stamp_change (v w : IV I) (b) :
    stamp e v b = stamp e w b + stamp e (changeBy v w) b := by
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp
  · simp [stamp_miss e _ _ k]

theorem tempZero_apply (i : I) : tempZero I i = 0 := by standardize; rfl

theorem stamp_zero (b) : stamp e (quant (tempZero I)) b = 0 := by
  rcases bank_cases e b with ⟨_,i,rfl⟩|k
  · simp [tempZero_apply]
  · rw [stamp_miss e _ _ k]

theorem stamp_moves (p : HPerm I) (v : Temp I) (b) :
    stamp e (quant (spin p v)) (bankSpin e p b) = stamp e (quant v) b := by
  apply stamp_spin
  intro i; rw [quant_apply,quant_apply,
    show spin p v (p i) = v i by standardize; simp]

end OAI.NumberTheory.RankCircuits.XTR.Player
