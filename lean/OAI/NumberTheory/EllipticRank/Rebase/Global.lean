module
public import OAI.NumberTheory.EllipticRank.Rebase.Wind
public import OAI.NumberTheory.EllipticRank.Rebase.SplitKit
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}

theorem leak_pad {V W U : Y.Sub} (h : V ≤ W ⊔ U) :
    V.leak U ≤ W.leak U := by
  have := Sub.leak_mono_left h U
  rwa [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero] at this

/-- Strip digits over a short sequence of shifts. -/
theorem winddown {U : X.Sub} {V : Y.Sub} {n : ℕˢ} (hn : G.Mod n)
    {g : Y ⟶ₕ Y} (gv : g.image V ≤ V)
    (p : ℕˢ → (Y ⟶ₕ Y)) (start : p 0 = Hom.id _)
    (step : ∀ i, p (i+1) = (p i).comp g) (stop : p n = 0)
    (f : ℕˢ → (X ⟶ₕ Y))
    (digit : ∀ i, ∃ t : X ⟶ₕ Y, t.image U ≤ V ∧ f i = t + g.comp (f (i+1)))
    (lp : Legal p := by legal) (lf : Legal f := by legal) :
    (f 0).image U ≤ V := by
  have preserve (i : ℕˢ) (mi : G.Mod i) : (p i).image V ≤ V := by
    have down := Legal.descend (f := fun j => ((p j).image V).leak V) (by legal) mi
      (fun j _ => by
        rw [step,Hom.image_comp]
        exact Sub.leak_mono_left (Hom.image_mono _ gv) _)
    rw [start,image_identity,Sub.leak_self] at down
    exact Sub.leak_eq_zero.mp (le_antisymm down (Sub.leak_nonneg _ _))
  have climb : (((p 0).comp (f 0)).image U).leak V ≤ (((p n).comp (f n)).image U).leak V := by
    apply Legal.ascend (f := fun i => (((p i).comp (f i)).image U).leak V) (by legal) hn
    intro i hi
    apply leak_pad
    rw [Hom.image_le]
    intro _ x hx
    obtain ⟨t,h,e⟩ := digit i
    have pv := preserve i (by
      have : (0 : ℝˢ) ≤ i ∧ (i:ℝˢ) ≤ n := by
        standardize with hi; exact ⟨by positivity,by exact_mod_cast hi.le⟩
      trop)
    have v := pv ((p i).mem_image_of_mem (h (t.mem_image_of_mem hx)))
    rw [Hom.mem_preimage,e]
    exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hx,_,v,by rw [step]; simp [add_comm]⟩
  have nil : ((p n).comp (f n)).image U ≤ V := by
    rw [stop,Hom.image_le]; intro _ _ _; simp
  rw [Sub.leak_eq_zero.mpr nil,start,Hom.id_comp] at climb
  exact Sub.leak_eq_zero.mp (le_antisymm climb (Sub.leak_nonneg _ _))

end

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Global branch action on double-bar slot (use for canonical flight). -/
def branch₂ (s p A) := z.air.fly₂ s p (z.atPrime p A)
@[legal] theorem legal_branch₂ : Legal z.branch₂ := by unfold branch₂; legal

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem branch₂ {A} (a : z.OkB A) (ha : z.FliesB s p .canon .canon A) :
    (z.branch₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  obtain ⟨k,hk,stop⟩ := z.exists_stop hs hp
  obtain ⟨f,e,j⟩ := z.peel_chain p (z.sepBill s p) a
  have flies_next (i) : z.FliesB s p .canon .canon (f (i+1)) := by
    obtain ⟨F,hF,m⟩ := (j i).1
    rw [m, Params.liftPow, Plates.FliesB,z.atPrime_mul]
    exact z.flies_cleared (hF.okLocal p) s
  rw [← e]
  have keep : (z.wind₂ s p z.n).image (z.knot₂ U s p) ≤ z.knot₂ U s p :=
    u.ver₂_short hs hp (z.ok_powMat p z.n) (by
      have fe : z.fare p z.n = p.log := by
        have n := z.n_pos
        standardize with n; push_cast; field_simp
      trop)
  refine winddown hk keep (fun i => z.wind₂ s p (i*z.n)) ?_ ?_ stop
    (fun i => z.branch₂ s p (f i)) ?_
  · rw [show 0*z.n = 0 by standardize; simp, z.wind₂_zero hs hp]
  · intro i
    rw [show (i+1)*z.n = i*z.n+z.n by standardize; ring,z.wind₂_add hs hp]
  intro i
  obtain ⟨C,o,r,q⟩ := (j i).2
  have fly : z.FliesB s p .canon .canon (f i) := by
    have cases' : i = 0 ∨ ∃ l, i = l+1 := by
      standardize
      cases i <;> simp
    rcases cases' with eq|⟨l,eq⟩
    · rwa [eq,e]
    · rw [eq]; exact flies_next l
  have t := z.fliesB_mul
    (show z.FliesB s p .canon .canon (z.vert (z.powMat p z.n)) from z.flies_pow ..)
    (flies_next i)
  have c := z.fliesB_add fly (z.fliesB_neg t)
  rw [q, show C + z.liftPow p z.n (f (i+1)) + -(z.vert (z.powMat p z.n) * f (i+1)) = C by
    standardize; simp] at c
  refine ⟨z.branch₂ s p C, u.fly₂_branch hs hp (z.cheap_peel hp (by trop) o r) c, ?_⟩
  unfold Plates.branch₂
  rw [q,Params.liftPow,z.atPrime_add,z.breeze.fly₂_add hs hp c t,z.atPrime_mul,
    z.breeze.fly₂_mul hs hp (z.flies_pow ..) (flies_next i), ← z.air_power hs hp]

theorem ver₂ {A} (a : z.OK A) :
    (z.ver₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  rw [← z.air_vertical hs hp a]
  exact u.branch₂ hs hp ((z.okB_vert _).mpr a) (z.fliesV (a.integralAt p) s .canon)

end Sync
end OAI.NumberTheory.RankCircuits.Square
