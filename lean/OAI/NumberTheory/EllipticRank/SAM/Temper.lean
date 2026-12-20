module
public import OAI.NumberTheory.EllipticRank.SAM.Merge
public import OAI.NumberTheory.EllipticRank.SAM.Bend
public import OAI.NumberTheory.EllipticRank.SAM.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {P p B : ℝˢ} {I D : NSA.Obj.{0}}

/-- Size of coefficient range: still a power-bounded cost in S, but
large enough to swamp child bound B. -/
structure Enough (c : Clock G) (B : ℝˢ) (n : ℕˢ) : Prop where
  mod : (n:ℝˢ) ≼ₐ[(c.S:ℝˢ)] 1
  large : B ≺ₐ[(c.q:ℝˢ)] n
  seed : Tiny c (HFin n)

theorem Room.enough (r : Room c B) : ∃ n, Enough c B n := by
  obtain ⟨k,m⟩ := r.mod
  rw [abs_one,mul_one,abs_of_pos (show 0 < B by trop [r.low]), abs_of_pos (by trop),max_eq_right (by trop)] at m
  refine ⟨c.S^(k+1),⟨by rw [hnatCast_pow]; exact pow_mod _ _,?_,?_⟩⟩
  · rw [hnatCast_pow,pow_succ]
    trop only [m,r.low]
  · let d : ℕˢ := c.t * ((k:ℕˢ)+1)
    rw [show c.S^(k+1) = 2^d by
      unfold d
      change (2^c.t : ℕˢ)^(k+1) = _
      standardize; simp [pow_mul]]
    refine ⟨d,Bits.fin d,?_⟩
    unfold d; xrtrop +cash only [nat_bdd k]

variable {n : ℕˢ}

theorem Enough.small (e : Enough c B n) : G.Small (HFin n) :=
  Scale.small_hFin (by trop only [e.mod])

theorem Enough.slim (e : Enough c B n) : Slim c (Coeff c n) :=
  e.seed.deck (by trop)

variable {X Z : C.Obj} {r : Rig I D c X Z} {h : G.R}
open Flag

theorem fee_cap (L : r.Laser P p h) (room : Room c B) (w : Ray I)
    (pose : Pose c P B w) {F : X.Flag} (hf : F.Within 0 1) :
    r.fee w F ≤ 2 * G.res B * G.res P := by
  have sq : (F.norm * (r.warm w).norm)^2 ≤ (G.res B * G.res P)^2 := by
    rw [mul_pow]
    apply (mul_le_mul ((norm_unit hf).trans L.dim_x)
      (L.warm_norm room pose) (sq_nonneg _) ((sq_nonneg _).trans
        ((norm_unit hf).trans L.dim_x))).trans
    exact le_of_eq (by ring)
  have a := abs_le.mp (pair_CS F (r.warm w))
  have b := abs_le.mp (pair_CS F (r.cold w))
  rw [←(r.axis _).norm_eq] at b
  have nn : 0 ≤ G.res B * G.res P :=
    mul_nonneg (by rtrop only [room.modG,room.low]) (X.dim_nonneg.trans L.dim_x)
  rw [Rig.fee,width]
  linarith only [a,b,le_of_sq_le_sq sq nn]

private theorem temper_tick (v : OK c P) (L : r.Laser P p h) (room : Room c B)
    (e : Enough c B n)
    [G.Small (HFin n)] [Nonempty (HFin n)]
    (W : Rays c I) (pose : ∀ i, Pose c P B (W i)) (b : Coeff c n) (i : HFin c.q)
    {F : X.Flag} (hf : F.Within 0 1) :
    ravg (fun t : HFin n => r.fee (W i)
      (r.spin (testRay W b i (hval t+1)) F)) ≤ₐ[c.d] 0 := by

  have pS : 0 ≤ (c.S:ℝˢ) := by trop
  have mS : G.Mod c.S := by trop
  have r1 := room.bigger e.mod
  have k := bend F (n:=n)
    (fun t a => unit c * r.read (testRay W b i t) a)
    (fun t => r.warm (testRay W b i t)) (fun t => r.cold (testRay W b i t))
    (by legal) (by legal)
    (fun _ l => L.warm r1 (test_pose pose _ _ l))
    (fun _ l => (L.cold r1 (test_pose pose _ _ l)).congr (by simp))
    ((L.warm room (pose i)).scale pS mS)
    (((L.cold room (pose i)).scale pS mS).congr (by simp))
    (fun t _ a => by simp only [Rig.read_eq,test_succ,hnatCast_add,hnatCast_mul]; ring)
  simp only [width_scale pS] at k
  rw [ravg_mul _ (by legal),mul_div_assoc] at k
  have q : r.fee (W i) F / G.res n ≺ₐ[c.d] 1 := by
    rtrop only [v.res,room.low,room.mod,e.mod,e.large,fee_cap L room _ (pose i) hf,
      r.fee_nonneg (W i) F]
  unfold Rig.fee Rig.spin at *
  rtrop only [q,k,norm_unit hf,L.dim_x,v.res]

/-- Random merge return has negligible mean width against each child.
Use bend averaged over just that coefficient; step scaled by S to absorb
the additive squared-norm fee. -/
theorem temper (v : OK c P) (L : r.Laser P p h) (room : Room c B)
    (e : Enough c B n) [Testable (Coeff c n)] [Nonempty (Coeff c n)]
    (W : Rays c I) (pose : ∀ i, Pose c P B (W i)) (i : HFin c.q)
    {F : X.Flag} (hf : F.Within 0 1) :
    ravg (fun b : Coeff c n => r.fee (W i) (r.spin (merge W b) F)) ≤ₐ[c.d] 0 := by
  have := e.small
  have := e.seed.ne
  rw [Deck.refresh (hval i) (fun b : Coeff c n => r.fee (W i) (r.spin (merge W b) F))]
  focus_sum; intro b
  simp only [merge_write]
  exact temper_tick v L room e W pose b i hf

end OAI.NumberTheory.EllipticRank.SAM
