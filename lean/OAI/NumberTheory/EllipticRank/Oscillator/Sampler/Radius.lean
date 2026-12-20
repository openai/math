module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Fade

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Radio

theorem info_draw : info (DrawSpace E) ≤ Q 976 := by
  rw [DrawSpace,info_prod,Coupon,info_prod,HalfSlip,info_prod,Coin,info_pow_two]
  trop [hlog_two,info_packet_bound E]

@[internal] def tapSlip (E : EC.Env) (j : ℕˢ) : Feed E ⟶ᵢ DrawSpace E :=
  coupons (iid _) j

variable {j : ℕˢ}

theorem tap_uniform (h : j < 2^spool) : hUniform (tapSlip E j) := by
  have p : j < slips := by rwa [spool_count]
  standardize with p
  simp only [dite_eq_left p]
  refine Indep.uniform_pair (Indep.fst_snd.of (.refl _) (fun _ _ e => congrFun e _))
    Uniform.fst ?_
  exact Uniform.snd.comp (uniform_coordinate (T:=fun _ => _) _)

theorem coupon_h (s : Draw E B) (h : j < 2^spool) :
    hH (coupons s j) = hH s := by
  have e := tap_uniform (E:=E) h
  standardize with e; exact e.H_comp s

open Arena.Pt

theorem Quarry.note_radius (q : Quarry E V) (p : V.Pt)
    {X : Read E B} (x : WideArrow X) :
    (p + q.note X).d p ^ 2 ≤ topS.res (W * hH X) := by
  rw [← q.note_sq x]
  exact pow_le_pow_left₀ (d_nonneg ..) (by simpa using d_add p p (q.note X) 0) _

namespace Console

variable (c : Console E V) {s : Draw E B}

theorem coupon_radius (x : WideArrow s) (hj : j < 2^spool) :
    (c.center + c.note (coupons s j)).d c.center ^ 2 ≤ topS.res (W * hH s) := by
  rw [← coupon_h _ hj]
  exact c.note_radius _ (coupon_wide x hj)

theorem width_spool (x : WideArrow s) :
    c.width s spool ^ 2 ≤ 4 * topS.res (W * hH s) := by
  rw [width,line,node_leaf,node_leaf]
  have u : (1:ℕˢ) < 2^spool := by
    rw [← spool_count]
    exact_mod_cast (show (1:ℝˢ) < slips by trop)
  generalize a : c.center + c.note (coupons s 0) = A'
  generalize b : c.center + c.note (coupons s 1) = B'
  have p := c.coupon_radius x u
  have q := c.coupon_radius x (show (0:ℕˢ)<_ from zero_lt_one.trans u)
  rw [b] at p; rw [a] at q
  have d := d_triangle A' c.center B'
  rw [d_comm c.center B'] at d
  linarith only [pow_le_pow_left₀ (d_nonneg ..) d 2,p,q,
    sq_nonneg (A'.d c.center - B'.d c.center)]

theorem sample_radius [Oven V] (x : WideArrow s) :
    (c.sample s).d c.center ^ 2 ≤ topS.res (W * hH s) := by
  obtain ⟨j,hj,e⟩ := worse_d spool_full
    (f:=fun i => c.center + c.note (coupons s i))
    (g:=fun _ => c.center) (by legal) (by legal)
  rw [bake_const spool_full] at e
  exact (pow_le_pow_left₀ (d_nonneg ..) e _).trans (c.coupon_radius x hj)
