module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.State

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}


namespace Cone
lemma zero (h : Cone K) : 0 ∈ K := by
  obtain ⟨x,hx⟩ := h.thick
  simpa using h.smul le_rfl (interior_subset hx)

lemma add_int (h : Cone K) (hx : x ∈ K) (hy : y ∈ interior K) : x+y ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  have h' : ∀ᶠ z in 𝓝 (x+y), z-x ∈ K :=
    (show Continuous (fun z => z-x) by fun_prop).continuousAt.eventually
      (by simpa using mem_interior_iff_mem_nhds.mp hy)
  filter_upwards [h'] with z hz
  simpa using h.add hx hz

lemma smul_int (h : Cone K) {a : ℝ} (ha : 0 < a) (hx : x ∈ interior K) :
    a • x ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  have h' : ∀ᶠ z in 𝓝 (a • x), a⁻¹ • z ∈ K :=
    (show Continuous (fun z : V => a⁻¹ • z) by fun_prop).continuousAt.eventually
      (by simpa [ha.ne'] using mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [h'] with z hz
  simpa [ha.ne'] using h.smul ha.le hz

end Cone

namespace State

lemma b_eq (s : State V) (x y) : s.b x y = s.e x y + s.h x y - s.g x y := rfl

lemma d_eq (s : State V) (x) : s.d x = s.w x - s.e x x - s.h x x := by
  rw [d, r, b_eq]; ring

lemma w_add (s t : State V) (x) : (s+t).w x = s.w x + t.w x :=
 rfl

lemma w_scale (a : ℝ) (s : State V) (x) : (a • s).w x = a * s.w x :=
 rfl

@[fun_prop] lemma w_cont (x : V) : Continuous (fun s : State V => s.w x) :=
  by unfold w; fun_prop

lemma e_add (s t : State V) : (s+t).e = s.e + t.e :=
 rfl

lemma e_scale (a : ℝ) (s : State V) : (a • s).e = a • s.e :=
 rfl

@[fun_prop] lemma e_cont : Continuous (fun s : State V => s.e) :=
  by unfold e; fun_prop

lemma g_add (s t : State V) : (s+t).g = s.g + t.g :=
 rfl

lemma g_scale (a : ℝ) (s : State V) : (a • s).g = a • s.g :=
 rfl

@[fun_prop] lemma g_cont : Continuous (fun s : State V => s.g) :=
  by unfold g; fun_prop

lemma h_add (s t : State V) : (s+t).h = s.h + t.h :=
 rfl

lemma h_scale (a : ℝ) (s : State V) : (a • s).h = a • s.h :=
 rfl

@[fun_prop] lemma h_cont : Continuous (fun s : State V => s.h) :=
  by unfold h; fun_prop

lemma r_add (s t : State V) (x) : (s+t).r x = s.r x + t.r x :=
 by simp only [r,w_add,g_add,Form.add_app]; ring

lemma r_scale (a : ℝ) (s : State V) (x) : (a • s).r x = a * s.r x :=
 by simp only [r,w_scale,g_scale,Form.smul_app]; ring

@[fun_prop] lemma r_cont (x : V) : Continuous (fun s : State V => s.r x) :=
  by unfold r; fun_prop

lemma b_add (s t : State V) : (s+t).b = s.b + t.b :=
 by rw [b,b,b,e_add,h_add,g_add]; abel

lemma b_scale (a : ℝ) (s : State V) : (a • s).b = a • s.b :=
 by rw [b,b,e_scale,h_scale,g_scale]; rw [smul_sub,smul_add]

@[fun_prop] lemma b_cont : Continuous (fun s : State V => s.b) :=
  (e_cont.add h_cont).sub g_cont

lemma d_add (s t : State V) (x) : (s+t).d x = s.d x + t.d x :=
 by simp only [d,r_add,b_add,Form.add_app]; ring

lemma d_scale (a : ℝ) (s : State V) (x) : (a • s).d x = a * s.d x :=
 by simp only [d,r_scale,b_scale,Form.smul_app]; ring

@[fun_prop] lemma d_cont (x : V) : Continuous (fun s : State V => s.d x) :=
  by unfold d; fun_prop

end State

namespace Refines

lemma trans {u} (h : Refines K s t) (g : Refines K t u) : Refines K s u :=
  ⟨h.e_eq.trans g.e_eq, fun x => (h.w_le x).trans (g.w_le x),
    fun x => (h.g_le x).trans (g.g_le x), fun hx hy => (h.h_le hx hy).trans (g.h_le hx hy)⟩

end Refines

namespace Legal

lemma w_ge (h : Legal K s) (hx : x ∈ K) : s.g x x ≤ s.w x :=
  sub_nonneg.mp (h.r_pos hx)

lemma w_pos (h : Legal K s) (x : V) : 0 ≤ s.w x := by
  by_cases hx : x ∈ K
  · exact (h.g_pos x).trans (h.w_ge hx)
  · exact (h.off hx).ge

lemma r_smul (h : Legal K s) (hx : x ∈ K) {a : ℝ} (ha : 0 ≤ a) :
    s.r (a • x) = a^2 * s.r x := by
  simp [State.r, h.w_smul hx ha]; ring

lemma d_smul (h : Legal K s) (hx : x ∈ K) {a : ℝ} (ha : 0 ≤ a) :
    s.d (a • x) = a^2 * s.d x := by
  simp [State.d, h.r_smul hx ha]; ring

lemma d_zero (h : Legal K s) (c : Cone K) : s.d 0 = 0 := by
  simpa using h.d_smul c.zero (le_refl 0)

lemma d_add (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K) :
    s.d x ≤ s.d (x+y) := by
  by_contra! hneg
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (s.b y y / (s.d x - s.d (x+y))))
  obtain ⟨hn, hn'⟩ := max_lt_iff.mp hn
  have hn' := (div_lt_iff₀ (sub_pos.mpr hneg)).mp hn'
  have hd (k : ℕ) : s.d ((n:ℝ) • x) - k * s.b y y ≤ s.d ((n:ℝ) • x + (k:ℝ) • y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hu := c.add (c.smul hn.le hx) (c.smul (Nat.cast_nonneg k) hy)
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
      generalize (n:ℝ) • x + (k:ℝ) • y = z at *
      rw [add_mul, one_mul, ← sub_sub]
      refine (sub_le_sub_right ih _).trans ?_
      simp only [State.d,Form.add1,Form.add2,s.b.sym y z]
      linarith [h.euler hu hy]
  have hi := hd n
  rw [← smul_add, h.d_smul hx hn.le,h.d_smul (c.add hx hy) hn.le] at hi
  linarith [mul_lt_mul_of_pos_left hn' hn]

lemma d_pos (h : Legal K s) (c : Cone K) (hx : x ∈ K) : 0 ≤ s.d x := by
  simpa [h.d_zero c] using h.d_add c c.zero hx

lemma r_add_flat (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K)
    (fy : s.r y = 0) : s.r (x+y) ≤ s.r x := by
  by_contra! hn
  obtain ⟨a,al,au⟩ := exists_between ((div_lt_one (by linarith [h.r_pos hx])).mpr hn)
  have al' := (div_lt_iff₀ (by linarith [h.r_pos hx])).mp al
  have ax : 0 < a := pos_of_mul_pos_left (lt_of_le_of_lt (h.r_pos hx) al') (h.r_pos (c.add hx hy))
  have by' : 0 < 1-a := by linarith
  have ht := h.convex (c.smul (inv_nonneg.mpr ax.le) hx) (c.smul (inv_nonneg.mpr by'.le) hy)
    ax.le by'.le (by ring)
  rw [smul_inv_smul₀ ax.ne',smul_inv_smul₀ by'.ne', h.r_smul hx (by positivity),
      h.r_smul hy (by positivity),fy,mul_zero,mul_zero,add_zero] at ht
  have he := mul_le_mul_of_nonneg_left ht ax.le
  exact al'.not_ge (by simpa [← mul_assoc, ← sq, ← mul_pow,ax.ne'] using he)

lemma r_add_bound (h : Legal K s) (c : Cone K) (hx : x ∈ K) (hy : y ∈ K) :
    s.r (x+y) ≤ 2*(s.r x + s.r y) := by
  have ht := h.convex hx hy (show 0 ≤ 1/2 by norm_num) (show 0 ≤ 1/2 by norm_num) (by norm_num)
  rw [← smul_add, h.r_smul (c.add hx hy) (by norm_num)] at ht
  linarith

lemma curvature_bound (h : Legal K s) (g : Legal K t) (c : Cone K)
    (ref : Refines K s t) (hx : x ∈ K) (hy : y ∈ interior K)
    (fx : s.r x = 0) (fy : t.r y = 0) (eq : t.w y = s.w y) :
    s.r y ≤ t.g (y-x) (y-x) - s.g (y-x) (y-x) := by
  let D : Form V := t.g - s.g
  have hy' := interior_subset hy
  have orig : s.r y = D y y := by
    simp [State.r, D]
    unfold State.r at fy
    linear_combination fy - eq
  suffices ha : D y x ≤ 0 by
    change _ ≤ D (y-x) (y-x)
    rw [orig,D.sub1,D.sub2,D.sub2,D.sym x y]
    linarith [show 0 ≤ D x x from sub_nonneg.mpr (ref.g_le x)]
  have hev : ∀ᶠ a in 𝓝[>] (0:ℝ), y - a • x ∈ K := by
    apply (show Tendsto (fun a : ℝ => y - a • x) (𝓝[>] 0) (𝓝 (y-(0:ℝ) • x)) from
      (show Continuous _ by fun_prop).continuousAt.mono_left nhdsWithin_le_nhds).eventually
    simpa using mem_interior_iff_mem_nhds.mp hy
  obtain ⟨a,ha,hz⟩ := ((eventually_mem_nhdsWithin.and hev)).exists
  change 0 < a at ha
  by_contra! pos
  have he : ∀ᶠ b in 𝓝[>] (0:ℝ), b*(t.r (y-a • x)+a^2*D x x)<2*a*D y x := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact gt_mem_nhds (show 0*(t.r (y-a • x)+a^2*D x x)<2*a*D y x from by rw [zero_mul]; positivity)
      |> (continuous_id'.mul continuous_const).continuousAt.eventually
  obtain ⟨b,⟨hb,hb'⟩,bound⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).and he).exists
  let z := y - (b*a) • x
  have zs : z = b • (y-a • x) + (1-b) • y := by
    unfold z; rw [smul_sub,sub_smul,one_smul,smul_smul]; abel
  have zy : (1-b) • y ∈ K := c.smul (by linarith) hy'
  have zk : z ∈ K := zs ▸ c.add (c.smul hb.le hz) zy
  have hi : D y y ≤ D z z + b^2*t.r (y-a • x) := calc
    _ = s.r (z + (b*a) • x) := by simpa [z] using orig.symm
    _ ≤ s.r z := h.r_add_flat c zk (c.smul (by positivity) hx)
        (by rw [h.r_smul hx (by positivity),fx,mul_zero])
    _ ≤ D z z + t.r z := by
        simp only [D,Form.sub_app,State.r]
        linarith [ref.w_le z]
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        rw [zs,← g.r_smul hz hb.le]
        exact g.r_add_flat c (c.smul hb.le hz) zy
          (by rw [g.r_smul hy' (by linarith),fy,mul_zero])
  simp only [z,Form.sub1,Form.sub2,Form.smul1,Form.smul2,D.sym x y] at hi
  linarith [mul_lt_mul_of_pos_left bound hb]

end Legal
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
