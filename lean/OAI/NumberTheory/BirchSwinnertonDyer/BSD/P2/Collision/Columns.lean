module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Localize


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Real NumberField
open scoped Classical

namespace BSD.P2.Collision

/-- Two columns over F, second coordinates nonzero. -/
structure Columns (F : Level) where
  r : F
  m : F
  s : F
  t : F
  m_ne : m ≠ 0
  t_ne : t ≠ 0
  det : r*t - s*m = 1
  unit (u : FPlace F) :
    let v := (gauge F (.finite u)).av
    v r ≤ 1 ∧ v m ≤ 1 ∧ v s ≤ 1 ∧ v t ≤ 1

namespace Columns
variable {F : Level} (c : Columns F)

def x : F := c.r / c.m
def y : F := c.s / c.t

lemma difference : c.x - c.y = 1 / (c.m * c.t) := by
  rw [x,y, div_sub_div _ _ c.m_ne c.t_ne, mul_comm c.m c.s, c.det]


lemma ne : c.x ≠ c.y := by
  rw [← sub_ne_zero,difference]
  exact div_ne_zero one_ne_zero (mul_ne_zero c.m_ne c.t_ne)

end Columns

variable {F : Level}

abbrev ag (F : Level) (v : IPlace F) := gauge F (.infinite v)

def embed (F : Level) (v : IPlace F) := v.toInfinite.embedding

lemma arch_norm (v : IPlace F) (x : F) :
    (ag F v).av x = ‖embed F v x‖ := by
  rw [gauge_norm,embed,InfinitePlace.norm_embedding_eq]
  exact v.norm_eq _

lemma dense_embed (v : IPlace F) : DenseRange (embed F v) := by
  let S := (embed F v).fieldRange
  rcases Complex.subfield_eq_of_closed S.isClosed_topologicalClosure with h|h
  · exfalso
    apply (InfinitePlace.isComplex_iff.mp (IsTotallyComplex.isComplex v.toInfinite))
    unfold ComplexEmbedding.IsReal IsSelfAdjoint
    ext1 x
    change star (embed F v x) = embed F v x
    obtain ⟨y,hy⟩ := h ▸ S.le_topologicalClosure (show embed F v x ∈ S from ⟨x,rfl⟩)
    rw [← hy]
    simp
  · intro x
    change x ∈ S.topologicalClosure
    rw [h]
    trivial

abbrev sun (F : Level) (v : IPlace F) := (Cell.place F (.infinite v)).pole

lemma sun_valid (F : Level) (v : IPlace F) : (sun F v).Valid F :=
  ⟨Cell.isPin_place _ _, Cell.atLevel _⟩

lemma sun_width (F : Level) (v : IPlace F) : 0 < (sun F v).width := by
  rw [Cell.width_pole]
  exact Cell.mass_pos _

lemma sun_down (v w : IPlace F) :
    (sun F v).down F (.infinite w) = if w = v then 1 else 0 := by
  simp [sun,Pole.down_place]

private lemma bend (F : Level) (v : IPlace F) :
    ∃ C : ℕ, ∀ᶠ h : ℝ in atTop, ∀ f : IPlace F → F, ∃ y : F,
      (∀ u : FPlace F, (gauge F (.finite u)).av y ≤ 1) ∧
      (ag F v).av (y - f v) ≤ h^C ∧
      ∀ w ≠ v, (ag F w).av (y - f w) ≤ (h^40)⁻¹ := by
  obtain ⟨C,hC⟩ := exists_nat_gt (80 / (sun F v).width)
  let p := (C:ℝ) • sun F v - (80:ℝ) • Pole.H
  have hp : p.Valid F := ((sun_valid F v).smul _).sub (Pole.Valid.H.smul _)
  have hw : 0 < p.width := by simpa [p] using (div_lt_iff₀ (sun_width F v)).mp hC
  refine ⟨C,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp tendsto_log_atTop).eventually
    (lattice_round hp hw),eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
    with h hround hpos hlog f
  let g : Place F → F
    | .finite _ => 0
    | .infinite w => f w
  obtain ⟨y,hy⟩ := hround g (fun _ => rfl)
  simp only [Function.comp_apply,p,Pole.down_sub,Pole.down_smul,down_H] at hy
  refine ⟨y,fun u => ?_,?_,fun w hw => ?_⟩
  · simpa [g,sun,Pole.down_place] using hy (.finite u)
  · refine (hy (.infinite v)).trans ?_
    rw [sun_down, _root_.ite_eq_left rfl, gauge_infinite,mul_one,mul_one]
    conv_rhs => rw [← exp_log hpos, ← exp_nat_mul]
    rw [exp_le_exp]
    nlinarith [Nat.floor_le (show 0 ≤ log h by linarith)]
  · refine (hy (.infinite w)).trans ?_
    rw [sun_down,_root_.ite_eq_right hw,gauge_infinite]
    conv_rhs => rw [← exp_log hpos, ← exp_nat_mul, ← exp_neg]
    rw [exp_le_exp]
    push_cast
    linarith [Nat.lt_floor_add_one (log h)]

/-- Bounds for the columns themselves. -/
structure Outline (v : IPlace F) (h : ℝ) (c : Columns F) : Prop where
  m_win (w : IPlace F) : (ag F w).av c.m ∈ Set.Icc (h^6) (2*h^6)
  x_win : (ag F v).av c.x ∈ Set.Icc (1-(h^5)⁻¹) (1+(h^5)⁻¹)
  t_win : (ag F v).av c.t ∈ Set.Icc (exp h/2) (2*exp h)
  x_far (w : IPlace F) : w ≠ v → (ag F w).av c.x ≤ h⁻¹
  t_far (w : IPlace F) : w ≠ v → (ag F w).av c.t ≤ (h^30)⁻¹

private lemma arch_two (w : IPlace F) : (ag F w).av 2 = 2 := by
  norm_num [arch_norm,map_ofNat]

private lemma pow_two (x : ℝ) (hx : 1 ≤ x) : ∃ n : ℕ, (2:ℝ)^n ∈ Set.Icc x (2*x) := by
  obtain ⟨n,h,h'⟩ := exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
  exact ⟨n+1,h'.le,by rw [pow_succ']; gcongr⟩

private lemma first_column (F : Level) :
    ∀ᶠ h : ℝ in atTop, ∀ q : IPlace F → F,
      ∃ r m s t : 𝓞 F, (r:F)*t - (s:F)*m = 1 ∧
        (∀ w : IPlace F, (ag F w).av m ∈ Set.Icc (h^6) (2*h^6)) ∧
        ∀ w : IPlace F, (ag F w).av (r / (m:F) - q w) ≤ (h^5)⁻¹ / 4 := by
  obtain ⟨C,hC,hround⟩ := round_arch F
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (8*C)] with h hh hh' q
  have h1 : 1 ≤ h := by linarith
  obtain ⟨n,hn⟩ := pow_two (h^6) (one_le_pow₀ h1)
  let m : 𝓞 F := 2^n
  obtain ⟨z,hz⟩ := hround (fun w => (m*q w - 1)/2)
  let r := 1 + 2*z
  obtain ⟨t,s,ht⟩ := show IsCoprime r m from IsCoprime.pow_right ⟨1,-z,by dsimp [r];ring⟩
  have mp : (m:F) ≠ 0 := by simp [m]
  have me (w : IPlace F) : (ag F w).av m = 2^n := by simp [m,map_ofNat,arch_two]
  refine ⟨r,m,-s,t,?_,fun w => (me w).symm ▸ hn,fun w => ?_⟩
  · simpa [mul_comm] using congrArg (fun a : 𝓞 F => (a:F)) ht
  have hr : (r:F) = 1 + 2*z := by simp [r,map_ofNat]
  rw [show r / (m:F) - q w = 2 * (z - (m*q w-1)/2)/m by rw [hr]; field_simp; ring,
    map_div₀, map_mul, arch_two,me]
  calc
    _ ≤ 2*C / h^6 := by
      gcongr
      · exact hz w
      · exact hn.1
    _ ≤ (h^5)⁻¹ / 4 := by field_simp; linarith

private lemma second_column (F : Level) (v : IPlace F) :
    ∀ᶠ h : ℝ in atTop, ∀ r m s t : 𝓞 F, (r:F)*t - (s:F)*m = 1 →
      (∀ w : IPlace F, (ag F w).av m ∈ Set.Icc (h^6) (2*h^6)) →
      ∃ c : Columns F, c.r = r ∧ c.m = m ∧
        (ag F v).av c.t ∈ Set.Icc (exp h/2) (2*exp h) ∧
        ∀ w ≠ v, (ag F w).av c.t ≤ (h^30)⁻¹ := by
  obtain ⟨C,hC⟩ := bend F v
  filter_upwards [eventually_ge_atTop 2, hC, (tendsto_exp_div_pow_atTop (C+6)).eventually
    (eventually_ge_atTop 6)] with h hh hb he r m s t heq hm
  obtain ⟨z,hz⟩ := (dense_embed v).exists_dist_lt (exp h) zero_lt_one
  let g (w : IPlace F) := if w = v then z else 0
  let f (w : IPlace F) := (g w - t)/m
  obtain ⟨a,ha,hv,hw⟩ := hb f
  let s' := s + a*r
  let t' := t + a*m
  have hm' : (m:F) ≠ 0 := (ag F v).av.pos_iff.mp ((hm v).1.trans_lt' (by positivity))
  have eq (w) : (ag F w).av (t' - g w) = (ag F w).av (a-f w) * (ag F w).av m := by
    rw [← map_mul, sub_mul]
    dsimp only [t',f]
    rw [div_mul_cancel₀ _ hm']
    congr 1
    ring
  have hv' : (ag F v).av t' ∈ Set.Icc (exp h / 2) (2*exp h) := by
    have e := mul_le_mul hv (hm v).2 ((ag F v).av.nonneg _) (by positivity)
    rw [← eq,arch_norm,map_sub,show g v = z by simp [g]] at e
    rw [arch_norm]
    have d := dist_triangle (embed F v t') (embed F v z) (exp h)
    rw [dist_comm] at hz
    have r := (abs_norm_sub_norm_le ..).trans
      ((dist_eq_norm ..).symm.trans_le (d.trans (add_le_add
        ((dist_eq_norm ..).trans_le e) hz.le)))
    rw [Complex.norm_real, norm_eq_abs,abs_of_pos (exp_pos _),abs_le] at r
    have hs := one_le_pow₀ (show 1 ≤ h by linarith) (n := C+6)
    rw [le_div_iff₀ (by positivity)] at he
    rw [pow_add] at hs he
    constructor <;> linarith only [r.1,r.2,hs,he]
  have ht' := (ag F v).av.pos_iff.mp (hv'.1.trans_lt' (by positivity))
  refine ⟨⟨r,m,s',t',hm',ht',?_,?_⟩,rfl,rfl,hv',?_⟩
  · dsimp [s',t']
    linear_combination heq
  · intro u
    let G := gauge F (.finite u)
    have good (x y : 𝓞 F) : G.av (x + a*y) ≤ 1 := by
      refine (G.ultra (gauge_finite u) ..).trans (max_le (gauge_int _ _) ?_)
      rw [map_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (G.av.nonneg _) (ha u)) (gauge_int ..)
    exact ⟨gauge_int ..,gauge_int ..,good s r,good t m⟩
  · intro w ne
    have e := mul_le_mul (hw w ne) (hm w).2 ((ag F w).av.nonneg _) (by positivity)
    rw [← eq,show g w = 0 by simp [g,ne],sub_zero] at e
    refine e.trans ?_
    field_simp
    exact hh.trans (le_self_pow₀ (by linarith) (by decide))

private lemma one_pair (F : Level) (v : IPlace F) :
    ∀ᶠ h : ℝ in atTop, ∀ ξ : ℂ, ‖ξ‖ = 1 → ∃ c : Columns F,
      Outline v h c ∧ dist ξ (embed F v c.x) < (h^5)⁻¹ := by
  filter_upwards [eventually_ge_atTop 2, first_column F, second_column F v] with h hh h₁ h₂ ξ hξ
  obtain ⟨z,hz⟩ := (dense_embed v).exists_dist_lt ξ (show 0 < (h^5)⁻¹/4 by positivity)
  obtain ⟨r,m,s,t,he,hm,hr⟩ := h₁ (fun w => if w = v then z else 0)
  obtain ⟨c,er,em,hv,hw⟩ := h₂ r m s t he hm
  have e : c.x = r/(m:F) := by rw [Columns.x,er,em]
  have hc : dist ξ (embed F v c.x) < (h^5)⁻¹ := by
    have hr' := hr v
    rw [← e,_root_.ite_eq_left rfl,arch_norm,map_sub, ← dist_eq_norm,dist_comm] at hr'
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le hz hr').trans_le
      (by linarith [show 0 ≤ (h^5)⁻¹ by positivity]))
  refine ⟨c, ⟨by rwa [em], ?_, hv, ?_,hw⟩,hc⟩
  · rw [arch_norm]
    have := (abs_norm_sub_norm_le ξ (embed F v c.x)).trans
      ((dist_eq_norm ..).symm.trans_le hc.le)
    rw [hξ,abs_le] at this
    constructor <;> linarith
  · intro w hw
    have hr' := hr w
    rw [← e,_root_.ite_eq_right hw,sub_zero] at hr'
    refine hr'.trans ?_
    field_simp
    linarith [one_le_pow₀ (show 1 ≤ h by linarith) (n := 4)]

/-- Columns covering the unit circle by the required mesh. -/
structure Mesh (v : IPlace F) (h : ℝ) (s : Finset (Columns F)) : Prop where
  outline (c) : c ∈ s → Outline v h c
  net (z : ℂ) : ‖z‖ = 1 → ∃ c ∈ s, ‖z - embed F v c.x‖ ≤ (h^5)⁻¹

lemma Mesh.nonempty {v : IPlace F} {h s} (hm : Mesh v h s) : s.Nonempty := by
  obtain ⟨c,hc,-⟩ := hm.net 1 norm_one
  exact ⟨c,hc⟩

lemma mesh (F : Level) (v : IPlace F) : ∀ᶠ h : ℝ in atTop, ∃ s, Mesh v h s := by
  filter_upwards [one_pair F v] with h hp
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:ℂ) 1).elim_finite_subcover
    (fun c : {c // Outline v h c} => Metric.ball (embed F v c.1.x) ((h^5)⁻¹))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => by
      obtain ⟨c,hc,h⟩ := hp z (by simpa using hz)
      exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,h⟩)
  refine ⟨s.image Subtype.val,fun c hc => ?_,fun z hz => ?_⟩
  · obtain ⟨c,-,rfl⟩ := Finset.mem_image.mp hc
    exact c.2
  · obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (hs (show z ∈ Metric.sphere 0 1 by simpa))
    exact ⟨c.1,Finset.mem_image_of_mem _ hc, (dist_eq_norm ..).symm.trans_le
      (Metric.mem_ball.mp h).le⟩

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
