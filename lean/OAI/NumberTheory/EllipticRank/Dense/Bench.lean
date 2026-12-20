module
public import OAI.NumberTheory.EllipticRank.Rebase.Peer
public import OAI.NumberTheory.EllipticRank.Dense.Harp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Bench
open Classical

abbrev Axis (n : ℕˢ) := HFin (n^2+1)
abbrev Row (n : ℕˢ) := Axis n ×ᵢ Axis n ×ᵢ Axis n

variable {n : ℕˢ}

@[internal] def step (i : Axis n) := (hval i : ℝˢ) / n

lemma round (hp : (0:ℝˢ) < n) (x : ℝˢ) (hx : 0 ≤ x) (h : x ≤ n) :
    (∃ i : Axis n, step i ≤ x ∧ x ≤ step i + (n:ℝˢ)⁻¹) ∧
    ∃ i : Axis n, x ≤ step i ∧ step i ≤ x + (n:ℝˢ)⁻¹ := by
  standardize with hp hx h
  have hi : x*n ≤ (n:ℝ)^2 := by rw [sq]; gcongr
  have lo : 0 ≤ x*n := mul_nonneg hx hp.le
  constructor
  · have a := Nat.floor_le lo
    refine ⟨⟨_,Nat.lt_succ_of_le ?_⟩,(div_le_iff₀ hp).mpr a,?_⟩
    · exact_mod_cast a.trans hi
    rw [← one_div, ← add_div]
    exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
  · refine ⟨⟨_,Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_)⟩,
      (le_div_iff₀ hp).mpr (Nat.le_ceil _), (div_le_iff₀ hp).mpr ?_⟩
    · push_cast; exact hi
    rw [add_mul,inv_mul_cancel₀ hp.ne']
    exact (Nat.ceil_lt_add_one lo).le

@[internal] def shape (a b t : ℝˢ) : Slot :=
  ★(if h : 0 < a ∧ a < b ∧ b ≤ 2*a ∧ 0 < t then
      (⟨⟨a,b,h.1,h.2.1⟩,t,h.2.2.2,h.2.2.1⟩ : Stamp) else default)

/-- Slot mesh. -/
@[internal] def chair (r : Row n) :=
  shape (step (ifst r)) (step (ifst (isnd r))) (step (isnd (isnd r)))

lemma shaped {a b t} (h : 0 < a ∧ a < b ∧ b ≤ 2*a ∧ 0 < t) :
    (shape a b t).a = a ∧ (shape a b t).b = b ∧ (shape a b t).t = t := by
  standardize with h; push_cast at h; rw [dite_eq_left h]; exact ⟨rfl,rfl,rfl⟩

lemma log (s : Slot) : s.ell = hlog s.b - hlog s.a := by
  standardize; exact Real.log_div s.pos'.ne' s.pos.ne'

/-- Inner mesh approximation. -/
lemma inside (G : Scale) (g : 1 ≺ₐ[G.v] (n:ℝˢ)) {s : Slot} (hs : s.Mod G)
    (w : G.res s.mu ≠ 0) :
    ∃ r : Row n, chair r ≤ s ∧ G.res (chair r).mu = G.res s.mu := by
  have hp : (0:ℝˢ) < n := by trop
  obtain ⟨i,ia,ib⟩ := (round hp s.a s.a_pos.le (by trop)).2
  obtain ⟨j,ja,jb⟩ := (round hp s.b s.b_pos.le (by trop)).1
  obtain ⟨k,ka,kb⟩ := (round hp s.t s.t_pos.le (by trop)).1

  refine ⟨ipair i (ipair j k),?_⟩
  simp only [chair,ifst_ipair,isnd_ipair]
  let t := shape (step i) (step j) (step k)
  change t ≤ s ∧ G.res t.mu = _
  have q : s.ell * s.a ≤ s.b - s.a := by
    -- as Rebase Peer
    standardize
    rw [← le_div_iff₀ s.pos, sub_div,div_self s.pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
  obtain ⟨ta,tb,tt⟩ : t.a = step i ∧ t.b = step j ∧ t.t = step k := shaped
    ⟨s.a_pos.trans_le ia,by rtrop,ja.trans (s.b_le.trans (mul_le_mul_of_nonneg_left ia zero_le_two)),
      by rtrop⟩
  have tsi : s.t =ₐ[G.v] t.t := by rw [tt]; trop only [ka,kb,g]
  have ell : s.ell =ₐ[G.v] t.ell := by
    rw [log,log]
    have a : hlog s.a =ₐ[G.v] hlog t.a := log_close s.a_pos t.a_pos hs.2.1 (by rw [ta]; trop only [ia,ib,g])
    have b : hlog s.b =ₐ[G.v] hlog t.b := log_close s.b_pos t.b_pos (by trop only [hs])
      (by rw [tb]; trop only [ja,jb,g])
    trop only [a,b]
  have me : s.mu =ₐ[G.v] t.mu := tsi.mul ell (by trop only [hs]) (by trop only [ell])
  rw [Slot.le_def,HB.subset]
  exact ⟨⟨⟨ia.trans ta.symm.le,tb.le.trans ja⟩,tt.le.trans ka⟩,by rtrop only [me,hs]⟩

end Bench

lemma Params.Extra.inner {z : Params} {s t} (hs : z.Extra s) (e : t ≤ s) : z.Extra t := by
  rw [Slot.le_def,HB.subset] at e
  exact ⟨e.2.trans hs.1,(inv_anti₀ s.a_pos e.1.1).trans hs.2.1,e.1.2.trans hs.2.2⟩

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable [Pages z] [PlusPage z]

/-- Restriction identifies slot cuts. -/
lemma inner_res (h : m.Full U) (hs : z.Extra s)
    (e : t ≤ s) (eq : z.G.res t.mu = z.G.res s.mu) (ht : m.Hear U t) :
    (z.res s t).Injective ∧ (z.res s t).image (m.reach U s.mu) = m.reach U t.mu := by
  have g := hs.inner e
  have surj : (z.res s t).Surjective := by
    have id := z.plus_res hs e (m.matinee g)
    rw [z.plus_ev_self g] at id
    intro _ y
    refine ⟨z.ev s t.mu y,?_⟩
    rw [← Hom.comp_apply,id,Hom.id_apply]
  have inj : (z.res s t).Injective := by
    rw [Hom.injective_iff_dim_le_rank,z.dim_V_mass (m.matinee hs), ← eq,
      ← z.dim_V_mass (m.matinee g)]
    exact Hom.surjective_iff_dim_le_rank.mp surj
  refine ⟨inj,Sub.eq_of_le_of_dim_ge ?_ ?_⟩
  · have a := z.plus_res hs e (m.matinee hs)
    rw [z.plus_ev_self hs,Hom.comp_id] at a
    rw [a]; exact ht.low h g (m.matinee hs) (by trop [hs.ports])
  · rw [inj.dim_image,h.length (m.matinee g),h.length (m.matinee hs),eq]

/-- Slot stability target. -/
def Tuned (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) :=
  m.Hear U s ∧ (z.Live s → ∀ A, z.CheapB A →
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu)

/-- Transport stability from mesh slot. -/
lemma tune (h : m.Full U) (hs : z.Extra s)
    {n : ℕˢ} (g : 1 ≺ₐ[z.G.v] (n:ℝˢ))
    (tune : ∀ r : Bench.Row n, z.Extra (Bench.chair r) → m.Tuned U (Bench.chair r)) :
    m.Tuned U s := by
  by_cases w : z.G.res s.mu = 0
  · have e : m.reach U s.mu = ⊤ := by
      apply Sub.eq_of_le_of_dim_ge le_top
      rw [Sub.dim_top,z.dim_V_mass (m.matinee hs),w,mul_zero]
      exact Sub.dim_nonneg _
    constructor
    · unfold Hear; rw [e]; exact le_top
    · intro _ _ _; rw [e]; exact le_top
  obtain ⟨r,e,eq⟩ := Bench.inside z.G g (by obtain ⟨_,_,_⟩ := hs; trop) w
  have k := tune r (hs.inner e)
  obtain ⟨inj,im⟩ := inner_res h hs e eq k.1
  constructor
  · unfold Hear
    rw [← Sub.leak_eq_zero,← inj.leak_image,im,← Hom.image_comp,z.plus_res hs e m.stage,
      Sub.leak_eq_zero]
    exact k.1
  · intro l A c
    rw [← Sub.leak_eq_zero,← inj.leak_image,← Hom.image_comp,z.res_br l e c,
      Hom.image_comp,im,Sub.leak_eq_zero]
    exact k.2 (l.mono e) A c

end Marquee
end OAI.NumberTheory.RankCircuits.Square
