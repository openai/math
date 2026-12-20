module
public import OAI.NumberTheory.RankCircuits.Trop
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public import OAI.NumberTheory.EllipticRank.Rebase.MM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

theorem log_close {g : Scale} {x y : ℝˢ} (xp : 0 < x) (yp : 0 < y)
    (i : g.Mod x⁻¹) (e : x =ₐ[g.v] y) :
    hlog x =ₐ[g.v] hlog y := by
  have h {u v : ℝˢ} (a : 0 < u) (b : 0 < v) : hlog u - hlog v ≤ (u-v) * v⁻¹ := by
    standardize with a b
    rw [← Real.log_div a.ne' b.ne',sub_mul,mul_inv_cancel₀ b.ne',← div_eq_mul_inv]
    exact Real.log_le_sub_one_of_pos (div_pos a b)
  have j : g.Mod y⁻¹ := by trop
  trop [h xp yp,h yp xp]

theorem inv_close {g : Scale} {x y : ℝˢ} (e : x =ₐ[g.v] y) (xp : 0 < x) (i : g.Mod x⁻¹) :
    x⁻¹ =ₐ[g.v] y⁻¹ := by xtrop

namespace Params
variable {z : Params} {s t : Slot}

/-- Close live slots of appreciable width. -/
structure Peer (z : Params) (s t : Slot) : Prop where
  left : z.Live s
  right : z.Live t
  pos : 1 ≼ₐ[z.G.v] s.mu
  near_a : s.a =ₐ[z.G.v] t.a
  near_b : s.b =ₐ[z.G.v] t.b
  near_t : s.t =ₐ[z.G.v] t.t

namespace Peer
variable (h : z.Peer s t)
include h

theorem ell : s.ell =ₐ[z.G.v] t.ell := by
  rcases h with ⟨_,_,_,a,b,_⟩
  have e (s : Slot) : s.ell = hlog (s.b/s.a) := by standardize; rfl
  rw [e s, e t]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  refine log_close ?_ ?_ ?_ (b.mul (inv_close a (by trop) (by trop)) (by trop) (by trop)) <;> trop

theorem mu : s.mu =ₐ[z.G.v] t.mu := by
  exact h.near_t.mul h.ell (by trop [h.left]) (by trop)

theorem nu : s.nu =ₐ[z.G.v] t.nu := by
  rcases h with ⟨_,_,_,a,b,d⟩
  unfold Slot.nu
  have i := inv_close a (by trop) (by trop)
  have j := inv_close b (by trop) (by trop)
  exact d.mul (by trop only [i,j]) (by trop) (by trop)

theorem self : s.self =ₐ[z.G.v] t.self := by
  have e := h.ell
  have n := h.nu
  rcases h with ⟨_,_,_,_,_,d⟩
  have l : hlog (2/s.ell) =ₐ[z.G.v] hlog (2/t.ell) := by
    apply log_close <;> xtrop
  have mod_s : z.G.Mod (hlog (2/s.ell)) := by
    have b := s.self_bounds
    unfold Slot.self at b
    trop
  unfold Slot.self
  exact (d.mul n (by trop) (by trop)).mul l (by trop) mod_s

theorem meet : ∃ u : Slot, u ≤ s ∧ u ≤ t ∧ z.Peer s u := by
  have q : s.ell * s.a ≤ s.b - s.a := by
    standardize
    rw [← le_div_iff₀ s.pos, sub_div,div_self s.pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
  have p : max s.a t.a < min s.b t.b := by
    cases h
    trop
  let I := HB.mk _ _ (by trop) p
  have a : I.a = max s.a t.a := HB.a_mk ..
  have b : I.b = min s.b t.b := HB.b_mk ..
  let u := Slot.mk I (min s.t t.t) (by trop) (by
    rw [a,b]
    exact (min_le_left ..).trans (s.b_le.trans (by gcongr; exact le_max_left ..)))
  have Iu : u.I = I := Slot.I_mk ..
  have tu : u.t = min s.t t.t := Slot.t_mk ..
  have us : u ≤ s := by
    rw [Slot.le_def,HB.subset,Iu,a,b,tu]
    exact ⟨⟨le_max_left ..,min_le_left ..⟩,min_le_left ..⟩
  have ut : u ≤ t := by
    rw [Slot.le_def,HB.subset,Iu,a,b,tu]
    exact ⟨⟨le_max_right ..,min_le_right ..⟩,min_le_right ..⟩
  refine ⟨_,us,ut,h.left,h.left.mono us,h.pos,?_,?_,?_⟩
  · rw [Slot.a,Slot.a,Iu,a]; trop only [h.near_a]
  · rw [Slot.b,Slot.b,Iu,b]; trop only [h.near_b]
  · rw [tu]; trop only [h.near_t]

end Peer
end Params

theorem Plates.MM_peer {plain} (z : Plates plain) [Pages z] {s t x y A}
    (p : z.Peer s t) (hx : z.Width x) (hy : z.Width y) (c : z.CheapB A) :
    z.MM s x y A = z.MM t x y A := by
  obtain ⟨u,i,j,q⟩ := p.meet
  rw [z.MM_slot p.left i hx hy q.mu c,
      z.MM_slot p.right j hx hy (by trop [q.mu,p.mu]) c]

end OAI.NumberTheory.RankCircuits.Square
