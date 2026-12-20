module
public import OAI.NumberTheory.RankCircuits.Rectangle.Pages
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.EllipticRank.QBar.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

namespace Plates

variable {plain : Bool} (z : Plates plain) {o : Obs z.G}

theorem mem_MM {s x y A} {a : z.C.Pin o (Knobs.prod z.w z.w)} :
    a ∈ₕ z.MM s x y A ↔
      ∃ hx hy, z.br s A (z.ev s x ((z.V x).view a.fst hx)) =
               z.ev s y ((z.V y).view a.snd hy) := by
  unfold MM
  constructor
  · intro h
    have k := (((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).hi h
    rw [← Obj.Sub.view_mem (h := k), Hom.mem_preimage, Hom.prod_apply,
      Hom.pair_mem_graph, Obj.El.view_fst, Obj.El.view_snd] at h
    exact ⟨_,_,h⟩
  · rintro ⟨hx,hy,e⟩
    rw [← Obj.Sub.view_mem (h := Zone.mem_prod.mpr ⟨hx,hy⟩), Hom.mem_preimage, Hom.prod_apply,
      Hom.pair_mem_graph, Obj.El.view_fst, Obj.El.view_snd]
    exact e

theorem mem_ev_ker {s x} {a : z.C.Pin o z.w} :
    a ∈ₕ (z.ev s x).ker.zone ↔ ∃ h, z.ev s x ((z.V x).view a h) = 0 := by
  constructor
  · exact fun h => ⟨(z.ev s x).ker.hi h, Hom.mem_ker.mp (Obj.Sub.view_mem.mpr h)⟩
  · rintro ⟨h,e⟩
    exact Obj.Sub.view_mem.mp (Hom.mem_ker.mpr e)

variable [Pages z]

theorem MM_zero {s} (hs : z.Live s) (x y) :
    z.MM s x y 0 = (z.v x).prod (z.ev s y).ker.zone := by
  ext
  rw [z.mem_MM, z.br_zero hs, Zone.mem_prod,z.mem_ev_ker]
  constructor
  · rintro ⟨hx,hy,h⟩
    rw [Hom.zero_apply] at h
    exact ⟨hx,hy,h.symm⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨hx,hy, (Hom.zero_apply _).trans h.symm⟩

theorem ht_MM_zero {s} (hs : z.Live s) (x y) :
    z.height (z.MM s x y 0) = z.height (z.ev s y).ker.zone := by
  rw [z.MM_zero hs, Chassis.height,z.Q.ht_prod]
  change z.height (z.v x) + _ = _
  rw [z.ht_v, zero_add]

theorem ev_view {s x y} (hs : z.Live s)
    (hx : z.Width x) (hy : z.Width y) {a : z.C.Pin o z.w} (u : a ∈ₕ z.v x) (v : a ∈ₕ z.v y) :
    z.ev s x ((z.V x).view a u) = z.ev s y ((z.V y).view a v) := by
  wlog h : x ≤ y generalizing x y
  · exact (this hy hx v u (le_of_not_ge h)).symm
  have p := hx.pass hy (by trop)
  have k : z.vx x y 1 ((z.V x).view a u) = (z.V y).view a v := by
    rw [z.vx_view p,Obj.view_eq,z.track_one,act_id,sub_self]
    exact Zone.zero_mem _
  rw [← k, ← Hom.comp_apply,z.ev_vx hs p,z.ver_one hs,Hom.id_comp]

theorem MM_width_le {s x x' y y'} (hs : z.Live s)
    (hx : z.Width x) (hx' : z.Width x') (hy : z.Width y) (hy' : z.Width y')
    (h : x ≤ₐ[z.G.v] x') (k : y ≤ₐ[z.G.v] y') (A) :
    z.MM s x y A ≤ z.MM s x' y' A := by
  intro _ _ ha
  obtain ⟨u,v,e⟩ := z.mem_MM.mp ha
  refine z.mem_MM.mpr ⟨z.v_mono hx hx' h u, z.v_mono hy hy' k v, ?_⟩
  rwa [z.ev_view hs hx' hx _ u, z.ev_view hs hy' hy _ v]

theorem MM_width {s x x' y y'} (hs : z.Live s)
    (hx : z.Width x) (hx' : z.Width x') (hy : z.Width y) (hy' : z.Width y')
    (h : x =ₐ[z.G.v] x') (k : y =ₐ[z.G.v] y') (A) :
    z.MM s x y A = z.MM s x' y' A :=
  le_antisymm (z.MM_width_le hs hx hx' hy hy' (by trop) (by trop) A)
    (z.MM_width_le hs hx' hx hy' hy (by trop) (by trop) A)

theorem MM_slot {s t x y A} (hs : z.Live s) (ht : t ≤ s)
    (hx : z.Width x) (hy : z.Width y)
    (h : s.mu =ₐ[z.G.v] t.mu) (c : z.CheapB A) :
    z.MM s x y A = z.MM t x y A := by
  have lt := hs.mono ht
  have i : (z.res s t).Injective := by
    refine ((z.res_surj hs ht).bijective ?_).1
    rw [z.dim_X_mass hs,z.dim_X_mass lt, show z.G.res s.mu = z.G.res t.mu by rtrop]
  ext a
  rw [z.mem_MM,z.mem_MM]
  apply exists_congr; intro u; apply exists_congr; intro v
  have g (u v : (z.X s).El ⊤) : u = v ↔ z.res s t u = z.res s t v :=
    ⟨by rintro rfl; rfl, fun e => i e⟩
  rw [g, ← Hom.comp_apply, z.res_br hs ht c,Hom.comp_apply,
    ← Hom.comp_apply (z.res s t), z.res_ev hs ht hx,
    ← Hom.comp_apply (z.res s t), z.res_ev hs ht hy]

end Plates

end OAI.NumberTheory.RankCircuits.Square
