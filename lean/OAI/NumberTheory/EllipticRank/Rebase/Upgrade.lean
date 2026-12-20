module
public import OAI.NumberTheory.EllipticRank.Rebase.Peer
public import OAI.NumberTheory.EllipticRank.Rebase.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params

attribute [local trop_unfold] Client quoteMesh

/-- Weaker eligibility than `Buys`, for final price page. -/
def Wants (z : Params) (s : Slot) (x y : ℝˢ) (A : z.branch) :=
  A = 0 ∨ ∃ B, A = z.booked B ∧ z.Dyad s ∧ z.OkB B ∧
    (x + z.htB B + z.logSize z.bookingNum ≤ₐ[z.sharp.v] y)

private theorem buy_gap {x y u v a g : ℝˢ}
    (hu : |u-x| ≤ quoteMesh⁻¹)
    (hv : |v - (y + 8*quoteMesh⁻¹)| ≤ quoteMesh⁻¹)
    (h : x+a+g ≤ₐ[(EjS 54).v] y) :
    u+a+g+(Ej 0)⁻¹ ≤ v := by
  obtain ⟨_,i⟩ := abs_le.mp hu
  obtain ⟨j,_⟩ := abs_le.mp hv
  have k : x+a+g - y ≤ quoteMesh⁻¹ := by trop
  have m : (Ej 0)⁻¹ ≤ quoteMesh⁻¹ := by trop
  linarith only [i,j,k,m, show 0 ≤ quoteMesh⁻¹ by trop]

variable {z : Params} {q : QuoteSheet} {s : Slot} {x y : ℝˢ} {A : z.branch}

private theorem wide_near (hx : z.Wide x) (w : z.floorWide ≤ y) (h : x =ₐ[z.G.v] y) :
    z.Wide y := by trop

theorem Net.fills (n : z.Net q)
    (G : z.G = SlackS 600000000) (sharp : z.sharp = EjS 54) (r : z.roomy = false)
    (hs : z.Live s) (hx : z.Wide x) (hy : z.Wide y)
    (m : 1 ≼ₐ[z.G.v] s.mu)
    (h : z.Wants s x y A) :
    ∃ j, let c : Quote := q.ask j
      z.Peer s c.s ∧ (x =ₐ[z.G.v] c.x) ∧ (y =ₐ[z.G.v] c.y) ∧
      z.Wide c.x ∧ z.Wide c.y ∧ z.Buys c A := by
  have gm := congrArg Scale.v G
  have d := congrArg Scale.v (z.d_small r)
  have k : z.Client (Quote.mk s x (y + 8*quoteMesh⁻¹)) := by
    rw [Client, Quote.s_mk,Quote.x_mk,Quote.y_mk]
    refine ⟨hs, ?_, hx.2, ?_, ?_, ?_⟩ <;> trop
  obtain ⟨j,j'⟩ := n.2 _ k
  refine ⟨j, ?_⟩
  generalize hc : q.ask j = c at j' ⊢
  have lc := hc ▸ n.1 j
  clear hc
  simp only [Quote.s_mk,Quote.x_mk,Quote.y_mk] at j'
  obtain ⟨a,b,t,u,v,dy⟩ := j'
  have i : x =ₐ[z.G.v] Quote.x c := by trop only [u,gm]
  have l : y =ₐ[z.G.v] Quote.y c := by trop only [v,gm]
  obtain ⟨ls,_,wx,_,wy,_⟩ := lc
  refine ⟨⟨hs,ls,m,by trop only [a,gm], by trop only [b,gm], by trop only [t,gm]⟩,
    i,l,wide_near hx wx i,wide_near hy wy l,?_⟩
  rcases h with h | ⟨B,o,f,k,h⟩
  · exact Or.inl h
  rw [sharp] at h
  exact Or.inr ⟨B,o,dy f,k,buy_gap u v h⟩

end Params

namespace Plates
variable (z : Plates true) [Pages z]

private theorem mm_tiny {s} (hs : z.Live s) (tiny : s.mu ≺ₐ[z.G.v] 1) (x y A) :
    z.height (z.MM s x y A) = 0 := by
  have e : (⊤ : (z.X s).Sub) = ⊥ := by
    rw [← Obj.Sub.dim_eq_zero, Obj.Sub.dim_top,z.dim_X_mass hs,
        show z.G.res s.mu = 0 by rtrop, mul_zero]
  have k (a : (z.X s).El ⊤) : a = 0 := by
    rw [← Obj.Sub.mem_bot, ← e]
    exact Obj.Sub.mem_top
  have h : z.MM s x y A = (z.v x).prod (z.v y) := by
    ext a
    rw [z.mem_MM,Zone.mem_prod]
    constructor
    · rintro ⟨h,g,_⟩; exact ⟨h,g⟩
    · rintro ⟨h,g⟩; exact ⟨h,g,(k _).trans (k _).symm⟩
  rw [h, Chassis.height,z.Q.ht_prod]
  change z.height (z.v x) + z.height (z.v y) = _
  rw [z.ht_v,z.ht_v, zero_add]

variable (G : z.G = SlackS 600000000) (sharp : z.sharp = EjS 54)
  (r : z.roomy = false) (unit : z.unit = 1)
include G sharp r unit

private theorem worth {s x y A} {q} (n : z.Net q) (sale : MeshSale z q)
    (hs : z.Live s) (hx : z.Wide x) (hy : z.Wide y)
    (h : z.Wants s x y A) :
    z.height (z.MM s x y A) ≤ z.G.res (y*s.nu + z.K0*s.self) := by
  by_cases m : 1 ≼ₐ[z.G.v] s.mu
  swap
  · rw [z.mm_tiny hs m x y A]
    rtrop
  obtain ⟨j,p,xx,yy,wx,wy,b⟩ := n.fills G sharp r hs hx hy m h
  let c : Quote := q.ask j
  change z.Peer s c.s at p
  change x =ₐ[z.G.v] c.x at xx
  change y =ₐ[z.G.v] c.y at yy
  have cheap := b.cheap (n.1 j) wy
  rw [z.MM_width hs hx.1 wx.1 hy.1 wy.1 xx yy, z.MM_peer p wx.1 wy.1 cheap]
  have gap := sale j wx wy A b
  rw [unit,div_one] at gap
  have same : y*s.nu + z.K0*s.self =ₐ[z.G.v] z.limit c :=
    (yy.mul p.nu (by trop only [hy]) (by trop only [hs])).add (p.self.mul_left (by trop))
  change z.height (z.MM c.s c.x c.y A) ≤ _
  change (z.height (z.MM c.s c.x c.y A)).val ≤ₐ[Slack 600000000] z.limit c at gap
  rtrop only [gap,same,congrArg Scale.v G,hs,hy]

/-- After coarsening: recover `PricePage` from net prices. -/
theorem upgrade : Upgrade z := by
  intro q n sale
  constructor
  · intro s x hs hx
    rw [← z.ht_MM_zero hs x]
    exact z.worth G sharp r unit n sale hs hx hx (.inl rfl)
  · intro s x y A hs hx hy d a k
    exact z.worth G sharp r unit n sale hs hx hy (.inr ⟨A,rfl,d,a,k⟩)

end Plates

end OAI.NumberTheory.RankCircuits.Square
