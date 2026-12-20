module
public import OAI.NumberTheory.EllipticRank.SAM.Climb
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

/-- A slim expanding site with tiny ticket count. -/
structure Site (c : Clock G) (V : C.Obj) where
  I : NSA.Obj.{0}
  J : NSA.Obj.{0}
  slim : Slim c I
  tiny : Tiny c J
  p : Net I J
  expands :
    letI := slim.testable
    letI := tiny.testable
    letI := slim.ne
    letI := tiny.ne
    Expands c.d V p

variable {c : Clock G}
namespace Site
variable (s : Site c V)

instance : Testable s.I := s.slim.testable
instance : Testable s.J := s.tiny.testable
instance : Nonempty s.I := s.slim.ne
instance : Nonempty s.J := s.tiny.ne

end Site

/-- Site with balanced projection onto any slim space. -/
def Supply (c : Clock G) (V : C.Obj) : Prop :=
  ∀ {A : NSA.Obj.{0}}, Slim c A → ∃ s : Site c V, ∃ g : s.I ⟶ᵢ A, Balanced g

namespace Zig
variable {U J A : NSA.Obj.{0}} {b t : ℕˢ}

@[internal] def size (b h : ℕˢ) := b * ((2:ℕˢ)^h - 1)

theorem bits (x : Bits U b) (h : ℕˢ) : Bits (Window U h) (size b h) := by
  unfold Bits; rw [card,x]; standardize; rw [pow_mul]

theorem size_mono {i h : ℕˢ} (l : i ≤ h) : size b i ≤ size b h := by
  standardize with l; gcongr

theorem choose (x : Bits U b) (p : 1 ≤ b) (ub : b ≤ c.q) (sa : Slim c A) :
    ∃ h : ℕˢ, (h : ℝˢ) ≼ c.L ∧
      (∀ i ≤ h, Slim c (Window U i)) ∧
      ∃ g : Window U h ⟶ᵢ A, Balanced g := by
  obtain ⟨n,e,r⟩ := sa
  have r5 : n+1 ≤ c.q ^ 5 := by xrtrop +cash
  obtain ⟨h,hb,f,g⟩ : ∃ h : ℕˢ, h ≤ c.L * 5 ∧ n ≤ size b h ∧ size b h ≤ 2*n + b := by
    unfold Clock.q at r5
    generalize c.L = L at *
    standardize with r5 p
    push_cast at r5 ⊢
    have endp : n ≤ b * (2^(L*5)-1) := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ p)
      rw [pow_mul]; omega
    have ex : ∃ i, n ≤ b * (2^i - 1) := ⟨_,endp⟩
    refine ⟨Nat.find ex,Nat.find_min' ex endp,Nat.find_spec ex,?_⟩
    cases e : Nat.find ex with
    | zero => simp
    | succ i =>
      have : b * (2^i - 1) < n := not_le.mp (Nat.find_min ex (m:=i) (by omega))
      rw [show 2^(i+1)-1=2*(2^i-1)+1 by rw [pow_succ]; have : 0 < 2^i := pow_pos (by decide) _; omega]
      nlinarith
  refine ⟨h, by xrtrop +cash, ?_, (bits x h).onto e f⟩
  intro i l
  exact ⟨_,bits x _, by xrtrop +cash [size_mono (b:=b) l]⟩

end Zig

open Zig

/-- Grow sites by the powered tile tower; height to cover a slim space
is logarithmic and powered tile move randomness fits in original cloud size. -/
theorem Port.supply [c.Fast] (port : Port c V) (vol : V.dim ≼ₐ[c.d] 1) :
    Supply c V := by
  obtain ⟨U,J,tU,tJ,nU,nJ,b,t,bl,bu,r,bU,bJ,z,ex⟩ := port
  change Bits U b at bU
  change Bits J t at bJ
  have x : Tiny c U := ⟨_,bU, by xrtrop +cash⟩
  have y : Tiny c J := ⟨_,bJ, by xrtrop +cash⟩
  intro A sa
  have bp : 1 ≤ b := le_trans (by standardize; norm_num) bl
  obtain ⟨h,small,all,g0,onto⟩ := Zig.choose bU bp bu sa
  have wh := all h le_rfl
  have := wh.testable
  obtain ⟨k,ek⟩ : ∃ k : ℕˢ, k = (2:ℕˢ)^(25:ℕˢ) := ⟨_,rfl⟩
  have kb : k = 33554432 := by rw [ek]; standardize; norm_num
  have bk : Bits (HFin k) 25 := ek.symm ▸ Bits.fin _
  have tk : Tiny c (HFin k) := ⟨_,bk,by xrtrop +cash⟩
  have k0 : (k:ℝˢ) ≼ 1 := by xrtrop +cash
  have large : 32000000 ≤ G.res k := by xrtrop +cash
  have := bk.ne
  have : G.Small (HFin k) := Scale.small_hFin (by trop)
  have key : Tiny c (Key J) := y.prod ((tiny_bit c).prod (tiny_bit c))
  have hop : Tiny c (Hop (Key J)) := key.prod (tiny_bit c)
  have : Testable (Trail k (Key J)) := deck_test hop.slim (by trop)
  have dice : Slim c (Dice U J k h) :=
    key.slim.prod (tk.slim.prod (x.slim.prod wh))
  have : Testable (Book U J k h) := deck_test dice (by xrtrop +cash)
  have ticket : Bits (Ticket k J) (25+(t+(1+1)+1)*k) :=
    bk.prod (((bJ.prod (Bits.bit.prod Bits.bit)).prod Bits.bit).deck k)
  have w : 25+(t+(1+1)+1)*k ≤ b := by
    rw [kb]
    standardize with bl r
    norm_num at *
    omega
  obtain ⟨g,bal⟩ := bU.onto ticket w
  have expand := expands bal ex vol large k0 small (fun i l => (all i l).testable)
  let s : Site c V := ⟨Window U h,U,wh,x,net z g h,expand⟩
  exact ⟨s,g0,onto⟩

end OAI.NumberTheory.EllipticRank.SAM
