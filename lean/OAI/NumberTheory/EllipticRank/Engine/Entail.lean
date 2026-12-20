module
public import OAI.NumberTheory.EllipticRank.Engine.SSA

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Classical
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}

variable {o : Obs G}

namespace Market

/-- Learning h adds negligible cost over g. -/
structure Knows (M : Market B) (o : Obs G) (g h : Guard s) : Prop where
  left : B.Ok g
  right : B.Ok h
  bill : o.Vanish (M.delta g h)

namespace Knows

theorem approx (p : M.Knows o g h) : o.Vanish (M.cost (g ⊔ h) - M.cost g) :=
  p.bill

theorem exactTop (p : M.Knows ⊤ g h) : M.cost (g ⊔ h) = M.cost g :=
  sub_eq_zero.mp (vanish_top.mp p.approx)

theorem free (hg : B.Ok g) (hh : B.Ok h) (l : M.cost (g ⊔ h) ≤ M.cost g) : M.Knows o g h :=
  ⟨hg,hh,by unfold delta; rtrop only [l,M.mono (hg.sup hh) le_sup_left]⟩

theorem ofTop (p : M.Knows ⊤ g h) : M.Knows o g h :=
  free p.left p.right p.exactTop.le

theorem of_le (hg : B.Ok g) (l : h ≤ g) : M.Knows o g h :=
  free hg (hg.down l) (by rw [sup_eq_left.mpr l])

theorem refl (hg : B.Ok g) : M.Knows o g g :=
  of_le hg le_rfl

theorem down (p : M.Knows o g h) (l : k ≤ h) : M.Knows o g k :=
  ⟨p.left,p.right.down l,by rtrop only [M.nonneg p.left (p.right.down l),M.delta_mono p.left p.right l,p.bill]⟩

theorem fst (p : M.Knows o g (h ⊔ k)) : M.Knows o g h := p.down le_sup_left
theorem snd (p : M.Knows o g (h ⊔ k)) : M.Knows o g k := p.down le_sup_right

theorem up (p : M.Knows o g h) (hk : B.Ok k) (l : g ≤ k) : M.Knows o k h :=
  ⟨hk,p.right,by rtrop only [M.nonneg hk p.right,M.shrink hk p.right l,p.bill]⟩

theorem thenBoth (p : M.Knows o g h) (q : M.Knows o (g ⊔ h) k) : M.Knows o g (h ⊔ k) :=
  ⟨p.left,p.right.sup q.right,by rw [M.chain]; rtrop only [p.bill,q.bill]⟩

theorem both (p : M.Knows o g h) (q : M.Knows o g k) : M.Knows o g (h ⊔ k) :=
  p.thenBoth (q.up (p.left.sup p.right) le_sup_left)

theorem trans (p : M.Knows o g h) (q : M.Knows o h k) : M.Knows o g k :=
  (p.thenBoth (q.up (p.left.sup p.right) le_sup_right)).snd

theorem batchTop (hg : B.Ok g) (hh : B.Ok h)
    (p : ∀ c ∈ h, M.Knows ⊤ g {c}) : M.Knows o g h :=
  free hg hh (M.receipt hg hh fun c m _ hk l => ((p c m).up hk l).exactTop.le).le

theorem reciprocal (p : M.Knows o g h) (q : M.Knows o h g) :
    o.Vanish (M.cost g - M.cost h) := by
  have b := q.approx; rw [sup_comm] at b
  rtrop only [b,p.approx]

end Knows
end Market

variable {I J : NSA.Obj}

@[simp] theorem splice_bot (F : I ⟶ᵢ HFinset J) : splice ⊥ F = ⊥ := by standardize; simp
@[simp] theorem splice_only (F : I ⟶ᵢ HFinset J) (i) : splice {i} F = F i := by standardize; simp
@[simp] theorem splice_sup (F : I ⟶ᵢ HFinset J) (r t) :
    splice (r ⊔ t) F = splice r F ⊔ splice t F := by standardize; exact Finset.union_biUnion

theorem splice_mono {F : I ⟶ᵢ HFinset J} {r t} (l : r ≤ t) : splice r F ≤ splice t F :=
  sup_eq_right.mp (by rw [← splice_sup,sup_eq_right.mpr l])

theorem le_splice (F : I ⟶ᵢ HFinset J) {i} {t : HFinset I} (m : i ∈ t) : F i ≤ splice t F := by
  rw [← splice_only]; exact splice_mono (only_iff.mpr m)

theorem light_of_obs (o : Obs G) {t : HFinset I} (h : o.q.Light t) : G.Light t :=
  ⟨by rtrop only [h.bound,o.le]⟩

namespace Market.Knows

/-- Combine entailments even for `o`-small arity. -/
theorem batch (hg : B.Ok g) (t : HFinset I) (F : I ⟶ᵢ HFinset (claims s))
    (ht : o.q.Light t) (p : ∀ i ∈ t, M.Knows o g (F i)) :
    M.Knows o g (splice t F) := by
  have ok := B.ok_splice t F (light_of_obs o ht) (fun i m => (p i m).right)
  refine ⟨hg,ok,?_⟩
  have e := sweepAny o t ht
    (fun r l => M.pay (g ⊔ splice r F) (hg.sup (ok.down (splice_mono l)))) (by
      intro r l i m _
      unfold pay
      rw [splice_sup,splice_only,← sup_assoc]
      exact ((p i m).up (hg.sup (ok.down (splice_mono l))) le_sup_left).approx)
  simpa [delta,pay] using e

theorem joinAll [o.q.Small I] (hg : B.Ok g) (F : I ⟶ᵢ HFinset (claims s))
    (p : ∀ i, M.Knows o g (F i)) : M.Knows o g (gather F) := by
  have := o.q.small_hFinite I
  rw [gather_splice]
  exact batch hg _ F inferInstance fun i _ => p i

theorem inPlug (p : M.Knows o g h) (f) : M.Knows o (plug f ▷ g) (plug f ▷ h) := by
  refine ⟨p.left.inPlug _,p.right.inPlug _,?_⟩
  unfold delta
  rw [← Op.load_sup,M.inPlug (p.left.sup p.right),M.inPlug p.left]
  exact p.approx

theorem move (p : M.Knows o g h) (f) {d} (md : G.Mod d) :
    M.Knows o (g.move f d) (h.move f d) := by
  refine ⟨p.left.move _ md,p.right.move _ md,?_⟩
  unfold delta
  rw [show _ ⊔ _ = (g ⊔ h).move f d by simp [Guard.move],
    M.move (p.left.sup p.right) _ md,M.move p.left _ md]
  exact p.approx
