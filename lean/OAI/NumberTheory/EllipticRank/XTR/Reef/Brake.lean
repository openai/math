module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

variable (g : Bins G)

def bill (X : Board A V) (s u v : HFinset A) :=
  ravg fun x => g.loss (X u x) (X v x) (X s x)

theorem bill_nn (s u v) (l : Legal X := by legal) : 0 ≤ bill g X s u v := by
  unfold bill; focus_sum; intro; exact g.loss_nonneg ..

theorem bill_edge (s u v) (l : Legal X := by legal) :
    bill g X s u v ≤ gap (X u) (X v) (X (oppSet u)) (X (oppSet v)) +
      bill g X s u (oppSet u) + bill g X s v (oppSet v) := by
  unfold bill gap d2; focus_sum; intro; exact g.loss_edge ..

def dragFee (X : Board A V) (u) := ravg (fun x => (X u x).d₁ 0)

theorem drag_bound (h : Surf T f X m) :
    ∃ c : G.R, 0 ≤ c ∧ ledgerD.Mod c.val ∧ ∀ u, 0 ≤ dragFee X u ∧ dragFee X u ≤ c := by
  have lx : Legal X := h.legal
  obtain ⟨b,mb,nb,w⟩ := h.bounded
  refine ⟨G.res' b (mb.mono h.coarse) * V.dim,
    by rtrop [V.dim_nonneg,h.coarse], by rtrop [h.coarse,h.mass], fun u => ⟨?_,?_⟩⟩
  · unfold dragFee; focus_sum; intro x; stage (X u x) (X u x); intros; positivity
  · unfold dragFee; focus_sum; intro x; stage (X u x) (X u x) [w u x]; intros; cash

/-- Clipped grading vertex is near enough to empty to pay for tails. -/
def Near (X : Board A V) (s) :=
  ∀ x, (X ∅ x).excess (g.trim (X s x)) 2 = 0

theorem bill_bound (s u v) (d : Near g X s) (hg : 0 < g.ht) (r : G.R) (hr : 0 ≤ r)
    (l : Legal X := by legal) :
    bill g X s u v ≤
      16*(r+2+g.ht)*((gap (X u) (X s) (X v) (X (oppSet s)) / 4 +
        g.err*(dragFee X u + dragFee X v))/g.ht) +
      4*ex (X u) (X ∅) r + 4*ex (X v) (X ∅) r := by
  have z : ex (X ∅) (fun x => g.trim (X s x)) 2 = 0 := by unfold ex; focus_sum; exact d
  have b u : 2*ex (X u) (fun x => g.trim (X s x)) (r+2) ≤ 4*ex (X u) (X ∅) r := by
    linarith only [z,ex_tri (X u) (X ∅) (fun x => g.trim (X s x)) r 2]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (b u)) (b v))
  unfold bill gap d2 dragFee ex; focus_sum; intro
  exact g.loss_center_bound _ _ _ _ hg (by positivity)

/-- Room conditions for precision change. -/
structure Ridge (T : Scale) (j : ℕ) : Prop where
  high : j ≤ 509999990
  le : locTier ≤ QS j
  room : T.Mod (Q (j+2))
  far : T < ledgerD

theorem card_mod (u : HFinset A) : locTier.Mod (HFinset.card u) := by
  have h : HFinite A := inferInstance
  have v : HFinset.card u ≤ hcard A := by
    standardize with h; let := Fintype.ofFinite A
    simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ u
  xrtrop +cash [locTier.small_mod A]

theorem brake (h : Surf T f X m) (flat : Smooth T X m)
    {j} (r : Ridge T j)
    (hg : 0 < g.ht) (thick : ¬ T.Tiny g.ht.val)
    (spare : ∀ u, Small T m (g.err * dragFee X u)) (s) (d : Near g X s)
    (u v) : Small (QS j) m (bill g X s u v) := by
  have lx : Legal X := h.legal
  have tail u := h.tail u j r.high ((card_mod u).mono r.le)
  have gapj := Q_gap (show j < j+2 by omega)
  have n : 0 ≤ G.res (Q (j+2))/2 := by rtrop only [r.room,r.far,h.coarse]
  have anti u : Small (QS j) m (bill g X s u (oppSet u)) := by
    have b := bill_bound g s u (oppSet u) d hg _ n
    rw [mul_add g.err] at b
    rtrop only [b,h.pos,h.coarse,r.far,r.room,gapj,hg,thick,spare u,
      spare (oppSet u),tail u,tail (oppSet u),flat _ _ _ _ (rect_oppSet u s),
      bill_nn g (X:=X) s u (oppSet u)]
  rtrop only [bill_edge g (X:=X) s u v,anti u,anti v,h.pos, r.room,gapj,
    flat _ _ _ _ (rect_oppSet u v),bill_nn g (X:=X) s u v]

/-- Binning within budgets. Grading costs little on average at any Near vertex. -/
structure Weir (L : Scale) (X : Board A V) (m : G.R) : Prop where
  count : ledgerD.Mod g.n
  shifts : ledgerD.Mod g.k
  start : ledgerD.Mod g.a
  mesh : ledgerD.Mod g.h
  loss : ∀ s, Near g X s → ∀ u v, Small L m (bill g X s u v)

theorem arch (h : Surf T f X m) (flat : Smooth T X m)
    {j} (r : Ridge T j)
    (n : ℕˢ) (a b : ℝˢ) (mn : ledgerD.Mod n) (ma : ledgerD.Mod a) (mb : T.Mod b)
    (pos : 0 < b) (big : ¬ T.Tiny b) :
    ∃ k : Bins G, k.n = n ∧ k.a = a ∧ k.h = b ∧ Weir k (QS j) X m := by
  obtain ⟨c,cn,mc,z⟩ := drag_bound h
  let price := ledgerD.v*(1+c.val)*(1+m.val⁻¹)
  have pn : 1 ≤ price := by unfold price; rtrop only [cn,h.pos]
  obtain ⟨v,vl,vr⟩ : ∃ v : ℕˢ, price ≤ v ∧ (v:ℝˢ) ≤ price + 1 := by
    generalize price = y at pn ⊢
    standardize with pn; exact ⟨_,Nat.le_ceil y,(Nat.ceil_lt_add_one (by positivity)).le⟩
  have mv : ledgerD.Mod v := by
    unfold price at *
    rtrop only [cn,mc,h.pos,h.big,vl,vr]
  have bd := mb.mono r.far.le
  let k : Bins G := ⟨n,v,a,b,mn.mono h.coarse,mv.mono h.coarse,ma.mono h.coarse,
    bd.mono h.coarse,by xrtrop +cash only [pn,vl],pos.le⟩
  refine ⟨k,rfl,rfl,rfl,mn,mv,ma,bd,brake k h flat r ?_ ?_ ?_⟩
  · simp only [Bins.ht,k]; rtrop only [h.coarse,r.far,pos,big,mb]
  · simp only [Bins.ht,k]; rtrop only [h.coarse,r.far,pos,big,mb]
  intro u; simp only [Bins.err,Bins.error,k]
  unfold price at vl
  rtrop only [h.pos,z u,vl,mv,mb,h.coarse,r.far]
