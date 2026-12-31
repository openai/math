module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Rig
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Raise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Floor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
Balance sheet for arm transactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {τ : ℝ} {J : Type} [Fintype J]

lemma bid_afford [Engine] {S : D.Basket} {b : ℝ} (k : w.Legal S)
    (h : w.Bid b (fun v _ => v.Has S)) : w.Afford S b :=
  World.Afford.of_gt fun r hr =>
    let ⟨_,c,g⟩ := h r hr
    c.afford k g

lemma sequential [LinearOrder J] {S : J → D.Basket} {b : J → ℝ}
    (h : ∀ j v, w ≤ v → (∀ i < j, v.Has (S i)) → v.Afford (S j) (b j)) :
    w.Afford (⨆ j, S j) (∑ j, b j) := by
  have aux (s : Finset J) (lower : ∀ j ∈ s, ∀ i, i < j → i ∈ s) :
      w.Afford (s.sup S) (∑ j ∈ s, b j) := by
    induction s using Finset.induction_on_max with
    | empty => rw [Finset.sup_empty,Finset.sum_empty]; exact World.has_bot
    | insert j s k ih =>
      have all (i) (hi : i < j) : i ∈ s :=
        (Finset.mem_insert.mp (lower _ (Finset.mem_insert_self ..) _ hi)).resolve_left hi.ne
      rw [Finset.sum_insert (fun hj => (k j hj).false),add_comm, Finset.sup_insert,sup_comm]
      refine (ih (fun j hj i e => all i (e.trans (k j hj)))).trans
        (h j _ (World.le_add _) fun i e => (World.has_add _).subset (Finset.le_sup (all i e)))
  simpa [Finset.sup_eq_iSup] using aux Finset.univ (by simp)

def Rack.credit (R : Rack J) (F : J → Plane → ℝ) : ℝ :=
  ∑ j, changeBy (R.ribbon j) (fun _ => R.base j) (F j)

namespace Rig
variable {R : Rack J} {T : Rig w a R} {H : ℝ → D.Basket}

section upper

variable [Engine] [Nontrivial N] (M) [Good M] [LinearOrder J]
include M

lemma Ready.pay (h : T.Ready) : (T.c.over 0).Afford (T.arms 0) (R.credit R.ask) := by
  refine sequential fun j v hv _ => ?_
  have r := (T.rides_zero j).up hv
  refine bid_afford (Clause.legal _ r)
    ((r.buy (Rate.const _) (R.rate j) (fun _ => le_max_left ..) (r.post M a)).map
      fun _ k x => ?_)
  exact Clause.has _ (r.up k) h.fast ((h.late j).extend (hv.trans k)) x

lemma Ready.upper (h : T.Ready) {p : ℝ}
    (k : ∀ v, T.Active 0 v → v.Afford (H 0) p) :
    (T.c.over 0).Afford (T.total H 0) (R.credit R.ask + p) :=
  (h.pay M).trans (k _ ⟨World.le_add _,World.has_add _⟩)

end upper

section lower

variable [LinearOrder J] {F : J → Plane → ℝ}

/-- Earnings at tax τ, capped at baseline. -/
def Earns (M : Model D.rawData) (T : Rig w a R) (H : ℝ → D.Basket)
    (F : J → Plane → ℝ) (τ : ℝ) : Prop :=
  ∀ j v, T.Done H τ v →
    (∀ i < j, Posted M a v (T.c.x i) (fun _ => R.base i)) →
      Posted M a v (T.c.x j) (capped (R.base j) τ (F j))

variable [Engine] [Nontrivial N] [Good M]

omit [LinearOrder J] in
lemma Active.full_iff (p : T.Active τ v) {j} :
    v.Has (D.full (0,0) (T.c.x j) (R.base j)) ↔
      Posted M a v (T.c.x j) (fun _ => R.base j) :=
  (has_iff_grade (R.ribbon j).nc ((p.rides j).live _) ((p.rides j).on_zero M a)).trans
    posted_const_iff.symm

lemma repurchase (p : T.Done H τ v) (h : Earns M T H F τ) (f : ∀ j, Rate (F j)) :
    v.Afford (T.c.center R.base)
      (∑ j, changeBy (R.ribbon j) (capped (R.base j) τ (F j)) (fun _ => R.base j)) := by
  rw [Cloth.center_eq]
  refine sequential fun j u hu prev => ?_
  have p' := p.extend hu
  have r := p'.rides j
  have k := h j u p' (fun i e => p'.full_iff.mp (prev i e))
  exact bid_afford (r.live 0).isOpen.legal_full
    ((r.buy ((f j).capped _ _) (.const _) (fun _ => min_le_left ..) k).map
      fun _ l => (p'.extend l).full_iff.mpr)

lemma AddOn.lower (g : T.AddOn H) (f : ∀ j, Rate (F j))
    (h : ∀ᶠ τ in atBot, Earns M T H F τ) :
    T.c.Floor (T.total H 0) (R.credit F) := by
  have lim : Tendsto (fun τ => ∑ j, gross (R.ribbon j) (R.base j) (F j) τ)
      atBot (nhds (R.credit F)) :=
    tendsto_finsetSum _ fun j _ => (f j).tendsto_gross _ _
  refine Cloth.Floor.limit fun y hy => ?_
  obtain ⟨τ,⟨e,ht⟩,k⟩ := (((lim.eventually (lt_mem_nhds hy)).and (eventually_le_atBot 0)).and h).exists
  refine ⟨_,e,?_⟩
  have l := Cloth.floor (g.legal_total le_rfl) (g.legal_total ht) (g.taxes_total ht)
    (repurchase (g.done ht) k f)
  have vol (j) : R.loom.mass j = (Λ Plane).real (R.ribbon j).cell :=
    congrArg (Λ Plane).real (Set.ext fun _ => (R.ribbon j).mem.symm)
  have b (j) : R.loom.d j = R.base j := rfl
  change T.c.Floor _ (∑ j, gross _ _ _ _)
  simp only [gross,Finset.sum_sub_distrib]
  simp only [vol,b,sub_add_eq_sub_sub,sub_self,zero_sub] at l
  exact l

end lower

/-- Price control in all surroundings, after subtracting the
strip baseline. -/
def Bounds (T : Rig w a R) (H : ℝ → D.Basket) (lo hi : ℝ) : Prop :=
  ∀ x y, x < lo → hi < y → ∀ᶠ n in D.U,
    Bounded (D.c n) (D.bg n) (w.k n)
      (((T.c.over 0).k n).add (T.total H 0 n))
      (T.c.fee n + x) (T.c.fee n + y)

variable [Engine] [Nontrivial N] {x y : ℝ}

lemma bounds (l : T.c.Floor (T.total H 0) x)
    (u : (T.c.over 0).Afford (T.total H 0) y) :
    T.Bounds H x y := by
  intro r s hr hs
  filter_upwards [l _ hr,u _ hs,T.c.bounded 0] with n low high base
  exact low.bounded (base.trans high.bounded)

lemma Bounds.cost (g : T.AddOn H) (h : T.Bounds H x y) :
    w.Cost (g.run le_rfl) (y-x) := by
  intro r hr
  let ε := (r-(y-x))/2
  have e : 0 < ε := half_pos (sub_pos.mpr hr)
  filter_upwards [h _ _ (sub_lt_self x e) (lt_add_of_pos_right y e)]
    with n k using k.spend (by unfold ε; linarith)

end Rig

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
