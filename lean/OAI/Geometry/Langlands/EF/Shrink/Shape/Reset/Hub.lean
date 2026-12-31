module

public import OAI.Geometry.Langlands.EF.Shrink.Export
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The redistribution hub tile and Reset
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Reset
variable {d q : ℕ}

/-- Family of permutations connecting the slots. -/
structure Net (d q : ℕ) where
  π : Fin q → Equiv.Perm (Fin d)
  link (f : Fin d → Bool) :
    (∀ a i, f i = f (π a i)) → ∀ i j, f i = f j

abbrev Node (d : ℕ) := Bool × Fin d

def hub (i : Fin d) : Node d := (false, i)
def leaf (i : Fin d) : Node d := (true, i)

/-- segment, slot, local copy -/
abbrev Dem (d : ℕ) := Fin 3 × Fin d × Fin d

/-- Expander edges between hubs, and bridges to leaves. -/
abbrev Sup (d q : ℕ) := (Fin q × Fin d) ⊕ Fin d

def dsrc (e : Dem d) : Node d :=
  hub (if e.1 = 0 then e.2.2 else e.2.1)

def ddst (e : Dem d) : Node d :=
  if e.1 = 0 then hub e.2.1 else if e.1 = 1 then leaf e.2.1 else hub e.2.2

def ssrc : Sup d q → Node d :=
  Sum.elim (fun e => hub e.2) hub

variable (h : Net d q)

def sdst : Sup d q → Node d :=
  Sum.elim (fun e => hub (h.π e.1 e.2)) leaf

theorem demand_sum (f : Node d → Node d → ℝ) :
    (∑ e, f (dsrc e) (ddst e)) =
      2 * (∑ i, ∑ j, f (hub i) (hub j)) + d * ∑ i, f (hub i) (leaf i) := by
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_three, Finset.sum_comm]
  simp [dsrc, ddst, ← Finset.mul_sum]
  ring

theorem supply_sum {M : Type*} [AddCommMonoid M] (f : Node d → Node d → M) :
    (∑ e, f (ssrc e) (sdst h e)) =
      (∑ a, ∑ i, f (hub i) (hub (h.π a i))) + ∑ i, f (hub i) (leaf i) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem src_sum (f : Node d → ℕ) :
    (∑ e : Sup d q, f (ssrc e)) = (q + 1) * ∑ i, f (hub i) := by
  simp [Fintype.sum_sum_type, ssrc, Fintype.sum_prod_type, add_mul]

theorem dst_sum (f : Node d → ℕ) :
    (∑ e, f (sdst h e)) = q * (∑ i, f (hub i)) + ∑ i, f (leaf i) := by
  have hπ (a) := Equiv.sum_comp (h.π a) (fun i => f (hub i))
  simpa [hπ] using supply_sum h (fun _ y => f y)

theorem connected (f : Node d → Bool) (hf : ∀ e, f (ssrc e) = f (sdst h e))
    (x y : Node d) : f x = f y := by
  have toHub (n : Node d) : f (hub n.2) = f n := by
    rcases n with ⟨_ | _, i⟩
    · exact rfl
    · exact hf (.inr i)
  rw [← toHub x, ← toHub y]
  exact h.link (fun i => f (hub i)) (fun a i => hf (.inl (a,i))) x.2 y.2

variable [NeZero d]

abbrev tile : Tile where
  Node := Node d
  Dem := Dem d
  Sup := Sup d q
  dport e t := if t then ddst e else dsrc e
  sport e t := if t then sdst h e else ssrc e
  keep _ _ := true
  ex_keep _ := ⟨false, rfl⟩
  linked := connected h

theorem prob (e : (tile h).Sup) : (tile h).prob e = 1 := by
  norm_num [Tile.prob, tile]

theorem spectral (W : Distances) (γ : ℝ) (hγ : 1 ≤ γ)
    (hexp : ∀ f, W (Node d) f →
      (∑ i, ∑ j, f (hub i) (hub j) ^ 2) ≤
      γ * d * ∑ a, ∑ i, f (hub i) (hub (h.π a i)) ^ 2) :
    (tile h).Spectral W (2 * γ * d) := by
  intro f hf
  simp only [prob, div_one]
  change (∑ e, f (dsrc e) (ddst e) ^ 2) ≤
    2 * γ * d * ∑ e, f (ssrc e) (sdst h e) ^ 2
  rw [demand_sum (fun x y => f x y ^ 2), supply_sum h (fun x y => f x y ^ 2), mul_add]
  apply add_le_add
  · rw [show 2 * γ * d = 2 * (γ * d) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp f hf) (by norm_num)
  · exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-! ## Placement

Each vertex gets one hub event; outgoing segment and bridge segment are there,
last segment assigned at the destination instead. New sites reindex old sites
as base slots. -/

open Basket
variable {k : ℕ} (e : Fin d ≃ Copies k) (G : Base d k)

abbrev pat (h : Net d q) (k : ℕ) : Pattern d k where
  events := vertex d k
  tile _ := tile h

def send (v : G.Old) : G.Arc := (v.1, e.symm v.2)

def atSite (v : G.V) (x : Node d) : G.Arc :=
  if x.1 then G.rot (v,x.2) else (v,x.2)

def layout : (pat h k).Layout (arc d k) where
  send _ := send e
  place _ G x := atSite G x.1 x.2
  key_bound := ((Fintype.card_congr e).trans (card_copies k)).le
  internal := by rintro _ _ _ ⟨⟩
  reach_send _ := .rooted _ _ (fun _ _ => rfl) ((old d k).here_key.map e.symm)
  reach_place _ := by
    have hk := (pat h k).nodes.here_key
    have hx : (pat h k).nodes.Reach (arc d k) (fun _ x => (x.1,x.2.2)) :=
      .rooted _ _ (fun _ _ => rfl) (hk.map fun i => i.2.2)
    exact Reach.ite (hk.map fun i => i.2.1 = true) ((Basket.reach_rot d k).comp hx) hx

theorem tally (b side : Bool) (f : G.Arc → ℕ) :
    (layout h e).tally b side G f = (q + 1) * ∑ y, f y := by
  rw [Pattern.Layout.tally_eq]
  cases side
  · change (∑ v : G.V, ∑ a : Sup d q, f (atSite G v (ssrc a))) = _
    simp_rw [show ∀ v, (∑ a : Sup d q, f (atSite G v (ssrc a))) =
      (q+1) * ∑ i, f (v,i) from fun v => src_sum (fun x => f (atSite G v x))]
    rw [← Finset.mul_sum, Fintype.sum_prod_type f]
  · change (∑ v : G.V, ∑ a : Sup d q, f (atSite G v (sdst h a))) = _
    simp_rw [show ∀ v, (∑ a, f (atSite G v (sdst h a))) =
      q * (∑ i, f (v,i)) + ∑ i, f (G.rot (v,i))
      from fun v => dst_sum h (fun x => f (atSite G v x))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Fintype.sum_prod_type f,
      ← Fintype.sum_prod_type (fun p => f (G.rot p)), Equiv.sum_comp, add_mul, one_mul]

theorem fits {n : ℕ} (le : q + 1 ≤ n) : (layout h e).Fits n := by
  apply Pattern.Layout.fits_test
  intro b G f
  rw [tally, tally]
  exact ⟨rfl, Nat.mul_le_mul_right _ le⟩

/-! ## Segments -/

def unslot : (pat h k).Dem G ≃ G.OldArc × Fin 3 where
  toFun x := (((x.1, e x.2.2.2), x.2.2.1), x.2.1)
  invFun p := ⟨p.1.1.1, p.2, p.1.2, e.symm p.1.1.2⟩
  left_inv := by rintro ⟨x, i, j, c⟩; simp
  right_inv := by intro p; simp

def pull (i : Fin 3) : Equiv.Perm G.OldArc :=
  if i = 2 then G.oldRot.symm else Equiv.refl _

def cross : Equiv.Perm (G.OldArc × Fin 3) where
  toFun p := (pull G p.2 p.1, p.2)
  invFun p := ((pull G p.2).symm p.1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def chain := (unslot h e G).trans (cross G)

omit [NeZero d] in
theorem cross_reach :
    ((oldArc d k).prod (Fin 3)).Reach ((oldArc d k).prod (Fin 3))
      (fun G p => cross G p) := by
  have h₁ := (oldArc d k).reach_fst (Fin 3)
  have h₂ := (oldArc d k).here_snd (Fin 3)
  have hr := (reach_oldRot d k).symm (A := oldArc d k) (B := oldArc d k) Base.oldRot
  refine Reach.pair ?_ h₂
  refine ((Reach.ite (h₂.map (· = 2))) (hr.comp h₁) h₁).congr ?_
  intro G p
  change _ = pull G p.2 p.1
  unfold pull; split <;> rfl

theorem chain_reach :
    (pat h k).demands.Reach ((oldArc d k).prod (Fin 3)) (fun G x => chain h e G x) := by
  have hu : (pat h k).demands.Reach ((oldArc d k).prod (Fin 3))
      (fun G x => unslot h e G x) :=
    .rooted _ _ (fun _ _ => rfl) ((pat h k).demands.here_key.map
      (fun i => ((e i.2.2.2, i.2.2.1), i.2.1)))
  exact cross_reach.comp hu

/-- First and last are images of old sites. The two internal
joints are hub slots at the outgoing and incoming ends. -/
def meet (p : G.OldArc × Fin 4) : G.Arc :=
  if p.2 = 0 then send e G p.1.1
  else if p.2 = 1 then G.base p.1
  else if p.2 = 2 then G.base (G.oldRot p.1)
  else send e G (G.oldRot p.1).1

omit [NeZero d] in
theorem meet_reach :
    ((oldArc d k).prod (Fin 4)).Reach (arc d k) (meet e) := by
  have hs : (old d k).Reach (arc d k) (send e) :=
    .rooted _ _ (fun _ _ => rfl) ((old d k).here_key.map e.symm)
  have h := hs.comp ((old d k).reach_fst (Fin d))
  have f := (oldArc d k).reach_fst (Fin 4)
  have hi := (oldArc d k).here_snd (Fin 4)
  have hr := (reach_oldRot d k).comp f
  exact Reach.ite (hi.map (· = 0)) (h.comp f) <|
    .ite (hi.map (· = 1)) ((reach_base d k).comp f) <|
      .ite (hi.map (· = 2)) ((reach_base d k).comp hr) (h.comp hr)

/-- Check the two ends of each demand. -/
theorem meets (x : (pat h k).Dem G) :
    atSite G x.1 (dsrc x.2) =
      meet e G ((chain h e G x).1, (chain h e G x).2.castSucc) ∧
    atSite G x.1 (ddst x.2) =
      meet e G ((chain h e G x).1, (chain h e G x).2.succ) := by
  rcases x with ⟨v,i,j,c⟩
  fin_cases i
  · refine ⟨?_, rfl⟩
    exact Prod.ext rfl (e.symm_apply_apply _).symm
  · exact ⟨rfl, rfl⟩
  · let p : G.OldArc := ((v,e c), j)
    change (v,j) = G.base (G.oldRot (G.oldRot.symm p)) ∧
      (v,c) = send e G (G.oldRot (G.oldRot.symm p)).1
    rw [Equiv.apply_symm_apply]
    exact ⟨rfl, Prod.ext rfl (e.symm_apply_apply _).symm⟩

/-- Reset the degree, given an expander on slots. -/
theorem exists_shape (h : Net d q) (e : Fin d ≃ Copies k) {n : ℕ} (le : q + 1 ≤ n)
    (W : Distances) (γ : ℝ) (hγ : 1 ≤ γ)
    (hexp : ∀ f, W (Node d) f →
      (∑ i, ∑ j, f (hub i) (hub j) ^ 2) ≤
      γ * d * ∑ a, ∑ i, f (hub i) (hub (h.π a i)) ^ 2) :
    ∃ S : Shape d k n 3, S.Spectral W (2 * γ * d) ∧
      ∀ G, Fintype.card (S.New G) = Fintype.card G.Old :=
  ⟨(layout h e).finish (fits h e le) (by decide)
    (chain h e) (chain_reach h e)
    (fun _ => meet e) (fun _ => meet_reach e)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ G x => (meets h e G x).1) (fun _ G x => (meets h e G x).2),
    (fun _ => spectral h W γ hγ hexp),
    (fun G => Fintype.card_congr (Equiv.prodCongr (Equiv.refl G.V) e))⟩

end Shape.Reset

end OAI.Geometry.Langlands.EF.Shrink
