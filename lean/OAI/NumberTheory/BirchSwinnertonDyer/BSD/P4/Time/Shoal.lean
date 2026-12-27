module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Packing.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic

/-!
# Rank bound and geometry for crossing a gap

For each grid at any given index, choose a subedge, the gap, with
the following properties:
* restriction to the gap measures errors, at rank dropping
  exponentially with gap precision;
* behind it, the two clocks always read a bright cell;
* for any paid prescription, splitting is possible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open P2 SharedCat _root_.CategoryTheory CategoryTheory BSD.Bound Log Real

variable {C : Context} {W : WX C} {e : Crossing W}

/-- Suitable gap. Concentrated on index i in the sense that
the remaining part is zero elsewhere. -/
structure Slice (e : Crossing W) (i : W.α) (g : Ticks) (r : ℝ) (v : Cut W.S) : Prop where
  ok : GapOK g r (e.p i) (v.val i)
  off (j) : j ≠ i → v.val j = e.p j

/-- Sufficiently cheap gap tests exist. -/
def Shoal (e : Crossing W) (X : Sh W.I W.T (Obj W.vp)) : Prop :=
  ∀ d : W.T, ∃ c, 0 ≤ c ∧ ∀ i g r, ∃ v Z, Slice e i g r v ∧
    Nonempty (Float X d (e.seamCut v) Z) ∧
    exp (2 * |r| / 3) * C.R.rankA.raw (𝟙 (Z.raw i)) ≤ exp (c * (1 + (|W.b.u i| + ell g.loss)))

variable {i : W.α} {g : Ticks} {r : ℝ} {v : Cut W.S}

lemma Slice.le (h : Slice e i g r v) : v ≤ e.line := by
  intro j
  by_cases m : j = i
  · subst j; exact h.ok.le
  · rw [h.off j m]

private lemma absorb (c r : ℝ) : c * ell r ≤ |r|/3 + (3*c^2 + 1) := by
  have h := pow_le_pow_left₀ (by positivity)
    (show ell r / 2 ≤ _ from (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) 2
  rw [sq (exp _), ← exp_add, add_halves, exp_ell] at h
  nlinarith [sq_nonneg (3*c - ell r/2)]

lemma Crossing.shoal (e : Crossing W) {w} (hw : W.Valid w) :
    Shoal e (e.tray w).slot := by
  intro d
  obtain ⟨B,hB,k⟩ := Packing.afloat hw e d
  obtain ⟨c,hc,b⟩ := hB.bound
  refine ⟨c + (3*c^2 + 1),by positivity,fun i g r => ?_⟩
  let j : Packing.Request W := ⟨i,g,r⟩
  obtain ⟨v,le,gap,ok,off⟩ := Packing.existence e j
  have s : Slice e i g r v := ⟨ok,off⟩
  obtain ⟨_,f,rk⟩ := k j le gap
  refine ⟨_,_,s,f,?_⟩
  rw [show 2 * |r| / 3 = (-|r|/3)+|r| by ring, exp_add,mul_assoc]
  specialize b j
  dsimp [Packing.scale,j] at b rk
  rw [abs_of_nonneg (show 0 ≤ |W.b.u i| + ell g.loss + ell r by positivity)] at b
  refine (mul_le_mul_of_nonneg_left (rk.trans (le_of_abs_le b)) (exp_nonneg _)).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith only [absorb c r, abs_nonneg r, show
    0 ≤ (3*c^2+1) * (|W.b.u i| + ell g.loss) by positivity]

lemma Shoal.shade {X} (h : Shoal e X) (d) :
    ∃ P : Growth, ∀ i g r, ∃ v Z, Slice e i g r v ∧
    Nonempty (Float X d (e.seamCut v) Z) ∧
    C.R.rankA.raw (𝟙 (Z.raw i)) ≤ Pane.shade P (W.b.u i) g r := by
  obtain ⟨c,hc,k⟩ := h d
  refine ⟨Growth.const c * (1 + Growth.id),fun i g r => ?_⟩
  obtain ⟨_,_,s,f,u⟩ := k i g r
  refine ⟨_,_,s,f,?_⟩
  rw [Pane.shade]
  refine le_trans (b := exp (_ - 2 * |r| / 3)) ?_ (exp_le_exp.mpr
    (sub_le_sub_left (by linarith [abs_nonneg r]) _))
  rw [exp_sub,le_div_iff₀' (exp_pos _)]
  simpa [abs_of_nonneg hc,max_eq_right (show 0 ≤ |W.b.u i| + ell g.loss by positivity)] using u

/-! ### Geometry -/

private def ThinAt (_e : Crossing W) (i : W.α) (v : Cut W.S) (s : Set ℝ) : Prop :=
  (∀ j, j ≠ i → v.val j = 0) ∧ (v.val i).times ⊆ s

/-- Shrink on one side. -/
def Side (_e : Crossing W) (i : W.α) (v : Cut W.S) (s : Set ℝ) : Prop :=
  ∀ q : Cut W.S, (q.val i).times ⊆ sᶜ → apart q.val v.val

private lemma ThinAt.side {s} (h : ThinAt e i v s) : Side e i v s := by
  intro q miss j z
  by_cases m : j = i
  · subst j
    by_cases k : q.val i z = 0
    · exact Or.inl k
    right
    by_contra l
    exact miss (Seam.mem_times ((q.2 i z).lt_of_ne' k)) (h.2 (Seam.mem_times ((v.2 i z).lt_of_ne' l)))
  · rw [h.1 j m]; exact Or.inr rfl

namespace Slice
variable {a : Tile}

lemma dark (s : Slice e i a.g a.r v) :
    ∃ q, q + v = e.line ∧ Blind a a.brightᶜ q := by
  let q : Cut W.S := ⟨_,sub_nonneg.mpr s.le⟩
  refine ⟨q,Subtype.ext (sub_add_cancel ..),fun j x y n h => ?_⟩
  by_cases m : j = i
  · subst j
    exact n (a.mem_bright (s.ok.safe h))
  have k : q.val j = 0 := sub_eq_zero.mpr (s.off j m).symm
  rwa [k, Seam.times_zero] at h

private lemma tail (s : Slice e i a.g a.r v)
    {t : Set ℤ} {b : Set a.Cell} (h : a.Flash (e.p i) t b) :
    ∃ l : Cut W.S, l.val i = s.ok.part t ∧ ThinAt e i l (a.g.bin ⁻¹' t) ∧ Blind a bᶜ l := by
  obtain ⟨l,k,off⟩ := Packing.patch (u:=W.b.u) 0 i (s.ok.part_nonneg t)
  refine ⟨l,k,⟨off,by rw [k]; exact fun _ m => s.ok.bin_mem m⟩,
    fun j x y n m => ?_⟩
  by_cases z : j = i
  · rw [z,k] at m
    exact n (h.part s.ok m)
  rw [show l.val j = 0 from off j z, Seam.times_zero] at m
  exact m

variable {f : Cut W.P}

lemma flash (s : Slice e i a.g a.r v)
    {t : Set ℤ} {b : Set a.Cell} (h : a.Flash (e.p i) t b)
    {w} (le : Pole.uniform w ≤ f.val i)
    (pay : Paid (e.p i) (|a.r| + a.g.loss) w (fun x => a.g.bin x ∈ t)) :
    ∃ l r, Shows e a b v l r f ∧ Side e i l (a.g.bin ⁻¹' t) ∧
      Side e i r (a.g.bin ⁻¹' t)ᶜ := by
  obtain ⟨l,x,L,on⟩ := tail s h
  obtain ⟨r,y,R,off⟩ := tail s h.compl
  rw [compl_compl] at off
  refine ⟨l,r,⟨⟨?_,?_,?_⟩,on,off⟩,L.side,R.side⟩
  · refine Subtype.ext (Ctrl.ext (funext fun j => ?_))
    change l.val j + r.val j + v.val j = e.p j
    by_cases z : j = i
    · rw [z,x,y,s.ok.parts_eq,sub_add_cancel]
    rw [L.1 j z,R.1 j z,s.off j z,add_zero,zero_add]
  · exact Apart.symm (L.side r R.2)
  obtain ⟨q,k,g⟩ := Packing.patch (u:=W.b.u) 0 i pay.uniform_nonneg
  refine ⟨q,fun j => ?_,fun j => ?_⟩
  · by_cases z : j = i
    · rw [z,k]; exact le
    rw [g j z]; exact f.2 j
  · by_cases z : j = i
    · rw [z,k,x,y]; exact pay.guards le_rfl s.ok
    rw [g j z,R.1 j z]
    exact Guards.zero _

lemma read {φ} (s : Slice e i g r v) (pay : e.Buys f i g r φ) :
    ∃ (a : Tile), a.g = g ∧ a.r = r ∧ ∃ u : a.Cell → ℝ,
      (∀ x y, e.when i x y → a.cell x y ∈ a.bright → u (a.cell x y) = φ (x-y)) ∧
      ∀ z, ∃ l r, Shows e a {c | c ∈ a.bright ∧ u c = z} v l r f := by
  obtain ⟨pt,w,le,k⟩ := pay
  obtain ⟨a,rfl,rfl,u,hc,h⟩ := k.read pt s.ok.compact r
  refine ⟨a,rfl,rfl,u,hc,fun z => ?_⟩
  obtain ⟨_,ht,p⟩ := h z
  obtain ⟨_,_,j,_⟩ := s.flash ht le p
  exact ⟨_,_,j⟩

end Slice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
