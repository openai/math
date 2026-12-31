module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff.Dot

/-!
# From principal to general seals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff

open Section Fam Topology
open scoped ENNReal

variable {D : DivSys} {F : Fam D}
open Filter (Tendsto atTop)

section

/-- Scalar families are intersections, including via principal minors. -/
lemma scalar_iInf [BasicAPI] [F.Sound] {ι : Type} {d : D} {f : ι → D}
    (h : ∀ j, f j ≤ d)
    (near : ∀ i ε, 0 < ε → ∃ j, D.deg d i - D.deg (f j) i < ε) :
    (⨅ j, F.scalar (f j)) = F.scalar d := by
  apply le_antisymm _ (le_iInf fun j => F.scalar_anti (h j))
  rw [← F.bd_scalar d, F.basic.le_bd_iff, F.basic.gen_scalar]
  refine ⟨le_top,fun i => ?_⟩
  apply le_antisymm _ bot_le
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [show (⊥ : ℝ≥0∞) = 0 from rfl, zero_add]
  by_cases fε : ε = ⊤
  · exact fε.ge.trans' le_top
  obtain ⟨j,t⟩ := near i _ (ENNReal.toReal_pos hε.ne' fε)
  have b := F.basic.beta_twist_self i (sub_nonneg.mpr (h j)) (F.line (-d))
  rw [F.basic.twist_line, show d - f j + -d = -(f j) by abel, val_line,val_line,neg_neg,neg_neg,
    map_sub, Pi.sub_apply] at b
  exact ((F.beta i).mono_left (iInf_le _ j)).trans
    (b.trans_le (ENNReal.ofReal_le_of_le_toReal t.le))

def Minor (d : D) := {p : D.pr // p.val ≤ d}
def Minor.money {d : D} (p : Minor d) : D := p.val.val
lemma Minor.near (d : D) (i ε) (hε : 0 < ε) :
    ∃ p : Minor d, D.deg d i - D.deg p.money i < ε := by
  obtain ⟨p,l,t⟩ := D.majorize i (-d) hε
  refine ⟨⟨-p, neg_le.mp l⟩, ?_⟩
  change _ - D.deg (-p.val) i < ε
  rw [map_neg,Pi.neg_apply] at *
  linarith

lemma scalar_minor [BasicAPI] [F.Sound] (d : D) :
    F.scalar d = (⨅ p : Minor d, F.scalar p.money) :=
  (scalar_iInf (fun p => p.prop) (Minor.near d)).symm

lemma through {ι : Type} [Nonempty ι] {f : ι → F} {a x : F}
    (hx : F.Small x) (l : ∀ j, f j ≤ x) (h : Directed (· ≥ ·) f)
    {z} (p : ∀ j, z ≤ f j ⊔ a) :
    z ≤ (⨅ j, f j) ⊔ a := by
  let y := ⨅ j, f j
  apply F.reflect; intro w
  let g := F.ell w
  suffices g x y + g z (y ⊔ a) ≤ g x y + 0 from
    nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left (hx.finite _ _).ne).mp this)
  conv_lhs => left; rw [F.upper w h]
  rw [add_zero,ENNReal.iSup_add]
  refine iSup_le fun j => ?_
  rw [← g.add (l j) (iInf_le ..)]
  exact add_le_add le_rfl ((g.mono_left (p j)).trans (g.sup_diag_le ..))

end

variable {E : Type} [CompleteLattice E] [Ranked E] (g : Glass F E)

lemma layer {x y : F} (hx : Quiet x) (hy : Quiet y) (a : E) :
    x ⊓ y ⊔ g.inc a = (x ⊔ g.inc a) ⊓ (y ⊔ g.inc a) := by
  apply le_antisymm (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl))
  let A := g.inc a
  have j : (y ⊔ A) ⊓ (x ⊔ y) = x ⊓ A ⊔ y := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm A,g.sup hx hy,
      sup_comm (x ⊓ _), ← sup_assoc, sup_inf_self, sup_comm]
  have k : (y ⊔ A) ⊓ x = x ⊓ A ⊔ x ⊓ y := by
    rw [inf_comm x y,← sup_inf_assoc_of_le _ inf_le_left, ← j,inf_assoc, inf_eq_right.mpr (show x ≤ x ⊔ y from le_sup_left)]
  rw [sup_comm x, sup_inf_assoc_of_le _ le_sup_right, inf_comm x,k]
  exact sup_le le_sup_right (sup_le (le_sup_of_le_right inf_le_right) le_sup_left)

variable [BasicAPI] [F.Sound]

lemma minor (a : E) (d : D) :
    F.scalar d ⊔ g.inc a = ⨅ p : Minor d, F.scalar p.money ⊔ g.inc a := by
  apply le_antisymm (le_iInf fun p => sup_le_sup (F.scalar_anti p.prop) le_rfl)
  let z := ⨅ p : Minor d, F.scalar p.money ⊔ g.inc a
  obtain ⟨p,_⟩ := Minor.near d false _ one_pos
  let x := F.scalar p.money
  let ι := {w : F // w ≤ x ∧ Quiet w ∧ z ≤ w ⊔ g.inc a}
  have point (q : Minor d) : z ≤ F.scalar q.money ⊔ g.inc a := iInf_le _ q
  have center : ι := ⟨x, le_rfl, .scalar _, point p⟩
  let : Nonempty ι := ⟨center⟩
  let meet (w : ι) (u) (qu : Quiet u) (pu : z ≤ u ⊔ g.inc a) : ι :=
    ⟨w.val ⊓ u,inf_le_of_left_le w.prop.1,w.prop.2.1.inf qu,
      by rw [layer g w.prop.2.1 qu]; exact le_inf w.prop.2.2 pu⟩
  have dir : Directed (· ≥ ·) (fun w : ι => w.val) :=
    fun i j => ⟨meet i _ j.prop.2.1 j.prop.2.2,inf_le_left,inf_le_right⟩
  apply (through (F.small_scalar _) (fun w => w.prop.1) dir (fun w => w.prop.2.2)).trans
  apply sup_le_sup _ le_rfl
  rw [scalar_minor d]
  exact le_iInf fun q => iInf_le_of_le (meet center _ (.scalar _) (point q)) inf_le_right

omit [BasicAPI] [F.Sound] in
lemma sealed_iInf {ι : Type} {x : ι → F} (h : ∀ i, F.bd (x i) = x i) :
    F.bd (⨅ i, x i) = ⨅ i, x i :=
  le_antisymm (le_iInf fun i => (F.bd.monotone (iInf_le _ i)).trans_eq (h i)) (F.le_bd _)

theorem full [AxisAPI] (a : E) : Full (g.inc a) (rk a) := by
  have h : Dot (g.inc a) (rk a) := {
    exact := fun w => by rw [g.cost w (.scalar _),F.free_rank,ENNReal.toReal_ofReal (vol_nonneg _)]
    cut := fun p => g.cut p a }
  have s (d) : F.bd (F.scalar d ⊔ g.inc a) = F.scalar d ⊔ g.inc a := by
    rw [minor]
    exact sealed_iInf (fun p => h.sealed _)
  exact ⟨fun w d => g.cost w (.scalar d) a,h.cut,s,h.meet s⟩

end OAI.NumberTheory.Langlands.BlochKato.Sheets.Coeff
