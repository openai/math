module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Stable

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

/-- Enflo with spectators by conditioning. -/
theorem act_cost [G.Small Col] {F : World → V.Flag} (lf : Legal F) (S : Mask)
    {b : G.R} (h : ∀ i, i ∈ S → ∀ p, cost F (act (single i p)) ≤ b)
    (a : Vertex) (nn : 0 ≤ b) :
    cost F (act (flipIn S a)) ≤ G.res cols * b := by
  let p := mask S a
  have d := cost_sections lf (fun s => act (flipPart s p))
    (fun i => act (single i (column i p))) ?_ ?_ ?_
  · rw [show flipIn S a = flipPart IPred.fullP p by unfold p; standardize; simp]
    refine d.trans ?_
    rw [← Col_card,← Scale.sum_const]
    focus_sum; intro i
    by_cases m : i ∈ S
    · exact h i m _
    · have : act (single i (column i p)) = 1 := by
        unfold p; standardize with m; ext <;> simp [m]
      rw [this,cost_one]; exact nn
  · standardize; ext <;> simp
  · standardize; intros; ext <;> simp
  · intro s j k x; standardize with k
    constructor <;> ext r i
    all_goals by_cases e : i = j <;> simp [e,k]
    all_goals by_cases u : s i <;> simp [u,e]

abbrev all := HFinset.univ Col


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem still {t} (m : t ≤ rounds) (w) (z) :
    e (Y t w all z) (X (ifst z)) ≤ dust r := by
  have ly : Legal Y := h.legal
  have lx : Legal X := h.charge.lx
  have u := h.root_le
  have k := propagate (show G.Mod rounds by trop only [u])
    (f := fun s y => e (Y s w all y) (X (ifst y))) (a := 0) (r := 2*fee r)
    ?_ ?_ t m z
  · refine k.trans ?_; unfold dust fee
    xrtrop +cash only [m,u,h.charge.pos]
  · intro y
    rw [h.start, show pad all y = ifst y by unfold all; standardize; simp, e_self]
  · intro s l y p hp
    have a S : all ∪ S = all := by unfold all; standardize; simp
    have d := step_one h.charge.dim (h.unit ..) (h.charge.unit (ifst y)) (h.step s l w all y)
    simp only [a,e_self] at d
    linarith only [d,hp y]

theorem near {t} (m : t ≤ rounds) (w) {S : Mask} (large : bulk ⊆ S) :
    d2 (fun z => X (ifst z)) (Y t w S) ≤ G.res cols * r / 1000 := by
  have ly : Legal Y := h.legal
  have lx : Legal X := h.charge.lx
  rw [d2_sym]
  have b : d2 (Y t w all) (fun z => X (ifst z)) ≤ dust r := by
    unfold d2; focus_sum; intro; exact h.still m w _
  have d := h.nested m w (show S ⊆ all from fun _ _ => HFinset.mem_univ _)
  have l : HFinset.card (all \ S) ≤ off rounds := by
    rw [← bulk_out]
    standardize with large
    apply Finset.card_le_card; intro i; simp; exact mt (fun m => large m)
  apply (via _ (Y t w all) _).trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left d (by norm_num))
    (mul_le_mul_of_nonneg_left b (by norm_num)))
  unfold dust cap
  xrtrop +cash only [l,h.root_le,h.charge.pos]

private theorem loud (t) (m : t ≤ rounds) (w) {S : Mask} (large : bulk ⊆ S) :
    ∃ i, i ∈ bulk ∧ ∃ p, r/100 < cost (Y t w S) (act (single i p)) := by
  by_contra! quiet
  have u := h.root_le
  have rp := h.charge.pos
  have : Breeze G := ⟨u⟩
  have := lift_small G Col
  have ly : Legal Y := h.legal
  have lx : Legal X := h.charge.lx
  have v : 0 < G.res cols * r := by rtrop only [u,rp]
  suffices variance X ≤ G.res cols * r / 2 by linarith only [h.charge.var,this,v]
  rw [cost_all lx all (HFinset.mem_univ)]
  focus_sum; intro a
  have b := cost_via (fun z => X (ifst z)) (Y t w S) (act (flipIn bulk a))
  have q : cost (fun z => X (ifst z)) (act (flipIn bulk a)) = cost X (flipIn bulk a) := by
    have eq z : ifst (act (flipIn bulk a) z) = flipIn bulk a (ifst z) := by standardize; rfl
    unfold cost; simp_rw [eq]; rw [ravg_pair _]; simp
  rw [q] at b
  have small : cost X (flipIn (oppSet bulk) a) ≤ G.res cols * r / 100 := by
    apply (cost_mask lx _ a (fun _ _ => h.charge.refresh _)).trans
    rw [bulk_out]
    rtrop only [u,rp]
  have fac : flipIn all a = flipIn bulk a * flipIn (oppSet bulk) a := by
    unfold all; generalize bulk = B; standardize; ext z r i; by_cases e : i ∈ B <;> simp [e]
  rw [fac]
  linarith only [cost_comp lx (flipIn bulk a) (flipIn (oppSet bulk) a),small,b,
    act_cost (by legal) bulk quiet a (by positivity), h.near m w large,v]

theorem signal {t} (m : t ≤ rounds) (w) {S T : Mask} (large : bulk ⊆ S)
    (i : Col) (short : i ∈ deck) (iS : i ∈ S) (iT : i ∉ T) :
    r/100000 ≤ d2 (Y t w S) (Y t w T) := by
  obtain ⟨j,jB,b,v⟩ := h.loud t m w large
  have iClear := deck_clear short t
  have jClear : j ∉ past t := fun e => bulk_clear jB (past_mono m e)
  have jS := large jB
  obtain ⟨p,ij,stab,fix⟩ : ∃ p : HPerm Col, p i = j ∧ himage p S = S ∧
      ∀ a, a ∈ past t → p a = a := by
    standardize with iS jS iClear jClear
    refine ⟨Equiv.swap i j,by simp, ?_, fun a ma =>
      Equiv.swap_apply_of_ne_of_ne (by aesop) (by aesop)⟩
    ext a; simp [Equiv.swap_apply_def]; grind
  let g := act (ren p)
  have renCost := h.renamed m w S p fix
  rw [stab] at renCost
  change cost (Y t w S) g ≤ _ at renCost
  have conj : act (single j b) = g * act (single i b) * g⁻¹ := by
    unfold g; rw [← ij, single_rename]; standardize; rfl
  rw [conj] at v
  let q := act (single i b)
  have same z : Y t w T (q z) = Y t w T z := by
    have ez : q z = ipair (single i b (ifst z)) (isnd z) := by unfold q; standardize; rfl
    rw [ez,h.reads t w T _ (ifst z)]
    · simp
    · intro r k m
      have n : k ≠ i := by rintro rfl; exact iT (m short)
      standardize with n; simp [n]
  have cq : cost (Y t w T) q = 0 := by unfold cost; simp [same]
  have ly : Legal Y := h.legal
  have ls : Legal (Y t w S) := by legal
  have a : 3*dust r ≤ r/10000 := by unfold dust; rtrop only [h.root_le,h.charge.pos]
  change r/100 < cost _ (g * q * g⁻¹) at v
  linarith only [v,cost_comp ls (g*q) g⁻¹,cost_inv ls g,cost_comp ls g q,
    cost_via (Y t w S) (Y t w T) q,cq,renCost,a,h.charge.pos]
