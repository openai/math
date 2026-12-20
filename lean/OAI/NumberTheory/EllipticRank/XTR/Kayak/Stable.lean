module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Run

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

def dust (r : G.R) := r / (G.res cols)^8

private theorem union_assoc (S T U : Mask) : S ∪ T ∪ U = S ∪ (T ∪ U) := by
  exact HFinset.ext (by simp [or_assoc])


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem root_le : root ≤ G := root_le_ledger.trans h.charge.coarse

theorem dust_pos : 0 < dust r := by unfold dust; rtrop only [h.root_le,h.charge.pos]

theorem stability {t} (m : t ≤ rounds) (w : Stream) (S T : Mask) (p : HPerm World)
    {b : G.R} (hb : ∀ U, U ⊆ past t →
      d2 (fun z => X (pad (S ∪ U) z)) (fun z => X (pad (T ∪ U) (p z))) ≤ b) :
    d2 (Y t w S) (fun z => Y t w T (p z)) ≤ b + dust r := by
  have ly : Legal Y := h.legal
  have k : (t:ℝˢ) ≤ rounds := by exact_mod_cast m
  have u := h.root_le
  let cut U := U \ oppSet (past t)
  have sub U : cut U ⊆ past t := by
    intro i; simp [cut]
  have keep U (l : U ⊆ past t) : cut U = U := HFinset.ext (by simp [cut]; exact fun _ h => l h)
  have e := propagate (show G.Mod t by xrtrop +cash)
    (f := fun s U => d2 (Y s w (S ∪ cut U)) (fun z => Y s w (T ∪ cut U) (p z)))
    (a := b) (r := 4*fee r) ?_ ?_ t le_rfl ∅
  · have emp A : A ∪ cut ∅ = (A : Mask) := by unfold cut; standardize; simp
    rw [emp,emp] at e
    apply e.trans
    gcongr
    unfold dust fee; xrtrop +cash [h.charge.pos]
  · intro U
    simpa only [show Y 0 w = _ from funext fun A => funext fun z => h.start w A z] using
      hb _ (sub U)
  · intro s l U c hc
    let A := S ∪ cut U
    let B := T ∪ cut U
    let d J := d2 (Y s w (A ∪ J)) (fun z => Y s w (B ∪ J) (p z))
    have bd J (g : J ⊆ past (s+1) \ past s) : d J ≤ c := by
      have q : cut U ∪ J ⊆ past t := fun _ z =>
        (HFinset.mem_union.mp z).elim (fun m => sub U m) fun j =>
          past_mono (by standardize with l; omega) (HFinset.mem_sdiff.mp (g j)).1
      simpa only [d,A,B,keep _ q,union_assoc] using hc (cut U ∪ J)
    let a := peek s w
    refine le_trans (b := (d (left s a) + d (rhs s a))/2 + 4*fee r) ?_
      (by linarith only [bd _ (blocks s a).1,bd _ (blocks s a).2.1])
    unfold d d2
    focus_sum; intro z
    have l' := l.trans_le m
    exact (perturb h.charge.dim (h.unit ..) (h.unit ..) (add_le_add
      (h.step s l' w A z) (h.step s l' w B (p z)))).trans
        (add_le_add (Flag.d_mid_diag_sq ..) (by apply le_of_eq; ring))

theorem renamed {t} (m : t ≤ rounds) (w) (S : Mask) (p : HPerm Col)
    (fix : ∀ i, i ∈ past t → p i = i) :
    d2 (Y t w S) (fun z => Y t w (himage p S) (act (ren p) z)) ≤ 3 * dust r := by
  rw [show 3*dust r = 2*dust r + dust r by ring]
  apply h.stability m
  intro U s
  have k : himage p (S ∪ U) = himage p S ∪ U := by
    standardize with fix s
    ext
    simp
    grind
  have e := pad_compare h.charge p (S := S ∪ U) (T := himage p S ∪ U)
    (by rw [k]; intro _; exact id)
  rw [k] at e -- simplify
  have z (A : Mask) : HFinset.card (A \ A) = 0 := by standardize; simp
  simpa [cap,z,dust] using e

theorem gated {t} (m : t ≤ rounds) (w) (S : Mask) (c : Col)
    (gate : ∀ U, U ⊆ past t → Pure (f c) (S ∪ U)) :
    cost (Y t w S) (act (align (f c))) ≤ 2 * dust r := by
  rw [two_mul]
  exact h.stability m w S S _ (fun U s => pad_file h.charge _ c (gate U s))

omit h in
@[trop_trigger hnatCast]
theorem mask_cols (S : Mask) : (HFinset.card S:ℝˢ) ≤ cols := by
  standardize; exact_mod_cast (S.card_le_univ.trans (by simp))

theorem nested {t} (m : t ≤ rounds) (w) {S T : Mask} (n : S ⊆ T) :
    d2 (Y t w S) (Y t w T) ≤ 3*dust r + 8 * (cap G (T \ S) * (2^80*r)) := by
  have b := h.stability m w S T (act (ren 1))
    (b := 2*dust r + 8 * (cap G (T \ S) * (2^80*r))) ?_
  · simp only [act_ren_id] at b
    exact b.trans (by apply le_of_eq; ring)
  · intro U _
    have st : himage 1 (S ∪ U) ⊆ T ∪ U := by
      rw [himage_id]; intro i; simp; exact Or.imp (fun m => n m) id
    have a := pad_compare h.charge 1 st
    rw [himage_id] at a
    apply a.trans
    have c : cap G ((T ∪ U) \ (S ∪ U)) ≤ cap G (T \ S) := by
      unfold cap
      suffices HFinset.card ((T ∪ U) \ (S ∪ U)) ≤ HFinset.card (T \ S) by
        xrtrop +cash only [this,h.root_le]
      standardize
      apply Finset.card_le_card; intro; simp; tauto
    have rp := h.charge.pos
    gcongr
    exact le_rfl
