module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Pad
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Means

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

open scoped Classical
variable {f : File} {X : Vertex → V.Flag} {r : G.R} (h : Charge f X r)

abbrev cap (G : Scale) (S : Mask) := G.res (HFinset.card S)

private theorem flip_link (S : Mask) (x y : Vertex) (agree : ∀ r i, i ∉ S → x r i = y r i) :
    ∃ p : HPerm Vertex, ∀ a, flipIn S a x = flipIn S (p a) y := by
  standardize with agree
  refine ⟨Current.Core.flip (Current.Core.flip x y), ?_⟩
  intro a; funext r i
  by_cases e : i ∈ S
  · simp only [Current.Core.flip_app,ite_eq_left e]; cases x r i <;> cases a r i <;> cases y r i <;> rfl
  · simp [e,agree r i e]

private theorem joint (S : Mask) (x y : Vertex)
    (agree : ∀ r i, i ∉ S → x r i = y r i) (lx : Legal X) :
    e (X x) (X y) ≤ 2 * ravg (fun a => e (X x) (X (flipIn S a x))) +
      2 * ravg (fun a => e (X y) (X (flipIn S a y))) := by
  obtain ⟨p,h⟩ := flip_link S x y agree
  conv_rhs => rhs; rw [← ravg_equiv p _]
  focus_sum; intro a
  rw [← h, e_comm (X y)]
  exact e_via ..

include h
private theorem tariff (S : Mask) :
    ravg (fun x => ravg (fun a => e (X x) (X (flipIn S a x)))) ≤ cap G S * (2^80*r) := by
  have : Breeze G := ⟨root_le_ledger.trans h.coarse⟩
  have := lift_small G Col
  have lx : Legal X := h.lx
  rw [ravg_swap _]
  focus_sum; intro
  exact cost_mask lx S _ (fun _ _ => h.refresh _)

theorem pad_compare {S T : Mask} (p : HPerm Col) (m : himage p S ⊆ T) :
    d2 (fun z => X (pad S z)) (fun z => X (pad T (act (ren p) z))) ≤
      2 * (r / (G.res cols)^8) + 8 * (cap G (T \ himage p S) * (2^80*r)) := by
  have lx : Legal X := h.lx
  obtain ⟨q,k⟩ := pad_relabel p m
  let σ : HPerm World := act (ren p)
  let b (x : Vertex) := ravg (fun a => e (X x) (X (flipIn (T \ himage p S) a x)))
  have lb : Legal b := by legal
  let u z := ren q (pad S z)
  let v z := pad T (σ z)
  have lu : Legal u := by legal
  have lv : Legal v := by legal
  have t : d2 (fun z => X (u z)) (fun z => X (v z)) ≤ 2 * ravg b + 2 * ravg b := by
    conv_rhs =>
      lhs; rw [← ravg_equiv (ren q) b, ← (pad_balanced S).reindex _]
    conv_rhs =>
      rhs; rw [← (pad_balanced T).reindex _, ← ravg_equiv σ _]
    unfold d2
    focus_sum; intro z
    exact joint _ _ _ (k z) lx
  refine (via _ (fun z => X (u z)) (fun z => X (v z))).trans (add_le_add ?_ ?_)
  · gcongr
    unfold d2 u
    rw [(pad_balanced S).reindex (fun x => e (X x) (X (ren q x)))]
    exact h.rename q
  · unfold b at t
    linarith only [t,tariff h (T \ himage p S)]

theorem pad_file (S : Mask) (c : Col) (m : Pure (f c) S) :
    cost (fun z => X (pad S z)) (act (align (f c))) ≤ r / (G.res cols)^8 := by
  have lx : Legal X := h.lx
  unfold cost
  rcases pad_gate S _ m with n | n
  · simp [n]
    have p := h.pos; positivity
  · simp_rw [n]
    rw [(pad_balanced S).reindex (fun x => e (X x) (X (align (f c) x)))]
    exact h.gate c

omit h in
@[simp] theorem himage_id (S : Mask) : himage 1 S = S := by standardize; simp

omit h in
@[simp] theorem act_ren_id (z : World) : act (ren 1) z = z := by unfold ren; standardize; rfl
