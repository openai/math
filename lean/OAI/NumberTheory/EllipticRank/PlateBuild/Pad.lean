module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Pull

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

/-- Projection diagonal on a line. -/
def pad (l : Line R) (U : Region letters) : Arr R R :=
  ⟨fun i j => if Key.store (l j) ∈ U ∧ i = j then 1 else 0, by legal⟩

lemma scan_pad (l m : Line R) (x y : Sigil p A) (U : Region letters)
    (onR : ∀ i j, Key.store (l j) ∈ U → cell x i (l j) = cell y i (m j))
    (offR : ∀ i j, Key.store (l j) ∉ U → cell x i (l j) = 0) :
    scan l x = (scan m y).comp (run h X (pad l U)) := by
  unfold scan; rw [←run_comp]
  refine congrArg _ (MatZ.eq_of_entries fun i j => ?_)
  rw [MatZ.comp_entry,Integer.sum_eq_single j _ ?_ ?_]
  · by_cases h : Key.store (l j) ∈ U
    · simp [form,pad,h,onR i j h]
    · simp [form,pad,h,offR i j h]
  · intro k e; simp [pad,e]
  · legal

lemma stable_cut (U : Region letters) : Stable (budget p) (cut U) := fun _ _ hx => hx.cut U

lemma scan_cut (l : Line R) (U) (x : Sigil p A) :
    scan l (act (stable_cut U) x) = (scan l x).comp (run h X (pad l U)) :=
  scan_pad l l _ _ U (fun _ _ e => Subtype.ext (by simp [cell,act,Expr.row_cut,e]))
    (fun _ _ e => Subtype.ext (by simp [cell,act,Expr.row_cut,e]))

variable (f : Socket letters) {d : ℝˢ}

/-- Rename a whole line. -/
def sendLine (d : ℝˢ) (l : Line R) : Line R := opack (fun j => Key.rename f d (l j))

lemma sendLine_apply (d : ℝˢ) (l : Line R) (j) :
    sendLine f d l j = Key.rename f d (l j) :=
  opack_apply (f := fun j => Key.rename f d (l j)) (by legal) j

lemma rows_peek : RowsMap (p := p) (Stable.peek f) := by
  intro R l
  refine ⟨sendLine f 0 l,Little.id R, fun x => ?_⟩
  rw [run_id,Hom.comp_id]
  unfold scan
  refine congrArg _ (MatZ.eq_of_entries fun i j => Subtype.ext ?_)
  simp [form_apply,sendLine_apply,act]
  rw [sendLine_apply,Key.tag_rename]

lemma cell_post (md : D.Mod d) (x : Sigil p A) (i) (j : Key letters) :
    cell (act (Stable.post f md) x) i (j.rename f d) = cell x i j :=
  Subtype.ext (by simp [cell,act]; rw [Key.tag_rename])

lemma scan_post (md : D.Mod d) (x : Sigil p A) (l : Line R) :
    scan (sendLine f d l) (act (Stable.post f md) x) = scan l x := by
  unfold scan; refine congrArg _ (MatZ.eq_of_entries fun _ _ => ?_)
  simp [form,sendLine_apply,cell_post f md]

/-- A matching receiver. -/
lemma back_exists (d : ℝˢ) {I : NSA.Obj} (l : I ⟶ᵢ keys letters) :
    ∃ m : I ⟶ᵢ keys letters, ∀ j, Key.store (l j) ∈ f.range →
      Key.rename f d (m j) = l j := by
  standardize
  have h (j : I) : ∃ k : font.Key, (l j).store ∈ Set.range f → k.rename f d = l j := by
    generalize l j = k
    by_cases h : k.store ∈ Set.range f
    · obtain ⟨x,h⟩ := h
      refine ⟨⟨k.tag,k.time-d,x⟩,fun _ => ?_⟩
      simp [Alphabet.Key.rename,h]
    · exact ⟨k,fun e => (h e).elim⟩
  exact Classical.skolem.mp h

/-- Substitution property for posting (rename into socket, adjust time). -/
lemma rows_post (md : D.Mod d) : RowsMap (p := p) (Stable.post f md) := by
  intro R l
  obtain ⟨m,k⟩ := back_exists f d l
  refine ⟨m,pad l f.range,fun x => ?_⟩
  apply scan_pad
  · intro i j t; rw [←k j t]; exact cell_post f md x i _
  · intro i j t
    exact Subtype.ext (by simp [cell,act,Expr.row_post_off _ _ _ _ _ _ t])

lemma spread_peel (i : Socket letters) (md : D.Mod d) :
    Spread (p := p) ((Stable.post i md).mul (Stable.peek f)) :=
  ((rows_post i md).mul (rows_peek f)).spread

lemma sol_post (md : D.Mod d) (l : Line R) (g : File p) :
    sol (sendLine f d l) (load (Stable.post f md) g) = sol l g := by
  rw [sol_load _ _ _ l (Little.id R), run_id]
  · ext; rw [Hom.mem_preimage,Hom.id_apply]
  intro c _
  rw [run_id,Hom.comp_id]
  exact scan_post f md _ _

/-- Price is even invariant: also test on the renamed line. -/
lemma price_post (md : D.Mod d) (g : File p) :
    price (load (Stable.post f md) g) = price g := by
  refine le_antisymm ((rows_post f md).spread.price_le g) ?_
  let l := line (spine g)
  refine le_trans ?_ (height_le (sendLine f d l))
  rw [height,sol_post f md]
  exact le_rfl

lemma scope_post (md : D.Mod d) (g : File p) (x : Sigil p A) :
    scope (load (Stable.post f md) g) (act (Stable.post f md) x) = scope g x := by
  refine le_antisymm ((rows_post f md).spread.scope_le g x) ?_
  let l := line (spine g ⊔ keysOf x)
  refine le_trans ?_ (reach_le (sendLine f d l))
  rw [reach,scan_post f md,sol_post f md]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.PlateBuild
