module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Turn

/-!
# Adjoining a plus event: blend relation

If an expression with one Boolean hole gives vanishing cuts X (assuming
the new atom false) and Y (assuming true), actual substitution of a plus
event gives a cut Z that is a *blend* of X,Y. The blend relation is a
sublattice by design. When X,Y are flat and gear invariant, Z is uniquely
determined on a slightly narrower region (two formulas), and is itself
flat there.

This file works with the pure cut content; no expressions yet.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Pen

variable {T : Tower} {C : Sheet}

/-- Region charged a budget `d`: only use widths which have at least
this much spare. -/
def pay (D : Set (HMat ℕ)) (d : HMat ℕ) : Set (HMat ℕ) := {u | u-d ∈ D}

@[simp] theorem mem_pay {D : Set (HMat ℕ)} {u d} : u ∈ pay D d ↔ u-d ∈ D := .rfl

@[simp] theorem pay_zero (D) : pay D 0 = D := by ext; simp

theorem pay_pay (D) (d e) : pay (pay D e) d = pay D (d+e) := by ext; simp [sub_add_eq_sub_sub]

theorem pay_sub {s D} (h : Domain s D) {d : HMat ℕ} (hw : d.Width s) (hn : 0 ≤ d) :
    pay D d ⊆ D := by
  intro u hu; simpa using h.add (mem_pay.mp hu) hw hn

theorem pay_domain {s D} (h : Domain s D) {d : HMat ℕ} (hw : d.Width s) :
    Domain s (pay D d) := by
  have eq : pay D d = {u : HMat ℕ | u.Width s ∧ u + -d ∈ D} := by
    ext u
    simp only [mem_pay, Set.mem_ofPred_eq, ← sub_eq_add_neg, iff_and_self]
    intro hu
    simpa using (h.width hu).add hw
  rw [eq]
  exact h.slice (Finset.Subset.refl _) _

namespace Turn

variable (p : Turn T C) (F : Pen T C)

/-- The blend relation: Y smaller, X larger kernel (hole replaced by
true, respectively false); Z result of filling the hole. -/
structure Blend (X Y Z : HMat ℕ → C.Cut) : Prop where
  le {u} : u ∈ F.dom → Y u ≤ X u
  row {u} : u-p.d ∈ F.dom →
    Z u ≤ X u ⊓ (p.row F u).comap (Y (u+p.d))
  col {u} : u-p.d ∈ F.dom →
    Y u ⊔ (p.col F (u-p.d)).map (X (u-p.d)) ≤ Z u

namespace Blend
variable {p F} {u v : HMat ℕ} {X Y Z X' Y' Z' : HMat ℕ → C.Cut}

theorem inf (h : p.Blend F X Y Z) (g : p.Blend F X' Y' Z') :
    p.Blend F (X ⊓ X') (Y ⊓ Y') (Z ⊓ Z') where
  le hu := inf_le_inf (h.le hu) (g.le hu)
  row hu := by
    simp only [Pi.inf_apply, comap_inf]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (h.row hu) (g.row hu)
  col hu := by
    simp only [Pi.inf_apply]
    exact le_inf
      ((sup_le_sup inf_le_left (map_mono _ inf_le_left)).trans (h.col hu))
      ((sup_le_sup inf_le_right (map_mono _ inf_le_right)).trans (g.col hu))

theorem sup (h : p.Blend F X Y Z) (g : p.Blend F X' Y' Z') :
    p.Blend F (X ⊔ X') (Y ⊔ Y') (Z ⊔ Z') where
  le hu := sup_le_sup (h.le hu) (g.le hu)
  row hu := by
    simp only [Pi.sup_apply]
    exact sup_le
      ((h.row hu).trans (inf_le_inf le_sup_left (comap_mono _ le_sup_left)))
      ((g.row hu).trans (inf_le_inf le_sup_right (comap_mono _ le_sup_right)))
  col hu := by
    simp only [Pi.sup_apply, Arr.map_sup]
    rw [sup_sup_sup_comm]
    exact sup_le_sup (h.col hu) (g.col hu)

end Blend

/-- A possible old kernel. -/
structure Safe (X : HMat ℕ → C.Cut) : Prop where
  flat : F.FlatCut X
  stable : p.Stable F X

variable {p F} {u v : HMat ℕ} {X Y Z X' Y' Z' : HMat ℕ → C.Cut}

namespace Valid
variable (k : p.Valid F) (hf : F.Ex)
include k hf

theorem sub : pay F.dom p.d ⊆ F.dom := pay_sub hf.toDomain k.width k.step.nonneg

theorem undo (hu : u-p.d ∈ F.dom) : u ∈ F.dom := k.sub hf hu

theorem safe_full : p.Safe F F.full := ⟨hf.flatCut_full, k.full⟩

omit k in
theorem safe_bot : p.Safe F ⊥ := ⟨hf.toSeparated.flatCut_bot, fun _ _ => .bot⟩

theorem fixed (h : p.Safe F X) : p.Blend F X X X where
  le _ := le_rfl
  row hu := by rw [k.row_comap hf h.flat h.stable hu]; exact le_inf le_rfl le_sup_right
  col hu := sup_le le_rfl (by simpa using k.col_le hf h.flat.toStable h.stable hu)

theorem activated : p.Blend F F.full ⊥ (p.plus F) where
  le _ := bot_le
  row hu := le_inf (k.le (k.undo hf hu)) le_rfl
  col hu := sup_le bot_le (by simpa using k.col_le_plus hf hu (F.full _))

theorem cross_eq (hx : p.Safe F X) (hy : p.Safe F Y) (hu : u-p.d ∈ F.dom)
    (hle : Y u ≤ X u) :
    X u ⊓ (p.row F u).comap (Y (u+p.d)) =
      Y u ⊔ (p.col F (u-p.d)).map (X (u-p.d)) := by
  rw [k.row_comap hf hy.flat hy.stable hu, k.col_map hf hx.flat.toLexCut hx.stable hu,
    sub_add_cancel, inf_comm, sup_comm (p.plus F u), sup_inf_assoc_of_le _ hle, inf_comm]

theorem row_eq (hx : p.Safe F X) (hy : p.Safe F Y)
    (h : p.Blend F X Y Z) (hu : u-p.d ∈ F.dom) :
    Z u = X u ⊓ (p.row F u).comap (Y (u+p.d)) := by
  apply le_antisymm (h.row hu)
  rw [k.cross_eq hf hx hy hu (h.le (k.undo hf hu))]
  exact h.col hu

theorem col_eq (hx : p.Safe F X) (hy : p.Safe F Y)
    (h : p.Blend F X Y Z) (hu : u-p.d ∈ F.dom) :
    Z u = Y u ⊔ (p.col F (u-p.d)).map (X (u-p.d)) := by
  rw [k.row_eq hf hx hy h hu, k.cross_eq hf hx hy hu (h.le (k.undo hf hu))]

theorem mono (hx : p.Safe F X') (hy : p.Safe F Y')
    (h : p.Blend F X Y Z) (h' : p.Blend F X' Y' Z')
    (leX : ∀ u ∈ F.dom, X u ≤ X' u) (leY : ∀ u ∈ F.dom, Y u ≤ Y' u)
    (hu : u-p.d ∈ F.dom) :
    Z u ≤ Z' u := by
  rw [k.row_eq hf hx hy h' hu]
  exact (h.row hu).trans (inf_le_inf (leX u (k.undo hf hu))
    (comap_mono _ (leY _ (k.add hf (k.undo hf hu)))))

private theorem row_hom :
    F.HomOn (F.slice F.supp p.d) (p.row F) F.dom where
  on hu := k.row_on hu
  natural {u v r} hu hv hr :=
    Arr.ext (by simp [(k.row_on hu).src]) (by simp [(k.row_on hv).tgt]; rfl)
      fun x => (k.row_square hf hu hv hr x).symm

private theorem lex (hx : p.Safe F X) (hy : p.Safe F Y)
    (h : p.Blend F X Y Z) :
    (F.over (pay F.dom p.d)).LexCut Z :=
  ((hx.flat.toLexCut.inf ((hy.flat.toLexCut.slice ..).comap
    (fun _ hu => ⟨hf.width hu, k.add hf hu⟩)
    (k.row_hom hf))).over (k.sub hf)).congr
    (fun _ hu => (k.row_eq hf hx hy h hu).symm)

private theorem col_hom :
    (F.slice F.supp (-p.d)).HomOn F (fun u => p.col F (u+ -p.d)) (pay F.dom p.d) where
  on {u} hu := by
    rw [mem_pay, sub_eq_add_neg] at hu
    simpa using! k.col_on hu
  natural {u v r} hu hv hr := by
    rw [mem_pay, sub_eq_add_neg] at hu hv
    refine Arr.ext ?_ ?_ fun x => ?_
    · simp [(k.col_on hu).src]; rfl
    · simp [(k.col_on hv).tgt]
    · simpa using! (k.col_square hf hu hv (r := r) (by simpa) x).symm

omit k hf in
private theorem gen_congr {s t} (h : F.Generate X u v s t)
    (hu : Y u = X u) (hv : Y v = X v) : F.Generate Y u v s t := by
  unfold Generate; rw [hu, hv]; exact h

/-- Any blend of safe inputs is flat after paying the step. -/
theorem flat (hx : p.Safe F X) (hy : p.Safe F Y)
    (h : p.Blend F X Y Z) :
    (F.over (pay F.dom p.d)).FlatCut Z where
  toLexCut := k.lex hf hx hy h
  generate {u d s t} hu hv hw hd hp := by
    change F.Generate Z (u+d) (u+d+d) s t
    have aux {i} (hi : i ∈ pay F.dom p.d) :
        i ∈ (F.slice F.supp (-p.d)).dom :=
      ⟨hf.width (k.sub hf hi), by simpa [mem_pay, sub_eq_add_neg] using hi⟩
    have hx' := ((hx.flat.slice F.supp (-p.d)).generate (aux hu) (aux hv) (aux hw) hd hp).map
      (k.col_hom hf) hv hw (by simpa using hp.left) (by simpa using hp.right)
    have hy' := hy.flat.generate (k.sub hf hu) (k.sub hf hv) (k.sub hf hw) hd hp
    apply gen_congr (hy'.sup hx')
    · rw [k.col_eq hf hx hy h hv, Pi.sup_apply, sub_eq_add_neg]
    · rw [k.col_eq hf hx hy h hw, Pi.sup_apply, sub_eq_add_neg]

theorem plus_flat (hx : p.Safe F X) :
    (F.over (pay F.dom p.d)).FlatCut (p.plus F ⊔ X) := by
  apply k.flat hf (k.safe_full hf) hx
  constructor
  · exact fun hu => hx.flat.le hu
  · intro u hu
    rw [k.row_comap hf hx.flat hx.stable hu, Pi.sup_apply]
    have h := k.undo hf hu
    exact le_inf (sup_le (k.le h) (hx.flat.le h)) le_rfl
  · intro u hu
    rw [k.col_map hf F.lexCut_full k.full hu, sub_add_cancel, Pi.sup_apply]
    exact sup_le le_sup_right (le_sup_of_le_left inf_le_right)

end Valid
end Turn
end OAI.NumberTheory.BSD.RADCOM.Trials
