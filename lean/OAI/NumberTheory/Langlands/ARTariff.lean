module

public import OAI.NumberTheory.Langlands.AR.Warehouse
public import OAI.CategoryTheory.Langlands.Dock
public import OAI.NumberTheory.Langlands.ImageCost
public import OAI.NumberTheory.Langlands.AR.Determinant

/-!
# Local images charged to generic cuts

A Sylvester rank in a big but fixed window. We charge negative degree with
a bias proportional to generic rank, and also local weight times length
for local images not covered by specialization.

This rank is the basis for assembling restriction diagrams; there will
be a further stabilization/completion under passive transitions before
realization by abelian categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Mor

variable {C : Ac} [Abel C] [Measured C]
    {X Y : C} (f : Mor X Y)

theorem rk_exchange (U : Sb X) (V : Sb Y) :
    rk (U ⊓ f.pull V) + rk (f.push U ⊔ V) = rk U + rk V := by
  have h := f.gap_gc U V
  rw [gap_eq, gap] at h
  linarith

theorem gap_exchange (D : Sb X) (E : Sb Y) (U : Sb X) (V : Sb Y) :
    gap (D ⊓ f.pull E) (U ⊓ f.pull V) + gap (f.push D ⊔ E) (f.push U ⊔ V) ≤
      gap D U + gap E V := by
  rw [gap_eq, gap_eq, gap_eq, gap_eq, sub_add_sub_comm, sub_add_sub_comm (rk (D ⊔ U)),
      rk_exchange, ← rk_exchange f (D ⊔ U) (E ⊔ V), f.push_sup, sup_sup_sup_comm (f.push D)]
  exact sub_le_sub (add_le_add (rk_mono <| sup_le
    (inf_le_inf le_sup_left (f.pull_mono le_sup_left))
    (inf_le_inf le_sup_right (f.pull_mono le_sup_right))) le_rfl) le_rfl

end Mor

namespace AR

open scoped Ac

namespace Tariff

open CategoryTheory.Langlands

variable {I V : Type} {n : I → ℝ} (p : Tariff n V) (R : AR n)

abbrev cat := Dock.cat (p.W R)

abbrev row := Dock.row (p.W R)
abbrev loc := Dock.loc (p.W R)

abbrev gen := (p.row R).seq R.gen

abbrev Cut (X : p.cat R) := ImageCost.Cut (p.loc R) X
abbrev Generic (X : p.cat R) := Sb (p.gen R X)

variable {X Y : p.cat R}

def spec (s : p.Generic R X) (v : V) : Sb (p.loc R v X) :=
  (Dock.inc X v).push (R.sp (p.e v) s (-p.T) p.T)

theorem spec_mono (v) {s t : p.Generic R X} (h : s ≤ t) :
    p.spec R s v ≤ p.spec R t v :=
  (Dock.inc X v).push_mono (R.sp_mono _ h _ _)

theorem spec_bot (v) : p.spec R (⊥ : p.Generic R X) v = ⊥ := by
  rw [spec, sp_bot, Mor.push_bot]

variable (f : Mor X Y) (s : p.Generic R X) (t : p.Generic R Y)

theorem push_spec_le (v) :
    ((p.loc R v).map f).push (p.spec R s v) ≤
      p.spec R (((p.gen R).map f).push s) v := by
  rw [spec, ← Mor.seq_push, ← Dock.square f v, Mor.seq_push]
  exact (Dock.inc Y v).push_mono (R.push_sp_le (p.e v) ((p.row R).map f) s _ _)

abbrev split (v : V) :=
  (p.spec R s v) ⊓ ((p.loc R v).map f).pull (p.spec R t v)

abbrev kernel := s ⊓ ((p.gen R).map f).pull t
abbrev combine := ((p.gen R).map f).push s ⊔ t

theorem spec_le_split (v) :
    p.spec R (p.kernel R f s t) v ≤ p.split R f s t v := by
  refine le_inf (p.spec_mono R v inf_le_left) (Mor.push_le_iff.mp ?_)
  exact (p.push_spec_le R f _ v).trans (p.spec_mono R v (Mor.push_le_iff.mpr inf_le_right))

def loss (v : V) := R.loss (p.e v) ((p.row R).map f) s t (-p.T) p.T

theorem gap_split (v) :
    gap (p.split R f s t v) (p.spec R (p.kernel R f s t) v) = p.loss R f s t v := by
  rw [gap_eq, sup_eq_left.mpr (p.spec_le_split ..), split, spec, ← Mor.push_inf_pull,
    ← Mor.seq_pull, ← Dock.square f v, Mor.seq_pull, spec, (Dock.monic _ _).pull_push, spec]
  rw [loss, R.loss_eq_inf]
  change (len _).sb _ - (len _).sb _ = _
  rw [Length.sb_push_monic _ (Dock.monic X v), Length.sb_push_monic _ (Dock.monic X v)]
  rfl

def extra (D : p.Cut R X) (u : p.Generic R X) (v : V) :=
  gap (D v) (p.spec R u v)

variable (D : p.Cut R X) (E : p.Cut R Y)

abbrev left := D ⊓ ImageCost.pull (p.loc R) f E
abbrev right := ImageCost.push (p.loc R) f D ⊔ E

theorem extra_exchange (v : V) :
    p.extra R (p.left R f D E) (p.kernel R f s t) v +
      p.extra R (p.right R f D E) (p.combine R f s t) v ≤
        p.extra R D s v + p.extra R E t v + p.loss R f s t v := by
  -- insert split as intermediate target for left extra
  have lhs := gap_triangle (p.left R f D E v) (p.split R f s t v)
    (p.spec R (p.kernel R f s t) v)
  rw [gap_split] at lhs
  have covers :
      ((p.loc R v).map f).push (p.spec R s v) ⊔ (p.spec R t v) ≤
        p.spec R (p.combine R f s t) v :=
    sup_le ((p.push_spec_le ..).trans (p.spec_mono R v le_sup_left))
      (p.spec_mono R v le_sup_right)
  refine (add_le_add lhs (gap_anti_right covers (p.right R f D E v))).trans ?_
  rw [add_right_comm _ (p.loss ..)]
  exact add_le_add (((p.loc R v).map f).gap_exchange ..) le_rfl

variable [Fintype V]

abbrev deg (u : p.Generic R X) := R.d (p.row R X) u

theorem angle :
    p.deg R s + p.deg R t + p.sum (p.loss R f s t) ≤
      p.deg R (p.combine R f s t) + p.deg R (p.kernel R f s t) := by
  let e : V ↪ I := ⟨p.e, p.injective⟩
  have h := R.angle_map ((p.row R).map f) s t
    (Finset.univ.map e) (fun _ => -p.T) (fun _ => p.T)
  rw [Finset.sum_map] at h
  exact h

def bill (A : p.Cut R X) (u : p.Generic R X) :=
  p.fee * rk u + p.sum (p.extra R A u)

def cost (A : p.Cut R X) (u : p.Generic R X) : EReal :=
  -p.deg R u + p.bill R A u

theorem bill_exchange :
    p.bill R (p.left R f D E) (p.kernel R f s t) +
      p.bill R (p.right R f D E) (p.combine R f s t) ≤
        p.bill R D s + p.bill R E t + p.sum (p.loss R f s t) := by
  unfold bill kernel combine
  rw [add_add_add_comm, add_add_add_comm (p.fee * rk s),
    add_assoc (_ + p.fee * rk t), ← mul_add, Mor.rk_exchange, mul_add]
  apply add_le_add le_rfl
  rw [← sum_add, ← sum_add (b := p.extra R E t), ← sum_add]
  exact p.sum_mono R (p.extra_exchange R f s t D E)

private theorem cost_aux {a b x y : EReal} {u v z w l : ℝ}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hx : x ≠ ⊤) (hy : y ≠ ⊤)
    (h : a + b + l ≤ y + x) (k : z + w ≤ u + v + l) :
    -x + z + (-y + w) ≤ -a + u + (-b + v) := by
  have sub (c d : EReal) : c - d = c + -d := rfl
  rw [add_add_add_comm, add_add_add_comm (-a), ← EReal.coe_add, ← EReal.coe_add,
    ← sub, ← EReal.neg_add (.inr hy) (.inl hx), ← sub, ← EReal.neg_add (.inr hb) (.inl ha), add_comm x]
  refine (add_le_add (EReal.neg_le_neg_iff.mpr h) (EReal.coe_le_coe k)).trans ?_
  rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), sub, add_assoc,
    ← EReal.coe_neg, ← EReal.coe_add, add_comm (u+v), neg_add_cancel_left]

theorem cost_exchange :
    p.cost R (p.left R f D E) (p.kernel R f s t) +
      p.cost R (p.right R f D E) (p.combine R f s t) ≤
        p.cost R D s + p.cost R E t :=
  cost_aux (R.d_ne_top _ _) (R.d_ne_top _ _) (R.d_ne_top _ _) (R.d_ne_top _ _)
    (p.angle R f s t) (p.bill_exchange R f s t D E)

theorem cost_nonneg (h : R.Flat) : 0 ≤ p.cost R D s :=
  add_nonneg (EReal.neg_nonneg.mpr (h.d_nonpos _ _)) (EReal.coe_nonneg.mpr <|
    add_nonneg (mul_nonneg (p.fee_nonneg R) (rk_nonneg _))
      (p.sum_nonneg R fun _ => gap_nonneg ..))

theorem cost_bot :
    p.cost R D ⊥ = p.sum (fun v => rk (D v)) := by
  simp [cost, deg, R.d_bot, bill, sum, extra, spec_bot, gap]

theorem cost_mono {A B : p.Cut R X} (h : A ≤ B) :
    p.cost R A s ≤ p.cost R B s :=
  add_le_add le_rfl (EReal.coe_le_coe (add_le_add le_rfl
    (p.sum_mono R fun v => gap_mono_left (h v) _)))

def cap (A : p.Cut R X) : ℝ :=
  (⨅ u, p.cost R A u).toReal

variable {R} (h : R.Flat)
include h

theorem coe_cap (A : p.Cut R X) :
    (p.cap R A : EReal) = ⨅ u, p.cost R A u := by
  have lo := le_iInf fun u => p.cost_nonneg R u A h
  apply EReal.coe_toReal _ ((show (⊥ : EReal) < 0 by simp).trans_le lo).ne'
  exact ((iInf_le _ ⊥).trans_lt (by rw [cost_bot]; exact EReal.coe_lt_top _)).ne

theorem cap_le (A : p.Cut R X) (u) :
    (p.cap R A : EReal) ≤ p.cost R A u := by
  rw [p.coe_cap h]
  exact iInf_le ..

theorem le_cap {A : p.Cut R X} {r : ℝ} (h' : ∀ u, (r : EReal) ≤ p.cost R A u) :
    r ≤ p.cap R A := by
  rw [← EReal.coe_le_coe_iff, p.coe_cap h]
  exact le_iInf h'

theorem exists_lt {A : p.Cut R X} {r : ℝ} (h' : p.cap R A < r) :
    ∃ u, p.cost R A u < r := by
  by_contra! hh
  exact h'.not_ge (p.le_cap h hh)

theorem cap_nonneg (A : p.Cut R X) : 0 ≤ p.cap R A :=
  p.le_cap h (fun u => by rw [EReal.coe_zero]; exact p.cost_nonneg R u A h)

theorem cap_mono {A B : p.Cut R X} (hab : A ≤ B) : p.cap R A ≤ p.cap R B :=
  p.le_cap h (fun u => (p.cap_le h A u).trans (p.cost_mono R u hab))

theorem cap_exchange :
    p.cap R (p.left R f D E) + p.cap R (p.right R f D E) ≤ p.cap R D + p.cap R E := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s',hs⟩ := p.exists_lt h (lt_add_of_pos_right (p.cap R D) (half_pos hε))
  obtain ⟨t',ht⟩ := p.exists_lt h (lt_add_of_pos_right (p.cap R E) (half_pos hε))
  rw [← add_halves ε, add_add_add_comm (p.cap R D), ← EReal.coe_le_coe_iff,
    EReal.coe_add, EReal.coe_add]
  exact (add_le_add (p.cap_le h _ _) (p.cap_le h _ _)).trans
    ((p.cost_exchange R f s' t' D E).trans (add_le_add hs.le ht.le))

def charge : ImageCost (p.loc R) where
  cost _ := p.cap R
  mono _ _ _ := p.cap_mono h
  bot X := by
    apply le_antisymm _ (p.cap_nonneg h _)
    have he := p.cap_le h (⊥ : p.Cut R X) ⊥
    simpa [cost_bot, sum] using he
  exchange f D E := p.cap_exchange f D E h

end Tariff

end AR

end OAI.NumberTheory.Langlands
