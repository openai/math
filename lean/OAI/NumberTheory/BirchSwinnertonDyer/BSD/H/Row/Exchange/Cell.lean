module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Contract.Pressure

/-!
# Two linked columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Flat Filter Mat Real
open scoped Topology ENNReal Classical

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

open MeasureTheory Plane Item

variable {e : Axis} {d p : ℝ} {r : Probe m e d A} {s : Probe m e d B}

namespace Contract

/-- The two-column pressure calculation.
For a long contract X and its interchange Y (graph map f),
the shortened contract X' certifies a ceiling on the
graph stack after folding the two columns. -/
theorem cell {u : ℝ} {r' : Probe m e u A} {X Y : Contract r} {X' : Contract r'}
    (hp : 1 < p) (he : d/u = p)
    (hX : X.Liquid) (hY : Y.Liquid)
    (base : Y.base = X.base)
    (f : Mat A A K)
    (swap_b : act f X.base.val = X.base.val)
    (swap_n : act f X.num.val = Y.num.val)
    (climb : r'.toTester.Climb r.toTester)
    (short_b : X'.base.val = X.base.val)
    (short_n : X'.num.val = X.num.val)
    (fold : ∀ z, 2 * r'.double.eval (act (rows 1 f) z) = r'.eval z) :
    1 + Y.num.worth ^ p ≤ (X'.base ⊔ X'.num).worth + X.credit p := by
  let b := X.base
  let x := X.num
  let y := Y.num
  let F : Mat (A+A) A K := rows 1 f
  let g := act F (b.val ⊔ x.val)
  let t := act F b.val ⊔ act (inr A A K) y.val
  let void := { X with num := ⊥ }
  let err := X.diag void
  have dec : t ≤ g ⊔ err.num.val := by
    apply sup_le
    · exact le_sup_of_le_left (act_mono _ le_sup_left)
    · change act _ Y.num.val ≤ _
      rw [← swap_n,act_act,show inr A A K ◆ f = F + -inl A A K by apply ext_rows <;> simp [F]]
      apply (act_add _ _ _).trans
      rw [act_neg]
      exact sup_le_sup (act_mono _ le_sup_right) le_sup_left
  let incl := { err with num := (b ⊔ x).diag (b ⊔ y) }
  have hIncl : incl.Liquid := by
    let L := { X with num := b ⊔ x }
    let R := { X with num := b ⊔ y }
    have hp0 : X.par.Liquid := liquid_flat rfl
    have hL : L.Liquid := hp0.merge (X'':=L) hX rfl rfl le_rfl
    have hR : R.Liquid := hp0.merge (X'':=R) hY base.symm rfl le_rfl
    intro p hp; exact hL.diag hR hp
  have bound : g ≤ incl.num.val := by
    rw [show g = act (inl A A K + inr A A K ◆ f) (X.base.val ⊔ X.num.val) by
      rw [show inl A A K + inr A A K ◆ f = F by apply ext_rows <;> simp [F]]]
    apply (act_add _ _ _).trans
    rw [← act_act f, act_sup f, swap_b, swap_n]
    exact le_rfl
  let graph := { err with num :=
    ⟨g,ne_top_of_le_ne_top incl.num.fin (r.double.mono bound)⟩ }
  let tri := { err with num :=
    ⟨t,ne_top_of_le_ne_top (graph.num ⊔ err.num).fin (r.double.mono dec)⟩ }
  have hgraph : graph.Liquid := hIncl.mono (X':=graph) rfl (Item.le.mpr bound)
  have v : void.Liquid := fun _ => (empty _ rfl).1
  have er : err.credit p = X.credit p / 2 := by
    rw [show err = X.diag void from rfl,(diagonal (hX hp) (v hp)).2,
      (empty p (X:=void) rfl).2,add_zero]
  let cost := X'.base ⊔ X'.num
  have ceil : graph.Ceiling u (cost.worth / 2) := by
    have gg : act (rows (1 : Mat A A K) f) cost.val = g := by
      simp [cost,g,b,x,F,short_b,short_n]
    have gg := (gg ▸ fold cost.val : 2 * r'.double.eval g = r'.eval cost.val)
    let z := { X'.diag X' with num :=
      ⟨g,fun h => cost.fin (by rw [← gg,h]; simp)⟩ }
    refine ⟨_,z,climb.double ?_,rfl,congrArg₂ Plane.sum short_b short_b,?_⟩
    · have ud : u < d := (one_lt_div r'.hd).mp (he ▸ hp)
      simp [← pos_sub,abs_of_pos,sub_pos.mpr ud,r.hd,r'.hd]
    · rw [le_div_iff₀' (by norm_num)]
      have k := congrArg ENNReal.toReal gg
      rw [ENNReal.toReal_mul] at k
      norm_num at k
      exact k.le
  have pos : 0 < cost.worth := lt_of_lt_of_le (by rw [X'.unit]; norm_num)
    (Item.mono le_sup_left)
  have ht : Item.Tri tri.num X.par.num Y.num :=
    ⟨by change act _ t = b.val; simp [t,F],le_sup_right⟩
  have hb : Item.Tri tri.base X.par.base Y.base := by rw [base]; exact b.diag_tri b
  have h := pressure (U:=X.par) (T:=tri) hp he (liquid_flat rfl) hY hgraph (hX.diag v)
    (Item.le.mpr dec) rfl rfl ht hb (half_pos pos) ceil
  change (X.base.worth ^ p + _)/2 ≤ _ + err.credit p at h
  rw [er,X.unit,one_rpow] at h
  linarith

end Contract

namespace Probe

variable (r)

private theorem copy (h : m.Near {pos e d} r.deck) :
    let p := pos e d
    let H := r.deck
    m.Free (H.prod H) ((H.prod H).double p)
      (cols 1 ((Reindex.swap r.col r.col).mat K).tr) := by
  intro p H
  have hn : m.Near {p} (H.prod H) := h.prod h
  have hd := Hub.band_local hn (hn.double (Set.mem_singleton p))
  have hh : m.Plain (H.prod H) :=
    r.plain.prod r.plain
  rw [cols_eq,one_mm]
  have hl := (hh.inlay ((H.prod H).double_stack p).inl).tr
  have hr := (hh.inlay ((H.prod H).double_stack p).inr).tr
  exact hd.free_add hl ((hh.inlay (H.inlay_swap H)).tr.mm hr)


/-- After shortening, both probes coincide and their deck lies by the
right endpoint; fold out the second column by controlled permutation
in that cluster. -/
theorem fold (h : m.Near {pos e d} r.deck) (z : Plane m (A*A)) :
    2 * (r.ten r).double.eval (act (rows 1 ((Reindex.swap A A).mat K)) z)
      = (r.ten r).eval z := by
  apply le_antisymm _ (by
    simpa using (r.ten r).triangle
      (p:=act (rows 1 ((Reindex.swap A A).mat K)) z) (q:=⊥) (by simp))
  induction z
  rename_i F x
  rw [act_span,double_span,tr_mm,tr_rows,mm_assoc,cols_bidi,tr_one,one_mm,eval_span]
  simp only [ten,Tester.ten]
  have hn :
      ((Reindex.swap A A).mat K).tr ◆ r.mat ⍟ r.mat =
       r.mat ⍟ r.mat ◆ ((Reindex.swap r.col r.col).mat K).tr := by
    rw [Reindex.tr_mat, Reindex.tr_mat]
    exact Reindex.swap_nat r.mat r.mat

  have k : cols (r.mat ⍟ r.mat) (((Reindex.swap A A).mat K).tr ◆ r.mat ⍟ r.mat) =
      r.mat ⍟ r.mat ◆ cols 1 ((Reindex.swap r.col r.col).mat K).tr := by
    rw [mm_cols,mm_one,hn]
  rw [k,← mm_assoc]
  exact (r.copy h).right r.hd _ _

end Probe

namespace Contract

/-- Couple long and short separations. -/
theorem couple {u : ℝ} {t : Probe m e d A} {s : Probe m e u A}
    {X : Contract r} {Y : Contract t} {Z : Contract s}
    (hp : 1 < p) (he : d/u = p)
    (hX : X.Liquid) (hY : Y.Liquid)
    (xb : X.base.val = Z.base.val)
    (xn : X.num.val = Z.num.val)
    (yb : Y.base.val = Z.base.val)
    (yn : Y.num.val = Z.num.val)
    (cx : s.toTester.Climb r.toTester)
    (cy : s.toTester.Climb t.toTester)
    (h : m.Near {pos e u} s.deck) :
    1 + Y.num.worth ^ p ≤ (Z.base ⊔ Z.num).worth + X.credit p := by
  have l : X.par.Liquid := liquid_flat rfl
  have k : Y.par.Liquid := liquid_flat rfl
  have b := cell (X':=Z.ten Z.par) hp he (hX.ten k) (l.ten hY) rfl
    ((Reindex.swap A A).mat K)
    (by simp [ten,par,xb,yb,ten_swap])
    (by simp [ten,par,xb,yb,xn,yn,ten_swap])
    (cx.ten cy)
    (congrArg₂ Plane.ten xb.symm yb.symm)
    (congrArg₂ Plane.ten xn.symm yb.symm)
    (s.fold h)
  rw [swap,ten_flat _ _ rfl] at b
  change 1 + (X.base.ten Y.num).worth ^ p ≤
    (Z.base.ten Z.base ⊔ Z.num.ten Z.base).worth + _ at b
  rwa [← Item.sup_ten,worth_ten,worth_ten,X.unit,Z.unit,one_mul,mul_one] at b

end Contract
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
