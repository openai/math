module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui.Liner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts.Leaf

/-!
# Paying for shifts

For a high pole at the root, a fixed subtraction of twists
supported at the root (including leg twists) does not affect
the leaf voucher test. It can change the root cost; use a higher pole.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Invoice Filter

variable {C : Context} {W : WX C}

private lemma voucher_shift {R : ChDiagram W.T (Obj (W.vpG (.clear _)))}
    {w} (hw : W.Valid w) {ps : List (Cut W.T)} {d e : W.T}
    {r i : W.I} {c : W.Depth}
    (h : Voucher R .high (W.margins hw) ps d Set.univ r i c)
    (hi : i ∉ e.live 0) :
    Voucher R .high (W.margins hw) ps (d-e) Set.univ r i c := by
  obtain ⟨a,b,m,t⟩ := h
  obtain ⟨p,s,l⟩ := (notMem_live ..).mp hi
  suffices k : ∀ x : W.T,
      Leaf .high (W.margins hw) Set.univ r i c a b x →
      Leaf .high (W.margins hw) Set.univ r i c a b (x-e) by
    refine ⟨a,b,m,fun qs hq => ?_⟩
    rw [sub_right_comm]
    exact k _ (t qs hq)
  intro x
  have he : W.margins hw (x-e).leg i = W.margins hw x.leg i := by
    ext
    simp [margins,l]
  rw [Leaf, Leaf, budget, budget, he]
  simp [p,s]

variable {α : Type} {F : Filter α} {a : α → W.Cap}
variable (high : ∀ d : W.Depth, ∀ᶠ k in F, d ≤ (a k).deg)

namespace Darts

variable {p q : W.Pose} {D : W.α → Dart}
variable (h : W.Darts p q D)

include high in
private lemma covers (c : W.Depth) (e : W.T) :
    ∀ᶠ k in F, Invoice.Covers (RΓ (W.XG (.clear _) h.box.w)) .high
      (W.margins h.valid_word) h.box.ps (h.dAt (a k) - e) p.root c := by
  let l := W.margins h.valid_word (-e.leg) p.root
  filter_upwards [high (c + l + mass (e.twist.pole p.root) - mass (h.X.base p.root))]
    with k hk
  have hb : c ≤ budget .high (W.margins h.valid_word) (h.dAt (a k) - e) p.root := by
    simp only [budget,wt_high,leg_sub,h.leg_zero,zero_sub,twist_sub,Twist.pole_sub,Pi.sub_apply,
      h.pole_root,map_sub,map_add, Ctrl.mass_uniform]
    rwa [le_sub_iff_add_le, le_sub_iff_add_le, ← sub_le_iff_le_add']
  exact Covers.pure ((budget_fixed (margin := W.margins h.valid_word) p.root
    (by simp [cut]) (by simp [cut])).mono fun _ he => hb.trans_eq he.symm)

include high in
private lemma tall {e : W.T} (n : e.live 0 ⊆ {p.root}) :
    ∀ᶠ k in F, ((h.wireBox.boxE (a k)).shift (-e)).Sound := by
  filter_upwards [covers high h (Invoice.total p.root h.cost) e] with k hk
  have u := Invoice.upper (W.flex_ord _ h.valid_word) (Set.mem_univ _) hk
    (fun i hi => voucher_shift h.valid_word
      (h.voucher _ _ h.rows hi (fun _ _ => rfl)) (fun m => hi (n m)))
  refine ⟨h.blankG _,(h.blankG _).regular.concentrated_iff.mpr ?_⟩
  simpa only [sub_eq_add_neg,Set.ncard_univ,add_neg_cancel] using! u

end Darts

include high in
lemma Pose.Lays.deep {p : W.Pose} {X} (h : p.Lays X)
    {l m : Cut W.T} (hl : l.val.live 0 ⊆ {p.root})
    (hm : m.val.live 0 ⊆ {p.root}) :
    ∀ᶠ k in F, Etui.Deep (h.wireBox.boxE (a k)) l m := by
  rw [← Darts.wireBox_one h]
  filter_upwards [Darts.tall high (Darts.one h) (e := 0) (by simp),
    Darts.tall high (Darts.one h) hl,
    Darts.tall high (Darts.one h) hm,
    Darts.tall high (Darts.one h) ((live_add ..).trans (Set.union_subset hl hm))]
    with k z g i j
  refine ⟨?_,g,i,j⟩
  have zz (x : W.Box) : x.shift (-0) = x := Box.ext rfl rfl (by simp)
  rwa [zz] at z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
