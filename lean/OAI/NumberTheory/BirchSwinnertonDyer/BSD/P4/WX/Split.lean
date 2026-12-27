module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellRefines

/-!
# Permutation and elementary kernel geometry

A segment is one of the elementary configurations (shrink a cut, or impose
a new cut), together with the kernel box. These give short exact sequences
under concentration conditions. They are stable under shifts and cutting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
namespace WX
variable {C : Context} {W V : WX C}

/-- Same, up to order of cuts. -/
structure Tray.Same (x y : W.Tray) : Prop where
  w : x.w = y.w
  ps : x.ps.Perm y.ps

/-- Same, up to order of cuts. -/
structure Box.Same (x y : W.Box) : Prop extends x.toTray.Same y.toTray where
  d : x.d = y.d

namespace Tray.Same

variable {x y z : W.Tray}

theorem refl (x : W.Tray) : x.Same x := ⟨rfl,.refl _⟩

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z :=
  ⟨h.w.trans k.w,h.ps.trans k.ps⟩

theorem symm (h : x.Same y) : y.Same x := ⟨h.w.symm,h.ps.symm⟩

theorem cut (h : x.Same y) (p) : (x.cut p).Same (y.cut p) :=
  ⟨h.w,h.ps.cons _⟩

theorem box (h : x.Same y) (d) : (x.box d).Same (y.box d) :=
  ⟨h,rfl⟩

theorem cut_comm (x : W.Tray) (p q) : ((x.cut p).cut q).Same ((x.cut q).cut p) :=
  ⟨rfl,.swap ..⟩

theorem match_iff (s : W.Step V) (x : W.Tray) (y : V.Tray) :
    s.MatchTray x y ↔ (s.tray x).Same y :=
  ⟨fun h => ⟨h.w,h.ps⟩,fun h => ⟨h.w,h.ps⟩⟩

theorem refl_iff : (Step.refl W).MatchTray x y ↔ x.Same y := by
  rw [match_iff, Step.refl_tray]

theorem step {s : W.Step V} {x' y'} (h : x.Same y)
    (hx : s.MatchTray x x') (hy : s.MatchTray y y') :
    x'.Same y' := by
  rw [match_iff] at hx hy
  exact hx.symm.trans (trans ⟨congrArg s.word h.w,h.ps.map _⟩ hy)

end Tray.Same


namespace Box
namespace Same

variable {x y z : W.Box}

theorem refl (x : W.Box) : x.Same x := ⟨.refl _,rfl⟩

theorem trans (h : x.Same y) (k : y.Same z) : x.Same z :=
  ⟨h.toSame.trans k.toSame,h.d.trans k.d⟩

theorem symm (h : x.Same y) : y.Same x :=
  ⟨h.toSame.symm,h.d.symm⟩

theorem cut (h : x.Same y) (p) : (x.cut p).Same (y.cut p) :=
  ⟨h.toSame.cut _,h.d⟩

theorem shift (h : x.Same y) (d) : (x.shift d).Same (y.shift d) :=
  ⟨h.toSame,congrArg (· + d) h.d⟩

theorem cut_comm (x : W.Box) (p q) : ((x.cut p).cut q).Same ((x.cut q).cut p) :=
  ⟨.cut_comm ..,rfl⟩

theorem match_iff (s : W.Step V) (x : W.Box) (y : V.Box) :
    s.MatchBox x y ↔ (s.box x).Same y :=
  ⟨fun h => ⟨⟨h.w,h.ps⟩,h.d⟩,fun h => ⟨⟨h.w,h.ps⟩,h.d⟩⟩

theorem refl_iff : (Step.refl W).MatchBox x y ↔ x.Same y := by
  rw [match_iff, Step.refl_box]

theorem step {s : W.Step V} {x' y'} (h : x.Same y)
    (hx : s.MatchBox x x') (hy : s.MatchBox y y') :
    x'.Same y' :=
  ⟨h.toSame.step hx.toMatchTray hy.toMatchTray,by rw [← hx.d,← hy.d,h.d]⟩

theorem refines (h : x.Same y) : x.Refines y :=
  (refl_iff.mpr h).refines.1

theorem addr (h : x.Same y) (i) : x.addr i = y.addr i :=
  (refl_iff.mpr h).addr i

theorem of_addr (h : Subsingleton W.α) {i} (e : x.addr i = y.addr i) : x.Same y :=
  refl_iff.mp ((Step.refl W).matchBox_of_addr i h e)

end Same

theorem shift_comm (x : W.Box) (d e) :
    (x.shift d).shift e = (x.shift e).shift d :=
  Box.ext rfl rfl (add_right_comm ..)

theorem cut_shift (x : W.Box) (p d) :
    (x.cut p).shift d = (x.shift d).cut p := rfl


/-- One elementary kernel configuration, up to ordering of cuts. -/
inductive Segment (x y z : W.Box) : Prop where
  | insert (a : W.Box) (p : Cut W.T)
      (hx : x.Same (a.shift (-p.val))) (hy : y.Same a)
      (hz : z.Same (a.cut p))
  | shrink (a : W.Box) (p q : Cut W.T)
      (hx : x.Same ((a.cut q).shift (-p.val))) (hy : y.Same (a.cut (p+q)))
      (hz : z.Same (a.cut p))

namespace Segment
variable {x y z : W.Box}

private theorem insertL (a : W.Box) (p : Cut W.T) :
    (a.shift (-p.val)).Refines a :=
  Refines.of_subset rfl (add_le_of_nonpos_right (neg_nonpos.mpr p.2)) (fun _ h => h)

theorem fst (h : x.Segment y z) : x.Refines y := by
  cases h with
  | insert a p hx hy =>
    exact hx.refines.trans ((insertL a p).trans hy.symm.refines)
  | shrink a p q hx hy =>
    refine hx.refines.trans (Refines.trans ?_ hy.symm.refines)
    rw [cut_shift]
    apply (insertL a p).cut_of
    exact le_of_eq (show a.d + -p.val - q.val = a.d - (p.val + q.val) by
      rw [← sub_eq_add_neg,sub_sub])

theorem snd (h : x.Segment y z) : y.Refines z := by
  cases h with
  | insert a p _ hy hz =>
    exact (hy.refines.cut_right p).trans hz.symm.refines
  | shrink a p q _ hy hz =>
    refine hy.refines.trans (Refines.trans ?_ hz.symm.refines)
    exact (Refines.refl a).cut_of
      (sub_le_sub_left (show p.val ≤ p.val + q.val from le_add_of_nonneg_right q.2) _)

theorem same {x' y' z' : W.Box} (h : x.Segment y z)
    (hx : x'.Same x) (hy : y'.Same y) (hz : z'.Same z) :
    x'.Segment y' z' := by
  cases h with
  | insert a p h₁ h₂ h₃ => exact .insert a p (hx.trans h₁) (hy.trans h₂) (hz.trans h₃)
  | shrink a p q h₁ h₂ h₃ => exact .shrink a p q (hx.trans h₁) (hy.trans h₂) (hz.trans h₃)

theorem shift (h : x.Segment y z) (d) :
    (x.shift d).Segment (y.shift d) (z.shift d) := by
  cases h with
  | insert a p hx hy hz =>
    exact .insert (a.shift d) p (by rw [shift_comm a]; exact hx.shift d)
      (hy.shift d) (hz.shift d)
  | shrink a p q hx hy hz =>
    exact .shrink (a.shift d) p q
      (by rw [← cut_shift,shift_comm (a.cut q)]; exact hx.shift d)
      (hy.shift d) (hz.shift d)

theorem cut (h : x.Segment y z) (r) :
    (x.cut r).Segment (y.cut r) (z.cut r) := by
  cases h with
  | insert a p hx hy hz =>
    exact .insert (a.cut r) p (hx.cut r) (hy.cut r)
      ((hz.cut r).trans (.cut_comm ..))
  | shrink a p q hx hy hz =>
    exact .shrink (a.cut r) p q
      ((hx.cut r).trans ((Same.cut_comm a q r).shift _))
      ((hy.cut r).trans (.cut_comm ..)) ((hz.cut r).trans (.cut_comm ..))

theorem step {s : W.Step V} {x' y' z'} (h : x.Segment y z)
    (hx : s.MatchBox x x') (hy : s.MatchBox y y') (hz : s.MatchBox z z') :
    x'.Segment y' z' := by
  cases h with
  | insert a p h₁ h₂ h₃ =>
    have g := s.match_box a
    exact .insert (s.box a) (s.tm.cut p) (h₁.step hx (g.shift (map_neg ..)))
      (h₂.step hy g) (h₃.step hz (g.cut rfl))
  | shrink a p q h₁ h₂ h₃ =>
    have g := s.match_box a
    exact .shrink (s.box a) (s.tm.cut p) (s.tm.cut q)
      (h₁.step hx ((g.cut rfl).shift (map_neg ..)))
      (h₂.step hy (g.cut (Subtype.ext (map_add s.tm.lin p.val q.val))))
      (h₃.step hz (g.cut rfl))

end Segment
end Box
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
