module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Match

/-!
# Elementary slot refinements

Sufficient condition for a restriction with twist increase: every source cut,
after allowing for the twist increase, suffices for at least one target cut.
This accounts also for kernel-vertex inclusions in shrink/activation cubes.
More general restrictions (e.g. indirect branch coverage) are justified separately
at the level of slot sheaves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace TCell

/-- Refinement (direction source → target). -/
structure Refines (x y : TCell) : Prop where
  w : x.w = y.w
  d : x.d ≤ y.d
  ps : ∀ p ∈ x.ps, ∃ q ∈ y.ps, x.d - p.val ≤ y.d - q.val

namespace Refines

variable {x y z : TCell}

theorem of_le (e : x.w = y.w) (d : x.d ≤ y.d)
    (h : ∀ p ∈ x.ps, ∃ q ∈ y.ps, q ≤ p) :
    x.Refines y := by
  refine ⟨e,d,fun p hp => ?_⟩
  obtain ⟨q,hq,hqp⟩ := h p hp
  exact ⟨q,hq,sub_le_sub d hqp⟩

theorem of_subset (e : x.w = y.w) (d : x.d ≤ y.d)
    (h : x.ps ⊆ y.ps) : x.Refines y :=
  of_le e d fun _ hp => ⟨_,h hp,le_rfl⟩

theorem refl (x : TCell) : x.Refines x :=
  of_subset rfl le_rfl (fun _ hp => hp)



theorem trans (h : x.Refines y) (g : y.Refines z) : x.Refines z := by
  refine ⟨h.w.trans g.w,h.d.trans g.d,fun p hp => ?_⟩
  obtain ⟨q,hq,h1⟩ := h.ps p hp
  obtain ⟨r,hr,h2⟩ := g.ps q hq
  exact ⟨r,hr,h1.trans h2⟩

theorem shift_mono (h : x.Refines y) {d e} (he : d ≤ e) :
    (x.shift d).Refines (y.shift e) := by
  refine ⟨h.w,add_le_add h.d he,fun p hp => ?_⟩
  obtain ⟨q,hq,h1⟩ := h.ps p hp
  exact ⟨q,hq,by
    rw [shift_d,shift_d,← sub_add_eq_add_sub,← sub_add_eq_add_sub]
    exact add_le_add h1 he⟩

theorem shift (h : x.Refines y) (d) : (x.shift d).Refines (y.shift d) :=
  h.shift_mono le_rfl

theorem cut_right (h : x.Refines y) (q) : x.Refines (y.cut q) :=
  h.trans (of_subset rfl le_rfl (fun _ hp => Multiset.mem_cons.mpr (.inr hp)))

theorem cut_left (h : x.Refines y) {p q} (hq : q ∈ y.ps)
    (e : x.d - p.val ≤ y.d - q.val) :
    (x.cut p).Refines y :=
  ⟨h.w,h.d,fun r hr => by
    rcases Multiset.mem_cons.mp hr with eq | hr
    · exact eq.symm ▸ ⟨q,hq,e⟩
    · exact h.ps _ hr⟩

theorem cut_of (h : x.Refines y) {p q}
    (e : x.d - p.val ≤ y.d - q.val) :
    (x.cut p).Refines (y.cut q) :=
  (h.cut_right q).cut_left (q := q) (by simp) e


theorem cut (h : x.Refines y) (p) :
    (x.cut p).Refines (y.cut p) :=
  h.cut_of (sub_le_sub h.d le_rfl)

end Refines
end TCell


namespace WX

variable {C : Context} {W V : WX C}

namespace Tray

theorem mem_stampCuts {x : W.Tray} {i} {p} :
    p ∈ x.stampCuts i ↔ ∃ q ∈ x.ps, (W.stamp i).cut q = p := List.mem_map

end Tray

namespace Box

theorem mem_addr_ps {x : W.Box} {i} {p} :
    p ∈ (x.addr i).ps ↔ ∃ q ∈ x.ps, (W.stamp i).cut q = p :=
  Tray.mem_stampCuts

/-- Refinement (direction source → target). -/
structure Refines (x y : W.Box) : Prop where
  w : x.w = y.w
  d : x.d ≤ y.d
  ps : ∀ p ∈ x.ps, ∃ q ∈ y.ps, x.d - p.val ≤ y.d - q.val

namespace Refines

variable {x y z : W.Box}

theorem of_le (e : x.w = y.w) (d : x.d ≤ y.d)
    (h : ∀ p ∈ x.ps, ∃ q ∈ y.ps, q ≤ p) :
    x.Refines y := by
  refine ⟨e,d,fun p hp => ?_⟩
  obtain ⟨q,hq,hqp⟩ := h p hp
  exact ⟨q,hq,sub_le_sub d hqp⟩

theorem of_subset (e : x.w = y.w) (d : x.d ≤ y.d)
    (h : x.ps ⊆ y.ps) : x.Refines y :=
  of_le e d fun _ hp => ⟨_,h hp,le_rfl⟩

theorem refl (x : W.Box) : x.Refines x :=
  of_subset rfl le_rfl (fun _ hp => hp)



theorem trans (h : x.Refines y) (g : y.Refines z) : x.Refines z := by
  refine ⟨h.w.trans g.w,h.d.trans g.d,fun p hp => ?_⟩
  obtain ⟨q,hq,h1⟩ := h.ps p hp
  obtain ⟨r,hr,h2⟩ := g.ps q hq
  exact ⟨r,hr,h1.trans h2⟩

theorem shift_mono (h : x.Refines y) {d e} (he : d ≤ e) :
    (x.shift d).Refines (y.shift e) := by
  refine ⟨h.w,add_le_add h.d he,fun p hp => ?_⟩
  obtain ⟨q,hq,h1⟩ := h.ps p hp
  exact ⟨q,hq,by
    rw [shift_d,shift_d,← sub_add_eq_add_sub,← sub_add_eq_add_sub]
    exact add_le_add h1 he⟩

theorem shift (h : x.Refines y) (d) : (x.shift d).Refines (y.shift d) :=
  h.shift_mono le_rfl

theorem cut_right (h : x.Refines y) (q) : x.Refines (y.cut q) :=
  h.trans (of_subset rfl le_rfl (fun _ hp => List.mem_cons.mpr (.inr hp)))

theorem cut_left (h : x.Refines y) {p q} (hq : q ∈ y.ps)
    (e : x.d - p.val ≤ y.d - q.val) :
    (x.cut p).Refines y :=
  ⟨h.w,h.d,fun r hr => by
    rcases List.mem_cons.mp hr with eq | hr
    · exact eq.symm ▸ ⟨q,hq,e⟩
    · exact h.ps _ hr⟩

theorem cut_of (h : x.Refines y) {p q}
    (e : x.d - p.val ≤ y.d - q.val) :
    (x.cut p).Refines (y.cut q) :=
  (h.cut_right q).cut_left (q := q) (by simp) e


theorem cut (h : x.Refines y) (p) :
    (x.cut p).Refines (y.cut p) :=
  h.cut_of (sub_le_sub h.d le_rfl)


theorem step {s : W.Step V} {x' y' : V.Box} (h : x.Refines y)
    (hx : s.MatchBox x x') (hy : s.MatchBox y y') :
    x'.Refines y' := by
  constructor
  · rw [← hx.w, ← hy.w,h.w]
  · rw [← hx.d, ← hy.d]; exact s.tm.monotone h.d
  intro p hp
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (hx.ps.mem_iff.mpr hp)
  obtain ⟨q,hq,h1⟩ := h.ps p hp'
  refine ⟨s.tm.cut q,hy.ps.mem_iff.mp (List.mem_map.mpr ⟨_,hq,rfl⟩),?_⟩
  rw [← hx.d, ← hy.d,TMap.coe_cut,TMap.coe_cut,← TMap.sub, ← TMap.sub]
  exact s.tm.monotone h1


theorem addr (h : x.Refines y) (i) : (x.addr i).Refines (y.addr i) := by
  refine ⟨?_,(W.stamp i).monotone h.d,?_⟩
  · simp [Tray.stampW,h.w]
  intro p hp
  obtain ⟨p,hp',rfl⟩ := mem_addr_ps.mp hp
  obtain ⟨q,hq,h1⟩ := h.ps p hp'
  refine ⟨_,mem_addr_ps.mpr ⟨_,hq,rfl⟩,?_⟩
  simpa only [addr_d,TMap.coe_cut,TMap.sub] using (W.stamp i).monotone h1


theorem of_addr (h : Subsingleton W.α) {i} (e : (x.addr i).Refines (y.addr i)) :
    x.Refines y := by
  constructor
  · funext j; rw [h.elim j i]
    exact WW.reaxis_injective (W.k i) e.w
  · exact le_iff_stamp.mpr fun j => by rw [h.elim j i]; exact e.d
  intro p hp
  obtain ⟨q,hq,h1⟩ := e.ps _ (mem_addr_ps.mpr ⟨_,hp,rfl⟩)
  obtain ⟨q,hq',rfl⟩ := mem_addr_ps.mp hq
  refine ⟨_,hq',le_iff_stamp.mpr fun j => ?_⟩
  rw [h.elim j i,TMap.sub,TMap.sub]; exact h1

end Refines
end Box


theorem Step.MatchBox.refines {x y : W.Box} (e : (Step.refl W).MatchBox x y) :
    x.Refines y ∧ y.Refines x :=
  ⟨(Box.Refines.refl _).step (.refl _) e,
   (Box.Refines.refl _).step e (.refl _)⟩

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
