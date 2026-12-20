module

public import OAI.NumberTheory.EllipticRank.Geo.Glide

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

variable {v q r : Momentum p.e.d}

private theorem relax {c} (h : CellCone p.e c v p.e.guard) : CellCone p.e c v :=
  ⟨h.r0, fun i => (h.tags i).trans (by
    apply mul_le_mul_of_nonneg_left _ h.r0
    cash only [p.valid.guard_pos,p.valid.eps_pos]),h.ball⟩

/-- Two-step path coverage with tag-trimmed endpoints. Pin fuel travels;
each tag requirement transfers through a step inactive there, from the
appropriate endpoint. Ballast coverage propagates backwards. -/
theorem overpass {f g : Step p} (ne : f.i ≠ g.i) (touch : f.t = g.s)
    {y w : Flash p} (same : w.1 = y.1)
    (hy : y.Valid f) (hw : w.Valid g) {x z}
    (hx : Resident y.1 f.s x) (hz : Resident w.1 g.t z)
    (u : Celluloid p) (hu : On f.t u) (k : Phase p) {a : ℝ} (ha : |a| ≤ 1)
    (left : CellCone p.e ((p.stock.place x).withH a) v p.e.guard)
    (first : BrickCone p.e (flashBrick y) q)
    (second : BrickCone p.e (flashBrick w) r)
    (right : CellCone p.e ((p.stock.place z).withH a) (v+q+r) p.e.guard)
    (one : (v+q+r) none = 1) :
    ∃ m, Resident y.1 f.t m ∧ m.node.tape = u ∧ m.node.phase = k ∧
      CellCone p.e ((p.stock.place m).withH a) (v+q) := by
  let cell (t : Slot p) := (p.stock.place t).withH a
  have ab := Hue.inj.ne ne
  have yf : (flashBrick y).shift (flashBrick w).active = 0 := by
    rw [hy.shift,hw.active,Hue.stripe,ite_eq_right ab.symm]
  have wf : (flashBrick w).shift (flashBrick y).active = 0 := by
    rw [hw.shift,hy.active,Hue.stripe,ite_eq_right ab]
  have span (i) : (cell z).tag i - (cell x).tag i =
      (flashBrick w).shift i + (flashBrick y).shift i := by
    simp only [cell,Cell.withH_tag,hx.1.tag,hz.1.tag,hx.2,hz.2,hy.shift,hw.shift]
    split
    · subst i; simp
    rw [g.paint,←touch,f.paint,Pi.add_apply,Pi.add_apply]
    abel
  have gx := p.fits.good p.valid ha x
  have gz := p.fits.good p.valid ha z
  have bridge : Housing.Bridge p.e (cell x) (cell z) v q r (v+q+r) :=
    ⟨gx.tag_bdd,relax left,relax right,rfl,one⟩
  have sq := first.ride p.valid y.good
  have sr := second.ride p.valid w.good
  obtain ⟨p₁,p₂⟩ := pin_two p.valid bridge sq sr
    ⟨y.good.far_step p.valid,by rw [span,wf,zero_add],wf⟩
    ⟨w.good.far_step p.valid,by rw [span,yf,add_zero],yf⟩
  obtain ⟨vert,grid,hg⟩ := hw.back hz second p₂ right one
  let m := stageSlot w.1 (Node.run g.s ⟨u,touch ▸ hu⟩ k grid)
  have mg : Resident w.1 g.s m := ⟨rfl,rfl⟩
  have mf : Resident y.1 f.t m := by rw [←same,touch]; exact mg
  refine ⟨m,mf,rfl,rfl,vert.le,fun i => ?_,hg⟩
  rw [sub_zero,one_mul]
  by_cases e : i = (flashBrick y).active
  · rw [←e] at wf
    rw [← sub_eq_zero.mp ((hw.htags mg hz a i).trans wf)]
    exact (sr.transferTag p.valid p₂.1 (by rw [one, sub_self, abs_zero]; exact p.valid.eps_pos.le)
      right (.inr rfl) wf (gz.tag_bdd _)).le
  · rw [hy.active] at e
    have other : (flashBrick y).shift i = 0 := by rw [hy.shift,Hue.stripe,ite_eq_right e]
    rw [sub_eq_zero.mp ((hy.htags hx mf a i).trans other)]
    exact (sq.transferTag p.valid p₁.1 (sq.end_height₂ sr p.valid p₁.1 p₂.1 one)
      left (.inl rfl) other (gx.tag_bdd _)).le

end OAI.NumberTheory.EllipticRank.Geo
