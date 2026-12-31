module

public import OAI.NumberTheory.Langlands.AG.GD.Stellar
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.FpqcDesc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Space _root_.CategoryTheory

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {J : GD Z}
  {g : X ⟶ Y} {f : Z ⟶ Y}

/-- Transfer for line sections. Both X (finite presentation in our application)
and Z (true markers) lie over a common stage Y.
The comparison Z → X need not be compatible with arrows. But given lifts in Z
of the endpoints of an arrow in X, it must be possible to re-lift its Y-image
between them fpqc locally. -/
structure Gate (u : Z ⟶ X) (F : J.Map H f) (D : G.Map H g) : Prop where
  over : u ≫ g = f
  fpqc : FpqcSurj u
  high {A} {x y : Z A} {a} : G.Edge a (u.app x) (u.app y) →
    FLocal A fun φ => ∃ b,
      J.Edge b (Z.map φ x) (Z.map φ y) ∧ F.arr.app b = D.arr.app (G.arr.map φ a)

variable {u : Z ⟶ X} {D : G.Map H g}

private lemma act_diag {M : EQC G} {A} {x y : X A}
    (e : x = y) (d : G.Edge (G.id.app x) x y) (m : M.val.obj x) :
    M.val.move e m = M.act d m := by
  subst y
  rw [EQC.act_id]
  simp

private lemma through {F : J.Map H (u ≫ g)}
    (gate : Gate u F D) {M : EQC H} {s} (hs : ((EQC.pull F).obj M).Inv s) :
    ∃ t, ((EQC.pull D).obj M).Inv t ∧ t.pull u = s := by
  let N := (EQC.pull D).obj M
  have inv {A} {x y : Z A} {a} (d : G.Edge a (u.app x) (u.app y)) :
      N.act d (s.eval x) = s.eval y := by
    refine QC.eq_of_fLocal (M := ((EQC.pull F).obj M).val) (x := y) ((gate.high d).mono ?_)
    rintro B φ ⟨b,bxy,e⟩
    have push := M.map_act φ (d.push D) (bxy.push F)
      ((u ≫ g).naturality φ x).symm ((u ≫ g).naturality φ y).symm
      ((D.arr.naturality φ a).symm.trans e.symm) (s.eval x)
    calc
      _ = ((EQC.pull F).obj M).act bxy
        (((EQC.pull F).obj M).val.map φ rfl (s.eval x)) := push
      _ = _ := by rw [s.naturality,s.naturality,hs]
  obtain ⟨t,et⟩ := gate.fpqc.joint.exists_sec (M := N.val) (fun _ => s) (by
    intro _ _ A x y e
    let d : G.Edge (G.id.app (u.app x)) (u.app x) (u.app y) :=
      ⟨(G.edge_id _).1,(G.edge_id _).2.trans e⟩
    exact (act_diag (M := N) e d _).trans (inv d))
  have base {A} {x y : X A} {a} (d : G.Edge a x y)
      (hx : x ∈ Set.range u.app) (hy : y ∈ Set.range u.app) :
      N.act d (t.eval x) = t.eval y := by
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    have v := inv d
    have ts : t.pull u = s := et ()
    rw [← ts] at v
    exact v
  refine ⟨t, ?_, et ()⟩
  intro A x y a d
  refine QC.eq_of_fLocal (((gate.fpqc x).and (gate.fpqc y)).mono ?_)
  rintro B φ ⟨hx,hy⟩
  rw [N.map_act φ _ (d.map φ) rfl _ rfl, t.naturality, t.naturality]
  exact base _ hx hy

lemma Gate.descend {F : J.Map H f} (gate : Gate u F D) {x : EPicR H}
    (rat : RealCoeff.Rational x)
    (source : J.Radiant (EPicR.pull F x)) : G.Radiant (EPicR.pull D x) := by
  obtain rfl : f = u ≫ g := gate.over.symm
  obtain ⟨n,p,l,e⟩ := rat
  intro y
  obtain ⟨z,rfl⟩ := gate.fpqc.pt y
  obtain ⟨U,s,hz⟩ := source z
  rw [← EPicR.Shade.nsmul_iff p, ← map_nsmul, e, EPicR.pull_of, EPicR.shade_of] at s
  obtain ⟨m,q,c⟩ := s
  rw [← map_nsmul] at c
  let L := (m • l).rep
  have r : L.cls = m • l := EPic.cls_rep _
  obtain ⟨s,hs,rfl⟩ := c.span (L := L.pull F) (congrArg (EPic.pull F) r)
  obtain ⟨t,ht,rfl⟩ := through (M := L.sheaf) gate hs
  have all := t.nonvanishing_pull (L.pull D).isLine.isBundle u
  refine ⟨t.nonvanishing,?_,all.subset hz⟩
  rw [← EPicR.Shade.nsmul_iff p, ← map_nsmul, e, EPicR.pull_of, EPicR.shade_of]
  refine ⟨m,q,L.pull D,?_,t,ht,rfl⟩
  exact (congrArg (EPic.pull D) r).trans (map_nsmul ..)

lemma Gate.restrict {W : Space k} {u' : W ⟶ Y} [Mono u']
    {f' : Z ⟶ W} {g' : X ⟶ W}
    {F : Map J (H.restrict u') f'} {D : Map G (H.restrict u') g'}
    (h : Gate u (F.trans (H.restrictMap u')) (D.trans (H.restrictMap u'))) :
    Gate u F D := by
  refine ⟨(cancel_mono u').mp h.over,h.fpqc,?_⟩
  intro A x y a d
  refine (h.high d).mono ?_
  rintro B φ ⟨b,w,e⟩
  suffices inj : Function.Injective ((H.restrictMap u').arr.app (A := B)) from
    ⟨b,w,inj e⟩
  intro c c' t
  exact Restrict.Arrow.ext
    (app_injective _ ((c.edge.src.symm.trans
      (congrArg H.src.app t)).trans c'.edge.src))
    (app_injective _ ((c.edge.tgt.symm.trans
      (congrArg H.tgt.app t)).trans c'.edge.tgt)) t

end OAI.NumberTheory.Langlands.AG.GD
