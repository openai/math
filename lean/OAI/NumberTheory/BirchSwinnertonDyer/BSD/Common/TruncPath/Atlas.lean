module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Open

/-!
# Position on absolute detector towers

Place a tower index at a point of the finite path group, relative to
a pose in the universal cover.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
open CategoryTheory AlgebraicGeometry BSD.P4.Interp
open scoped Analytic

variable {X : Sch Ω} [X.IsAffineCurve] {a : X.pts Ω} {d m : ℕ}

namespace Detector
variable (T : Detector X d a m)

def absoluteDeck (e : Ω →+* ℂ) : Deck T.D.f (T.G e) where
  act g := (T.shift g).map
  one := congrArg Cover.Hom.map (T.shift_one e)
  mul g k := congrArg Cover.Hom.map (T.shift_mul g k)
  over g := (T.shift g).over
  transitive x z hx := by
    obtain ⟨g,hg,u⟩ := T.shift_transitive e ⟨x,hx⟩ ⟨z,rfl⟩
    exact ⟨g,congrArg Subtype.val hg,fun v hv => u v (Subtype.ext hv)⟩

end Detector

structure Atlas (X : Sch Ω) [X.IsAffineCurve] (d : ℕ) (a : X.pts Ω) where
  B : Curve Ω
  j : X ⟶ B.toSch
  isOpen : IsOpenImmersion j.scheme.left
  high (n : ℕ+) : Detector X d a n

namespace Atlas

lemma nonempty (X : Sch Ω) [X.IsAffineCurve] (d : ℕ) (a : X.pts Ω) :
    Nonempty (Atlas X d a) := by
  obtain ⟨B,j,h⟩ := X.exists_compactification inferInstance inferInstance inferInstance
    (GeometricallyConnected.connectedSpace _ X.scheme.hom.isOpenMap)
  exact ⟨B,j,h,fun n => (Detector.nonempty X d a n baseEmb).some⟩

variable (L : Atlas X d a)

abbrev site : Site where
  B := L.B
  U := X
  j := L.j
  j_open := L.isOpen

abbrev system : System L.site where
  Y n := (L.high n).D.Y
  map n := (L.high n).D.f
  finite n := (L.high n).D.fin
  etale n := (L.high n).D.etale
  connected n := (L.high n).conn
  down {m n} h := ((L.high n).drop (L.high m) h baseEmb).map
  down_map {m n} h := ((L.high n).drop (L.high m) h baseEmb).over

lemma solvable : ∃ D, L.system.IsSolvableCover D := by
  obtain ⟨D,h⟩ := Image.solvable d (X.geometric baseEmb a)
  exact ⟨D, fun n => ⟨(L.high n).G baseEmb, inferInstance,inferInstance,(h n n.pos.ne').1,
    (h n n.pos.ne').2,⟨(L.high n).absoluteDeck baseEmb⟩⟩⟩

variable {T : Tower} (F : Along T L.system) {U V : DivTable T} {n : ℕ+}

abbrev tip (i : U.Index n) : X.pts Ω :=
  F.target.onPts _ (U.pt i.base)

def address (i : U.Index n) : (L.high n).D.fiber (L.tip F i) :=
  ⟨F.label i,F.map_label i⟩

variable {Z : Type} [TopologicalSpace Z] {x : Z} {e e' : Ω →+* ℂ}
    (σ : Z ≃ₜ X.pt e) (hx : σ x = X.geometric e a)

abbrev Lands (u : Univ x) (i : U.Index n) : Prop :=
  σ u.proj = X.geometric e (L.tip F i)

/-- Position of the index at pose u (assuming it lands). -/
def pos (hx : σ x = X.geometric e a) (u : Univ x) (i : U.Index n) :
    Image (ZMod n) d x x :=
  Classical.epsilon fun t => ∀ (hu : L.Lands F σ u i) (g : Loop x),
    Image.loop g = t ↔
    (L.high n).D.walk (send (σ : C(Z,X.pt e)) hx hu (g • u.q)) (L.high n).y = L.address F i

theorem pos_iff {u : Univ x} {i : U.Index n} (hu : L.Lands F σ u i) (g : Loop x) :
    Image.loop g = L.pos F σ hx u i ↔
    (L.high n).D.walk (send (σ : C(Z,X.pt e)) hx hu (g • u.q))
      (L.high n).y = L.address F i := by
  let P (t : Image (ZMod n) d x x) :=
    ∀ (hu : L.Lands F σ u i) (g : Loop x), Image.loop g = t ↔
      (L.high n).D.walk (send (σ : C(Z,X.pt e)) hx hu (g • u.q))
        (L.high n).y = L.address F i
  suffices ∃ t, P t from Classical.epsilon_spec this hu g
  obtain ⟨r,hr⟩ := (L.high n).exists_pre e (L.address F i)
  have he : ∃ v : Loop x, send (σ : C(Z,X.pt e)) hx hu (v • u.q) = r := by
    obtain ⟨v,hv⟩ := transitive u.q (send (σ.symm : C(X.pt e,Z))
      (σ.symm_apply_eq.mpr hx.symm) (σ.symm_apply_eq.mpr hu.symm) r)
    exact ⟨v, by rw [hv, send_cancel σ.apply_symm_apply]⟩
  obtain ⟨v,rfl⟩ := he
  refine ⟨Image.loop v, fun _ y => ?_⟩
  rw [← hr, ((L.high n).detects e).iff_cls,
    ← mapTo_cls, ← mapTo_cls,
    ← mapEquiv_apply, ← mapEquiv_apply, (mapEquiv σ hx hu).injective.eq_iff,
    ← img_val, ← img_val, ← Image.ext_iff, smul_def, smul_def,
    Image.img_trans, Image.img_trans, (Image.trans_inj_left _).eq_iff]
  rfl

theorem pos_down {l : ℕ+} (h : (l:ℕ) ∣ n)
    {u : Univ x} {i : U.Index n} (hu : L.Lands F σ u i) :
    Image.reduce h (L.pos F σ hx u i) = L.pos F σ hx u (i.down h) := by
  obtain ⟨g,hg⟩ := Image.loop_surj (L.pos F σ hx u i)
  let D := (L.high n).drop (L.high l) h baseEmb
  rw [← hg]
  refine (Image.reduce_img h _).trans
    ((L.pos_iff F σ hx (i := i.down h) hu g).mpr ?_)
  rw [← Detector.drop_y (L.high n) (L.high l) h baseEmb,
    ← Cover.Hom.app_walk]
  refine (congrArg D.app ((L.pos_iff F σ hx hu _).mp hg)).trans ?_
  exact Subtype.ext (F.label_down h i).symm

theorem gal_pos (τ : Z ≃ₜ X.pt e') (hx' : τ x = X.geometric e' a)
    {u u' : Univ x} {g g' : Loop x} {i : U.Index n}
    {b : X.pts Ω} (h : L.tip F i = b)
    (hu : σ u.proj = X.geometric e b) (hu' : τ u'.proj = X.geometric e' b)
    (hg : Image.loop g = L.pos F σ hx u i)
    (hg' : Image.loop g' = L.pos F τ hx' u' i) :
    galM X d n a b e e' (cls _ _ (send (σ : C(Z,X.pt e)) hx hu (g • u.q))) =
      cls _ _ (send (τ : C(Z,X.pt e')) hx' hu' (g' • u'.q)) := by
  subst b
  exact (galM_spec X d n a _ e e').of_walk ((L.high n).detects e')
    (((L.pos_iff F σ hx hu _).mp hg).trans ((L.pos_iff F τ hx' hu' _).mp hg').symm)

theorem pos_trans {u v : Univ x} {i : U.Index n} {j : V.Index n}
    (hu : L.Lands F σ u i) (hv : L.Lands F σ v j)
    (g : Loop x) (r : Arc u.proj v.proj)
    (hp : u.q.trans r = g • v.q)
    (hw : (L.high n).D.walk (send (σ : C(Z,X.pt e)) hu hv r) (L.address F i) =
      L.address F j) :
    L.pos F σ hx u i * Image.loop g = L.pos F σ hx v j := by
  obtain ⟨k,hk⟩ := Image.loop_surj (L.pos F σ hx u i)
  rw [← hk, ← map_mul, L.pos_iff F σ hx hv]
  rw [mul_smul, ← hp, smul_def, ← Path.Homotopic.Quotient.trans_assoc,
    send_trans (σ : C(Z,X.pt e)) hx hu, Cover.walk_trans]
  erw [(L.pos_iff F σ hx hu _).mp hk]
  exact hw


theorem pos_path {u v : Univ x} {i : U.Index n} {j : V.Index n}
    (hu : L.Lands F σ u i) (hv : L.Lands F σ v j)
    (g : Loop x) (r : Path u.proj v.proj)
    (hp : u.q.trans (.mk r) = g • v.q)
    (w : C(unitInterval,(L.system.Y n).pt e))
    (w0 : w 0 = (L.system.Y n).geometric e (F.label i))
    (w1 : w 1 = (L.system.Y n).geometric e (F.label j))
    (hw : ∀ s, (L.system.map n).app e (w s) = σ (r s)) :
    L.pos F σ hx u i * Image.loop g = L.pos F σ hx v j := by
  apply L.pos_trans F σ hx hu hv g _ hp
  exact ((L.high n).D.walk_iff ..).mpr
    ⟨send w w0 w1 (.mk Path.id),
     send_square (p := r.toContinuousMap) (hp := r.source) (hp' := r.target)
       hw (.mk Path.id)⟩

end Atlas

/-! ## From synchronized walks on tower and universal cover -/

namespace Lower

variable {W : Site} {T : Tower} {D : System W} (F : Along T D)
    {n : ℕ+} {U : DivTable T} {e : Ω →+* ℂ}

abbrev Pair (T : Tower) (n : ℕ+) := Sch.fiberProd (T.p n) T.j

def film (n : ℕ+) : Pair T n ⟶ D.Y n where
  app _ z := ((F.liftEquiv n z.val.2).symm ⟨z.val.1,z.property⟩).val
  naturality := by
    rintro _ _ _ _ f g k h ⟨⟨x,o⟩,hx⟩
    set y := (F.liftEquiv n o).symm ⟨x,hx⟩
    let y' : {v // (D.map n).app g v = F.target.app g (T.O.map k h o)} :=
      ⟨(D.Y n).map k h y.val, by rw [(D.map n).naturality,y.prop,F.target.naturality]⟩
    have he : F.lift n o y.val y.prop = x :=
      congrArg Subtype.val ((F.liftEquiv n o).apply_symm_apply ⟨x,hx⟩)
    refine congrArg Subtype.val
      ((F.liftEquiv n (T.O.map k h o)).symm_apply_eq.mpr
        (show _ = (F.liftEquiv n _) y' from Subtype.ext ?_))
    exact (congrArg _ he.symm).trans (F.map_lift n k h o y.val y.prop)

lemma over (z : (Pair T n).pt e) :
    (D.map n).app e ((film F n).app e z) = F.target.app e z.val.2 :=
  ((F.liftEquiv n z.val.2).symm ⟨z.val.1,z.property⟩).property

lemma film_pt (i : U.Index n) (z : (Pair T n).pt e)
    (hl : z.val.1 = (T.X n).toSch.geometric e i.pt)
    (hr : z.val.2 = T.O.geometric e (U.pt i.base)) :
    (film F n).app e z = (D.Y n).geometric e (F.label i) := by
  have he : z = (Pair T n).geometric e ⟨(i.pt,U.pt i.base),i.over⟩ :=
    Subtype.ext (Prod.ext hl hr)
  rw [he]; exact (film F n).naturality ..

private lemma push_q {Z : Type} [TopologicalSpace Z] {x : Z}
    (h : IsCoveringMap (Univ.proj (a := x)))
    {u v : Univ x} (p : Path u v) :
    u.q.trans (.mk (p.map h.continuous)) = v.q := by
  obtain ⟨f,h₀,hF,h₁⟩ := Univ.lift_path u (p.map h.continuous)
  have eq : u.push (p.map h.continuous) = v :=
    h₁.symm.trans ((congrFun (h.eq_of_comp_eq f.continuous p.continuous hF 0
      (h₀.trans p.source.symm)) 1).trans p.target)
  exact eq_of_heq (Univ.mk.inj (show Univ.mk _ _ = Univ.mk v.proj v.q from eq)).2

end Lower

open Lower in
theorem Atlas.pos_extend (L : Atlas X d a) {T : Tower} (F : Along T L.system)
    {U V : DivTable T} {n : ℕ+}
    {Z : Type} [TopologicalSpace Z] {x : Z} {e : Ω →+* ℂ}
    (σ : Z ≃ₜ X.pt e) (hx : σ x = X.geometric e a)
    (hc : IsCoveringMap (Univ.proj (a := x)))
    {u v : Univ x} {i : U.Index n} {j : V.Index n}
    (hu : L.Lands F σ u i) (hv : L.Lands F σ v j)
    (p : Path u v)
    (w : C(unitInterval,(L.system.Y n).pt e))
    (w0 : w 0 = (L.system.Y n).geometric e (F.label i))
    (w1 : w 1 = (L.system.Y n).geometric e (F.label j))
    (hw : ∀ s, (L.system.map n).app e (w s) = σ (p s).proj) :
    L.pos F σ hx u i = L.pos F σ hx v j := by
  simpa only [map_one, mul_one] using!
    L.pos_path F σ hx hu hv 1 (p.map hc.continuous)
      (by rw [one_smul]; exact push_q hc p) w w0 w1 hw

open Lower in
theorem Atlas.pos_sync (L : Atlas X d a) {T : Tower} (F : Along T L.system)
    {U V : DivTable T} {n : ℕ+}
    {Z : Type} [TopologicalSpace Z] {x : Z} {e : Ω →+* ℂ}
    (σ : Z ≃ₜ X.pt e) (hx : σ x = X.geometric e a)
    (hc : IsCoveringMap (Univ.proj (a := x)))
    {u v : Univ x} {i : U.Index n} {j : V.Index n}
    (g : Loop x) (p : Path u (g • v))
    (q : Path ((T.X n).toSch.geometric e i.pt) ((T.X n).toSch.geometric e j.pt))
    (s : Path (T.O.geometric e (U.pt i.base)) (T.O.geometric e (V.pt j.base)))
    (hp : ∀ t, F.target.app e (s t) = σ (p t).proj)
    (hq : ∀ t, (T.p n).app e (q t) = T.j.app e (s t)) :
    L.pos F σ hx u i * Image.loop g = L.pos F σ hx v j := by
  let z (t) : (Pair T n).pt e := ⟨(q t, s t),hq t⟩
  have hz : Continuous z :=
    (Sch.fiberSquare ..).continuous_iff.mpr ⟨q.continuous,s.continuous⟩
  let w := ContinuousMap.mk _ (((film F n).continuous_app e).comp hz)
  refine L.pos_path F σ hx ?_ ?_ g _ (push_q hc p)
    w (film_pt F _ _ q.source s.source) (film_pt F _ _ q.target s.target)
    (fun t => (over F (z t)).trans (hp t))
  · have h := (hp 0).symm
    rw [p.source,s.source] at h
    exact h.trans (F.target.naturality ..)
  · have h := (hp 1).symm
    rw [p.target,s.target] at h
    exact h.trans (F.target.naturality ..)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
