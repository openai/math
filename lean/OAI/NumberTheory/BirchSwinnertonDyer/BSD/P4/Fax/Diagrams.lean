module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Aperture

/-!
# Fare bids are stable under the diagram rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat Filter

variable {C : Context} {W : WX C} {A B L D E : Primary}

namespace Sheet

variable (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ)

section
variable (w : W.Probe)

private abbrev rc (f : A.obj ⟶ B.obj) :=
  readCoeff w.sense (p.page w).ps (plus A i c) (plus B i c) f.matrix

private lemma vis (f : A.obj ⟶ B.obj) :
    Visible bareScene (rc p i c w f) (fun _ => f.matrix.castInt _) :=
  Visible.coeff (WOp.coeffHom_avail f i le_rfl) (.inl rfl)

private lemma rc_comp (f : A.obj ⟶ B.obj) (g : B.obj ⟶ D.obj) :
    rc p i c w (f ≫ g) = rc p i c w f ≫ rc p i c w g :=
  Visible.eq (bare_accurate _) (vis ..) ((vis ..).comp (vis ..))
    fun _ _ => Matrix.castInt_mul ..

private lemma rc_add (f g : A.obj ⟶ B.obj) :
    rc p i c w (f + g) = rc p i c w f + rc p i c w g :=
  Visible.eq (bare_accurate _) (vis ..) ((vis ..).add (vis ..))
    fun _ _ => Matrix.castInt_add ..

end

lemma mapPlus_comp (f : A.obj ⟶ B.obj) (g : B.obj ⟶ D.obj) :
    p.mapPlus i t c (f ≫ g) = p.mapPlus i t c f ≫ p.mapPlus i t c g :=
  funext fun w => (congrArg ((p.page w).read _) (rc_comp ..)).trans (Page.read_read ..).symm

lemma mapPlus_add (f g : A.obj ⟶ B.obj) :
    p.mapPlus i t c (f+g) = p.mapPlus i t c f + p.mapPlus i t c g :=
  funext fun w => (congrArg ((p.page w).read _) (rc_add ..)).trans (Page.read_add ..)

lemma mapPlus_nsmul (k : ℕ) (f : A.obj ⟶ B.obj) :
    p.mapPlus i t c (k • f) = k • p.mapPlus i t c f :=
  map_nsmul (AddMonoidHom.mk' _ (p.mapPlus_add i t c)) k f

end Sheet

namespace Msg

variable {p : Nat.Primes} {x : FormIn A p} {y : FormIn B p} {z : FormIn L p}
  {hx : x.Safe} {hy : y.Safe} {hz : z.Safe} {f : A.obj ⟶ B.obj} {g : A.obj ⟶ L.obj}
  {s : Cut ℝ} {c : ℝ} {d : ℕ}

lemma fax_align [Subsingleton W.α] (a : x.Align y f)
    (l : (x.msg hx).Loaded s c d) (k : (y.msg hy).Paid d) (i : W.I) (t : W.T) :
    let v := (x.msg hx).line i s
    (x.msg hx).fax i s t c d ≫ v.mapPlus i t c f = (y.msg hy).fax i s t c d := by
  intro v
  have e : (x.msg hx).tx v i t c d ≫ v.mapPlus i t c f = (y.msg hy).tx v i t c d := by
    funext w
    exact (Page.read_read ..).trans (congrArg _ (send_align (m := x.msg hx) a le_rfl l k
      ((x.msg hx).dials_line i s w)))
  rw [fax, Category.assoc, e]
  rfl

lemma Quote.post (a : x.Align y f) (q : (x.msg hx).Quote C s c d) :
    (y.msg hy).Quote C s c d := by
  intro W _ _ i
  obtain ⟨n,pos,l,k⟩ := clears_pos (clears_mul d
    (((x.msg hx).load s c).and ((y.msg hy).load s c)))
  refine copy_high pos k (.of_forall fun t => ?_)
  obtain ⟨_,b,-⟩ := q W i
  have h := (b.thin l t).lite.post (((x.msg hx).line i s).lift_mapPlus i t c f)
  rw [fax_align a l k.paid] at h
  exact ⟨h⟩

lemma Quote.down (a : x.Align y f) (j : B.obj ⟶ A.obj) {k : ℕ}
    (tr : f ≫ j = k • 𝟙 _) (q : (y.msg hy).Quote C s c d) :
    (x.msg hx).Quote C s c (k*d) := by
  intro W _ _ i
  obtain ⟨n,pos,l,h⟩ := clears_pos (clears_mul d
    (((x.msg hx).load s c).and ((y.msg hy).load s c)))
  apply copy_high pos
  · rw [mul_left_comm]; exact l.mul k
  apply Filter.Eventually.of_forall
  intro t
  constructor
  obtain ⟨_,b,-⟩ := q W i
  let v := (x.msg hx).line i s
  have u : v.mapPlus i t c (𝟙 A.obj) = 𝟙 _ :=
    (x.msg hx).cut_self ..
  have z := (b.thin h t).lite.post (v.lift_mapPlus i t c j)
  rw [← fax_align a l h.paid, Category.assoc, ← v.mapPlus_comp, tr,
    v.mapPlus_nsmul, u, Preadditive.comp_nsmul, Category.comp_id] at z
  rw [mul_left_comm, fax_mul l]
  exact z

lemma Quote.collect (a : x.Align y f) (b : x.Align z g)
    (v : B.obj ⟶ D.obj) (w : L.obj ⟶ D.obj) {q : D.obj ⟶ E.obj}
    (k : Coeff.Designated ((f ≫ v)+(g ≫ w)) q)
    (r : (y.msg hy).Quote C s c d) (u : (z.msg hz).Quote C s c d) :
    (x.msg hx).Quote C s c d := by
  intro W _ _ i
  obtain ⟨n,pos,j,l,h⟩ := clears_pos (clears_mul d
    (((x.msg hx).load s c).and (((y.msg hy).load s c).and ((z.msg hz).load s c))))
  refine copy_high pos j ?_
  obtain ⟨_,r,-⟩ := r W i
  obtain ⟨_,u,-⟩ := u W i
  let t := (x.msg hx).line i s
  filter_upwards [t.lsm_high i c k] with e mono
  constructor
  apply mono.lite_of_comp
  rw [t.mapPlus_add,t.mapPlus_comp,t.mapPlus_comp,Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc _ (t.mapPlus i e c g),
    fax_align a j l.paid,fax_align b j h.paid]
  exact ((r.thin l e).lite.post (t.lift_mapPlus i e c v)).add
    ((u.thin h e).lite.post (t.lift_mapPlus i e c w))

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
