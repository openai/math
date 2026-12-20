module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Reflection of wall laws

Through total PP maps reflecting the subobject lattice of each object.
Typedness is assumed for reflection: such maps need not be injective on
objects.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet

variable {C C' : Sheet} (F : C.Map C') [F.Total] [F.PP] [F.Reflects]
    {J : Type} {W W' : WallRep C J} {D : WallDom}

private theorem square {a b c d : C.Arr} {X Y Z U V : C.Ob}
    (ta : a :ₒ X ⟶ Y) (tb : b :ₒ Y ⟶ Z)
    (tc : c :ₒ X ⟶ U) (td : d :ₒ U ⟶ V) (e : Z = V)
    (h : F.arr b ⊚ F.arr a = F.arr d ⊚ F.arr c) : b ⊚ a = d ⊚ c := by
  subst V
  apply (F.arr_injT ((tb.comp ta).par (td.comp tc))).mp
  rwₒ [F.arr_compT, F.arr_compT]
  exact h

private theorem pair {a b c : C.Arr} {X Y Z U : C.Ob}
    (ta : a :ₒ X ⟶ Y) (tb : b :ₒ Y ⟶ Z)
    (tc : c :ₒ X ⟶ U) (e : Z = U)
    (h : F.arr c = F.arr b ⊚ F.arr a) : c = b ⊚ a := by
  subst U
  apply (F.arr_injT (tc.par (tb.comp ta))).mp
  rwₒ [F.arr_compT]
  exact h

theorem laws_of_map (dc : D.Closed) (t : W.Typed D)
    (h : (W.map F).Laws D) : W.Laws D where
  on := t.on
  zero ha hp z := by
    have ta := t.on ha hp
    rw [Wall.wt_zero z, add_zero] at ta
    apply (F.arr_injT (ta.par (by wt))).mp
    rw [F.arr_idT]
    exact h.zero ha hp z
  add ha hp hq e := pair F
    (t.on ha hp) (t.on (dc.step ha hp) hq)
    (t.on ha (dc.step_add hp hq)) (by rw [Wall.wt_add e.1, add_assoc]) (h.add ha hp hq e)
  comm ha hp hq := square F
    (t.on ha hp) (t.on (dc.step ha hp) hq)
    (t.on ha hq) (t.on (dc.step ha hq) hp)
    (by rw [add_right_comm]) (h.comm ha hp hq)

private theorem nz {X : C.Ob} (h : X.full ≠ ⊥) : (F.ob X).full ≠ ⊥ := by
  rwa [Ne, ← F.cut_fullT, ← F.cut_bot, F.cut_injT le_rfl bot_le]

private theorem cover {a b : C.Arr} {X Y Z U : C.Ob}
    (ta : a :ₒ X ⟶ Y) (tb : b :ₒ Z ⟶ U) (e : Y = U)
    (h : (F.arr a).im ⊔ (F.arr b).im = (F.ob Y).full) :
    a.im ⊔ b.im = Y.full := by
  subst U
  have ia : a.im ≤ Y.full := ta.tgt ▸ a.im_le_full
  have ib : b.im ≤ Y.full := tb.tgt ▸ b.im_le_full
  apply (F.cut_injT (sup_le ia ib) le_rfl).mp
  rw [F.cut_sup, F.cut_imT, F.cut_imT, F.cut_fullT]
  exact h

theorem cover_of_map (dc : D.Closed) (t : W.Typed D)
    (h : (W.map F).Cover D) : W.Cover D := by
  intro A p q ha hp hq alt hne
  exact cover F (t.on (dc.step ha hp) hq) (t.on (dc.step ha hq) hp)
    (by rw [add_right_comm]) (h ha hp hq alt (nz F hne))

theorem hom_of_map (dc : D.Closed) (t : W.Typed D) (t' : W'.Typed D)
    {f} (tf : ∀ ⦃A⦄, D.Valid A → f A :ₒ W.X A ⟶ W'.X A)
    (h : (W.map F).Hom D (W'.map F) (fun A => F.arr (f A))) :
    W.Hom D W' f where
  on ha := tf ha
  comm ha hp := square F (t.on ha hp) (tf (dc.step ha hp))
    (tf ha) (t'.on ha hp) rfl (h.comm ha hp)

theorem iso_of_map (dc : D.Closed) (t : W.Typed D) (t' : W'.Typed D)
    {f} (tf : ∀ ⦃A⦄, D.Valid A → f A :ₒ W.X A ⟶ W'.X A)
    (h : (W.map F).Iso D (W'.map F) (fun A => F.arr (f A))) :
    W.Iso D W' f where
  toHom := hom_of_map F dc t t' tf h.toHom
  iso ha := (F.iso_arr_iffT _).mp (h.iso ha)

theorem isStd_of_map [C.Length] [C'.Length] [F.LengthPreserving]
    {s rw c} (t : W.Typed (.axes s rw))
    (h : (W.map F).IsStd s rw c) : W.IsStd s rw c where
  laws := laws_of_map F (WallDom.axes_closed ..) t h.laws
  cover := cover_of_map F (WallDom.axes_closed ..) t h.cover
  rk ha := (F.rk_ob (F.dom_all _)).symm.trans (h.rk ha)

theorem triangle_of_map {Z : WallRep C ℤ} {s rw}
    (t : Z.Typed (.axes s rw)) (h : (Z.map F).Triangle s) : Z.Triangle s := by
  intro i j hi hj ne
  apply triangleAt_intro rw hi hj
  intro k a rat low high p q r hp hq hr
  have imLe {w} (hw : (WallDom.axes s rw).Step w) :=
    t.im_le (WallDom.axes_closed ..) (valid_triWidth rw hi hj) hw
  apply (F.cut_le_cutT (imLe hp) (sup_le (imLe hq) (imLe hr))).mp
  rw [F.cut_sup, ← map_im, ← map_im, ← map_im]
  exact h hi hj ne k rat low high

variable {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}

theorem markLaws_of_map [T.BasicLaws] (dc : D.Closed) (pc : D.MarkClosed P)
    (t : W.Typed D) (u : W.MarkTyped D P m)
    (h : (W.map F).MarkLaws D P (m.map F)) : W.MarkLaws D P m where
  on := u.on
  one ha := by
    have ta := u.on ha pc.zero Tower.one_mem
    rw [add_zero] at ta
    apply (F.arr_injT (ta.par (by wt))).mp
    rw [F.arr_idT]
    exact h.one ha
  add ha hg hs ht := by
    have ts := u.on ha hg hs
    have tt := u.on ha hg ht
    apply (F.arr_injT ((u.on ha hg ((T.H _).add_mem hs ht)).par (by wt))).mp
    rw [F.arr_addT (ts.par tt)]
    exact h.add ha hg hs ht
  mul ha hg hk hs ht :=
    pair F (u.on ha hg hs) (u.on (pc.valid ha hg) hk ht)
      (u.on ha (pc.add hg hk) (by rw [mul_comm]; exact Tower.mul_mem hs ht))
      (by rw [add_assoc]) (h.mul ha hg hk hs ht)
  comm ha hg hs hp :=
    square F (t.on ha hp) (u.on (dc.step ha hp) hg hs)
      (u.on ha hg hs) (t.on (pc.valid ha hg) hp) (by rw [add_right_comm])
      (h.comm ha hg hs hp)

theorem markCover_of_map (pc : D.MarkClosed P) (u : W.MarkTyped D P m)
    (h : (W.map F).MarkCover D P (m.map F)) : W.MarkCover D P m := by
  intro A H s t ha hg hs p hne
  exact cover F (u.on (pc.valid ha hg) hg p.right) (u.on (pc.valid ha hg) hg p.left) rfl
    (h ha hg hs p (nz F hne))

theorem markLinear_of_map [T.BasicLaws] [C.Linear KB] [C'.Linear KB] [F.Linear KB]
    (h0 : P 0) (u : W.MarkTyped D P m)
    (h : (W.map F).MarkLinear D (m.map F)) : W.MarkLinear D m := by
  intro A ha x
  have ta := u.on ha h0 (Tower.scalar_mem x)
  rw [add_zero] at ta
  apply (F.arr_injT (ta.par ((Sheet.Linear.scalar x).on _))).mp
  exact (h ha x).trans (Map.Linear.sca _ (F.dom_all _) x).symm

theorem intertwine_of_map (pc : D.MarkClosed P) (u : W.MarkTyped D P m)
    {m' : MarkMap T C} (u' : W'.MarkTyped D P m')
    {f} (tf : ∀ ⦃A⦄, D.Valid A → f A :ₒ W.X A ⟶ W'.X A)
    (h : (m.map F).Intertwine D P (m'.map F) (fun A => F.arr (f A))) :
    m.Intertwine D P m' f :=
  fun _ _ _ a p g => square F (u.on a p g) (tf (pc.valid a p))
    (tf a) (u'.on a p g) rfl (h a p g)

end OAI.NumberTheory.BSD.RADCOM.WallRep
