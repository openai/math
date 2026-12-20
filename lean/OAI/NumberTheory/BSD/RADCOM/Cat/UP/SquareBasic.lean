module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Square
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub

/-!
# Square operations

Horizontal maps are assumed total.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Map.UPLink

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}
variable (q : Square φ F G S T)

theorem reflect_arr [T.Total] [T.Faithful] {l m : F.UPLink} {f g}
    (hs : ∀ᶠ i in U, f i :ₒ l.src i ⟶ m.src i) (ht : g :ₒ l.tgt ⟶ m.tgt)
    (h : (q.send l).Arr (q.send m) (fun i => (S i).arr (f (φ i))) (T.arr g)) :
    l.Arr m f g :=
  ⟨hs, Map.Faithful.inj (by wt) (by wt) (by wt)
    ((q.arr (show l.Arr m f _ from ⟨hs, rfl⟩)).unique h)⟩

section
variable [∀ i, (S i).StrictAdd] [T.StrictAdd]

@[simp] theorem send_zero : q.send 0 = 0 :=
  eq_zero (funext fun i => (S i).ob_zero) T.ob_zero

@[simp] theorem send_plus [∀ i, (S i).Total] [T.Total] (l m : F.UPLink) :
    q.send (l.plus m) = (q.send l).plus (q.send m) := by
  refine eq_plus (funext fun i => (S i).ob_plusT ..) ?_ ?_
  · simpa only [Map.arr_fstT] using! q.arr (Map.UPLink.Arr.fst l m)
  · simpa only [Map.arr_sndT] using! q.arr (Map.UPLink.Arr.snd l m)

end

variable [∀ i, (S i).Total]
variable {l m : F.UPLink}

theorem cmp_send (h : ∀ᶠ i in U, l.src i = m.src i) :
    (q.send l).cmp (q.send m) = T.arr (l.cmp m) := by
  refine (arr_cmp ?_).unique ?_
  · exact (q.tendsto.eventually h).mono fun i hi => congrArg (S i).ob hi
  · simpa only [Map.arr_idT] using! q.arr (arr_cmp h)

theorem injective_on [T.Total] [T.Faithful] (hs : l.src = m.src)
    (ht : l.tgt = m.tgt) (e : q.send l = q.send m) : l = m := by
  refine eq_of_cmp hs ?_
  have a : T.arr (l.cmp m) = T.arr l.tgt.id := by
    rw [← q.cmp_send (Eventually.of_forall (congrFun hs)), ← e, cmp_self, T.arr_idT]
    rfl
  exact Map.Faithful.inj (by wt) (by wt) (by wt) a

variable [T.Total] [∀ i, (S i).PP] [T.PP]
variable [F.Total] [F.PP] [G.PP] [∀ i, (C i).Reg] [D.Reg]

theorem cut {A b} (h : l.Cut A b) :
    (q.send l).Cut (fun i => (S i).cut (A (φ i))) (T.cut b) := by
  have d := (q.arr (Map.UPLink.Arr.incl l A)).im
  rw [← T.cut_imT, Ob.im_incl (l.cut_le_full A), h.eq] at d
  refine d.congr ((q.tendsto.eventually h.host).mono fun i hi => ?_)
  rw [← (S i).cut_imT, Ob.im_incl hi]

theorem cut_send (l : F.UPLink) {A}
    (h : ∀ᶠ i in U, A i ≤ (l.src i).full) :
    (q.send l).cut (fun i => (S i).cut (A (φ i))) = T.cut (l.cut A) :=
  (q.cut (l.cut_self h)).eq

variable [G.Total]

theorem send_sub [∀ i, (C' i).Reg] [D'.Reg]
    [∀ i, (S i).StrictSub] [T.StrictSub] (l : F.UPLink) {A}
    (h : ∀ i, A i ≤ (l.src i).full) :
    q.send (l.sub A) = (q.send l).sub (fun i => (S i).cut (A (φ i))) := by
  refine eq_sub (funext fun i => (S i).ob_subT (h _)) ?_
  rw [q.cut_send l (Eventually.of_forall h)]
  have e := q.arr (Map.UPLink.Arr.incl l A)
  rw [T.arr_inclT (l.cut_le_full A)] at e
  exact e.congr (Eventually.of_forall fun i => (S i).arr_inclT (h _))

theorem send_quot [∀ i, (C i).Coker] [D.Coker] [∀ i, (C' i).Coker] [D'.Coker]
    [∀ i, (S i).StrictQuot] [T.StrictQuot] (l : F.UPLink) {A}
    (h : ∀ i, A i ≤ (l.src i).full) :
    q.send (l.quot A) = (q.send l).quot (fun i => (S i).cut (A (φ i))) := by
  refine eq_quot (funext fun i => (S i).ob_quotT (h _)) ?_
  rw [q.cut_send l (Eventually.of_forall h)]
  have e := q.arr (Map.UPLink.Arr.proj l A)
  rw [T.arr_projT (l.cut_le_full A)] at e
  exact e.congr (Eventually.of_forall fun i => (S i).arr_projT (h _))

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
