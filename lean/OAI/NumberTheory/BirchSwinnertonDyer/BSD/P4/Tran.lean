module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Whisker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Cash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertTip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display

/-!
# Availability of transport

Translate crossing orientations, use pilot and whiskering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Surf LegTwist

variable {p : Nat.Primes} {I : Type} {i j : I} {E : Cut Seam}

lemma WZone.edge_refine {z : WZone I} (hz : z.Fits (.edge i j E)) :
    ∃ D ≤ E, z ≤ .edge i j D ∧ .edge i j D ≤ z := by
  obtain ⟨_,hz⟩ := hz
  cases hz with
  | edge h => exact ⟨_,h,le_rfl,le_rfl⟩
  | edgeRev h => exact ⟨_,h,WZone.Under.edgeRev le_rfl,WZone.Under.edgeRev (by simp)⟩

variable {A : Primary} {ci cj : ℝ} {P Q : Pole} {w : Bool}

lemma WAtom.wfAt_tran (p : Nat.Primes) (h : i ≠ j) (hp : Pays A E w Q) :
    (tran A i j ci cj E w Q).WFAt p where
  wf := (wf_tran ..).mpr ⟨⟨h,hp.compact E.2⟩,hp.nonneg,hp.pin⟩
  key := (WKey.wfAt_edge ..).mpr ⟨h,hp.compact E.2⟩
  cont _ := A.obj.continuous_act p
  decomp := by simp

section
variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable (S : Sense R p I)

namespace Sense

lemma ready_passage (r : Crossing I) (u : Wrd I)
    {a : WAtom (r.X*u) (r.Y*u)} (ha : a.WFAt p)
    (hk : a.key = .edge r.x r.y E ∨ a.key = (WKey.edge r.x r.y E).rev)
    (hm : ∀ g : I → GQ, a.testMat p S.n (a.key.label g) =
      WW.rightMat r.X r.Y (some u) (r.color p S.n (g r.x / g r.y)))
    (hc : E.val.Compact) (hf : r.o.Margin E.val r.cx r.cy) (hw : r.A.Elastic p)
    (hp : SharpPays p r.A.coeff E.val P Q) (disk : DiskPays p r.A.coeff E.val P)
    (hd : unary r.x P + unary r.y Q ≤ a.cost) :
    a.Ready S := by
  cases isEmpty_or_nonempty u.ι
  · exact WAtom.ready_vacuous ha ⟨fun i => isEmptyElim i.2⟩
  let d := SBase.ordPin p r.x ⟨P,hp.first⟩ + SBase.ordPin p r.y ⟨Q,hp.second⟩
  obtain ⟨f,pil⟩ := S.pilot r (some u) (P := ⟨P,hp.first⟩) (Q := ⟨Q,hp.second⟩) hc hf hw hp disk
  have le : (STw.plainCut d).val ≤ STw.ofTT p a.cost := by
    unfold d
    refine le_trans ?_ ((STw.ofTT p).monotone' hd)
    change _ ≤ STw.ofTT p _
    rw [map_add, map_add, STw.ofTT_unary, STw.ofTT_unary]
    exact le_rfl
  classical
  refine ⟨ha,(fun ps => if h : S.Restr (r.seam p E) ps then (f.onSlot h).relax le else 0),?_⟩
  constructor
  · intro ps qs h hl
    have ha' : S.Listens ps (.edge r.x r.y E) := by
      rcases hk with hk|hk <;> simpa only [hk,listens_rev] using hl
    obtain ⟨_,hr⟩ := ha'
    change S.Restr (r.seam p E) ps at hr
    rw [dite_eq_left hr,dite_eq_left (hr.trans h),Sat.descend_relax,Crew.descend_onSlot hr h]
  · intro z g hg
    have hz : z.Fits (.edge r.x r.y E) := by
      rcases hk with hk|hk <;> simpa only [hk,WZone.fits_rev] using hg.fits
    obtain ⟨D,hD,hL,hR⟩ := WZone.edge_refine hz
    have h : S.Restr (r.seam p D) (z.scuts p) := S.restr_zone hL
    have hr := (S.restr_seam r hD).trans h
    rw [dite_eq_left hr,hm,← Crew.onSlot_restrict hD h]
    refine Display.relax ((pil hD ?_).descend h) _
    intro t ht
    change r.color p S.n t.g = _
    let g' := fun x => if x = r.x then t.g else 1
    have ht' : g' r.x / g' r.y = t.g := by simp [g',Ne.symm r.ne]
    have hl : (WZone.edge r.x r.y D).Labels g' := ⟨t.t,by rw [ht']; exact ht⟩
    have e := hg.eq g' (hl.mono hR)
    rw [hm,hm,ht'] at e
    obtain ⟨k⟩ := ‹Nonempty u.ι›
    ext i j
    simpa using congrFun (congrFun e (i,k)) (j,k)

lemma robust_jump (w : WW Unit) (hne : i ≠ j) (hc : E.val.Compact)
    (hf : Forward E.val ci cj) (hw : w.Elastic p) (hp : SharpPays p w.coeff E.val P Q)
    {x y : Wrd I} (hx : x = w.focus j cj) (hy : y = w.focus i ci)
    {a : WAtom x y} (ha : a.WFAt p)
    (hk : a.key = .edge i j E) (hm : ∀ g, a.mat p g ≍ w.coeff.act p g)
    (hd : unary i P + unary j Q ≤ a.cost) :
    a.Robust S := by
  subst x y
  refine WAtom.robust_of_right ha fun u => ?_
  have test (g : I → GQ) : (a.right u).testMat p S.n ((a.right u).key.label g) =
      WW.rightMat _ _ (some u) (((w.coeff.matRep p).clip S.n).act (g i / g j)) := by
    rw [WAtom.testMat_right, WAtom.testMat, eq_of_heq (hm _), WAtom.right_key, hk]
    rfl
  rcases hp.disk with h|h
  · refine S.ready_passage ⟨w,i,j,hne,.toX,ci,cj⟩ u (ha.right u)
      (Or.inl hk) ?_ hc hf hw hp h hd
    intro g
    exact test g
  · refine S.ready_passage ⟨w,j,i,hne.symm,.toY,cj,ci⟩ u (ha.right u)
      (Or.inr (by simp [hk])) ?_ (rev_compact hc) ?_ hw hp.transpose h
      ((add_comm ..).le.trans hd)
    · intro g
      simp only [Crossing.color,Disk.Dir.dest_toY, inv_div]
      exact test g
    · change Forward E.val.transpose.transpose ci cj
      simpa

end Sense
end

lemma WAtom.sharp_availAt (w : WW Unit)
    (hne : i ≠ j) (hc : E.val.Compact)
    (hf : Forward E.val ci cj) (hw : w.Elastic p) (hp : SharpPays p w.coeff E.val P Q)
    {a : WAtom (w.focus j cj) (w.focus i ci)} (ha : a.WFAt p)
    (hk : a.key = .edge i j E) (hm : ∀ g, a.mat p g = w.coeff.act p g)
    (hd : unary i P + unary j Q ≤ a.cost) :
    a.op.AvailAt p where
  wfAt := ha
  all S σ hs := by
    let e := Function.Embedding.mk σ hs
    refine S.robust_jump w (hs.ne hne) hc hf hw hp
      (WW.reaxis_focus ..) (WW.reaxis_focus ..) (ha.reaxis hs)
      (by simp [hk]) (fun g => heq_of_eq (hm g)) ?_
    change unary (e i) P + unary (e j) Q ≤ (a.reaxis e).cost
    rw [WAtom.cost_reaxis]
    simpa using extend_mono e hd

lemma WOp.Impl.tran_avail (h : i ≠ j) (hf : Forward E.val ci cj) (hp : Pays A E.val w Q) :
    (WAtom.tran A i j ci cj E w Q).op.Avail := by
  intro p
  have hs : SharpPays p A.obj E.val (if w then Q else 0) (if w then 0 else Q) := by
    cases w
    · simpa using (hp.transpose.tip p).transpose
    · exact hp.tip p
  refine WAtom.sharp_availAt (.atom (.plus A) ()) h (hp.compact E.2) hf
    ⟨A.height, A.height_spec.localRep p⟩ hs (WAtom.wfAt_tran p h hp) rfl (fun _ => rfl) ?_
  cases w <;> simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
