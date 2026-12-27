module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Loose.Touch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardContact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sufficient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Common SharedCat Filter

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x y : W.I} {c d : ℝ}

theorem WX.Invoice.nonemptyImpl (hx : W.Tagged ps x c) (hy : W.Tagged ps y d)
    (n : x ≠ y) (V : Primary) : Nonempty (W.Invoice ps V x y c d) := by
  obtain ⟨a,ac,m,i⟩ := hx.marked
  obtain ⟨b,bd,k,j⟩ := hy.marked
  obtain ⟨E,h,t⟩ := Leg.exists_thick b d a c k m
  obtain ⟨z,l,f⟩ := exists_forward h d c
  obtain ⟨P,p⟩ := exists_pays V h true
  exact ⟨⟨hx,hy,n,E,h,P,p,z,l,f,a,b,ac,bd,m,k,i,j,t⟩⟩


theorem Leg.priced_const {α : Type} {b : Log.Budget α} (l : b.Light) (p : Pole) (a : Leg) :
    Priced (Ctrl.const b.u p) (ClosedLeg.const l a) := by
  let r (_ : α) : Unit := ()
  let d : Log.Budget Unit := ⟨0,0⟩
  have h : d.Bounded := d.bounded_finite
  have le : (d.comp r).LinLe b := (h.comp r).linLe l
  exact (priced_bounded h (Ctrl.const _ p) (ClosedLeg.const h.light a)).reindex r le

namespace WX

open LegTwist _root_.CategoryTheory CategoryTheory QSlot

variable {V : Primary}
variable {a : ℝ} (l : W.b.Light)

abbrev many (n : ℕ) (ac : a ≤ c) : Cut W.L :=
  ⟨ClosedLeg.const l (n • Leg.band a c),
    map_nonneg _ (nsmul_nonneg (Leg.band_nonneg.mpr ac) _)⟩

lemma leg_many (n : ℕ) (ac : a ≤ c) :
    legCut x (many l n ac) = n • W.bandCut l x ac := by
  apply Subtype.ext
  change oneLeg x (ClosedLeg.const l (n • _)) = n • _
  rw [map_nsmul,map_nsmul]; rfl


lemma res_dom {w} {g : Glass C.R} {qs : List (Cut W.T)}
    (h : ∀ q ∈ qs, ∃ p ∈ ps, p ≤ q) :
    Restr (W.XG g w) qs ps := by
  intro q hq
  obtain ⟨p,hp,pq⟩ := h _ hq
  exact (QSlot.killed _ hp).mono pq

namespace Invoice
variable (j : W.Invoice ps V x y c d)

theorem cuts_eq : j.cuts = [edgeCut y x j.seam] := rfl

theorem restricts : W.station.Restr j.cuts ps ∧ j.Bound := by
  obtain ⟨a,b,ac,bd,m,n,u,v,t⟩ := j.binds
  let r := many j.fromTag.light m ac
  let l := many j.fromTag.light n bd
  have dom : ∀ q ∈ ([legCut y l,legCut x r] : List (Cut W.T)), ∃ p ∈ ps, p ≤ q := by
    simp only [l,r,leg_many,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl)
    exacts [v,u]
  constructor
  · rw [j.cuts_eq]
    exact (W.restr_thick j.distinct.symm j.seam l r
      (fun _ => ⟨_,_,_,_,_,_,bd,ac,rfl,rfl,t⟩)).trans (W.station.restr_of_le dom)
  · intro w hw
    rw [j.cuts_eq]
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact (W.loose_rat.thick hw j.distinct.symm j.seam l r
      (fun _ => ⟨_,_,_,_,_,_,bd,ac,rfl,rfl,t⟩)).res (res_dom dom)

end Invoice

section
variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* D] [Abelian D] {F : T ⥤ D} {ps qs : List (Cut T)}

lemma invertible_price (q : Cut T) (h : IsIso (increase (QSlot F ps) q)) (r : Restr F ps qs) :
    ((Sat.id (QSlot F qs)).relax q.prop).IsInvertible := by
  rw [← Sat.id_qslot, ← Sat.relax_qslot]
  refine Sat.IsInvertible.res ?_ r r
  rw [Sat.relax_qslot,Sat.id_qslot,Sat.IsInvertible.iff_asNat']
  exact h

end

abbrev constPin (W : WX C) (p : Cut Pole) : Cut W.P :=
  ⟨Ctrl.const _ p.val,fun _ => p.prop⟩

theorem fee_inv {w} (hw : W.Valid w) {ac : a ≤ c} {n : ℕ} {l : W.b.Light}
    (r : Restr (W.XG (.rat _) w) [n • W.bandCut l x ac] ps)
    (p : Cut Pole) (hp : p.val.IsPin) :
    ((Sat.id (W.stage (.rat _) ps w)).relax (pinCut x (W.constPin p)).prop).IsInvertible := by
  have h := W.unpinned_rat (many l n ac) (W.constPin p) (fun _ => hp) (Leg.priced_const l _ _)
  rw [← leg_many] at r
  exact invertible_price _ (h.pin W.loose_rat hw x) r

lemma Tagged.fee_inv (h : W.Tagged ps x c) {w} (hw : W.Valid w) (p : Cut Pole) (hp : p.val.IsPin) :
    ((Sat.id (W.stage (.rat _) ps w)).relax (pinCut x (W.constPin p)).prop).IsInvertible := by
  obtain ⟨a,ac,n,u⟩ := h.marked
  exact WX.fee_inv (n := n) (ac := ac) (l := h.light) hw
    (res_dom (by simpa only [List.mem_singleton,forall_eq] using u)) p hp

theorem Invoice.invertible_feeImpl (j : W.Invoice ps V x y c d)
    {w} (hw : W.Valid w) :
    ((Sat.id (W.stage (.rat _) ps w)).relax j.nonneg).IsInvertible :=
  j.toTag.fee_inv hw ⟨_,j.pays.nonneg⟩ j.pays.pin


lemma Tagged.fee_next (h : W.Tagged ps x c) {w} (hw : W.Valid w) (cd : c ≤ d) (m : ℕ) :
    ((Sat.id (W.stage (.rat _) ps w)).relax (m • W.bandCut h.light x cd).prop).IsInvertible := by
  obtain ⟨a,ac,n,u⟩ := h.marked
  have r : Restr (W.XG (.rat _) w) [legCut x (many h.light n ac)] ps := by
    rw [leg_many]
    exact res_dom (by simpa only [List.mem_singleton,forall_eq])
  apply invertible_price _ _ r
  rw [← leg_many]
  apply W.sep_rat h.light hw
  intro i t
  change (n • Leg.band a c) t = 0 ∨ (m • Leg.band c d) t = 0
  rw [Leg.nsmul_apply,Leg.nsmul_apply,Leg.band_apply_of_le ac,Leg.band_apply_of_le cd]
  split
  · right; rw [ite_eq_right (by grind)]; simp
  · simp


lemma Tray.inverted_castSat (x y : W.Tray) (p : Glass C.R) (k : p.Over) {q r : W.T}
    {f : Sat (x.slotG p) (y.slotG p) q} {g : Sat (y.slotG p) (x.slotG p) r}
    (h : f.InvertedBy g) : (x.castSat y p k f).InvertedBy (y.castSat x p k g) := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · rw [← Tray.castSat_comp,h.left, Tray.castSat_relax, Tray.castSat_id]
  · rw [← Tray.castSat_comp,h.right, Tray.castSat_relax, Tray.castSat_id]

namespace Rear
variable (r : W.Rear)

lemma works {k : Gate W.b W.I} {u v : W.α → Wrd W.I} {q : W.T}
    {f : ∀ i, WOp (u i) (v i)} (h : W.station.Works k q f) :
    W.station.Works k q (fun i => (f i).onRight (r.bg i)) := by
  obtain ⟨_ | _,w⟩ := r
  exacts [h,h.right w]

variable (V) (x)

abbrev ascend (c d : ℝ) (i : W.α) :=
  (WOp.cutoff (.plus V) x c d).onRight (r.bg i)

lemma ascend_works (l : W.b.Light) (cd : c ≤ d) :
    W.station.Works .glob 0 (r.ascend x V c d) :=
  r.works (Station.Ports.cutoff (.plus V) x (fun _ => c) (fun _ => d)
    (fun _ => cd) (W.voice_ok V x c l) (W.voice_ok V x d l))

abbrev roll (c d : ℝ) (i : W.α) :=
  (WOp.rollFee (.plus V) x c d V.height).onRight (r.bg i)

lemma roll_works (l : W.b.Light) (cd : c ≤ d) :
    W.station.Works .glob (V.height • W.bandCut l x cd).val (r.roll x V c d) :=
  r.works (W.works_height l (.plus V) x
    (Bound.Lin.const _ c) (Bound.Lin.const _ d) (Or.inl fun _ => cd))

lemma inverted (l : W.b.Light) (cd : c ≤ d) {k : Gate W.b W.I} (wf : k.WF) (p : Glass C.R) :
    (W.evalG p (k.cuts W.dial) 0 (r.ascend x V c d)).InvertedBy
      (W.evalG p (k.cuts W.dial) (V.height • W.bandCut l x cd).val (r.roll x V c d)) := by
  refine (W.shelf _ (r.voice V x c)).inverted_castSat (W.shelf _ (r.voice V x d)) (.clear _) p ?_
  refine ((r.ascend_works x V l cd).of_glob wf).invertedBy
    ((r.roll_works x V l cd).of_glob wf)
    (by rw [zero_add]; exact (V.height • W.bandCut l x cd).prop) ?_ ?_
  all_goals
    intro i q g _
    unfold roll ascend
    rw [WOp.mat_onRight, WOp.mat_onRight, WOp.mat_rollFee, WOp.mat_cutoff]
    cases r.bg i <;> simp


end Rear

section
variable {T D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* D] [Abelian D] {F G : T ⥤ D} {ps qs : List (Cut T)}

private lemma pay {d : Cut T}
    {f : Sat (QSlot F ps) (QSlot G ps) 0} {g : Sat (QSlot G ps) (QSlot F ps) d.val}
    (h : f.InvertedBy g) (s : Restr F ps qs) (t : Restr G ps qs)
    (a : ((Sat.id (QSlot F qs)).relax d.prop).IsInvertible)
    (b : ((Sat.id (QSlot G qs)).relax d.prop).IsInvertible)
    {e} (he : 0 ≤ e) (b' : ((Sat.id (QSlot G qs)).relax he).IsInvertible) :
    ((f.relax he).descend s t).IsInvertible := by
  have i : (f.descend s t).InvertedBy (g.descend t s) := by
    refine ⟨h.nonneg, ?_, ?_⟩
    · rw [← Sat.descend_comp, h.left, Sat.descend_relax, Sat.descend_id]
    · rw [← Sat.descend_comp, h.right, Sat.descend_relax, Sat.descend_id]
  have q : i.cost = d := Subtype.ext (zero_add _)
  have u (x) : IsIso ((f.descend s t).app x x (by simp)) := by
    apply i.iso_app _ (by simp)
    · rw [q]
      intro x
      have : IsIso (inc (QSlot F qs) d x) := a.app (by simp) (by simp)
      infer_instance
    · rw [q]
      exact b.app (by simp) (by simp)
  rw [Sat.descend_relax]
  refine Sat.IsInvertible.of_app₀ fun x => ?_
  have v : IsIso ((QSlot G qs).map (homOfLE (le_add_of_nonneg_right he) : x ⟶ x+e)) :=
    b'.app₀ x
  rw [Sat.relax_app, ← Sat.post _ (add_zero x).le (homOfLE (le_add_of_nonneg_right he))]
  infer_instance

end

theorem Invoice.invertible_totalImpl (j : W.Invoice ps V x y c d) (r : W.Rear) (h : j.Bound) :
    (j.total r h).IsInvertible := by
  have w := r.voice_ok V y d j.toTag.light
  have w' := r.voice_ok V y j.top j.toTag.light
  exact pay (d := V.height • W.bandCut j.toTag.light y j.le_top)
    (r.inverted y V j.toTag.light j.le_top j.wf (.rat _))
    (h w) (h w') (j.toTag.fee_next w j.le_top _) (j.toTag.fee_next w' j.le_top _)
    j.nonneg (j.invertible_feeImpl w')

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
