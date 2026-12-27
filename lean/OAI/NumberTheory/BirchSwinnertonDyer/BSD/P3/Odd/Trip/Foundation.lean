module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Both
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# Basic foundations for trip frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {I C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {X : Sh I T C} {p q g : Cut T} {d d' c c' : T}

/-- Guard division -/
structure Division (X : Sh I T C) (d c : T) : Prop where
  nonneg : 0 ≤ d
  slides : Sat.Slides X (c-d) ⟨d,nonneg⟩

namespace Division

omit [Abelian C] in
lemma self (h : 0 ≤ d) : Division X d d :=
  ⟨h, .nonneg _ (sub_nonneg.mpr le_rfl) _⟩

omit [Abelian C] in
lemma add (h : Division X d c) (h' : Division X d' c') :
    Division X (d+d') (c+c') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  rw [add_sub_add_comm]
  exact h.slides.add h'.slides

lemma of_unit (h : ∀ t, IsIso (inc X p t)) :
    Division X p 0 := by
  have hreg : Reg X p := fun t => by have := h t; infer_instance
  have hk : Killed (QSlot X [p]) 0 := by
    intro t
    let s := t - (0 : Cut T)
    have hs : (π X [p]).app s = 0 :=
      (cancel_epi (inc X p s)).mp ((π_kills X [p] s p (by simp)).trans (comp_zero).symm)
    rw [← cancel_epi ((π X [p]).app s), hs, zero_comp, zero_comp]
  exact ⟨p.2,.of_killed hreg hk⟩

end Division

/-- Contacts with a guard. -/
structure Hinged (X : Sh I T C) (p q g : Cut T) : Prop where
  regular : Regular X [p,q]
  kill : Killed (QSlot X [p,q]) g

namespace Hinged

lemma symm (h : Hinged X p q g) : Hinged X q p g :=
  ⟨h.regular.subperm (List.Perm.swap ..).subperm, h.kill.of_iso (perm X (.swap ..))⟩

lemma division (h : Hinged X p q g) : Division (QSlot X [q]) p g :=
  ⟨p.2, .of_killed h.regular.head h.kill⟩

end Hinged

variable [Finite I] [LinearOrder I]

lemma berth (r : Reg X p) (h : ((RΓ X).obj (d-p)).Acyclic) :
    Berth X [p] d :=
  r.iso_sections ((Γzero ..).isZero_iff.mp (h 0).isZero_homology) (h 1).isZero_homology

lemma mono_to_contact (r : Regular X [p,q])
    (h : ((RΓ X).obj (d-q)).Acyclic)
    (k : ((RΓ X).obj (d-q-p)).Acyclic) :
    Mono ((Γmap (res _ _ _ (restrict_head X p q))).app d) := by
  have r' : Regular X [q,p] := r.subperm (List.Perm.swap ..).subperm
  have := berth (regular_singleton.mp r'.tail) k
  have hz : IsZero ((Γ (QSlot X [p])).obj (d-q)) :=
    IsZero.of_epi ((Γmap (π X [p])).app (d-q))
      ((Γzero ..).isZero_iff.mp (h 0).isZero_homology)
  have m := r'.head.mono_sections hz
  have rs : Restr X [p,q] [q,p] := fun _ i => killed X ((List.Perm.swap ..).mem_iff.mp i)
  have e : res _ _ _ (restrict_head X p q) ≫ res _ _ _ rs = π (QSlot X [p]) [q] := by
    rw [← cancel_epi (π X [p]), π_res_assoc, π_res]
    change _ = _ ≫ 𝟙 _ ≫ _
    rw [Category.id_comp]
    rfl
  refine @mono_of_mono _ _ _ _ _ _ ((Γmap (res _ _ _ rs)).app d) ?_
  rw [← NatTrans.comp_app, ← Γmap_comp,e]
  exact m

section

variable {P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

structure Silent (i : Bool) (d : Twist Bool P S) : Prop where
  width : d.width i = (0 : W)
  null : d.seam false true ∈ nulls S

namespace Silent

variable {i : Bool} {d : Twist Bool P S}

lemma add_unary (h : Silent (!i) d) (q : P) : Silent (!i) (d + .unary i q) where
  width := by simp [h.width]
  null := by simpa using h.null

lemma sub_unary (h : Silent (!i) d) (q : P) : Silent (!i) (d - .unary i q) where
  width := by simp [h.width]
  null := by simpa using h.null

variable [IsOrderedAddMonoid P] [Apart P] [IsOrderedAddMonoid S] [Apart S]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] [PoleSite P] [SeamSite S]
variable {lo hi : Bool → W} {G : Rules (Twist Bool P S)} {R : ChDiagram (Twist Bool P S) C}

lemma acyclic (h : Silent i d) (frame : IsFrame lo hi G R)
    (l : lo i = 0) (r : hi i = 0) :
    (R.obj d).Acyclic := by
  have : Nonempty (Atlas P) := PoleSite.atlas_exists
  refine frame.toInertia.critical frame.cr (U := {i}) (V := ∅) (by simp)
    (by simp) (by simp [l,h.width]) (by simp [r,h.width]) ?_
  rintro j _ k _
  have n := h.null
  have n' := d.seam.symm false true ▸ rev_mem_nulls_iff.mpr n
  cases j <;> cases k <;> simp [n,n']

end Silent

end

/-! ## Some calculations with bills -/

open P4
variable {i j : Bool}

namespace Bill

def paddedDen (f : Bill i j) (p : Halt i) : Grade := f.den + p.extra

def totalPole (f : Bill i j) (q : Halt j) : Pole := f.feePole + q.pad.pole

def paddedCharge (f : Bill i j) (q : Halt j) : Grade := f.charge + q.extra

lemma paddedCharge_eq (f : Bill i j) (q : Halt j) :
    f.paddedCharge q = Twist.unary j (f.totalPole q) :=
  (Twist.unary_add ..).symm

lemma flip_of_ne (e : i ≠ j) : i = (!j) := by cases i <;> cases j <;> simp_all

lemma paddedDen_switch (f : Bill i j) (p : Halt i) (e : i ≠ j) :
    f.paddedDen p = Twist.unary (!j) (f.pin+p.pad.pole) := by
  rw [paddedDen, den,_root_.ite_eq_right e,Twist.unary_add]
  cases flip_of_ne e; rfl

variable {f : Bill i j} {p : Halt i} {q : Halt j} {T : Primary}

namespace Good

lemma silent (h : f.Good T p q) : Silent (!j) (q.d - f.stamp) :=
  ⟨h.critical,h.null⟩

lemma silent_padded (h : f.Good T p q) :
    Silent (!j) (q.padded - f.stamp) := by
  rw [Halt.padded, add_sub_right_comm]
  exact h.silent.add_unary _

lemma same_extra (h : f.Good T p q) (e : i = j) :
    p.extra = q.extra := by
  cases e
  simp only [Halt.extra,(h.straight rfl).pad]

lemma paddedDen (h : f.Good T p q) (hp : p.Good) : 0 ≤ f.paddedDen p :=
  add_nonneg h.den hp.extra

lemma totalPole (h : f.Good T p q) (hq : q.Good) : 0 ≤ f.totalPole q :=
  add_nonneg h.feePole hq.pad_nn

lemma longPole (h : f.Good T p q) (hq : q.Good) : 0 ≤ f.longPole q :=
  add_nonneg hq.guardPole h.lossPole

lemma long_le (h : f.Good T p q) (e : i = j) :
    f.longPole q ≤ p.guardPole := by
  rw [Bill.longPole, Halt.guardPole, Bill.lossPole, ← add_smul]
  exact smul_le_smul_of_nonneg_right (h.straight e).time Pole.H_nonneg

end Good

lemma le_tally (f : Bill i j) (hp : p.Good) (hq : q.Good) :
    f.report q ≤ f.tally p q :=
  add_le_add hq.le (le_add_of_nonneg_right hp.extra)

namespace Cheap
variable {I : Type} {v : I → ℝ} {f : I → Bill i j}
  {p : I → Halt i} {q : I → Halt j}

lemma paddedDen (h : Cheap v f) (hp : Halt.Cheap v p) :
    Calm v (fun n => (f n).paddedDen (p n)) :=
  h.den.add hp.extra

lemma charge (h : Cheap v f) : Calm v (fun n => (f n).charge) :=
  .unary _ h.feePole

lemma paddedCharge (h : Cheap v f) (hq : Halt.Cheap v q) :
    Calm v (fun n => (f n).paddedCharge (q n)) :=
  h.charge.add hq.extra

end Cheap
end Bill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
