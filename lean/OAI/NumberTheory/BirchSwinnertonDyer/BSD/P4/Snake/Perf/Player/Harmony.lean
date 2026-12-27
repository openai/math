module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Chamber

/-!
# Physical wire relations

Resolve triangle and disjoint-square equalities on a covered chamber.
Move the phases aside; matrix tests now compare the integral strike
parts, and the assumed phase law compares the rest. All of this can
involve paying extra pin denominators, and is cleanly expressed
modulo such payments. But on the chamber slot any such denominators
can ultimately be cancelled by regularity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

set_option maxHeartbeats 30000

namespace Perf.Player

variable {X : Perf C T v u} (D : X.Player o)
variable {σ τ τ' υ : State T (o.axes T)}
variable {f g : Edge ℝ} {F G : List (Edge ℝ)}
variable {c d k : (X.W o).T}

/-- Equality modulo pin denominators. -/
def Sync (a : Sat (D.stave σ F) (D.stave τ F) c) (b : Sat (D.stave σ F) (D.stave τ F) d) :
    Prop :=
  ∃ k, ∃ h : c ≤ k, ∃ l : d ≤ k, X.Clears o (k-c) ∧ X.Clears o (k-d) ∧
    a.relax h = b.relax l

namespace Sync
variable {D} {a : Sat (D.stave σ F) (D.stave τ F) c}
variable {b : Sat (D.stave σ F) (D.stave τ F) d}

@[symm] lemma symm (h : D.Sync a b) : D.Sync b a :=
  let ⟨_,_,_,l,r,q⟩ := h; ⟨_,_,_,r,l,q.symm⟩

lemma same (e : c = d) (q : a.relax e.le = b) : D.Sync a b := by
  subst d
  exact ⟨c,le_rfl,le_rfl,by rw [sub_self]; exact .zero,by rw [sub_self]; exact .zero,q⟩

@[refl] lemma refl (a) : D.Sync (σ := σ) (τ := τ) (F := F) (c := c) a a := same rfl rfl

lemma trans {t : Sat (D.stave σ F) (D.stave τ F) k} (h : D.Sync a b) (l : D.Sync b t) :
    D.Sync a t := by
  obtain ⟨x,h,p,left,right,r⟩ := h
  obtain ⟨y,q,l,left',right',s⟩ := l
  have u : x ≤ x + y - d := le_sub_iff_add_le.mpr (add_le_add_right q _)
  have v : y ≤ x + y - d := le_sub_iff_add_le'.mpr (add_le_add_left p _)
  refine ⟨_, h.trans u, l.trans v, ?_, ?_, ?_⟩
  · rw [sub_right_comm,add_sub_right_comm,add_sub_assoc]; exact left.add left'
  · rw [add_sub_right_comm,add_sub_assoc]; exact right.add right'
  · exact (congrArg (·.relax u) r).trans (congrArg (·.relax v) s)

lemma comp {m} {a' : Sat (D.stave τ F) (D.stave υ F) k}
    {b' : Sat (D.stave τ F) (D.stave υ F) m}
    (h : D.Sync a b) (l : D.Sync a' b') : D.Sync (a.comp a') (b.comp b') := by
  obtain ⟨x,h,p,left,right,r⟩ := h
  obtain ⟨y,l,q,left',right',s⟩ := l
  refine ⟨_, add_le_add h l, add_le_add p q, ?_, ?_, ?_⟩
  · rw [add_sub_add_comm]; exact left.add left'
  · rw [add_sub_add_comm]; exact right.add right'
  · rw [← Sat.relax_comp _ _ h l,r,s,Sat.relax_comp]

lemma assoc {χ} (a : Sat (D.stave σ F) (D.stave τ F) c)
    (b : Sat (D.stave τ F) (D.stave υ F) d) (t : Sat (D.stave υ F) (D.stave χ F) k) :
    D.Sync ((a.comp b).comp t) (a.comp (b.comp t)) :=
  same (add_assoc ..) (by rw [Sat.assoc]; rfl)

lemma add (h : 0 ≤ c) (l : 0 ≤ d) (p : X.Clears o c) (q : X.Clears o d)
    (eq : a.relax (le_add_of_nonneg_right l) = b.relax (le_add_of_nonneg_left h)) :
    D.Sync a b :=
  ⟨_,_,_, by simpa, by simpa, eq⟩

lemma agrees (s : D.Sync a b) (fr : Forest F) : a.Agrees b := by
  obtain ⟨k,h,l,left,_,q⟩ := s
  obtain ⟨p,reg,t⟩ := left.regular (D.floor τ) fr
  intro x y i j
  have z : x + k ≤ y + p :=
    (add_le_add_right (sub_le_iff_le_add'.mp t) x).trans (by
      rw [← add_assoc]; exact add_le_add_left i _)
  let f : y ⟶ (y+p) := homOfLE (le_add_of_nonneg_right p.2)
  have m : Mono ((D.stave τ F).map f) := reg.mono_map f le_rfl
  rw [← cancel_mono ((D.stave τ F).map f),Sat.post,Sat.post]
  exact congrArg (·.app _ _ z) q

end Sync

lemma sync_play (r : Run e σ τ) (h : T.scene.Covers F [e]) :
    D.Sync (D.playOn r h) (D.leadOn r h) := by
  obtain ⟨p,pins,q⟩ := Clears.step (X := X) (o := o) r.live
  have cp : X.Clears o p.val := ⟨p,pins,le_rfl⟩
  refine ⟨X.charge o r.live + p, q.trans (le_add_of_nonneg_left (X.charge_nonneg ..)),
    le_add_of_nonneg_right p.2, ?_, by simpa, ?_⟩
  · rw [sub_eq_add_neg]
    exact .add (.add (.charge _) cp) (.neg_step _)
  · exact Sat.ext fun x y i => D.playOn_agrees r h _ _ _
      ((add_le_add_right (le_add_of_nonneg_right p.2) x).trans i)

variable (H : X.Chamber o F)

lemma sync_prints {a : Sat (X.stave o σ F) (X.stave o τ F) c}
    {b : Sat (X.stave o σ F) (X.stave o τ F) d}
    (h : H.Prints a) (l : H.Prints b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (cc : X.Clears o c) (cd : X.Clears o d) :
    D.Sync (D.push a) (D.push b) := by
  apply Sync.add hc hd cc cd
  rw [push,push, ← WX.Paint.push_relax, ← WX.Paint.push_relax]
  exact congrArg D.push ((h.relax _).unique (l.relax _))

include H

lemma sync_central (l : Live (o.axes T) e) (h : T.scene.Covers F [e])
    (a : Sat (X.stave o σ F) (X.stave o τ F) c) :
    D.Sync ((D.phaseOn σ l h).comp (D.push a))
      ((D.push a).comp (D.phaseOn τ l h)) :=
  Sync.symm (.same (add_comm ..) (D.lawful.central H.lit H.forest l h
    (X.valid_word o σ) (X.valid_word o τ) a).symm)

lemma sync_swap (σ) (l : Live (o.axes T) e) (m : Live (o.axes T) f)
    (h : T.scene.Covers F [e]) (j : T.scene.Covers F [f]) :
    D.Sync ((D.phaseOn σ l h).comp (D.phaseOn σ m j))
      ((D.phaseOn σ m j).comp (D.phaseOn σ l h)) :=
  Sync.symm (.same (add_comm ..) (D.lawful.swap H.lit H.forest l m h j (X.valid_word o σ)).symm)

lemma sync_seq {z : ℝ} (σ) (l : Live (o.axes T) (x,y)) (m : Live (o.axes T) (y,z))
    (n : Live (o.axes T) (x,z)) (h j k) :
    D.Sync (F := F) ((D.phaseOn σ l h).comp (D.phaseOn σ m j)) (D.phaseOn σ n k) :=
  Sync.add (add_nonneg (X.fuel_nonneg ..) (X.fuel_nonneg ..)) (X.fuel_nonneg ..)
    (.add (.fuel _) (.fuel _)) (.fuel _)
    (D.lawful.tri H.lit H.forest l m n h j k (X.valid_word o σ))

lemma sync_turn (σ) (t : T.Turn e f g)
    (l : Live (o.axes T) e) (m : Live (o.axes T) f) (n : Live (o.axes T) g)
    (h j k) :
    D.Sync (F := F) ((D.phaseOn σ l h).comp (D.phaseOn σ m j)) (D.phaseOn σ n k) := by
  cases t with
  | horn | span => exact D.sync_seq H ..
  | horn' | span' => exact (D.sync_swap H ..).trans (D.sync_seq H ..)

/-- Move the phases behind the strikes. -/
lemma sync_postpone (l : Run e σ τ) (m : Run f τ υ) (h j) :
    D.Sync (F := F) ((D.playOn l h).comp (D.playOn m j))
      ((D.push ((X.strikeOn o l h).comp (X.strikeOn o m j))).comp
        ((D.phaseOn υ l.live h).comp (D.phaseOn υ m.live j))) := by
  rw [push,WX.Paint.push_comp]
  refine ((D.sync_play l h).comp (D.sync_play m j)).trans ?_
  refine (Sync.assoc ..).trans (Sync.trans (.comp (.refl _) ?_) (Sync.assoc ..).symm)
  exact (Sync.assoc ..).symm.trans
    (((D.sync_central H l.live h (X.strikeOn o m j)).comp (.refl _)).trans (Sync.assoc ..))

lemma sync_tri (t : T.Turn e f g)
    (b : Bend σ.arity τ.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (n : Run g σ υ)
    (i : H.Hears l.live) (j : H.Hears m.live) (k : H.Hears n.live) :
    D.Sync ((D.playOn l i.covers).comp (D.playOn m j.covers)) (D.playOn n k.covers) := by
  refine (D.sync_postpone H ..).trans (Sync.trans ?_ (D.sync_play ..).symm)
  exact (D.sync_prints H
    ((H.prints l i).comp (H.prints m j) b)
    (H.prints n k)
    (add_nonneg (X.price_nonneg ..) (X.price_nonneg ..))
    (X.price_nonneg ..)
    (.add (.price _) (.price _))
    (.price _)).comp
      (D.sync_turn H υ t l.live m.live n.live ..)

lemma sync_sq
    (b : Bend σ.arity τ.arity υ.arity)
    (b' : Bend σ.arity τ'.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (l' : Run f σ τ') (m' : Run e τ' υ)
    (i : H.Hears l.live) (j : H.Hears m.live) :
    D.Sync ((D.playOn l i.covers).comp (D.playOn m j.covers))
      ((D.playOn l' j.covers).comp (D.playOn m' i.covers)) := by
  refine (D.sync_postpone H ..).trans (Sync.trans ?_ (D.sync_postpone H ..).symm)
  exact (D.sync_prints H
    ((H.prints l i).comp (H.prints m j) b)
    ((H.prints l' j).comp (H.prints m' i) b')
    (add_nonneg (X.price_nonneg ..) (X.price_nonneg ..))
    (add_nonneg (X.price_nonneg ..) (X.price_nonneg ..))
    (.add (.price _) (.price _))
    (.add (.price _) (.price _))).comp
      (D.sync_swap H υ l.live m.live ..)

omit H

lemma descend_pair (l : Run e σ τ) (m : Run f τ υ)
    (i : T.scene.Covers G [e]) (j : T.scene.Covers G [f]) (r : T.scene.Covers F G) :
    ((D.playOn l i).comp (D.playOn m j)).descend (D.restr σ r) (D.restr υ r) =
      (D.playOn l (r.trans i)).comp (D.playOn m (r.trans j)) := by
  rw [Sat.descend_comp _ _ _ (D.restr τ r),D.descend_playOn _ _ r,D.descend_playOn _ _ r]

lemma tri_impl (t : T.Turn e f g)
    (b : Bend σ.arity τ.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (n : Run g σ υ)
    (he : T.scene.Covers F [e]) (hf : T.scene.Covers F [f]) (hg : T.scene.Covers F [g]) :
    ((D.playOn l he).comp (D.playOn m hf)).Agrees (D.playOn n hg) := by
  obtain ⟨_,r,H,i,j,k⟩ := X.hears_turn o t l.live m.live n.live he hf hg
  have u := ((D.sync_tri H t b l m n i j k).agrees H.forest).descend (D.restr σ r) (D.restr υ r)
  rw [D.descend_pair (r := r),D.descend_playOn _ _ r] at u; exact u

lemma sq_impl (p : Skew e f)
    (b : Bend σ.arity τ.arity υ.arity)
    (b' : Bend σ.arity τ'.arity υ.arity)
    (l : Run e σ τ) (m : Run f τ υ) (l' : Run f σ τ') (m' : Run e τ' υ)
    (he : T.scene.Covers F [e]) (hf : T.scene.Covers F [f]) :
    ((D.playOn l he).comp (D.playOn m hf)).Agrees
      ((D.playOn l' hf).comp (D.playOn m' he)) := by
  obtain ⟨H,i,j⟩ := X.hears_skew o l.live m.live p
  have u := ((D.sync_sq H b b' l m l' m' i j).agrees H.forest).descend
    (D.restr σ (he.cons hf)) (D.restr υ (he.cons hf))
  rw [D.descend_pair (r := he.cons hf),D.descend_pair (r := he.cons hf)] at u; exact u

end Perf.Player

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
