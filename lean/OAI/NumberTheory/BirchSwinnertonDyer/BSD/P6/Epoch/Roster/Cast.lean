module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Spell

/-!
# Casting soft spells

Obtain a spell when corresponding masks are paid.
In particular when the depth gap buys the archimedean fee.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}


variable {z : (hs.wx b.u).T} {f : X.Op Y p z}


lemma send_inc (g : X.Gate d t) (g' : X.Gate d' t')
    {m m' : Finset Bool} (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : X.hat d t m ≤ X.hat d' t' m') :
    (X.softBadge p.rail g hm).send (X.softBadge p.rail g' hm')
      ((Γ (X.scrim p.rail)).map (homOfLE l)) = X.softInc p g g' hm hm' l :=
  X.softBadge_inc p.rail g g' hm hm' l


lemma Spell.exists_of (f : X.Op Y p z) (g : X.Gate d t) (g' : Y.Gate d' t')
    (pay : ∀ m, X.hat d t m + z ≤ Y.hat d' t' m) :
    ∃ a, Spell p g g' f a := by
  let M (m : Finset Bool) (hm : m.Nonempty) :=
    (X.softBadge p.rail g hm).send (Y.softBadge p.rail g' hm)
      (f.Γ.app _ _ (pay m))
  let hi := M Finset.univ Finset.univ_nonempty
  have sq (m : Finset Bool) (hm : m.Nonempty) :
      X.softInc p g g hm Finset.univ_nonempty (X.hat_mono le_rfl le_rfl (Finset.subset_univ _)) ≫
        hi = M m hm ≫
        Y.softInc p g' g' hm Finset.univ_nonempty (Y.hat_mono le_rfl le_rfl (Finset.subset_univ _)) := by
    unfold hi M
    rw [← send_inc, ← send_inc, ← RepBy.send_comp, ← RepBy.send_comp, Sat.pre, Sat.post]
  refine ⟨_,pay _,(X.softTwine p g).desc_eq (hi ≫ Y.softPin p g') ?_ ?_⟩
  all_goals rw [← Category.assoc, sq, Category.assoc]

  · rw [(Y.softTwine p g').left, comp_zero]
  · rw [(Y.softTwine p g').right, comp_zero]


/-- A soft prefix arrow as witnessed at some gates. -/
def Charm (p : Spend b) {X Y : e.Roster hs b k} (f : X.Op Y p z)
    (a : X.hem p d ⟶ Y.hem p d') : Prop :=
  ∃ (t t' : Rise b.u) (g : X.Gate d t) (g' : Y.Gate d' t'), Spell p g g' f a

variable {g : X.Gate d t} {g' : Y.Gate d' t'} {a a' : X.hem p d ⟶ Y.hem p d'}

lemma Spell.charm (h : Spell p g g' f a) : Charm p f a := ⟨_,_,g,g',h⟩

lemma Charm.uniq (h : Charm p f a) (h' : Charm p f a') : a = a' :=
  let ⟨_,_,_,_,u⟩ := h; let ⟨_,_,_,_,v⟩ := h'
  u.uniq v

lemma Charm.spell (h : Charm p f a) (g : X.Gate d t) (g' : Y.Gate d' t')
    (pay : ∀ m, X.hat d t m + z ≤ Y.hat d' t' m) :
    Spell p g g' f a := by
  obtain ⟨a',ha'⟩ := Spell.exists_of f g g' pay
  rwa [h.uniq ha'.charm]


variable {q : Spend c}

lemma softPin_pull (g : X.Gate d t) (h : p.Change q r) :
    (h.pass.pull e.toContext s).map (X.softPin p g) =
      (X.pull h.budget).softPin q (g.pull h.budget) := rfl


section
variable (h : p.Change q r) {z'} {f' : (X.pull h.budget).Op (Y.pull h.budget) q z'}

lemma Spell.pull (w : Spell p g g' f a)
    (rel : (X.softTxn h.budget h.pass).Rel (Y.softTxn h.budget h.pass) f f') :
    Spell q (g.pull h.budget) (g'.pull h.budget) f' ((h.pass.pull e.toContext s).map a) := by
  have l := X.hat_pull h.budget d t Finset.univ
  have m := Y.hat_pull h.budget d' t' Finset.univ
  have paid := rel.fee w.paid
  unfold crown at paid
  rw [l,m] at paid
  refine ⟨paid, ?_⟩
  have u := rel.repMap_square (X.softBadge p.rail g Finset.univ_nonempty)
    (Y.softBadge p.rail g' Finset.univ_nonempty)
    ((X.pull h.budget).softBadge q.rail (g.pull h.budget) Finset.univ_nonempty)
    ((Y.pull h.budget).softBadge q.rail (g'.pull h.budget) Finset.univ_nonempty)
    w.paid paid l.le m.le
  rw [X.softBadge_pull,Y.softBadge_pull] at u
  have v := ((Category.comp_id _).symm.trans u).trans (Category.id_comp _)
  let F := h.pass.pull e.toContext s
  refine (F.map_comp (X.softPin p g) a).symm.trans ?_
  rw [w.square, Functor.map_comp]
  exact congrArg (fun k => k ≫ F.map (Y.softPin p g')) v


lemma Charm.pull (w : Charm p f a)
    (rel : (X.softTxn h.budget h.pass).Rel (Y.softTxn h.budget h.pass) f f') :
    Charm q (d := d.pull r h.budget.param) (d' := d'.pull r h.budget.param)
      f' ((h.pass.pull e.toContext s).map a) :=
  let ⟨_,_,_,_,u⟩ := w
  (u.pull h rel).charm

end


/-- Physical depth fee. -/
def room (X : e.Roster hs b k) (d d' : Rise b.u) : (hs.wx b.u).Depth :=
  ⟨fun i => X.scale i * ((d i : ℝ) - d' i),
    (X.scale_bound.mul (d.bound.sub d'.bound)).mono (hs.wx b.u).b.v_lin⟩

lemma room_val (X : e.Roster hs b k) (d d' i) :
    X.room d d' i = X.scale i * ((d i : ℝ) - d' i) := rfl

lemma room_nonneg : 0 ≤ X.room d d' ↔ d' ≤ d := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · simpa [room_val,(X.scale_pos i), mul_nonneg_iff_of_pos_left] using
      (show (0:ℝ) ≤ X.room d d' i from h i)
  · exact mul_nonneg (X.scale_pos i).le (sub_nonneg.mpr (Nat.cast_le.mpr (h i)))

lemma room_mono {d₀ d₁ : Rise b.u} (h : d ≤ d₀) (h' : d₁ ≤ d') :
    X.room d d' ≤ X.room d₀ d₁ := fun i => mul_le_mul_of_nonneg_left
  (sub_le_sub (Nat.cast_le.mpr (h i)) (Nat.cast_le.mpr (h' i))) (X.scale_pos i).le

lemma room_add (X : e.Roster hs b k) (d d' d'' : Rise b.u) :
    X.room d d' + X.room d' d'' = X.room d d'' := by
  refine Ctrl.ext (funext fun i => ?_)
  change X.room _ _ i + X.room _ _ i = X.room _ _ i
  simp [room_val, ← mul_add]



abbrev arch (X : e.Roster hs b k) (w : (hs.wx b.u).Depth) : (hs.wx b.u).T :=
  (hs.wx b.u).pole X.rx ((Places.const _ e.station.z).single w)

lemma arch_mono {w w' : (hs.wx b.u).Depth} (h : w ≤ w') : X.arch w ≤ X.arch w' :=
  (WX.pole_le ..).mpr ((Places.single_le_single ..).mpr h)

lemma arch_zero (X : e.Roster hs b k) : X.arch 0 = 0 := by simp [arch]

lemma arch_add (X : e.Roster hs b k) (w w') : X.arch (w+w') = X.arch w + X.arch w' := by
  simp [arch]


lemma room_paid (hr : X.root = Y.root) (hd : d' ≤ d) (hz : z ≤ X.arch (X.room d d'))
    (ht : t ≤ t') (m) :
    X.hat d t m + z ≤ Y.hat d' t' m :=
  (add_le_add_right hz _).trans <|
    (X.hat_arch hd ht le_rfl (fun _ => le_rfl)).trans (X.hat_same hr _ _ _).le

lemma Charm.exists_room (f : X.Op Y p z) (hx : X.head ≤ d) (hy : Y.head ≤ d')
    (hr : X.root = Y.root) (hd : d' ≤ d) (hz : z ≤ X.arch (X.room d d')) :
    ∃ a : X.hem p d ⟶ Y.hem p d', Charm p f a :=
  let ⟨a,u⟩ := Spell.exists_of f (X.gate hx le_sup_left) (Y.gate hy le_sup_right)
    (room_paid hr hd hz le_rfl)
  ⟨a,u.charm⟩


lemma room_more (X : e.Roster hs b k) (d : Rise b.u) (w : (hs.wx b.u).Depth) :
    ∃ d', d ≤ d' ∧ w ≤ X.room d' d := by
  have hx : ExpLin b.u (fun i => (X.scale i)⁻¹) := X.good.geo.inv_scale
  obtain ⟨m,hm⟩ := Rise.exists_bound (d.bound.add (hx.mul
    (ExpLin.mono w.controlled (Budget.basic_lin _))))
  refine ⟨d ⊔ m,le_sup_left,fun i => (inv_mul_le_iff₀ (X.scale_pos i)).mp ?_⟩
  exact le_sub_iff_add_le'.mpr ((hm i).trans (Nat.cast_le.mpr (le_max_right ..)))


lemma Charm.raise {w} (h : Charm p f a) (l : z ≤ w)
    (hr : X.root = Y.root) (hd : d' ≤ d) (hz : w ≤ X.arch (X.room d d')) :
    Charm p (f.relax l) a := by
  obtain ⟨_,_,g,g',_⟩ := id h
  obtain ⟨b,hb⟩ := Charm.exists_room (f.relax l) g.deep g'.deep hr hd hz
  have ⟨_,_,_,_,s⟩ := hb
  rwa [h.uniq s.of_relax.charm]

lemma Charm.of_relax {w} {l : z ≤ w} (h : Charm p (f.relax l) a) :
    Charm p f a :=
  let ⟨_,_,_,_,u⟩ := h; u.of_relax.charm



lemma Charm.pre {d₀} (h : Charm p f a)
    (hr : X.root = Y.root) (hd : d' ≤ d) (hz : z ≤ X.arch (X.room d d'))
    (l : d ≤ d₀) : Charm p (d := d₀) f ((p.atZone e s).π X.y d₀ d ≫ a) := by
  obtain ⟨t,t',g,g',_⟩ := id h
  have G := X.gate (g.deep.trans l) (le_sup_left (b := t))
  exact ((h.spell (g.rise le_sup_right) (g'.rise le_sup_left)
    (room_paid hr hd hz le_sup_right)).pre G l le_rfl).charm

lemma Charm.post {d₁} (h : Charm p f a) (l : d₁ ≤ d') (hd : Y.head ≤ d₁) :
    Charm p (d' := d₁) f (a ≫ (p.atZone e s).π Y.y d' d₁) :=
  let ⟨_,_,_,_,u⟩ := h
  (u.post (Y.gate hd le_sup_left) l le_sup_right).charm


end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
