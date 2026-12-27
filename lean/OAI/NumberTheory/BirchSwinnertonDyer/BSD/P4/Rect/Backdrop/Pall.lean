module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Clout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Hoarfrost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Depth Wide P2 P3.Stars

variable {C : Context} {ι : Type} {u : ι → ℝ}

open Limits

/-- The two plates differ only on a single axis. -/
structure Shave (A B : Plate) (x : ℝ) : Prop where
  mem : x ∈ A.face
  le : A ≤ B
  face : A.face = B.face
  same : ∀ y ∈ A.face, y ≠ x → A.slab y = B.slab y

section

variable {A B Z : Plate} {x : ℝ}

lemma Shave.apart (h : Shave A B x) (k : A ≤ Z) (d : Disjoint B.set Z.set)
    (z : Z.Live) (b : B.Live) :
    (Z.slab x).hi ≤ (B.slab x).lo ∨ (B.slab x).hi ≤ (Z.slab x).lo := by
  by_contra! both
  obtain ⟨v,vz⟩ := Z.set_nonempty.mpr z
  have bx : x ∈ B.face := h.face ▸ h.mem
  have zx := k.1 h.mem
  let t := max (Z.slab x).lo (B.slab x).lo
  let w y := if y = x then t else v y
  refine Set.disjoint_left.mp d (show w ∈ B.set from ?_) ?_
  · intro y hy
    by_cases e : y = x
    · subst y
      simp only [w, _root_.ite_true]
      exact ⟨le_max_right .., max_lt both.2 (b _ bx)⟩
    have ay : y ∈ A.face := h.face.symm ▸ hy
    rw [← h.same y ay e]
    simp only [w, ite_eq_right e]
    exact Slab.set_anti (k.2 _ ay) (vz _ (k.1 ay))
  · intro y hy
    by_cases e : y = x
    · subst y
      simp only [w, _root_.ite_true]
      exact ⟨le_max_left .., max_lt (z _ zx) both.1⟩
    · simpa only [w, ite_eq_right e] using vz _ hy

lemma catkin (hx : x ∈ A.face) :
    Plate.single x (A.slab x) ≤ A := by
  simpa [Plate.le_def, Plate.single] using hx

variable (D : Backdrop C) (Y : Primary)

attribute [local instance_reducible] Plate.single

abbrev arc (hx : x ∈ A.face) : D.step Y (Aster.single x) (A.slab x) ⟶ D.cell Y A :=
  D.showCell Y (B:=.single x (A.slab x)) (thick_single ..) ≫ D.act Y (catkin hx)

@[reassoc] lemma arc_act (hx : x ∈ A.face) (k : A ≤ Z) :
    D.arc Y hx ≫ D.act Y k =
    D.turn Y (.self (Aster.single x) (k.2 _ hx)) ≫ D.arc Y (k.1 hx) := by
  unfold arc showCell act turn
  rw [go_go, go_go, go_go, go_go]


lemma inset_formula (h : Shave A B x) (hs : Here C (Aster.single (G:=Unit) x).face)
    (g : D.cell Y B ⟶ D.step Y (Aster.single x) (B.slab x))
    (hg : g ≫ D.arc Y (h.le.1 h.mem) = 𝟙 _) :
    g ≫ D.ballast Y hs (h.le.2 _ h.mem) ≫ D.arc Y h.mem =
    D.inset Y h.le h.face := by
  by_cases b : B.Live
  · apply D.eq_inset
    · rw [Category.assoc, Category.assoc, arc_act, ballast_turn_assoc, hg]
    · intro Z k _ d
      by_cases z : Z.Live
      · rw [Category.assoc, Category.assoc, arc_act,
          ballast_off_assoc _ _ _ _ (k.2 _ h.mem) (h.apart k d z b), zero_comp, comp_zero]
      · exact (D.cell_empty Y Z z).eq_of_tgt _ _
  · exact (D.cell_empty Y B b).eq_of_src _ _

lemma arc_sec (hx : x ∈ B.face) (g : D.cell Y B ⟶ D.cell Y (.single x (B.slab x)))
    (hg : g ≫ D.act Y (catkin hx) = 𝟙 _) :
    (g ≫ D.skim Y (gen_single x (B.slab x))) ≫ D.arc Y (A:=B) hx = 𝟙 _ := by
  unfold arc
  rw [Category.assoc, skim_show_assoc, hg]


@[reassoc] lemma inset_inset (b : B ≤ Z) (a : A ≤ B)
    (f : B.face = Z.face) (e : A.face = B.face) :
    D.inset Y b f ≫ D.inset Y a e = D.inset Y (a.trans b) (e.trans f) :=
  (D.sight_law Y).inset_inset ..

variable {D}

@[reassoc] lemma rise_act {E} (b : D ≤ E) (ab : A ≤ B) :
    rise b Y (.cell A) ≫ E.act Y ab = D.act Y ab ≫ rise b Y (.cell B) :=
  rise_go ..

lemma rise_inset {E} (b : D ≤ E) (ab : A ≤ B) (e : A.face = B.face) :
    rise b Y (.cell B) ≫ E.inset Y ab e =
    D.inset Y ab e ≫ rise b Y (.cell A) := by
  have on :
      (rise b Y (.cell B) ≫ E.inset Y ab e) ≫ E.act Y ab =
        (D.inset Y ab e ≫ rise b Y (.cell A)) ≫ E.act Y ab := by
    rw [Category.assoc, Category.assoc, rise_act, inset_act, inset_act_assoc,
      Category.comp_id]
  apply (E.sight_law Y).joint_boundary ab e on
  intro Z k _ d
  change _ ≫ E.act Y k = _ ≫ E.act Y k
  rw [Category.assoc, Category.assoc, rise_act, inset_act_off _ _ _ _ k d,
    inset_act_off_assoc _ _ _ _ k d, zero_comp, comp_zero]

end

namespace Frozen

variable {D : ι → Backdrop C} (d : Frozen u D) (Y : Primary)
variable {A B : ι → Plate} (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)

attribute [local instance_reducible] Plate.single

include d a b in
lemma shave_paid {x : ι → ℝ} (h : ∀ i, Shave (A i) (B i) (x i))
    (paid : ∀ i, (D i).PaidFresh Y.height (.single (x i) ((B i).slab (x i))) (B i)) :
    (hard C).GoodMap u (fun i ↦ (D i).inset Y (h i).le (h i).face) := by
  have ha i := (h i).mem
  have hb i := (h i).le.1 (ha i)
  have hx i := a.here i (ha i)
  have sa := Plate.Frozen.single u hx (a.slab ha)
  have sb := Plate.Frozen.single u hx (b.slab hb)
  obtain ⟨g,pg,hg⟩ := d.lift_act Y sb b (fun i ↦ catkin (hb i)) paid
  have m := (d.chill_single hx).ballast Y (a.slab ha) (b.slab hb) (fun i ↦ (h i).le.2 _ (ha i))
  refine ((pg.comp (d.skim Y sb x (fun _ ↦ gen_single ..))).comp
    (m.comp ((d.showCell Y sa x (fun _ ↦ thick_single ..)).comp
      (d.act Y sa a (fun i ↦ catkin (ha i)))))).congr fun i ↦ ?_
  exact (D i).inset_formula Y (h i) _ _ ((D i).arc_sec Y (hb i) (g i) (hg i))


include d a b in
lemma shave {x : ι → ℝ} (h : ∀ i, Shave (A i) (B i) (x i)) :
    (hard C).GoodMap u (fun i ↦ (D i).inset Y (h i).le (h i).face) := by
  obtain ⟨E,e,r,f,t⟩ := d.boost_paid b Y.height
  refine (((d.rise Y e b r f).comp (e.shave_paid Y a b h (fun i ↦ t _ _))).comp
    (d.rise_inv Y e a r (fun i ↦ (h i).face ▸ f i))).congr fun i ↦ ?_
  rw [rise_inset,Category.assoc,← riseIso_hom (r i) Y _ _,Iso.hom_inv_id,Category.comp_id]
  rw [Packet.cell_face,(h i).face]; exact f i

end Frozen

namespace Peel

variable (A B : Plate)

def stage (k : ℕ) : Plate where
  face := A.face
  nonempty := A.nonempty
  slab x := if h : x ∈ A.face then
      if (A.face.equivFin ⟨x,h⟩).val < k then A.slab x else B.slab x
    else A.slab x

variable {A B} (ab : A ≤ B)
include ab

lemma edge (j : Fin A.face.card) :
    Shave (stage A B (tgt j)) (stage A B (src j)) (A.face.equivFin.symm j) where
  mem := Subtype.property _
  face := rfl
  le := by
    refine ⟨le_rfl, fun x (hx : x ∈ A.face) ↦ ?_⟩
    change (stage A B (j.val+1)).slab x ≤ (stage A B j.val).slab x
    simp only [stage,dite_eq_left hx]
    split_ifs <;> first | exact le_rfl | exact ab.2 _ hx | omega
  same x (hx : x ∈ A.face) ne := by
    have : (A.face.equivFin ⟨x,hx⟩).val ≠ j.val := by
      intro h
      exact ne (by rw [← Fin.ext h, Equiv.symm_apply_apply])
    change (stage A B (j.val+1)).slab x = (stage A B j.val).slab x
    simp only [stage,dite_eq_left hx]
    split_ifs <;> first | rfl | omega

omit ab

lemma above (e : A.face = B.face) :
    Shave (stage A B 0) B A.nonempty.choose := by
  have s (x) (hx : x ∈ A.face) : (stage A B 0).slab x = B.slab x := by simp [stage,hx]
  exact ⟨A.nonempty.choose_spec,⟨e.le,fun x h ↦ (s x h).le⟩,e,fun x h _ ↦ s x h⟩

lemma below (A B) :
    Shave A (stage A B A.face.card) A.nonempty.choose := by
  have s (x) (_hx : x ∈ A.face) :
      A.slab x = (stage A B A.face.card).slab x := by simp [stage]
  exact ⟨A.nonempty.choose_spec,⟨le_rfl,fun x h ↦ (s x h).le⟩,rfl,fun x h _ ↦ s x h⟩

lemma frozen {A B : ι → Plate} (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (eq : ∀ i, (A i).face = (B i).face) (k : ι → ℕ) :
    Plate.Frozen C u (fun i ↦ stage (A i) (B i) (k i)) where
  card := a.card
  here := a.here
  range := by
    obtain ⟨_,f,h⟩ := a.range
    obtain ⟨_,g,t⟩ := b.range
    refine ⟨_,f.union g,fun i x (hx : x ∈ (A i).face) ↦ ?_⟩
    simp only [stage,dite_eq_left hx]
    split
    · exact Or.inl (h i x hx)
    · exact Or.inr (t i x (eq i ▸ hx))


lemma chain_formula (D : Backdrop C) (Y : Primary) (ab : A ≤ B)
    (eq : A.face = B.face)
    {n : ℕ} (P : Fin (n+1) → Plate)
    (up : P fstV ≤ B)
    (edges : ∀ j, P (tgt j) ≤ P (src j))
    (bot : A ≤ P lastV)
    (face : ∀ j, (P j).face = A.face) :
    D.inset Y up ((face _).trans eq) ≫
      chain (X := fun j ↦ D.cell Y (P j))
        (fun j ↦ D.inset Y (edges j) ((face _).trans (face _).symm)) ≫
      D.inset Y bot (face _).symm =
    D.inset Y ab eq := by
  induction n with
  | zero => rw [chain_nil, Category.id_comp]; exact D.inset_inset ..
  | succ n ih =>
    rw [chain_cons, Category.assoc, inset_inset_assoc]
    exact ih (fun j ↦ P (tgt j)) ((edges fstV).trans up) (fun j ↦ edges (tgt j)) bot
      (fun _ ↦ face _)

end Peel

open Peel

theorem Frozen.inset_impl {D : ι → Backdrop C} (d : Frozen u D) (Y : Primary)
    {A B : ι → Plate} (a : Plate.Frozen C u A) (b : Plate.Frozen C u B)
    (le : ∀ i, A i ≤ B i) (eq : ∀ i, (A i).face = (B i).face) :
    (hard C).GoodMap u (fun i ↦ (D i).inset Y (le i) (eq i)) := by
  apply TameSys.GoodMap.congr _ (fun i ↦ chain_formula (D i) Y (le i) (eq i)
    (n := (A i).face.card) (fun j ↦ stage (A i) (B i) j)
    (above (eq i)).le (fun j ↦ (edge (le i) j).le) (below ..).le (fun _ ↦ rfl))
  refine (d.shave Y (frozen a b eq _) b (fun i ↦ above (eq i))).comp
    (TameSys.GoodMap.comp ?_ (d.shave Y a (frozen a b eq _) (fun i ↦ below ..)))
  refine TameSys.GoodMap.chain_pos a.card (fun i ↦ Finset.card_pos.mpr (A i).nonempty)
    (X := fun i j ↦ (D i).cell Y (stage (A i) (B i) j)) ?_
  let k : (Σ i, Fin (A i).face.card) → ι := Sigma.fst
  exact (d.reindex k).shave Y
    (frozen (a.reindex k) (b.reindex k) (fun _ ↦ eq _) _)
    (frozen (a.reindex k) (b.reindex k) (fun _ ↦ eq _) _)
    (fun j ↦ edge (le (k j)) j.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
