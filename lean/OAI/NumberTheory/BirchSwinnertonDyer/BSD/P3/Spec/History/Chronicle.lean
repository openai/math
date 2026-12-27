module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Merlin

/-!
# Actual records and functoriality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History
open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent Raw

variable {S : Finset Nat.Primes} {C : P4.Context} {I : Finset ℝ}
variable (live : (I : Set ℝ) ⊆ C.model.axes)

include live in
lemma valid (a : Laurent.Shape I) : Raw.Valid C (spokes a) :=
  ⟨fun _ h => live (a.sub h),spoke_lc a⟩

abbrev Page (I) := Chart SAC.weights I

variable {m n : Laurent.Mode (world S)} {a b : Laurent.Shape I} {d e : Page I}

lemma pass (h : d ≤ e) (u : a ≤ b) :
    Pass (sheet C live d) (sheet C live e) (spokes a) (spokes b) :=
  ⟨sheet_mono C live h,spokes_le.mpr u, valid live a, valid live b⟩

abbrev view (m : Laurent.Mode (world S)) (d : Page I) (a : Laurent.Shape I) :=
  (sheet C live d).view (node m).panel (spokes a)

abbrev restriction (i : m ≤ n) (h : d ≤ e) (u : a ≤ b) :
    view live m d a ⟶ view live n e b :=
  (sheet C live d).jump (spokes a) (node_le i) ≫
    (pass live h u).change _ ((pass live h u).nodeReady (node n))

abbrev supply (m : Laurent.Mode (world S)) (d : Page I) (a : Laurent.Shape I) :=
  (sheet C live d).seed (spokes a) ≫
    (sheet C live d).jump (spokes a) (node m).glob_empty_le

lemma restriction_refl (m : Laurent.Mode (world S)) (d : Page I) (a : Laurent.Shape I) :
    restriction live (le_refl m) (le_refl d) (le_refl a) = 𝟙 _ := by
  unfold restriction
  rw [Sheet.jump_refl,Pass.change_refl,Category.id_comp]

lemma restriction_trans {o c g} (i : m ≤ n) (h : d ≤ e) (u : a ≤ b)
    (i' : n ≤ o) (h' : e ≤ g) (u' : b ≤ c) :
    restriction live i h u ≫ restriction live i' h' u' =
      restriction live (i.trans i') (h.trans h') (u.trans u') := by
  unfold restriction
  rw [Category.assoc, Pass.change_jump_assoc, Sheet.jump_jump_assoc, Pass.change_change]

lemma supply_restriction (i : m ≤ n) (h : d ≤ e) (u : a ≤ b) :
    supply live m d a ≫ restriction live i h u =
      Functor.whiskerLeft FAb.incl (Sheet.inc (sheet_mono C live h)) ≫ supply live n e b := by
  unfold supply restriction
  rw [Category.assoc, Sheet.jump_jump_assoc, ← Pass.change_jump, Sheet.seed_change_assoc]

abbrev source (d : Page I) (a : Laurent.Shape I) (B : FiniteAb) :=
  (sheet C live d).wide (spokes a) (ab B)

variable (S)

abbrev chronicle : Chronicle (rig C live) (world S) where
  V m d a B := (view live m d a).obj (ab B)
  move i h u B := (restriction live i h u).app (ab B)
  map m d a B E f := (view live m d a).map (arr B E f)
  act _ d a B E f := (sheet C live d).act (wheel C live a) (fun x => arr B E (f x))
  tap m d a B := (supply live m d a).app (ab B)
  depth v d a B k := ((source live d a B).band v.val).depth k

lemma functorial : (chronicle S live).Functorial where
  move_refl m d a B := NatTrans.congr_app (restriction_refl live m d a) (ab B)
  move_trans i h u j h' u' B :=
    NatTrans.congr_app (restriction_trans live i h u j h' u') (ab B)
  map_id m d a B := (view live m d a).map_id (ab B)
  map_add m d a B E f g := (view live m d a).map_add (f := arr B E f) (g := arr B E g)
  map_comp m d a B E D f g := ((view live m d a).map_comp (arr B E f) (arr E D g)).symm
  map_move i h u B E f := (restriction live i h u).naturality (arr B E f)
  tap_move i h u B := NatTrans.congr_app (supply_restriction live i h u) (ab B)
  tap_map m d a B E f := ((supply live m d a).naturality (arr B E f)).symm

lemma actions : (chronicle S live).Actions where
  add _ d a _ _ _ _ hf hg :=
    (sheet C live d).act_add (wheel C live a) (wheel_label live hf) (wheel_label live hg)
  comp _ d a _ _ _ _ _ hf hg :=
    (sheet C live d).act_act (wheel C live a) (wheel_label live hf) (wheel_label live hg)
  commute _ _ i h u _ _ _ hf :=
    Sheet.act_move (sheet_mono C live h) (node_le i) (wheel_le live u) (wheel_label live hf)
  const _ d a B E f :=
    (sheet C live d).act_const (wheel C live a) (arr B E f)
  congr _ d a _ _ _ _ hf hg h :=
    (sheet C live d).act_ext (wheel C live a) (wheel_label live hf) (wheel_label live hg)
      (fun x hx => congrArg _ (h x (good_iff.mpr hx)))

variable {S}

/-- At fixed mode, restriction is the wide shift. -/
lemma move_panel (m : Laurent.Mode (world S)) (h : d ≤ e) (u : a ≤ b) (B) :
    (chronicle S live).move (le_refl m) h u B =
      (node m).panel.map _ ((pass live h u).nodeReady (node m) (ab B)) := by
  have eqn : restriction live (le_refl m) h u =
      (pass live h u).change _ ((pass live h u).nodeReady (node m)) := by
    unfold restriction
    rw [Sheet.jump_refl,Category.id_comp]
  exact NatTrans.congr_app eqn (ab B)

lemma expand_loc (v : (world S).V) (d a B) :
    (chronicle S live).expand v d a B =
      (source live d a B).loc (Common.Splaces ℚ S) v.val := by
  have eqn : restriction live (Laurent.Mode.toLaur v) (le_refl d) (le_refl a) =
      (sheet C live d).jump (spokes a) (node_le (Laurent.Mode.toLaur v)) := by
    unfold restriction
    rw [Pass.change_refl,Category.comp_id]
  exact (NatTrans.congr_app eqn (ab B)).trans (Node.jump_laur (source live d a B) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History
