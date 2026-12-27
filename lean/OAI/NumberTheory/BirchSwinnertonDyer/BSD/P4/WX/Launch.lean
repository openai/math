module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Target
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Passage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi

/-!
# Firing the branch needle

A branch layout passes the two omission tests (at the gate by
pad subtraction; at the check by leaf-width pin subtraction).
Passage gave restriction coverage and payment. Regularity is
just by forests. We use a spoke orientation to which we can add
an outer edge with its source outside the star, or marks including
at the root; this permits combinations in the double removal square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open LegTwist

namespace WX

variable {C : Context} {W : WX C}

namespace Pose

variable (q : W.Pose)

def tier (i : W.I) : ℕ :=
  if i = q.root then 0 else if i ∈ q.leaves then 1 else 2

/-- Another arrow in the spoke orientation. -/
structure Sprig (i : W.I) (p : Cut W.T) : Prop where
  fresh : i ∉ q.leaves
  arrow : ArrowOK (Mark false) (Edge W.edgeRule) (tier q) i p

lemma sprig_pole {i : W.I} (hi : i ∉ q.leaves)
    (c : W.Cap) (p : Cut W.T) (hc : 0 ≤ c) (e : p.val = W.pole i c) :
    q.Sprig i p := by
  let d : Cut W.P := ⟨c.uniform,by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; exact hc⟩
  rw [show p = pinCut i d from Subtype.ext e]
  exact ⟨hi,.mark (.pin _)⟩

lemma sprig_pin (v : W.Plc) (t : W.Depth) :
    q.Sprig q.root (W.pin q.root v t) :=
  sprig_pole q q.root_notMem_nodes (v.single (max t 0)) _ (by simp) rfl


namespace Lays
variable {q} {Y : W.α → Ribbon} (hy : q.Lays Y)

private lemma oriented :
    Oriented (Mark false) (Edge W.edgeRule) (tier q) hy.box.ps q.nodes := by
  refine ⟨q.nodup_nodes,?_⟩
  simp only [box_ps,List.forall₂_map_right_iff,List.forall₂_same]
  intro i hi
  exact .edge q.root (by simp [tier,q.ne_root hi,show i ∈ q.leaves from hi])
    (.seam _ (Ctrl.Capped.of_edge (hy.geo.edge _).short))

lemma blank₁ {i p} (s : q.Sprig i p) :
    (hy.box.toTray.cut p).Blank :=
  (W.loose_ord _).blankG hy.valid_word
    ((hy.oriented.cons s.arrow s.fresh).forest)

lemma blank₂ {i j a b} (s : q.Sprig i a) (t : q.Sprig j b) (ne : j ≠ i) :
    ((hy.box.toTray.cut a).cut b).Blank :=
  (W.loose_ord _).blankG hy.valid_word
    (((hy.oriented.cons s.arrow s.fresh).cons t.arrow
      (fun m => (List.mem_cons.mp m).elim ne t.fresh)).forest)

end Lays
end Pose


variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

lemma sprig_bill : q.Sprig q.root h.bill :=
  q.sprig_pole q.root_notMem_nodes _ _ h.cost_nonneg rfl

variable [Nonempty W.α]

lemma sprig_F : q.Sprig h.leaf h.needle.F := by
  refine ⟨h.fresh,.edge h.hook ?_ (.seam _ (Ctrl.Capped.of_edge h.ctrl.edge.short))⟩
  rcases h.hook_mem with e|m
  · simp [Pose.tier,e,h.leaf_ne,h.fresh]
  · simp [Pose.tier,q.ne_root m,m,h.leaf_ne,h.fresh]

lemma sprig_Z : q.Sprig h.leaf h.needle.Z :=
  q.sprig_pole h.fresh _ _ (by simpa using h.duration_nonneg) h.Z_val

lemma away : Away hy.box.ps h.leaf := by
  intro z hz
  obtain ⟨i,m,rfl⟩ := hy.mem_ps.mp hz
  exact fun live => (live_pair _ _ _ live).elim (fun e => h.fresh (e.symm ▸ m)) h.leaf_ne

omit [Nonempty W.α] in
private lemma pad_null : h.pad - h.edge ∈ nulls W.S :=
  fun i => (b i).edge.pad_nulls (h.fits i).gap_pos


omit [Nonempty W.α] in
private lemma pad_mass :
    mass (h.pad - h.edge) = -mass (hx.base h.leaf) := by
  rw [map_sub]
  ext i
  simp only [Ctrl.sub_apply, Ctrl.neg_apply, Ctrl.mass_apply, pad_apply, edge_apply,
    Branch.pad, Spoke.pad_mass, Sample.base_apply,h.leaf_eq]
  change (b i).edge.mass - _ - (b i).edge.mass = -(X i).width (b i).leaf
  abel

private lemma gate_atBase :
    (hy.box.box (hx.twist + pair h.leaf h.hook (h.pad-h.edge))).CriticalAt ∅ h.leaf where
  away := h.away
  width := by
    have e : mass (hx.base h.leaf) + mass (h.pad - h.edge) = 0 := by rw [h.pad_mass,add_neg_cancel]
    simpa [Sample.twist,h.leaf_hook] using e
  leg := by simp [Sample.twist]
  margin := Pose.margin_ne h.leaf_ne _
  seam := by
    intro j _
    simp [Sample.twist,SeamTuple.pair_apply,h.leaf_hook]
    split_ifs <;> simp [h.pad_null]

private lemma check_atBase :
    (hy.box.shift (-h.needle.Z.val)).CriticalAt ∅ h.leaf where
  away := h.away
  width := by
    have e : h.duration = mass (hy.base h.leaf) := by
      ext i
      rw [h.duration_eq,Ctrl.mass_apply,Sample.base_apply,h.leaf_eq]
      rfl
    simp [Sample.twist,h.Z_val,pole_apply,e,-Places.uniform_single]
  leg := by simp [Sample.twist,h.Z_val,pole_apply]
  margin := Pose.margin_ne h.leaf_ne _
  seam := by simp [Sample.twist,h.Z_val,pole_apply]


variable {a c : W.Cap}

/-- Base test. -/
lemma ready (pay : a + h.cost ≤ c) :
    h.needle.Ready (hx.wireBox.boxE a) (hy.wireBox.boxE c) h.bill h.leaf where
  project := .of_subset h.w.symm h.box_subset
  cover := h.cover
  le := (le_add_of_nonneg_right h.bill.property).trans (h.bill_pay pay)
  paid := h.bill_pay pay
  slides := h.slide_Z
  gate := by
    have e : (h.needle.mid (hx.wireBox.boxE a) (hy.wireBox.boxE c)).shift
        (-h.needle.F.val) =
        (hy.box.box (hx.twist + pair h.leaf h.hook (h.pad-h.edge))).shift
          (W.pole q.root a) := by
      refine Box.ext rfl rfl ?_
      change hx.twist + W.pole p.root a + h.needle.P.val + -h.needle.F.val =
        hx.twist + pair _ _ (h.pad-h.edge) + W.pole q.root a
      rw [h.root,P_val,F_val,map_sub]; abel
    rw [e]
    exact h.gate_atBase.shift (fun m => h.leaf_ne (live_unary _ _ m))
  check := by
    rw [WireBox.boxE, Box.shift_comm]
    exact h.check_atBase.shift (fun m => h.leaf_ne (live_unary _ _ m))
  away m := h.leaf_ne (live_unary _ _ m)


lemma blank_F_impl : (hy.box.toTray.cut h.needle.F).Blank := hy.blank₁ h.sprig_F
lemma blank_Z_impl : (hy.box.toTray.cut h.needle.Z).Blank := hy.blank₁ h.sprig_Z

lemma fired_impl (pay : a + h.cost ≤ c) :
    h.needle.Fired (hx.wireBox.boxE a) (hy.wireBox.boxE c) :=
  (h.ready pay).fired h.blank_F_impl h.blank_Z_impl (hy.blank₁ h.sprig_bill)

/-! ### With root mark -/

variable (v : W.Plc) (pay : a + h.cost ≤ c) {t u : W.Depth}
include pay in
lemma readyR (len : t = u) :
    h.needle.Ready (hx.wireBox.boxR v a t) (hy.wireBox.boxR v c u) h.bill h.leaf := by
  have e : hx.wireBox.mark v t = hy.wireBox.mark v u := by
    simp [WireBox.mark,h.root,len]
  rw [WireBox.boxR, e]
  exact (h.ready pay).cut (fun m => h.leaf_ne (live_unary _ _ m))

open _root_.CategoryTheory CategoryTheory

lemma gateR_impl (len : t = u) :
    IsIso (h.readyR v pay len).zig.gate :=
  (h.readyR v pay len).iso (hy.blank₂ (q.sprig_pin ..) h.sprig_F h.leaf_ne)


lemma moreR_impl (len : t = u)
    (s : (hy.wireBox.boxR v c u).Sends (hy.wireBox.boxR v (c+h.cost) u)) :
    ∃ f, (h.readyR v pay len).zig.check ≫ f = s.hom := by
  obtain ⟨f,hf⟩ := (h.readyR v pay len).via_check
    (hy.blank₂ (q.sprig_pin ..) h.sprig_Z h.leaf_ne)
  have r : ((hy.wireBox.boxR v c u).shift h.bill.val).Fills
      (hy.wireBox.boxR v (c+h.cost) u) := by
    refine ⟨?_,?_⟩
    · rw [Box.shift_toTray,WireBox.boxR_tray, WireBox.boxR_tray]
      exact .refl _
    change hy.twist + W.pole q.root c + W.pole q.root h.cost ≤
      hy.twist + W.pole q.root (c+h.cost)
    rw [map_add,add_assoc]
  exact ⟨f ≫ r.hom, by rw [← Category.assoc, hf, Box.Fills.hom_comp]⟩

end BranchPose
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
