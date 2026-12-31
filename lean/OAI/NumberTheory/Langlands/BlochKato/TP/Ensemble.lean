module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Dusk

/-!
# Local fee calculus and JV
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric
namespace Studio.Fabric.Waived

variable {F} {r s : D} {f g : DC.End F.A}
variable (hf : F.Waived F K f r)
include hf

theorem map_exact (i : a+r ≤ b) :
    hf.op.map i = (hf.weaken (le_sub_iff_add_le'.mpr i)).op.map (add_sub_cancel a b).le := by
  rw [← hf.pay (le_sub_iff_add_le'.mpr i), Op.pay_map]

theorem map_same (hg : F.Waived F K g s) (eq : f = g) (i : a+r ≤ b) (j : a+s ≤ b) :
    hf.op.map i = hg.op.map j := by
  subst g
  rw [hf.map_exact, hg.map_exact]

theorem map_comp {v} {h : DC.End F.A} (hg : F.Waived F K g s) (hh : F.Waived F K h v)
    (eq : g*f = h) (i : a+r ≤ b) (j : b+s ≤ c) (k : a+v ≤ c) :
    (hg.op.map j).comp (hf.op.map i) = hh.op.map k := by
  rw [← Op.comp_map, ← hg.op_comp hf (hg.comp hf)]
  exact map_same _ _ eq ..

end Studio.Fabric.Waived

namespace Local.Act

variable {F e} {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable {U : Spot p} {x y z : G.S} {r l : ℝ}

section
variable (k : Focus F n U K)

def drift (h : G.near U x s) (i : a + U.stepper n s ≤ b) :
    F.slot K a ⟶d F.slot K b :=
  (A.waived k cl h).op.map i

theorem drift_one (h : G.near U 1 s) (i : a + U.stepper n s ≤ b) (j : a ≤ b) :
    A.drift cl k h i = F.up K j := by
  have hw : F.Waived F K (1 : DC.End F.A) 0 := CarryOp.id.waived
  rw [drift,Waived.map_same _ hw (map_one A.run) _ ((add_zero a).le.trans j), hw.op_id]
  rfl

theorem drift_same (h : G.near U x s) (i : a + U.stepper n s ≤ b)
    (h' : G.near U x t) (j : a + U.stepper n t ≤ b) :
    A.drift cl k h i = A.drift cl k h' j :=
  Waived.map_same _ _ rfl ..

theorem drift_comp (hx : G.near U x r) (hy : G.near U y s) (hz : G.near U z t)
    (eq : y*x = z) (i : a+U.stepper n r ≤ b) (j : b+U.stepper n s ≤ c)
    (p : a+U.stepper n t ≤ c) :
    (A.drift cl k hy j).comp (A.drift cl k hx i) = A.drift cl k hz p :=
  Waived.map_comp _ _ _ (by rw [← map_mul, eq]) ..

def ensemble (d : D) : G.subring U →+* Module.End E.R (sheet F K d) :=
  ((End.cyclesRing _ _).comp (Op.diagRing d)).comp (A.here cl k)

theorem ensemble_val (d : D) (x : G.subring U) (v) :
    (A.ensemble cl k d x v).val = ((A.waived_zero cl k x.property).op.map (add_zero d).le).f v.val := by
  change ((A.here cl k x).diag d).f v.val = _
  rw [here_eq]; rfl

theorem ensemble_drift (x : G.subring U) (v)
    (h : G.near U x s) (i : d+U.stepper n s ≤ d) :
    (A.ensemble cl k d x v).val = (A.drift cl k h i).f v.val := by
  rw [ensemble_val,drift,Waived.map_same _ (A.waived k cl h) rfl _ i]

end

end Local.Act
namespace Local

variable {F e}
variable (ht : 0 ≤ t) {r : ℝ}

theorem up_head_gain (hr : 0 ≤ r) (ec : c+e r = d) (le : c ≤ d)
    {x : F.slot {e t} c} (hx : x ∈ headKer F e ht c s) :
    (F.up _ le).f x ∈ headKer F e ht d (s+r) := by
  subst d
  change (raise F e _ c hr).f x ∈ _
  rcases le_total (s+r) t with i|i
  · rwa [raise_head ht hr i,add_sub_cancel_right]
  · rw [head_zero ht _ i,raise_null ht]
    exact head_anti ht c (sub_le_iff_le_add.mpr i) hx

namespace Act
variable {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable {U : Spot p}


theorem ensemble_gain (x : G.subring U) (h : G.near U x (-r)) (hr : 0 ≤ r)
    {v : sheet F {U.stepper n t} d} (hv : v ∈ dusk F _ ht d s) :
    A.ensemble cl (Focus.win U ht) d x v ∈ dusk F _ ht d (s+r) := by
  let e := U.stepper n
  have i : d+e (-r) ≤ d :=
    add_le_of_nonpos_right (map_nonpos _ (neg_nonpos.mpr hr))
  rw [mem_dusk] at hv ⊢
  rw [A.ensemble_drift cl _ x v h i,drift,← Op.post_apply _ le_rfl i]
  apply up_head_gain ht hr (by rw [map_neg,neg_add_cancel_right])
  exact head_op ht _ _ hv

theorem ensemble_through {x y : G.subring U} {q : G.S}
    (h : G.near U q r) (eq : q * (x : G.S) = y)
    (hr : 0 ≤ r) (le : s ≤ t) {v}
    (hv : A.ensemble cl (Focus.win U ht) d x v ∈ dusk F _ ht d s) :
    A.ensemble cl (Focus.win U ht) d y v ∈ dusk F _ ht d (s-r) := by
  rw [mem_dusk, ensemble_val] at hv ⊢
  let k := Focus.win (F:=F) (n:=n) U ht
  have eq' : A.run q * A.run x = A.run y := by rw [← map_mul, eq]
  rw [← raise_head ht hr le,raise,Op.post_apply, ← Waived.map_comp
    (A.waived_zero cl k x.property) (A.waived k cl h) _ eq' (add_zero d).le le_rfl]
  exact head_op ht _ _ hv

end Act

theorem dusk_ker (hr : 0 ≤ r) (le : r ≤ t) (eq : min (max s 0) t = r) :
    dusk F e ht d s = LinearMap.ker ((F.winShort e d hr le).cycles 0) := by
  ext x
  rw [mem_dusk,headKer_test F e hr le eq,LinearMap.mem_ker,Subtype.ext_iff,Hom.cycles_val]
  rfl

theorem dusk_compact (solid : ∀ t, 0 ≤ t → E.Stone (sheet F {e t} d)) (s : ℝ) :
    E.Compact (dusk F e ht d s : Set (sheet F {e t} d)) := by
  have hr := le_min (le_max_right s 0) ht
  rw [dusk_ker ht hr (min_le_right ..) rfl]
  exact Point.Stone.ker (solid _ ht) (solid _ hr) _

namespace Act
variable {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
variable (U : Spot p)

theorem plays (solid : ∀ t, 0 ≤ t → E.SolidRank (sheet F {U.stepper n t} d)) :
    G.Plays (E:=E) U t (dusk F _ ht d) (A.ensemble cl (Focus.win U ht) d) where
  stone := (solid _ ht).stone
  finite := lt_top_iff_ne_top.mpr (solid _ ht).finite
  depth_nonneg := ht
  deep_antitone := dusk_anti ht
  deep_zero := dusk_all ht le_rfl
  deep_last := dusk_zero ht le_rfl
  deep_compact := dusk_compact ht (fun _ i => (solid _ i).stone)
  gain h _ hr hv := ensemble_gain ht A cl _ h hr hv
  through h eq hr _ i hv := ensemble_through ht A cl h eq hr i hv

def strings (d : D) : Pens Intpt E.R (sheet F {U.stepper n t} d) :=
  G.pens (A.ensemble cl (Focus.win U ht) d)

theorem strings_jv (w : G.Works) (solid : ∀ t, 0 ≤ t → E.SolidRank (sheet F {U.stepper n t} d)) :
    JV (E:=E) (U.lens t) (A.strings ht cl U d) (dusk F _ ht d) :=
  w.jv (A.plays ht cl U solid)

theorem octave_nib (d i m) :
    A.octave cl (U.focus ht) d (ScriptWord.pen i m) = (A.strings ht cl U d).run i m := by
  rw [octave,RingHom.comp_apply,tune_pen, ← A.pen_eq cl (Focus.win U ht) (U.focus ht)]
  rfl

theorem visible (w : G.Works)
    (solid : ∀ V : Spot p, ∀ t, 0 ≤ t → E.SolidRank (sheet F {V.stepper n t} d))
    (kill : ∀ V : Spot p, ∀ x : sheet F {V.stepper n t} d, p • x = 0)
    (a : ScriptWord p) (h : A.octave cl (Focus.timed ht) d a ≠ 0) :
    a.Visible t :=
  A.octave_visible ht cl (fun U => ⟨kill U,_, A.octave_nib ht cl U d,
    A.strings_jv ht cl U w (solid U)⟩) a h

end Act

theorem UnaryJet.contact_tail
    {B V : Type} [CommRing B] [AddCommGroup V] [Module E.R V]
    {ℓ : Lens B} {P : Pens B E.R V} {deep : ℝ → Submodule E.R V}
    (j : UnaryJet (E:=E) ℓ P deep)
    (i : ℕ) {a b : B} {u : ℝ} (h : ℓ.ge (b-a) u)
    (hu : 0 ≤ u) (le : s ≤ t) (near : ℓ.depth ≤ (t-s)*u) :
    P.read i b s * P.read i a t = P.read i b s := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, ← sub_eq_zero, ← map_sub]
  have e : P.read i a t (P.read i a t x - x) = 0 := by
    rw [map_sub, ← Module.End.mul_apply, j.read_cross, sub_self]
  have g := j.gain h hu le (le_refl 0) e (by rw [j.deep_zero]; trivial)
  rw [zero_add] at g
  have v := j.deep_antitone near g
  rw [j.deep_last] at v
  exact v

theorem Act.similar {n : Pin →+o D} {G : Globe} (A : Act G F n) (cl : Clear F n)
    (w : G.Works) {good : D → Prop}
    (solid : ∀ d, good d → ∀ (p : ℕ) [Fact p.Prime] (U : Spot p),
      ∀ t, 0 ≤ t → E.SolidRank (sheet F {U.stepper n t} d)) :
    A.Similar cl good := by
  intro p _ U t ht k i a b u r s h hu le near d hd
  rw [map_mul, A.octave_nib ht, A.octave_nib ht]
  exact (A.strings_jv ht cl U w (solid d hd p U)).toUnaryJet.contact_tail i h hu le near
