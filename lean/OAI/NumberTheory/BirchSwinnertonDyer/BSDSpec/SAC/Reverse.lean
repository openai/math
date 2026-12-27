module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Crop
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Solution
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACOrdinary


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Ordinary

attribute [local instance 2000] Preorder.smallCategory

variable {w : Weights}

set_option smartUnfolding false in
/-- The implementation sees exactly these sensors. -/
structure Mirrors {u} (J : P2.Joint u) (j : Jets (wire J.W)) : Prop where
  sensor (I : Type) [Finite I] (d : I → Pole) (x : Subobject (rectangle (wire J.W) d)) :
    Sensor j d x ↔ P2.IsSensor (J.W.onRect J.j (poles ∘ d)) x
  jet (s : Slot) (x) :
    ∃ y, ∀ B, j.level B s x = (J.j (poles B) y).level

namespace JointRules

/-! Translate a marker question back into the spec language. -/

section
variable {L M : Type*} (f : M → Expr L)

def translate : Expr M → Expr L
  | .atom m => f m
  | .const c => .const c
  | .shift e c => .shift (translate e) c
  | .scale e c h => .scale (translate e) c h
  | .inf e e' => .inf (translate e) (translate e')
  | .add e e' => .add (translate e) (translate e')

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Length C]

lemma translate_weak {X : C} (l : L → ℝ → Subobject X) (v : M → ℝ → Subobject X)
    (h : ∀ m, (f m).weak l = v m) (e : Expr M) :
    (translate f e).weak l = e.weak v := by
  induction e with
  | atom m => exact h m
  | const => rfl
  | shift _ _ ih | scale _ _ _ ih =>
    funext
    rw [translate, Expr.weak, Expr.weak, ih]
  | inf _ _ ih ik | add _ _ ih ik =>
    funext
    simp_rw [translate, Expr.weak, ih, ik]

end

variable {I : Type}

open Classical in
def ask (r : Tickets) (s : I → Slot) :
    P2.Marker (fun i => (r.slot (s i)).P) → Expr (Marker s)
  | .pin p =>
    if h : ∃ d : Direction, poles d.val = p then .atom (.inl h.choose) else .const 0
  | .jet i x => .atom (.inr ⟨i, (r.mark _).symm x⟩)

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]
  [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
  {W : P2.Wire C}

variable {r : Tickets}

private lemma pos_iff (p : Pole) : 0 < poles p ↔ 0 < p := by
  rw [← map_zero poles, lt_iff_le_not_ge, poles_le,poles_le, ← lt_iff_le_not_ge]

lemma translate_ask (hw : W.Standard) (j : Jets (wire W)) (s : I → Slot) (B : Pole)
    (jet) (h : ∀ i x, j.level B (s i) x = (jet i (r.mark _ x)).level)
    (e : P2.Term (P2.Marker (fun i => (r.slot (s i)).P))) :
    (translate (ask r s) (asExpr e)).weak (marks j B) =
      (e.eval (W.mark _ (poles B) jet)).level := by
  rw [← asExpr_eval _ e, ← Expr.weak_level]
  refine translate_weak _ _ _ ?_ _
  rintro (p | ⟨i,x⟩)
  · rw [ask]; split
    · rename_i hex
      have ed := hex.choose_spec
      generalize hex.choose = d at *
      subst p
      funext t
      rw [Expr.weak, marks, lower_eq,
          P2.Wire.mark_pin _ _ _ _ ((poles_pin _).mpr d.prop.1),
          (hw.below _).depth_level ((pos_iff _).mpr d.prop.2)]
    · rename_i hn
      rw [P2.Wire.mark_pin_of_neg]
      · rfl
      · obtain ⟨p,rfl⟩ := poles_surjective p
        intro h
        apply hn
        exact ⟨⟨p,(poles_pin _).mp h.1,(pos_iff _).mp h.2⟩,rfl⟩
  · obtain ⟨x,rfl⟩ := (r.mark _).surjective x
    rw [ask, Equiv.symm_apply_apply]
    exact h i x

variable [Linear ℚ C] [SymmetricCategory C]
variable {hw : W.Standard} {j : Jets (wire W)}
variable (ha : JointRules (stock W hw j)) (R : Reps r)

include ha in
private theorem displays (u : P2.Factorial) [Finite I] (v : I → P2.PencilSlot)
    (inj : Function.Injective v) (hg : ∀ i, (v i).P.IsGeom) (p) :
    W.Displays (fun i => (v i).P) p (fun i x => R.crop j p ⟨v i,x⟩)
      u (fun i => (v i).a) 1 := by
  obtain ⟨B,rfl⟩ := poles_surjective p
  choose s hs he using fun i => R.hits _ (hg i)
  have : r.slot ∘ s = v := funext he
  subst v
  have hd : Pairwise fun i k => ¬ (s i).Same (s k) :=
    fun _ _ ne h => ne (inj ((r.exact _ _).mpr h))
  obtain ⟨J,hf⟩ := P2.exists_joint u
  intro e t
  have eq := ha.agrees (lawsAll J hf r) hd B (translate (ask r s) (asExpr e)) t
  change size ((translate (ask r s) (asExpr e)).weak (marks j B) t) = _ at eq
  rw [translate_ask hw j s B (fun i x => R.crop j (poles B) ⟨r.slot (s i),x⟩)
        (fun i x => R.crop_level j B _ x (hs i)) e,
      translate_ask J.standard (jets J r) s B
        (fun i x => J.j (poles B) ⟨r.slot (s i),x⟩) (fun _ _ => rfl) e] at eq
  exact eq.trans
    (J.displays ⟨_,inj⟩ (fun i => hf.geom _ (hg i)) (poles B) e t)

private def joint (ha : JointRules (stock W hw j)) (R : Reps r) (u : P2.Factorial) : P2.Joint u where
  C := C
  W := W
  standard := hw
  admits := P2.Pencil.IsGeom
  j := R.crop j
  restricts := R.restricts j
  nonneg := R.nonneg j
  upper := R.upper j
  displays v := displays ha R u v v.injective
  entropy D := R.entropy j hw ha.entropy D

private theorem full (u) : (ha.joint R u).Full where
  geom _ h := h
  sharp := ha.sharp.square hw
  dummy := R.crop_dummy j

private theorem tickets (u : P2.Factorial) : Nonempty Tickets :=
  let ⟨J,h⟩ := P2.exists_joint u
  let ⟨r,_⟩ := solution J h
  ⟨r⟩

theorem reverse {A : Stock weights} (h : JointRules A) (hc : Clean A) (u : P2.Factorial) :
    ∃ J : P2.Joint u, J.Full ∧ ∃ j, Mirrors J j ∧ stock J.W J.standard j = A := by
  induction A using onWire with | step C W hw j =>
  obtain ⟨r⟩ := tickets u
  obtain ⟨R⟩ := exists_reps r
  exact ⟨_, h.full R u, j, ⟨fun _ _ => R.sensor_iff j hw hc, R.crop_keeps j hw hc⟩, rfl⟩

include ha in
private theorem jet_patch (u : Ultrafilter ℕ) (hu : u.toFilter ≤ Filter.atTop)
    (s : I → Slot) (hd : Pairwise fun i k => ¬ (s i).Same (s k)) :
    ∃ j' : Jets (wire W), Laws u weights j' ∧
      ∀ B i x, j.level B (s i) x = j'.level B (s i) x := by
  obtain ⟨r⟩ := tickets ⟨u,hu⟩
  obtain ⟨R,h⟩ := hasReps r s hd
  exact ⟨_, lawsAll _ (ha.full R ⟨u,hu⟩) r u hu, fun B i x => R.crop_level j B _ x (h i)⟩

include ha in
private theorem laws (u : Ultrafilter ℕ) (hu : u.toFilter ≤ Filter.atTop) :
    Laws u weights j := by
  obtain ⟨_,h0,_⟩ := ha.jet_patch u hu Empty.elim (fun {i} => i.elim)
  refine { h0 with strict := ?_, lengths := ?_ }
  · intro B s x t
    obtain ⟨j',h,e⟩ := ha.jet_patch u hu (fun _ : Unit => s)
      (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
    rw [e B ()]
    exact h.strict ..
  · intro I D _ _ s hd G p c hl z hz F hb ho hr hg
    obtain ⟨j',h,e⟩ := ha.jet_patch u hu s hd
    have em (B) : marks (s := s) j B = marks j' B := by
      funext m
      rcases m with (_|⟨i,x⟩)
      · rfl
      · exact e ..
    have ec i : cut p.val j z (c i) (hl i) = cut p.val j' z (c i) (hl i) := by
      exact congrArg (fun m => imageSubobject
        ((Expr.weak m (c i).e (c i).t).arrow ≫ inc (wire W) (add_le_add_left (hl i) z))) (em _)
    rw [funext ec]
    exact h.lengths s hd G p c hl z hz F hb ho hr hg

theorem toSolution {A : Stock w} (h : JointRules A) : Solution A := by
  obtain rfl := h.weights_eq
  induction A using onWire with | step C W hw j =>
  let u : P2.Factorial := ⟨_,Ultrafilter.of_le _⟩
  obtain ⟨r⟩ := tickets u
  obtain ⟨R⟩ := exists_reps r
  obtain ⟨r',h'⟩ := solution _ (h.full R u)
  exact { h' with
    jets := h.laws
    entropy := h.entropy
    sensors := (backed j).closure hw (back_restricts j) }

end JointRules

theorem jointTheorem : JointTheorem := by
  refine ⟨fun _ _ => ⟨JointRules.toSolution, Solution.jointRules⟩, ?_⟩
  obtain ⟨J,h⟩ := P2.exists_joint ⟨_,Ultrafilter.of_le _⟩
  obtain ⟨r,hr⟩ := solution J h
  exact ⟨_, _, hr.jointRules, clean_stockOf J r⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
