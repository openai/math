module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RoutePoint

/-!
# Sharpening at a point
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}


open Log

/-- Positive-delay refinement of the pointwise PM bound. We also
use this notation at δ = 0 (ordinary bound). -/
def Ease {X Y : ℕ → Log.Shape} (δ : ℝ) (a : PMMF W X Y) : Prop :=
  Decays (fun e : Σ D, X D × Y D => ell e.1) δ (fun _ => 0)
    (fun e => a e.1 e.2.1 e.2.2)

/-- Witness in the positive-delay ideal, with simultaneous support. -/
def Mellow {X Y : QShape (point W)} (S : Subalgebra ℝ (End W)) (f : QMat X Y) : Prop :=
  ∃ a, f.Represents a ∧ QMat.Entries S a ∧ ∃ δ > 0, Ease δ a

namespace Ease

variable {A B E : ℕ → Log.Shape} {δ ε : ℝ} {a a' : PMMF W A B}

section
omit [CostLinear ℝ C]
lemma entries (ha : Ease δ a)
    {J : Type*} (d : J → ℕ) (x : ∀ j, A (d j)) (y : ∀ j, B (d j)) :
    Decays (fun j => ell (d j)) δ (fun _ => 0)
      (fun j => a (d j) (x j) (y j)) :=
  Decays.reindex ha (fun j => ⟨_,x j,y j⟩)

lemma pm (ha : Ease δ a) :
    ∃ b, δ ≤ b ∧ PMMWeight (fun D : ℕ => ell D) (fun _ => δ) (fun _ => b) (fun _ => 0) a :=
  Decays.pm_zero ha

lemma of_pm {b : ℝ}
    (ha : PMMWeight (fun D : ℕ => ell D) (fun _ => δ) (fun _ => b) (fun _ => 0) a) :
    Ease δ a :=
  Decays.of_pm (fun _ => le_rfl) zero_lt_one (by simpa using ha)

end

lemma of_good (ha : (point W).ctrl.Good a) : Ease 0 a :=
  good_entries ha _ _ _

section
omit [CostLinear ℝ C]
lemma relax (ha : Ease δ a) (h : ε ≤ δ) : Ease ε a :=
  Decays.relax ha h

lemma add (ha : Ease δ a) (hb : Ease δ a') : Ease δ (a+a') :=
  Decays.add ha hb

lemma neg (ha : Ease δ a) : Ease δ (-a) :=
  Decays.neg ha

end

lemma mul {b : PMMF W B E} (ha : Ease δ a) (hb : Ease ε b) (h : (point W).Size B) :
    Ease (δ+ε) (a*b) := by
  obtain ⟨A',_,ha⟩ := ha.pm
  obtain ⟨B',_,hb⟩ := hb.pm
  exact of_pm (b := A'+B') (by simpa using ha.mul hb h)

variable {X Y : RList} {m : RMat W X Y}

omit [CostLinear ℝ C] in
lemma compress (hm : m.Decay δ (RMat.gap X Y 1)) : Ease δ (compress m) := by
  let J := Σ D, Y.cut D × X.cut D
  have h := (Decays.reindex hm (fun j : J => (j.2.1.val, j.2.2.val))).mono
    (size_poly (fun j => j.2.1.prop) (fun j => j.2.2.prop))
  exact h.of_le (fun _ => RMat.gap_nonneg ..)

end Ease

variable {S : Subalgebra ℝ (End W)}

namespace Mellow

variable {X Y Z : QShape (point W)} {f g : QMat X Y}

lemma zero : Mellow S (0 : QMat X Y) :=
  ⟨0, .zero, fun _ _ _ => (Formal.support S).zero_mem, 1, zero_lt_one, Decays.zero⟩

lemma add (hf : Mellow S f) (hg : Mellow S g) : Mellow S (f+g) := by
  obtain ⟨a,ha,ea,δ,hδ,wa⟩ := hf
  obtain ⟨b,hb,eb,ε,hε,wb⟩ := hg
  exact ⟨_, ha.add hb, fun _ _ _ => (Formal.support S).add_mem (ea _ _ _) (eb _ _ _),
    _, lt_min hδ hε, (wa.relax (min_le_left ..)).add (wb.relax (min_le_right ..))⟩

lemma neg (hf : Mellow S f) : Mellow S (-f) := by
  obtain ⟨a,ha,ea,δ,hδ,wa⟩ := hf
  exact ⟨_, ha.neg, fun _ _ _ => (Formal.support S).neg_mem (ea _ _ _), _, hδ, wa.neg⟩

lemma sub (hf : Mellow S f) (hg : Mellow S g) : Mellow S (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma supp (hf : Mellow S f) : f.Supported S :=
  hf.imp fun _ h => ⟨h.1, h.2.1⟩

lemma mono {T : Subalgebra ℝ (End W)} (hf : Mellow S f) (h : S ≤ T) : Mellow T f := by
  obtain ⟨a,ha,ea,wa⟩ := hf
  exact ⟨a,ha,fun _ _ _ => Formal.support_mono h (ea _ _ _), wa⟩

private lemma mul_aux {g : QMat Y Z} {a b} {δ ε : ℝ} (h : 0 < δ + ε)
    (ha : f.Represents a) (ea : QMat.Entries S a) (wa : Ease ε a)
    (hb : g.Represents b) (eb : QMat.Entries S b) (wb : Ease δ b) :
    Mellow S (g*f) := by
  refine ⟨_, hb.mul ha, fun i x y => ?_, _, h, wb.mul wa Y.size⟩
  rw [MF.mul_apply, Matrix.mul_apply]
  exact (Formal.support S).sum_mem fun _ _ =>
    (Formal.support S).mul_mem (eb _ _ _) (ea _ _ _)

lemma mul_left (hf : Mellow S f) {g : QMat Y Z} (hg : g.Supported S) :
    Mellow S (g*f) := by
  obtain ⟨a,ha,ea,δ,hδ,wa⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact mul_aux (by simpa using hδ) ha ea wa hb eb (.of_good hb.good)

lemma mul_right {g : QMat Y Z} (hg : Mellow S g) (hf : f.Supported S) :
    Mellow S (g*f) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb,δ,hδ,wb⟩ := hg
  exact mul_aux (by simpa using hδ) ha ea (.of_good ha.good) hb eb wb

end Mellow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
