module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin

/-!
# Paying for the coefficients

Use one profile of margins, covering the width tests both in raw sensing
and in the integral models of washed coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
open P2 Log BSD.Bound

variable {α β I J : Type}

abbrev Amount (b : Budget α) := Ctrl b.bump.u ℝ
abbrev Cost (b : Budget α) (I : Type) := Profile b.bump.u I

structure Meter (b : Budget α) (w : α × ℕ → Wrd I) (m : Cost b I) : Prop where
  ctrl : WrdCtrl (rate₀ b) w
  covers (j : I) (i) : safe (w i) j ≤ m j i
  temper : Temper (rate₀ b) m

structure Paid (b : Budget α) (M : ModelPlan) (y : Yarn (α × ℕ) I) (m : Cost b I) : Prop where
  meter : Meter b y.word m
  dry : WrdCtrl (rate₀ b) y.dry
  covers (j : I) (i) : (y.dry i).margin M.cost j ≤ m j i

namespace Net
variable {b : Budget α} {N : Net b}

abbrev Pt.amt (i : N.Pt) (t : Amount b) : Amount i.budget :=
  sub i.rr t

abbrev Pt.profile (i : N.Pt) (m : Cost b I) : Cost i.budget I :=
  i.amt ∘ m

abbrev Pt.v (i : N.Pt) := rate₀ i.budget

lemma Pt.amt_small (i : N.Pt) {t : Amount b} (ht : Small (rate₀ b) t) :
    Small i.v (i.amt t) :=
  ht.comp i.rr

end Net


variable {b : Budget α} {M : ModelPlan} {N : Net b} {m n : Cost b I}

lemma safe_nonneg (w : Wrd I) : 0 ≤ safe w :=
  fun _ => WW.margin_nonneg _ _ (fun a => a.poleHeight_nonneg)

lemma safe_cost (M : ModelPlan) (w : Wrd I) (i) : safe w i ≤ w.margin M.cost i :=
  w.margin_mono _ (fun _ _ _ => (M.paysCost _).le)

namespace Meter

variable {w z : α × ℕ → Wrd I}

lemma nonneg (h : Meter b w m) : 0 ≤ m :=
  fun j i => (safe_nonneg (w i) j).trans (h.covers j i)

lemma ctrl' (h : Meter b w m) : WrdCtrl b.bump.u w :=
  h.ctrl.mono b.linLe_bump.lin

lemma mono (h : Meter b w m) (ht : Temper (rate₀ b) n) (hle : m ≤ n) : Meter b w n :=
  ⟨h.ctrl, fun _ _ => (h.covers _ _).trans (hle _ _), ht⟩

lemma point (h : Meter b w m) (i : N.Pt) :
    Meter i.budget (i.pre w) (i.profile m) :=
  ⟨h.ctrl.comp i.rr, fun j k => h.covers j (i.rr k), fun j => i.amt_small (h.temper j)⟩

lemma mul (h : Meter b w m) (k : Meter b z n) :
    Meter b (fun i => w i * z i) (m+n) :=
  ⟨h.ctrl.mul k.ctrl, fun _ _ => add_le_add (h.covers _ _) (k.covers _ _), h.temper.add k.temper⟩

lemma cost (h : WrdCtrl (rate₀ b) w) (ht : Temper (rate₀ b) m)
    (hp : ∀ j i, (w i).margin M.cost j ≤ m j i) :
    Meter b w m :=
  ⟨h, fun _ _ => (safe_cost ..).trans (hp _ _), ht⟩


end Meter

namespace Paid
variable {x y : Yarn (α × ℕ) I}

lemma nonneg (h : Paid b M x m) : 0 ≤ m := h.meter.nonneg

lemma temper (h : Paid b M x m) : Temper (rate₀ b) m := h.meter.temper

lemma dry_meter (h : Paid b M x m) : Meter b x.dry m :=
  Meter.cost h.dry h.temper h.covers

lemma margin (h : Paid b M x m) {B} {n} (k : M.OK n b.bump B x.dry) :
    k.margin ≤ m :=
  h.covers

lemma mono (h : Paid b M x m) (ht : Temper (rate₀ b) n) (hle : m ≤ n) :
    Paid b M x n :=
  ⟨h.meter.mono ht hle, h.dry, fun _ _ => (h.covers _ _).trans (hle _ _)⟩

lemma point (h : Paid b M x m) (i : N.Pt) :
    Paid i.budget M (x.pull i.rr) (i.profile m) :=
  ⟨h.meter.point i, h.dry.comp i.rr, fun j k => h.covers j (i.rr k)⟩

lemma times (h : Paid b M x m) (k : Paid b M y n) :
    Paid b M (x.times y) (m+n) :=
  ⟨h.meter.mul k.meter, h.dry.mul k.dry, fun _ _ => add_le_add (h.covers _ _) (k.covers _ _)⟩

lemma bare {w : α × ℕ → Wrd I} (h : WrdCtrl (rate₀ b) w) (ht : Temper (rate₀ b) m)
    (hp : ∀ j i, (w i).margin M.cost j ≤ m j i) :
    Paid b M (.bare w) m :=
  ⟨Meter.cost h ht hp, h, hp⟩


private lemma move (f : I ↪ J) {c : Cost b J} (hm : ∀ i, c (f i) = m i)
    (hc : ∀ i ∉ Set.range f, c i = 0) (k : Letter → ℝ)
    {w : α × ℕ → Wrd I} (h : ∀ j i, (w i).margin k j ≤ m j i)
    (j i) : ((w i).reaxis f).margin k j ≤ c j i := by
  by_cases hj : j ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hj
    rw [WW.margin_reaxis _ _ _ f.injective, hm]
    exact h j i
  · rw [hc j hj, WW.margin_of_notMem]
    · exact le_rfl
    · rw [WW.axes_reaxis]
      exact fun q => hj (Set.image_subset_range _ _ q)

lemma reaxis (h : Paid b M x m) (f : I ↪ J) {c : Cost b J}
    (hm : ∀ i, c (f i) = m i) (hc : ∀ i ∉ Set.range f, c i = 0) :
    Paid b M (x.reaxis f) c := by
  refine ⟨⟨h.meter.ctrl.reaxis (fun _ => f), move f hm hc _ h.meter.covers, ?_⟩,
    h.dry.reaxis (fun _ => f), move f hm hc _ h.covers⟩
  intro j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hj
    rw [hm]
    exact h.temper j
  · rw [hc j hj]
    exact Small.zero

open Plus

lemma oldAxes (h : Paid b M x m) :
    Paid b M (x.reaxis old) (append m 0) :=
  h.reaxis _ (fun _ => rfl) (by
    intro j; cases j using Plus.cases
    · exact fun hj => (hj ⟨_,rfl⟩).elim
    · exact fun _ => rfl)

end Paid


open Plus

section
variable {u : α → ℝ} (c : Profile u I)

/-- Augment a profile at a single axis. -/
def extra (c : Profile u I) (x : I) (e : Ctrl u ℝ) : Profile u I :=
  open scoped Classical in fun j => if j=x then e+c j else c j

@[simp]
lemma extra_here (x) (e) : extra c x e x = e + c x := by simp [extra]

@[simp]
lemma extra_away {x y} (e) (h : y ≠ x) : extra c x e y = c y := by simp [extra,h]

lemma extra_add (x) (e) : extra c x e = extra (0 : Profile u I) x e + c := by
  funext j; unfold extra; rw [Pi.add_apply]; split <;> simp

lemma extra_old (d) (x) (e) : extra (append c d) (old x) e = append (extra c x e) d := by
  funext j; cases j using Plus.cases
  · rename_i j
    by_cases h : j=x
    · subst j; simp
    · simp [h, old.injective.ne h]
  · simp

lemma extra_new (e) : extra (append c 0) new e = append c e := by
  funext j; cases j using Plus.cases <;> simp

end

namespace Net
variable (i : N.Pt)

lemma Pt.profile_extra (x : I) (e) :
    i.profile (extra m x e) = extra (i.profile m) x (i.amt e) := by
  funext j
  unfold extra profile
  rw [Function.comp_apply]
  split <;> rfl

lemma Pt.profile_append (e) : i.profile (append m e) = append (i.profile m) (i.amt e) := by
  funext j; cases j using Plus.cases <;> rfl


abbrev PaidFor (M : ModelPlan) (w : N.Fabric I) (m : Cost b I) :=
  Paid b M w.toYarn m

namespace Ferry

/-- Rate for the carrier. -/
structure Rate (p : N.Ferry) (e : Amount b) : Prop where
  ctrl : WrdCtrl (rate₀ b) p.word
  bound (i : α × ℕ) : safe (p.word i) () ≤ e i
  small : Small (rate₀ b) e

namespace Rate
variable {p : N.Ferry} {e : Amount b} (h : p.Rate e)
include h

lemma nonneg : 0 ≤ e :=
  fun i => (safe_nonneg (p.word i) ()).trans (h.bound i)

lemma paid (M : ModelPlan) :
    PaidFor M p.fabric (fun _ => e) := by
  refine ⟨⟨h.ctrl,fun _ _ => h.bound _,fun _ => h.small⟩, ?_, fun _ i => ?_⟩
  · obtain ⟨s,hs⟩ := p.fixed
    refine (WrdCtrl.const _ (WW.base s)).congr fun i => ?_
    rw [← hs i]
    rfl
  · exact h.nonneg i

variable {w : N.Fabric I}

lemma withAt (x : I) (hw : PaidFor M w m) :
    PaidFor M (p.withAt x w) (extra m x e) := by
  rw [extra_add]
  apply Paid.times _ hw
  apply (h.paid M).reaxis (place x)
  · simp
  · intro j hj
    exact extra_away _ _ (show j ≠ x from by rintro rfl; exact hj ⟨(),rfl⟩)

lemma withNew (hw : PaidFor M w m) :
    PaidFor M (p.withNew w) (append m e) :=
  extra_new m e ▸ h.withAt (w:=w.reaxis old) new hw.oldAxes

end Rate
end Ferry
end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short
