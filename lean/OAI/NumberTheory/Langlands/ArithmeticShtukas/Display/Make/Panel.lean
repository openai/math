module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow

/-!
# Panels: formulas over an ultralimit

Used twice: preparing columns in the patch argument (angular ultralimit),
then building the display over a given ultrafilter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb


variable (U P) in
structure Panel (X : (U.brew fun _ => B).N) (d : ℝ) where
  cell (i : I) : Form P (see i X) d

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}

namespace Panel

variable (f : Panel P U X d)

/-- Reading at a raw family of points. -/
def spots (z : I → D.Pt) : Sb ((E).W.eval d X) :=
  U.bsub bb d X (fun i => (f.cell i).spot (z i))

def wave (z : a.Ends I) : Sb ((E).W.eval d X) := f.spots (fun i => z i)

lemma wave_len (z : a.Ends I) :
    Tendsto (fun i => rk ((f.cell i).spot (z i))) U.f (𝓝 (rk (f.wave z))) :=
  U.bsub_len bb d X _

def meet (g : Panel P U X d) : Panel P U X d :=
  ⟨fun i => (f.cell i).meet (g.cell i)⟩

lemma spots_meet (g : Panel P U X d) (z : I → D.Pt) :
    (f.meet g).spots z = f.spots z ⊓ g.spots z := by
  rw [spots, spots, spots, ← U.bsub_inf]
  exact congrArg _ (funext fun i => (f.cell i).val_meet _ _)

lemma wave_meet (g : Panel P U X d) (z : a.Ends I) :
    (f.meet g).wave z = f.wave z ⊓ g.wave z := f.spots_meet ..

variable {e : ℝ}

/-- Cellwise projection. -/
def Posts (g : Panel P U Y e) (m : U.RawEdge bb d e X Y) : Prop :=
  ∀ i z, (g.cell i).spot z = (m i).push ((f.cell i).spot z) ∧
    (g.cell i).gross (pt P z) = (f.cell i).gross (pt P z)

def post (n : Mor X Y) : Panel P U Y d :=
  ⟨fun i => (f.cell i).post (.neu ((see i).map n))⟩

lemma posts_post (n : Mor X Y) :
    f.Posts (f.post n) (fun i => (B.W.eval d).map ((see i).map n)) := by
  intro i z
  refine ⟨?_,rfl⟩
  simp only [post, Form.spot, Form.val_post, Reading.co_neu]
  rfl

def short (h : e ≤ d) : Panel P U X e :=
  ⟨fun i => (f.cell i).short h⟩

lemma posts_short (h : e ≤ d) :
    f.Posts (f.short h) (fun i => B.W.down h (see i X)) :=
  fun _ _ => ⟨Form.val_short ..,rfl⟩

def pull (n : Mor Y X) : Panel P U Y d :=
  ⟨fun i => (f.cell i).pull (.neu ((see i).map n))⟩

lemma spots_pull (n : Mor Y X) (z : I → D.Pt) :
    (f.pull n).spots z = (((E).W.eval d).map n).pull (f.spots z) := by
  rw [spots, spots, ← U.bedge_map, ← U.bsub_pull]
  simp only [pull, Form.spot, Form.val_pull, Reading.co_neu]
  rfl

variable {f}

lemma Posts.spots {g : Panel P U Y e} {m} (h : f.Posts g m) (z : I → D.Pt) :
    g.spots z = (U.bedge bb d e X Y m).push (f.spots z) := by
  rw [Panel.spots, Panel.spots, ← U.bsub_push]
  exact congrArg (U.bsub bb e Y) (funext fun i => (h i (z i)).1)

variable (f)

lemma spots_post (n : Mor X Y) (z : I → D.Pt) :
    (f.post n).spots z = (((E).W.eval d).map n).push (f.spots z) := by
  rw [(f.posts_post n).spots, U.bedge_map]

lemma spots_short (h : e ≤ d) (z : I → D.Pt) :
    (f.short h).spots z = ((E).W.down h X).push (f.spots z) := by
  rw [(f.posts_short h).spots, U.bedge_down]

end Panel

/-! ### Uniform transfer -/

/-- An informal limsup bound, not requiring a lower bound. -/
def NearLe (U : UFrame I) (f : I → ℝ) (x : ℝ) : Prop :=
  ∀ ⦃y⦄, x < y → ∀ᶠ i in U.f, f i ≤ y

section

omit [Serre.Available.{0}] [Brew]

variable {f g : I → ℝ} {x y : ℝ}

lemma near_of_lim (h : Tendsto f U.f (𝓝 x)) : NearLe U f x :=
  fun _ h' => h.eventually (ge_mem_nhds h')

lemma NearLe.weaken (h : NearLe U f x) (k : x ≤ y) :
    NearLe U f y :=
  fun _ t => h (k.trans_lt t)

lemma NearLe.add (h : NearLe U f x) (k : NearLe U g y) :
    NearLe U (fun i => f i + g i) (x+y) := by
  intro z hz
  obtain ⟨r,rx,ry⟩ := exists_between (show x < z - y by linarith)
  have v : y < z - r := by linarith
  filter_upwards [h rx, k v] with i hi ki
  linarith

/-- Choosing a violating wave. -/
lemma uniform_all {α : I → Type} [∀ i, Nonempty (α i)]
    {R : ∀ i, α i → Prop}
    (h : ∀ x : ∀ i, α i, ∀ᶠ i in U.f, R i (x i)) :
    ∀ᶠ i in U.f, ∀ z, R i z := by
  classical
  let x i := Classical.epsilon (fun t => ¬ R i t)
  filter_upwards [h x] with i hi z
  by_contra hz
  exact Classical.epsilon_spec (p := fun t => ¬ R i t) ⟨z,hz⟩ hi

end

namespace Panel

/-- Oscillation of bills on the annulus is asymptotically at most ε. -/
def Bill (f : Panel P U X d) (a : Band D) (ε : ℝ) : Prop :=
  ∀ z y : a.Ends I,
    NearLe U (fun i => (f.cell i).bill (pt P (z i)) - (f.cell i).bill (pt P (y i))) ε

lemma bill_iff (f : Panel P U X d) :
    f.Bill a ε ↔ ∀ δ, ε < δ → ∀ᶠ i in U.f, Slack a (f.cell i) δ := by
  constructor
  · intro h δ e
    refine uniform_all fun z => uniform_all fun y => ?_
    exact (h z y e).mono fun _ hi => sub_le_iff_le_add'.mp hi
  · intro h z y δ e
    exact (h δ e).mono fun i hi => sub_le_iff_le_add'.mpr (hi (z i) (y i))

variable {f : Panel P U X d}

lemma Bill.meet (h : f.Bill a ε) {g : Panel P U X d} (k : g.Bill a δ) :
    (f.meet g).Bill a (ε+δ) := by
  intro z y
  simp only [Panel.meet, Form.bill_meet, add_sub_add_comm]
  exact (h z y).add (k z y)

lemma Bill.pull (h : f.Bill a ε) (n : Mor Y X) :
    (f.pull n).Bill a ε := by
  intro z y
  simp only [Panel.pull, Form.bill_pull, add_sub_add_left_eq_sub]
  exact h z y

lemma Bill.weaken (h : f.Bill a ε) (e : ε ≤ δ) : f.Bill a δ :=
  fun z y => (h z y).weaken e

lemma Posts.bill {e : ℝ} {g : Panel P U Y e} {m} (h : f.Posts g m)
    (k : f.Bill a ε)
    (loss : ∀ z y : a.Ends I,
      rk (f.wave z ⊓ (U.bedge bb d e X Y m).ker) ≤
      rk (f.wave y ⊓ (U.bedge bb d e X Y m).ker) + δ)
    : g.Bill a (ε+δ) := by
  have eq i z :
      (g.cell i).bill (pt P z) = (f.cell i).bill (pt P z) -
        rk ((f.cell i).spot z ⊓ (m i).ker) := by
    rw [← eq_sub_iff_add_eq.mp ((g.cell i).spot_length z)]
    rw [(h i z).2, (h i z).1]
    have r := rk_push_add (m i) ((f.cell i).spot z)
    linarith only [r, (f.cell i).spot_length z]
  have l (z : a.Ends I) : Tendsto
      (fun i => rk ((f.cell i).spot (z i) ⊓ (m i).ker)) U.f
      (𝓝 (rk (f.wave z ⊓ (U.bedge bb d e X Y m).ker))) := by
    rw [wave, Panel.spots, ← U.bsub_ker, ← U.bsub_inf]
    exact U.bsub_len bb d X _
  intro z y
  simp_rw [eq]
  conv =>
    arg 2
    ext
    rw [sub_sub_sub_comm, sub_eq_add_neg _ (_ - _), neg_sub]
  exact (k z y).add ((near_of_lim ((l y).sub (l z))).weaken
    (sub_le_iff_le_add'.mpr (loss y z)))

end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
