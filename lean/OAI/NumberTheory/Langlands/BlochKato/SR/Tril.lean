module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Tangent
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reaction
public import OAI.NumberTheory.Langlands.BlochKato.SR.Nest
import OAI.NumberTheory.Langlands.BlochKato.Cal.Support

/-!
# Reading the response on a chart

SR. A calibrated marker port (possibly activated); a probe
heats selected readings. When a combination is determined
by those readings, the response in a frame over the chart
sees no leakage on that combination (in whitened coordinates).
When a column is invisible to the probe there is conversely
no response on that column.
-/

@[expose] public section
noncomputable section

open OAI.Probability.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cal Cov

variable {I κ m n : Type} {q : Filter I} {W : I → Type}
    [∀ i, CommRing (W i)]
    {E : κ → Type} {L : I → Lab finiteKit}
    [Fintype m] [DecidableEq m] [Fintype n]
    {C : Circuit q W E} {p : Cal.Ports L m W}
    {S : Stack E m} {T : Stack E n}
    {t : Probes L} {d : ℝ} {f : Point m → ℝ}

lemma tangent_of (h : Reaction C S p t d f) (F : Frame m) :
    Tangent f d F (response (-f) F) :=
  ⟨h.concave,h.gradient F,h.nonneg F,h.bound F⟩

lemma compress (h : Reaction C S p t d f)
    {B M} (l : C S T B M)
    (hot : ∀ a < d, ∀ᶠ i in q, ∀ x y,
      B i *ᵥ (p i).read x ≠ B i *ᵥ (p i).read y → a ≤ t i x y)
    (F : Frame m) :
    let A := M * F.val
    (-(A * (d • 1 - response (-f) F).val * Aᴴ)).PosSemidef := by
  rw [←neg_sub (response (-f) F)]
  simpa only [show ∀ E : Herm m, (-E).val = -E.val from fun _ => rfl, Matrix.mul_neg, Matrix.neg_mul, neg_neg] using h.lower l hot F

lemma suppress (h : Reaction C S p t d f)
    {B M} (l : C T S B M)
    (cold : ∀ a > 0, ∀ᶠ i in q, ∀ x v, t i x ((p i).shift x (B i *ᵥ v)) ≤ a)
    (F : Frame m) :
    let A := ((F⁻¹ : Frame m).val * M)ᴴ
    (-(A * (response (-f) F).val * Aᴴ)).PosSemidef := by
  simpa using h.upper l cold F

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Heating a whole stack

On a port, specify readings (not necessarily calibrated)
with shifts compatible with the port. We heat their total
or select any subfamily.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cal Cov

variable {I m n : Type} {W : I → Type}
    [∀ i, CommRing (W i)] {L : I → Lab finiteKit}

/-- The whole-stack reading can differ from the port's own reading
by any function of background variables unchanged by shift. -/
structure Glint (p : Cal.Ports L m W) where
  read : ∀ i, L i → m → W i
  law : ∀ i x u, read i ((p i).shift x u) = read i x + u

namespace Glint
variable {p : Cal.Ports L m W} (g : Glint p)

def whole (d : ℝ) : Probes L :=
  fun i => Tone.single (g.read i) d

def part (e : n → m) (d : ℝ) : Probes L :=
  fun i => Tone.single (fun x => g.read i x ∘ e) d

def port : Cal.Ports L m W :=
  fun i => {(p i) with read := g.read i, read_shift := g.law i}

variable [Fintype m] [DecidableEq m] [Fintype n]

lemma whole_heat (d : ℝ) :
    g.whole d = fun i => heat (g.port i) (1 : Matrix m m _) d := by
  funext i
  simp [heat,port,whole]

variable (R : Type) [CommRing R]

def select (e : n → m) : Matrix n m R :=
  Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype n] in
lemma select_vec (e : n → m) (x) : select R e *ᵥ x = x ∘ e := by
  ext i; simp [select,Matrix.mulVec,dotProduct]

omit [Fintype n] in
lemma part_heat (e : n → m) (d : ℝ) :
    g.part e d = fun i => heat (g.port i) (select _ e) d := by
  funext i; simp [heat,port,select_vec, part]

variable {e : n → m}

omit [Fintype n] in
lemma select_on (he : Function.Injective e) : On (select R e) :=
  fun y => ⟨Function.extend e y 0, by rw [select_vec]; ext; exact he.extend_apply ..⟩

variable [∀ i, Finite (W i)] {q : Filter I} {X : I → EN.Geo finiteKit} {r : ℝ}
    (h : WordRate q X r W) {d : ℝ}
include h

lemma moderate (hd : 0 ≤ d) : Moderate q X (g.whole d) := by
  rw [whole_heat]
  exact h.moderate_heat _ (Eventually.of_forall fun _ => on_one) hd

lemma partial_mod (he : Function.Injective e) (hd : 0 ≤ d) :
    Moderate q X (g.part e d) := by
  rw [part_heat]
  exact h.moderate_heat _ (Eventually.of_forall fun _ => select_on _ he) hd

lemma fits_part (he : Function.Injective e) (hd : 0 ≤ d) : Fits q X p (g.part e d) d where
  toModerate := g.partial_mod h he hd
  tempered _ ha := Eventually.of_forall fun i => by
    refine ⟨fun x y => ?_,?_⟩
    · unfold part Tone.single
      split <;> exact ⟨by linarith,by linarith⟩
    · intro x y v
      unfold part Tone.single
      have k : g.read i ((p i).shift x v) ∘ e = g.read i ((p i).shift y v) ∘ e ↔
          g.read i x ∘ e = g.read i y ∘ e := by rw [g.law,g.law]; exact add_left_inj (v ∘ e)
      split
      · rw [ite_eq_left (k.mp ‹_›)]
      · rw [ite_eq_right (mt k.mpr ‹_›)]

lemma fits (hd : 0 ≤ d) : Fits q X p (g.whole d) d :=
  g.fits_part h Function.injective_id hd

lemma lip {j : Reward L m} (hj : JLaw q X r j) (he : Function.Injective e)
    (hd : 0 ≤ d) {a c : ℝ} (ha : 0 ≤ a)
    (hc : Fintype.card m + Fintype.card n * (a^2 - 2*a) = c) (hc' : 0 ≤ c) :
    Lip (d * √c) (j (g.whole d)-j (g.part e (a*d))) := by
  have hb := mul_nonneg ha hd
  apply hj.lip (g.moderate h hd) (g.partial_mod h he hb)
  rw [whole_heat,part_heat]
  filter_upwards [h.reg (n := m),h.reg (n := n)] with i mm nn
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(On.beam_unit (g.port i) (select_on _ he) hb hd).symm.eq,
    (On.beam (g.port i) on_one hd hd).self,(On.beam (g.port i) (select_on _ he) hb hb).self,
    mm,nn,mul_pow,mul_pow,Real.sq_sqrt h.pos.le,Real.sq_sqrt hc',←hc]
  exact le_of_eq (by ring)

end Glint
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Testing three glints

We compare three readings: a main and two auxiliaries.
A combination "main − A·left − B·right" cancels all dependence
on hidden letters in marker coordinates of the calibrated chart
(which may be activated).
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open scoped _root_.Matrix ComplexOrder _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open Cal Cov

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def perched (P : Point α) (x y z : ℝ) : Point (Prong α β) :=
  (scale x P).prod ((scale y 1).prod (scale z 1))

variable {I κ : Type} {q : Filter I} {W : I → Type}
    [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
    {E : κ → Type} {L : I → Lab finiteKit}
    {X : I → EN.Geo finiteKit} {r : ℝ}
    {C : Circuit q W E} {S : Stack E (Prong α β)} {T : Stack E α}
    {p : Cal.Ports L (Prong α β) W} {j : Reward L (Prong α β)}

lemma Glint.estimate [Compression] [q.NeBot]
    (h : WordRate q X r W) (dock : Dockable X r C S j p)
    (g : Glint p) {D M N} (wire : C S T D (claws M N))
    (kill : ∀ᶠ i in q, ∀ x y, g.read i x = g.read i y →
      D i *ᵥ (p i).read x = D i *ᵥ (p i).read y)
    {F : Frame α} {x y c} (m : ‖whisk F (y-x) M‖ ≤ c) (n : ‖whisk F (y-x) N‖ ≤ c)
    {d u} (hd : 0 ≤ d) (hu : 0 ≤ u) :
    let a := amplify c
    let s := (a-1)⁻¹
    let Δ t b c e :=
      j t (perched (F • (1 : Point α)) (x+b) (y+c) (y+e)) -
        j t (perched (F • (1 : Point α)) x y y)
    Δ (g.part Sum.inl (d/2)) u (2*u) (2*u) + u*d/2 * Fintype.card α ≤
      u * (a-1) * ((a*d * Fintype.card β - Δ (g.part Prong.left (a*d)) s (-1) s) +
                   (a*d * Fintype.card β - Δ (g.part Prong.right (a*d)) s s (-1))) := by
  intro a s Δ
  have ha : 1 < a := one_lt_amplify c
  have na : 0 ≤ a := le_trans zero_le_one ha.le
  have react := Compression.reaction h dock (g.fits h hd)
  have tac := tangent_of react (nest β x y F)
  have pin := whisk_compress tac.room (compress react wire (fun _ b =>
    kill.mono fun i eq x y e => by
      rw [whole,Tone.single,ite_eq_right (mt (eq x y) e)]
      exact b.le) _) m n
  have pos x y z : 0 ≤ triples α β x y z := by unfold triples; positivity
  have t := tac.compare ha pin
    (g.lip h dock.law Sum.inl_injective hd (a := 1/2) (by norm_num) ?_ (pos ..))
    (g.lip h dock.law (show Function.Injective Prong.left from
      Sum.inr_injective.comp Sum.inl_injective) hd na ?_ (pos ..))
    (g.lip h dock.law (show Function.Injective Prong.right from
      Sum.inr_injective.comp Sum.inr_injective) hd na ?_ (pos ..)) hu
  · rw [←show 1/2*d = d/2 by ring]
    simpa only [nest_origin,steer_nest,Δ,perched,s] using t
  all_goals simp [triples,Prong]; ring


/-- If cooling the main marker has bounded reward limit for some probe,
that reward is already constant along the cooling line. -/
lemma perch_frozen {f : Point (Prong α β) → ℝ} {d}
    (h : ∀ F, Tangent f d F (response (-f) F))
    (F : Frame α) (y z) {b : ℝ}
    (l : ∀ᶠ x in atTop, b ≤ f (perched (F • (1 : Point α)) x y z)) :
    ∀ x x', f (perched (F • (1 : Point α)) x y z) = f (perched (F • (1 : Point α)) x' y z) := by
  let k x := f (perched (F • (1 : Point α)) x y z)
  suffices e : ∀ x t, k t ≤ k x from fun x t => le_antisymm (e t x) (e x t)
  intro x
  let G : Frame (Prong α β) := (spread x F).prod ((spread y 1).prod (spread z 1))
  let w := ink (response (-f) G) Sum.inl
  have row (t : ℝ) :
      G • diag (triad t 0 0 : Prong α β → ℝ) = perched (F • (1 : Point α)) (x+t) y z := by
    have e : diag (triad t 0 0 : Prong α β → ℝ) =
        (scale t 1).prod ((scale 0 1).prod (scale 0 1)) := by
      simp only [Cov.scale_one]
      apply Point.ext
      ext (i|i|i) (j|j|j) <;> simp [Point.val_prod,val_diag,Matrix.diagonal_apply,triad,Matrix.one_apply]
    simp only [e,G,Cov.prod_smul_prod,spread_smul,one_smul,←Cov.scale_smul,←Cov.scale_add,
      zero_add,perched]
    rw [add_comm t]
  have zero : G • (1 : Point (Prong α β)) = perched (F • (1 : Point α)) x y z := by
    simpa only [show (triad 0 0 0 : Prong α β → ℝ) = 0 by
      ext (_|_|_) <;> rfl,diag_zero,add_zero] using row 0
  have e (t) : k t - k x ≤ -(w*(t-x)) := by
    have u := (h G).secant (triad (t-x) 0 0)
    rw [row,add_sub_cancel,zero] at u
    simpa [triad,k,w,ink,Finset.sum_mul] using u
  have a : w = 0 := by
    refine le_antisymm ?_ ((h G).gain_nonneg _)
    by_contra! o
    obtain ⟨t,l,t'⟩ := (l.and (eventually_gt_atTop ((k x - b)/w + x))).exists
    have d : k x - b < (t-x)*w := (div_lt_iff₀ o).mp (by linarith)
    change b ≤ k t at l
    linarith [e t]
  simpa [a] using e

/-- Comparison on the three single readouts, without moving the other markers. -/
def Sampled (x y c mass auxMass : ℝ) (f l v : ℝ → ℝ → ℝ) : Prop :=
  ∀ d, 0 < d → ∀ u, 0 ≤ u →
    let b := 2*amplify c*d
    f d (x+u) - f d x + u*d*mass ≤
      u * (amplify c-1) * ((b*auxMass - (l b (y-1) - l b y)) +
                            (b*auxMass - (v b (y-1) - v b y)))

/-- Identities the joint chart needs, at points shaped as a perch.
`aux`: we only need to identify auxiliary rewards as the main block
goes cold. This matters if the main marker is activated. -/
structure Perchings (r : ℝ) (j : Reward L (Prong α β))
    (g : Glint p) (P : Point α) (f l v : ℝ → ℝ → ℝ) : Prop where
  main {d} : 0 < d → ∃ e : ℝ, ∀ x y z,
    j (g.part Sum.inl d) (perched P x y z) * r = f d x + e
  aux {d} : 0 < d → ∃ e e' : ℝ, ∀ y z,
    Tendsto (fun x => j (g.part Prong.left d) (perched P x y z) * r) atTop (𝓝 (l d y + e)) ∧
    Tendsto (fun x => j (g.part Prong.right d) (perched P x y z) * r) atTop (𝓝 (v d z + e'))

lemma Glint.samples [Compression] [q.NeBot]
    (h : WordRate q X r W) (dock : Dockable X r C S j p)
    (g : Glint p) {D M N} (wire : C S T D (claws M N))
    (kill : ∀ᶠ i in q, ∀ x y, g.read i x = g.read i y →
      D i *ᵥ (p i).read x = D i *ᵥ (p i).read y)
    {F : Frame α} {x y c} (m : ‖whisk F (y-x) M‖ ≤ c) (n : ‖whisk F (y-x) N‖ ≤ c)
    {f l v} (perch : Perchings r j g (F • 1) f l v) :
    Sampled x y c (Fintype.card α * r) (Fintype.card β * r) f l v := by
  intro d hd u hu b
  have hb : 0 < b := by
    have ha := one_lt_amplify c
    unfold b; positivity
  let P := F • (1 : Point α)
  obtain ⟨k,mk⟩ := perch.main hd
  obtain ⟨i,n',vv⟩ := perch.aux hb
  have lift {e : β → Prong α β} (he : Function.Injective e) {y z o}
      (a : Tendsto (fun x => j (g.part e b) (perched P x y z) * r) atTop (𝓝 o)) (x) :
      j (g.part e b) (perched P x y z) * r = o := by
    have react := Compression.reaction h dock (g.fits_part h he hb.le)
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds a
      (Eventually.of_forall fun t => congrArg (· * r)
        (perch_frozen (tangent_of react) F y z (b := (o-1)/r) ?_ x t))
    filter_upwards [a.eventually_const_le (show o-1 < o by linarith)] with x hx
    exact (div_le_iff₀ h.pos).mpr hx
  have L y z := lift (e := Prong.left) (Sum.inr_injective.comp Sum.inl_injective) (vv y z).1
  have R y z := lift (e := Prong.right) (Sum.inr_injective.comp Sum.inr_injective) (vv y z).2
  have e := g.estimate h dock wire kill m n (show 0 ≤ 2*d by positivity) hu
  simp only [show amplify c*(2*d) = b by unfold b; ring, show 2*d/2 = d by ring] at e
  let s := (amplify c-1)⁻¹
  rw [sub_eq_add_neg y 1]
  have := h.pos
  linear_combination r*e - mk (x+u) (y+2*u) (y+2*u) + mk x y y -
    u*(amplify c-1)*(L (y+ -1) (y+s) (x+s) - L y y x + R (y+s) (y+ -1) (x+s) - R y y x)

end OAI.NumberTheory.Langlands.BlochKato.SR
