module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Therm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Boxes

/-!
# Smoothness by graded plots

We prove finite-order smoothness of the renderer and its linearization
on the scale of C spaces, by bounds on divided differences on cubes.
This is crude regularity (with a loss per order), not a gain as in the
Sobolev secant estimates.

A convenient representation of a cube is recursive. For a cube of
positive dimension we require bounds on two faces, and on their
normalized difference, all of dimension one lower. In addition, we
can require the two faces to have an extra derivative in the estimates
at this lower dimension. `Plot` supports such a graded bound.

* Calculus of plots (through composition of functions into spaces
  of jets).
* Inverse bound: Peel away one cube dimension. The divided difference
  satisfies another equation for `A`. On its right hand side is
  a term `L` involving the solution, a term losing one derivative; but
  this only involves a face of the solution cube, already controlled with
  an extra derivative at lower cube dimension!
* Preparation of the coefficient plots.
* Smoothness: bridge with gauge boxes; finish `BoxAPI`.

Cf. V.C1.4–1.5 on regularity of the gas renderer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Damping.Driver

/-! ## Plot calculus -/

abbrev Grid := List (Hy ℝ)
abbrev Tree (E : Type*) := List Bool → Hy E

section Calculus

variable {E F G : Type*}

def side (b : Bool) (x : Tree E) : Tree E :=
  fun v => x (b :: v)

variable [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

def jump (s : Hy ℝ) (x : Tree E) : Tree E :=
  fun v => s • (side true x v - side false x v)

/-- Bound `P` on all face coefficients. Its grade is the codimension.
Entries of the grid are inverse lengths. -/
def Plot (P : ℕ → Hy E → Prop) : Grid → Tree E → Prop
  | [], x => P 0 (x [])
  | s :: l, x =>
      (∀ b, Plot (fun i => P (i+1)) l (side b x)) ∧ Plot P l (jump s x)

abbrev FlatPlot (P : Hy E → Prop) := Plot (fun _ => P)

variable {P P' : ℕ → Hy E → Prop} {Q : ℕ → Hy F → Prop} {R : ℕ → Hy G → Prop}
  {l : Grid} {s : Hy ℝ} {x x' : Tree E} {y : Tree F}

abbrev Graded (P : ℕ → Hy E → Prop) (j : ℕ) := Plot (fun i => P (j+i))

namespace Plot

theorem nil : Plot P [] x ↔ P 0 (x []) := by rw [Plot]

theorem cons : Plot P (s :: l) x ↔
    (∀ b, Plot (fun i => P (i+1)) l (side b x)) ∧ Plot P l (jump s x) := by rw [Plot]

theorem rise {j : ℕ} :
    Graded P j (s :: l) x ↔
      (∀ b, Graded P (j+1) l (side b x)) ∧ Graded P j l (jump s x) := by
  unfold Graded
  rw [cons]
  simp only [Nat.succ_add]
  rfl

theorem congr_rel (hx : Plot P l x) (ρ : Hy E → Hy E → Prop)
    (hd : ∀ (s : Hy ℝ) (a b a' b' : Hy E), ρ a a' → ρ b b' → ρ (s • (b - a)) (s • (b' - a')))
    (h : ∀ i (a b : Hy E), ρ a b → P i a → P i b)
    (he : ∀ v, ρ (x v) (x' v)) :
    Plot P l x' := by
  induction l generalizing P x x' with
  | nil => exact nil.mpr (h _ _ _ (he _) (nil.mp hx))
  | cons s l ih =>
    obtain ⟨ha, hb⟩ := cons.mp hx
    exact cons.mpr ⟨fun b => ih (ha b) (fun _ => h _) (fun _ => he _),
      ih hb h (fun _ => hd s _ _ _ _ (he _) (he _))⟩

theorem congr (hx : Plot P l x) (h : ∀ i (a b : Hy E), P i a → Ev (a = b) → P i b)
    (he : ∀ v, Ev (x v = x' v)) :
    Plot P l x' :=
  hx.congr_rel (fun (a b : Hy E) => Ev (a = b))
    (fun s _ _ _ _ ha hb => filter_all _ => congrArg₂ (fun a b => s • (b - a)) ¡ha ¡hb)
    (fun _ _ _ he ha => h _ _ _ ha he) he

theorem mono (hx : Plot P l x) (h : ∀ i ≤ l.length, ∀ a : Hy E, P i a → P' i a) :
    Plot P' l x := by
  induction l generalizing P P' x with
  | nil => exact nil.mpr (h _ le_rfl _ (nil.mp hx))
  | cons s l ih =>
    obtain ⟨ha, hb⟩ := cons.mp hx
    exact cons.mpr ⟨fun b => ih (ha b) (fun i hi => h (i+1) (Nat.succ_le_succ hi)),
      ih hb (fun i hi => h i (Nat.le_succ_of_le hi))⟩

theorem change (hx : Plot P l x) (he : ∀ v, ∀ [UIdx], x' v = x v) :
    Plot P l x' := by
  have : x' = x := by funext v i; exact he v
  rwa [this]

theorem map₂ (hx : Plot P l x) (hy : Plot Q l y) (f : Hy (E → F → G))
    (hf : ∀ [UIdx] (s : ℝ) a b c d, s • (f c d - f a b) = f (s • (c - a)) (s • (d - b)))
    (h : ∀ i (a : Hy E) (b : Hy F), P i a → Q i b → R i (f a b)) :
    Plot R l (fun v => f (x v) (y v)) := by
  induction l generalizing P Q R x y with
  | nil => exact nil.mpr (h _ _ _ (nil.mp hx) (nil.mp hy))
  | cons s l ih =>
    obtain ⟨hu, hd⟩ := cons.mp hx
    obtain ⟨hu', hd'⟩ := cons.mp hy
    refine cons.mpr ⟨fun b => ih (hu b) (hu' b) (fun _ => h _), ?_⟩
    exact (ih hd hd' h).change (fun _ _ => hf ..)

theorem map (hx : Plot P l x) (f : Hy (E → F))
    (hf : ∀ [UIdx] (s : ℝ) a b, s • (f b - f a) = f (s • (b - a)))
    (h : ∀ i (a : Hy E), P i a → Q i (f a)) :
    Plot Q l (fun v => f (x v)) :=
  hx.map₂ hx (fun a _ => f a) (fun _ _ _ _ _ => hf ..)
    (fun _ _ _ ha _ => h _ _ ha)

protected theorem sub (hx : Plot P l x) (hx' : Plot P l x')
    (h : ∀ i (a b : Hy E), P i a → P i b → P i (a - b)) :
    Plot P l (fun v => x v - x' v) :=
  hx.map₂ hx' (· - ·) (by intros; rw [← smul_sub]; congr 1; abel) h

protected theorem add (hx : Plot P l x) (hx' : Plot P l x')
    (h : ∀ i (a b : Hy E), P i a → P i b → P i (a + b)) :
    Plot P l (fun v => x v + x' v) :=
  hx.map₂ hx' (· + ·) (by intros; rw [← smul_add]; congr 1; abel) h

/-- Bilinear operation with grade control. -/
theorem bi (hx : Plot P l x) (hy : Plot Q l y) (f : Hy (E → F → G))
    (hf : ∀ [UIdx] (s : ℝ) a b c d, s • (f c d - f a b) =
      f (s • (c - a)) b + f c (s • (d - b)))
    (ha : ∀ i (a b : Hy G), R i a → R i b → R i (a + b))
    (h : ∀ i j k, i ≤ j → i ≤ k → ∀ a : Hy E, ∀ b : Hy F, P j a → Q k b → R i (f a b)) :
    Plot R l (fun v => f (x v) (y v)) := by
  induction l generalizing P Q R x y with
  | nil => exact nil.mpr (h _ _ _ le_rfl le_rfl _ _ (nil.mp hx) (nil.mp hy))
  | cons s l ih =>
    obtain ⟨hu, hd⟩ := cons.mp hx
    obtain ⟨hu', hd'⟩ := cons.mp hy
    refine cons.mpr ⟨fun b => ih (hu b) (hu' b) (fun _ => ha _)
      (fun _ _ _ h₁ h₂ => h _ _ _ (Nat.succ_le_succ h₁) (Nat.succ_le_succ h₂)), ?_⟩
    have h₁ := ih hd (hu' false) ha (fun _ _ _ a b => h _ _ _ a (Nat.le_succ_of_le b))
    have h₂ := ih (hu true) hd' ha (fun _ _ _ a b => h _ _ _ (Nat.le_succ_of_le a) b)
    exact (h₁.add h₂ ha).change (fun _ _ => hf ..)

end Plot

end Calculus

section Jets

open scoped FastInstances.Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {j : ℕ} {l : Grid}
  {x y : Tree (Pt → E)}

abbrev JPlot (b : Budget) (j : ℕ) : Grid → Tree (Pt → E) → Prop :=
  FlatPlot (fun f => JetAt b j 1 f 0)

namespace JPlot

theorem congr (hx : JPlot b j l x) (h : ∀ v, Ev (y v =ᶠ[𝓝 0] x v)) : JPlot b j l y :=
  hx.congr_rel (fun f g => Ev (g =ᶠ[𝓝 0] f))
    (fun s _ _ _ _ ha hb => filter_all _ => (¡hb |>.sub ¡ha).const_smul s)
    (fun _ _ _ he ha => ha.congr he) h

theorem pair {z : Tree (Pt → F)} (hx : JPlot b j l x) (hz : JPlot b j l z) :
    JPlot b j l (fun v => fun t => (x v t, z v t)) :=
  hx.map₂ hz (fun a c t => (a t, c t)) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ ha hc => ha.prodMk hc)

theorem apply_clm (hx : JPlot b j l x)
    {m : Tree (Pt → E →L[ℝ] F)} (hm : JPlot b j l m) :
    JPlot b j l (fun v => fun t => m v t (x v t)) := by
  refine hm.bi hx (fun a d t => a t (d t)) ?_
    (fun _ _ _ ha hb => ha.add hb)
    (fun _ _ _ _ _ _ _ ha hd =>
      (ha.clm_apply hd (.const _)).mono (.of_ev_eq (.of_forall (one_mul _))))
  intros
  funext
  simp [smul_sub]

theorem smooth [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hx : JPlot b j l x) (hv : ∀ v, JetAt Budget.base j 1 (x v) 0)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    JPlot b j l (fun v => fun t => f (x v t)) := by
  induction l generalizing E F with
  | nil => exact Plot.nil.mpr (hot hf (hv _))
  | cons s l ih =>
    obtain ⟨ha, hd⟩ := Plot.cons.mp hx
    refine Plot.cons.mpr ⟨fun i => ih (ha i) (fun _ => hv _) hf, ?_⟩
    have hg := ih (pair (ha true) (ha false)) (fun _ => (hv _).prodMk (hv _)) (chord_cd hf)
    refine (apply_clm hd hg).change ?_
    intro v n
    funext t
    let r := x (true :: v) t
    let w := x (false :: v) t
    change s • (f r - f w) = chord f (r, w) (s • (r - w))
    rw [map_smul, chord_sub hf]

end JPlot

end Jets

/-! ## Graded inverse estimate -/

abbrev KPlot (a : Band) := Graded (fun i => KBound a i 1)
abbrev ZPlot (a : Band) := Graded (fun i => ZBound a i 1)
abbrev OPlot (a : Band) := Graded (fun i => OBound a i 1)

variable {a : Band} {i j ℓ : ℕ} {l : Grid}
  {d e : Tree Seed} {k : Tree Coeff}

section Inverse

variable {u : Tree Ans} {w w' : Tree Triple}

theorem KPlot.lower (hk : KPlot a j l k) (h : i ≤ j) : KPlot a i l k :=
  hk.mono (fun _ _ _ hk => hk.lower (by omega))

theorem KPlot.feed (hk : KPlot a j l k) : ZPlot a j l (fun v => feed (k v)) :=
  hk.map Cabin.feed (by simp) (fun _ _ hk => hk.feed)

theorem ZPlot.sub (h : ZPlot a j l w) (h' : ZPlot a j l w') :
    ZPlot a j l (fun v => w v - w' v) :=
  Plot.sub h h' (fun _ _ _ h h' => h.sub h')

theorem ZPlot.congr (h : ZPlot a j l w) (he : ∀ v, Ev (w v = w' v)) :
    ZPlot a j l w' :=
  Plot.congr h (fun _ _ _ h => h.congr) he

theorem KPlot.act (hk : KPlot a j l k) (hs : a.Soft) (hu : OPlot a (j+1) l u) :
    ZPlot a j l (fun v => L (k v) (u v)) :=
  hk.bi hu (fun k u => L k u) (by simp [smul_sub])
    (fun _ _ _ h h' =>
      ⟨h.launch.add h'.launch, h.force.add h'.force, h.stress.add h'.stress⟩)
    (fun _ _ _ _ _ _ _ hk hu =>
      (hk.lower (by omega)).act_soft hs (hu.lower (by omega)) .one_right)

variable [GasAPI]

theorem plot_back (hs : a.Soft) (hj : j + l.length ≤ i)
    (hd : ∀ v, Thermal a i ℓ (d v))
    (hk : KPlot a j l (fun v => coeff ℓ (d v)))
    (hu : ∀ v, Ev (Admissible (u v)))
    (hz : ZPlot a j l (fun v => A (coeff ℓ (d v)) (u v))) :
    OPlot a j l u := by
  induction l generalizing j d u with
  | nil => exact Plot.nil.mpr (((hd _).lower hj).back (hu _) (Plot.nil.mp hz))
  | cons s l ih =>
    obtain ⟨hk, dk⟩ := Plot.rise.mp hk
    obtain ⟨hz, dz⟩ := Plot.rise.mp hz
    rw [List.length_cons] at hj
    have faces (b) : OPlot a (j+1) l (side b u) :=
      ih (d := side b d) (by omega) (fun _ => hd _) (hk b) (fun _ => hu _) (hz b)
    refine Plot.rise.mpr ⟨faces,
      ih (d := side true d) (by omega) (fun _ => hd _)
        (KPlot.lower (hk true) j.le_succ) ?_ ?_⟩
    · exact fun v => filter_all _ =>
        ((¡(hu (true :: v))).sub ¡(hu (false :: v))).smul s
    · exact (ZPlot.sub dz (KPlot.act dk hs (faces false))).change (fun _ _ => A_delta ..)

theorem plot_output (hs : a.Soft) (hj : j + l.length ≤ i)
    (hd : ∀ v, Thermal a i ℓ (d v))
    (hk : KPlot a j l (fun v => coeff ℓ (d v))) :
    OPlot a j l (fun v => output ℓ (d v)) :=
  plot_back hs hj hd hk (fun v => (hd v).trip.mono Trip.adm)
    (hk.feed.congr (fun v => (hd v).trip.mono fun h => h.equation.symm))

theorem plot_dOutput (hs : a.Soft) (hj : j + 1 + l.length ≤ i)
    (hd : ∀ v, Thermal a i ℓ (d v)) (he : ∀ v, Loaded ℓ (e v))
    (hk : KPlot a (j+1) l (fun v => coeff ℓ (d v)))
    (hk' : KPlot a j l (fun v => dCoeff ℓ (d v) (e v))) :
    OPlot a j l (fun v => dOutput ℓ (d v) (e v)) :=
  let t v := (hd v).variation (he v)
  plot_back hs (by omega) hd (hk.lower j.le_succ) (fun v => (t v).mono Variation.adm)
    ((hk'.feed.sub (hk'.act hs (plot_output hs hj hd hk))).congr
      (fun v => (t v).mono fun h => h.equation.symm))

end Inverse

/-! ## Coefficient plots -/

abbrev LaunchPlot (a : Band) (i : ℕ) : Grid → Tree Launch → Prop :=
  FlatPlot (PBound a i 1)

abbrev PrepPlot (a : Band) (i : ℕ) : Grid → Tree Seed → Prop :=
  FlatPlot (Prep a i 1)

section Coefficients

variable {z : Hy Pt}
  {K : Set (EAlg.Ten ℝ)} {f : Mark → Co}

namespace LaunchPlot

variable {x y : Tree Launch}

theorem mul (hx : LaunchPlot a i l x) (hy : LaunchPlot a i l y) :
    LaunchPlot a i l (fun v => x v * y v) :=
  hx.bi hy (· * ·) (by intros; funext t p; simp; ring)
    (fun _ _ _ h h' => h.add h')
    (fun _ _ _ _ _ _ _ h h' => h.mul h' .one_right)

theorem twice (hx : LaunchPlot a i l x) :
    LaunchPlot a i l (fun v => (2 : ℝ) • x v) :=
  hx.map ((2 : ℝ) • ·) (by intros; rw [← smul_sub, smul_comm])
    (fun _ _ h => h.twice)

theorem input (hx : LaunchPlot a i l x) :
    LaunchPlot a i l (fun v => input ℓ (x v)) := by
  by_cases h : ℓ = 1
  · simpa only [Gas.input, ite_eq_left h, sq] using hx.mul hx
  · simpa only [Gas.input, ite_eq_right h]

theorem dInput (hx : LaunchPlot a i l x) (hy : LaunchPlot a i l y) :
    LaunchPlot a i l (fun v => dInput ℓ (x v) (y v)) := by
  by_cases h : ℓ = 1
  · simpa only [Gas.dInput, ite_eq_left h] using (hx.mul hy).twice
  · simpa only [Gas.dInput, ite_eq_right h]

end LaunchPlot

theorem PrepPlot.launch (hd : PrepPlot a i l d) :
    LaunchPlot a i l (fun v => (d v).2) :=
  hd.map Prod.snd (fun _ _ _ => rfl) (fun _ _ h => h.launch)

theorem PrepPlot.to_dCloud (hd : PrepPlot a i l d) (hz : Ev (z ∈ Driver.shell)) :
    JPlot a.b i l (fun v => dCloud a z (d v).1) :=
  hd.map (fun d => dCloud a z d.1) (by simp)
    (fun _ _ h => h.metric.dCloud (hz.mono fun h => h.1))

theorem PrepPlot.to_cloud (hd : PrepPlot a i l d) (hw : ∀ v, Air a i (d v).1)
    (hz : Ev (z ∈ Driver.shell)) :
    JPlot a.b i l (fun v => cloud a z (d v).1) := by
  induction l generalizing d with
  | nil => exact Plot.nil.mpr (jet_up (air_cloud (hw _) hz))
  | cons s l ih =>
    obtain ⟨hs, hj⟩ := Plot.cons.mp hd
    refine Plot.cons.mpr ⟨fun b => ih (hs b) (fun _ => hw _),
      (PrepPlot.to_dCloud hj hz).change ?_⟩
    intro v n
    let g := (d (false :: v)).1
    let g' := (d (true :: v)).1
    funext t
    let y := pc a.B z t
    change s • (mark g' y - mark g y) = dMark y (s • (g' - g))
    rw [map_smul, mark_sub]

theorem plot_pack (hl : LaunchPlot a i l (fun v => (k v).1))
    (hc : ∀ z : Hy Pt, Ev (z ∈ Driver.shell) →
      JPlot a.b i l (fun v => fun t => (k v).2 (pc a.B z t))) :
    FlatPlot (KBound a i 1) l k := by
  induction l generalizing k with
  | nil => exact Plot.nil.mpr ⟨Plot.nil.mp hl, fun _ hz => Plot.nil.mp (hc _ hz)⟩
  | cons s l ih =>
    obtain ⟨hl, hd⟩ := Plot.cons.mp hl
    exact Plot.cons.mpr ⟨fun b => ih (hl b) (fun _ hz => (Plot.cons.mp (hc _ hz)).1 b),
      ih hd (fun _ hz => (Plot.cons.mp (hc _ hz)).2)⟩

theorem kplot (hj : j + l.length ≤ i) (hl : LaunchPlot a i l (fun v => (k v).1))
    (hc : ∀ z : Hy Pt, Ev (z ∈ Driver.shell) →
      JPlot a.b i l (fun v => fun t => (k v).2 (pc a.B z t))) :
    KPlot a j l k :=
  (plot_pack hl hc).mono (fun _ _ _ h => h.lower (by omega))

theorem PrepPlot.to_coeff (hd : PrepPlot a i l d) (hw : ∀ v, Air a i (d v).1)
    (hj : j + l.length ≤ i) (hf : Reader K f) (hk : ∀ v, Holds K (d v).1) :
    KPlot a j l (fun v => coeff ℓ (d v)) :=
  kplot hj (hd.launch.input (ℓ := ℓ)) fun _ hz =>
    ((hd.to_cloud hw hz).smooth (fun v => air_cloud (hw v) hz) hf.cd).congr
      (fun v => reader_co (d := d v) hf (hk v) hz)

theorem PrepPlot.to_dCoeff (hd : PrepPlot a i l d) (hw : ∀ v, Air a i (d v).1)
    (he : PrepPlot a i l e)
    (hj : j + l.length ≤ i) (hf : Reader K f) (hk : ∀ v, Holds K (d v).1) :
    KPlot a j l (fun v => dCoeff ℓ (d v) (e v)) :=
  kplot hj (hd.launch.dInput (ℓ := ℓ) he.launch) fun _ hz =>
    ((he.to_dCloud hz).apply_clm ((hd.to_cloud hw hz).smooth
      (fun v => air_cloud (hw v) hz) (hf.cd.fderiv_right (by simp)))).congr
        (fun v => reader_d (d := d v) hf (hk v) hz)

end Coefficients

/-! ## Bridge with gauge boxes -/

section Box

structure Cut (b : Hy Box) (l : Grid) (J : Tree (Finset ℕ)) : Prop where
  valid v : Ev (J v ⊆ b.axes)
  bound_iff {E : Type} [AddCommGroup E] [Module ℝ E]
      {B : Budget} {p : Gauge E} {x : Hy (Cu E)} :
    p.Valid → (x ≲g[B, p.box b] 1 ↔
      FlatPlot (fun z => z ≲g[B, p] 1) l (fun v => vertex (J v) x))

variable {b : Hy Box} {J : Tree (Finset ℕ)} {r : Hy ℕ}

theorem Cut.empty (h : Ev (b.axes = ∅)) :
    Cut b [] (fun _ => ∅) where
  valid _ := .of_forall (by intro; exact Finset.empty_subset _)
  bound_iff hp := by rw [hp.evValid.box_empty h, FlatPlot, Plot.nil]

def extendCut (r : Hy ℕ) (J : Tree (Finset ℕ)) : Tree (Finset ℕ)
  | [] => ∅
  | false :: v => J v
  | true :: v => J v ∪ {r}

theorem peel_normalized {E : Type} [AddCommGroup E] [Module ℝ E]
    {B : Budget} {p : Gauge E} {x : Hy (Cu E)}
    (hp : p.Valid) (hr : Ev (r ∈ b.axes)) :
    x ≲g[B, p.box b] 1 ↔
      x ≲g[B, p.box (b.erase r)] 1 ∧
      cshift {r} x ≲g[B, p.box (b.erase r)] 1 ∧
      (b.len r)⁻¹ • (cshift {r} x - x) ≲g[B, p.box (b.erase r)] 1 := by
  have hv := hp.evValid
  have hw := hv.box (b.erase r)
  constructor
  · intro hx
    obtain ⟨hx₀, hd⟩ := (hv.box_peel_iff hr).mp hx
    have hs := hx.box_shift hv (hr.mono Finset.singleton_subset_iff.mpr)
    refine ⟨hx₀, ((hv.box_peel_iff hr).mp hs).1, ?_⟩
    refine (hw.smul .rfl hd).trans (.of_ev_eq (.of_forall ?_))
    intro
    rw [one_mul, inv_mul_cancel₀ (b.pos r).ne']
  · rintro ⟨hx, _, hd⟩
    refine (hv.box_peel_iff hr).mpr ⟨hx, ?_⟩
    have hs := hw.smul (.refl (b.len r)) hd
    simp only [one_mul, mul_one] at hs ⊢
    exact hs.congr (.of_forall (smul_inv_smul₀ (b.pos r).ne' _))

theorem Cut.extend (hr : Ev (r ∈ b.axes)) (h : Cut (b.erase r) l J) :
    Cut b (((fun [UIdx] => (b.len r)⁻¹) : Hy ℝ) :: l) (extendCut r J) where
  valid v := by
    have hx w : Ev (J w ⊆ b.axes) := by
      filter_upwards [h.valid w] with i hi
      exact Finset.Subset.trans hi (Finset.erase_subset ..)
    match v with
    | [] => exact .of_forall (by intro; exact Finset.empty_subset _)
    | false :: v => exact hx v
    | true :: v =>
      filter_upwards [hx v, hr] with i hv hi
      exact Finset.union_subset hv (Finset.singleton_subset_iff.mpr hi)
  bound_iff hp := by
    rw [peel_normalized hp hr, h.bound_iff hp, h.bound_iff hp, h.bound_iff hp]
    symm
    refine Plot.cons.trans ?_
    rw [Bool.forall_bool, and_assoc]
    rfl

theorem exists_cut {D : ℕ} (h : Ev (b.dim ≤ D)) :
    ∃ l J, Cut b l J ∧ l.length ≤ D := by
  induction D generalizing b with
  | zero =>
    exact ⟨_, _, Cut.empty (h.mono fun h => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)), le_rfl⟩
  | succ D ih =>
    by_cases he : Ev (b.axes = ∅)
    · exact ⟨_, _, Cut.empty he, Nat.zero_le _⟩
    have hn : Ev (∃ r, r ∈ b.axes) := (ev_not.mpr he).mono Finset.nonempty_iff_ne_empty.mpr
    obtain ⟨r, hr⟩ := ev_exists.mp hn
    have hh : Ev ((b.erase r).dim ≤ D) := by
      filter_upwards [h, hr] with n h hr
      unfold Box.dim at *
      rw [Box.axes_erase, Finset.card_erase_of_mem hr]
      omega
    obtain ⟨_, _, hc, hl⟩ := ih hh
    exact ⟨_, _, hc.extend hr, Nat.succ_le_succ hl⟩

end Box

/-! ## Smoothness -/

variable {D : ℕ} {b : Hy Box} {J : Tree (Finset ℕ)}
  {u v : Hy Seed} {x y : Hy (Cu Seed)}

theorem Cut.prep (h : Cut b l J) (hx : x ≲g[a.b, (srcG ℓ (i+1)).box b] 1) :
    PrepPlot a i l (fun v => vertex (J v) x) :=
  ((h.bound_iff srcG_valid).mp hx).mono (fun _ _ _ h => .of_src h)

theorem Cut.out (h : Cut b l J) (hs : a.Soft) {z : Hy (Cu Ans)}
    (hz : OPlot a j l (fun v => vertex (J v) z)) :
    z ≲g[a.b, (outG j).box b] 1 :=
  (h.bound_iff outG_valid).mpr (hz.mono (fun _ _ _ h => (h.lower (by omega)).gauge hs))

theorem soft_box (ha : a.Soft) (hu : u ≲g[srcG ℓ i] a.B)
    (hx : x - u ≺₀g[(srcG ℓ i).box b] 1) :
    x ≲g[a.b, (srcG ℓ i).box b] 1 :=
  let h := srcG_valid (ℓ := ℓ) (k := i) |>.evValid
  ((h.box b).add (hx.bound.mono (Budget.base_le _))
    ((soft_bound ha hu).const_box h b)).congr
      (.of_forall (by intro; funext; exact sub_add_cancel ..))

theorem reader_family {I : Type} (P : Hy (I → Prop)) (g : Hy (I → Tensor))
    (h : ∀ t : Hy I, Ev (P t) → Modeled Base (g t)) :
    ∃ K f, Reader K f ∧ ∀ t : Hy I, Ev (P t) → Holds K (g t) := by
  obtain ⟨K, hs, hk, he⟩ := compact_range open_sliced
    (fun p : I × V 4 => P p.1 ∧ p.2 ≠ 0) (fun p => g p.1 p.2)
    (fun _ hp => (modeled_point (h _ (hp.mono And.left)) (hp.mono And.right)).1)
  obtain ⟨f, hf⟩ := reader hk hs
  exact ⟨K, f, hf, fun t ht => filter_all _ => fun x hx => (¡he) (t, x) ⟨¡ht, hx⟩⟩

variable [GasAPI]

theorem Mild.box (h : Mild a (j+D+8) ℓ u) (hb : Ev (b.dim ≤ D))
    (hx : x - u ≺₀g[(srcG ℓ (j+D+8)).box b] 1) :
    output ℓ x ≲g[a.b, (outG j).box b] 1 ∧
    (∀ y : Hy (Cu Seed), y ≲g[a.b, (srcG ℓ (j+D+8)).box b] 1 →
      dOutput ℓ x y ≲g[a.b, (outG j).box b] 1) := by
  obtain ⟨l, J, hc, hl⟩ := exists_cut hb
  have ht (s : Hy (Finset ℕ)) (hs : Ev (s ⊆ b.axes)) : Thermal a (j+D+7) ℓ (vertex s x) :=
    (h.near (hx.vertex hs)).thermal le_rfl
  obtain ⟨K, f, hf, hk⟩ := reader_family (· ⊆ b.axes) (fun s => (vertex s x).1)
    (fun s hs => (ht s hs).base)
  have hd v := ht _ (hc.valid v)
  have hw v := (hd v).air
  have hold v := hk _ (hc.valid v)
  have hp := hc.prep (soft_box h.soft h.size hx)
  have hj : j + 1 + l.length ≤ j+D+7 := by omega
  have h₀ : j + l.length ≤ j+D+7 := by omega
  have cp := hp.to_coeff (ℓ := ℓ) hw hj hf hold
  refine ⟨hc.out h.soft (plot_output h.soft h₀ hd (cp.lower j.le_succ)), ?_⟩
  intro y hy
  exact hc.out h.soft (plot_dOutput h.soft hj hd
    (fun v => (lower_src (hy.vertex (hc.valid v)) h.order).mem) cp
    (hp.to_dCoeff hw (hc.prep hy) h₀ hf hold))

omit [GasAPI] in
theorem smooth_budget {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F} {x : Hy E} {f : E → F}
    (hp : p.Valid) (hq : q.Valid) (hx : Ev (p.mem x)) (B : Budget)
    (h : ∀ b : Hy Box, Ev (b.dim ≤ D) → ∀ y : Hy (Cu E),
      (y - x ≺₀g[p.box b] 1) → (f y ≲g[B, q.box b] 1)) :
    Ev (p.SmoothNear q D f x) := by
  obtain ⟨R, hR⟩ := B.proper
  have ht : 1 ≺[B] R := mt B.bound_one.mp hR
  exact hp.evValid.smoothNear hq.evValid hx R fun _ hb _ hy =>
    (((h _ hb _ hy).trans_rel ht.little).little_mono B.base_le).bound

theorem Mild.smooth_output (h : Mild a (j+D+8) ℓ u) :
    Ev ((srcG ℓ (j+D+8)).SmoothNear (outG j) D (output ℓ) u) :=
  smooth_budget srcG_valid outG_valid h.size.mem a.b (fun _ hb _ hx => (h.box hb hx).1)

theorem Mild.smooth_d (h : Mild a (j+D+8) ℓ u)
    (hv : v ≲g[srcG ℓ (j+D+8)] a.B) :
    Ev (((srcG ℓ (j+D+8)).prod (srcG ℓ (j+D+8))).SmoothNear (outG j) D
      (fun p => dOutput ℓ p.1 p.2) (u, v)) := by
  have hs := srcG_valid (ℓ := ℓ) (k := j+D+8)
  refine smooth_budget (hs.prod hs) outG_valid
    ((hs.evValid.prod_iff hs.evValid).mpr ⟨h.size, hv⟩).mem a.b ?_
  intro b hb w hw
  obtain ⟨hx, hy⟩ := (hs.evValid.box_prod_iff hs.evValid).mp hw
  exact (h.box (x := w.1) hb hx).2 w.2 (soft_box h.soft hv hy)

theorem makeBoxAPI : BoxAPI where
  smooth {ℓ j D d} hℓ hm hd := by
    let p := srcG ℓ (j+D+8)
    have hl : Ev (∀ e, p.mem e →
        (p.prod p).SmoothNear (outG j) D (fun z => dOutput ℓ z.1 z.2) (d, e)) := by
      refine ev_forall.mpr fun e => ev_imp.mpr fun he => ?_
      obtain ⟨a, ha, hx, hy⟩ := soft_pair srcG_valid hd he
      exact Mild.smooth_d ⟨ha, hℓ, by omega, hm, hx⟩ hy
    obtain ⟨a, ha, hx, _⟩ := soft_pair srcG_valid hd hd
    have h : Mild a (j+D+8) ℓ d := ⟨ha, hℓ, by omega, hm, hx⟩
    exact filter_all _ => ⟨¡h.smooth_output, ¡hl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.Cabin.makeBoxAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin
