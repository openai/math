module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfCaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Wire

/-!
# Bus and port lemmas

Factoring atlas operators through standard torus operators on an
enlarged fiber, to permit reuse of the torus interaction estimates.
Includes the requisite radial trimming and cutoff widening.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Stat Stat.Rf Micro Ultra
open Stat.Power (Radial Leak)
open scoped FastInstances

/-!
# Hard radial trimming

For estimating interaction vertices, an atlas operator can be regarded as
the sum of a band-preserving part and a smoothing part. The former has
*exact* locality on frequency radii (up to a factor of two), yet retains
sharp estimates since its difference from the original is smoothing.
-/

section

variable {I J K : Type}

def neighbors (k : Λ 3) : Set (Λ 3 × I) := { l | Radial k l.1 }

theorem neighbors_refl (k : Λ 3) (i : I) : (k,i) ∈ neighbors k :=
  Power.radial_self _

/-- An operator preserving bands (with a factor of two leeway). -/
def Banded (T : FOp 3 I J) : Prop :=
  ∀ (k : Λ 3 × J) {x y : FSeq 3 I}, Set.EqOn x y (neighbors k.1) → T x k = T y k

/-- Pointwise (in frequency). -/
def Fiberwise (T : FOp 3 I J) : Prop :=
  ∀ (k : Λ 3 × J) {x y : FSeq 3 I}, (∀ i, x (k.1,i) = y (k.1,i)) → T x k = T y k

theorem Fiberwise.id : Fiberwise (LinearMap.id : FOp 3 I I) :=
  fun k _ _ h => h k.2

theorem Fiberwise.diag (d : FSeq 3 I) : Fiberwise (diagOp d) :=
  fun k _ _ h => congrArg _ (h k.2)

variable {T : FOp 3 I J} {U : FOp 3 J K}

theorem Fiberwise.banded (h : Fiberwise T) : Banded T :=
  fun k _ _ e => h k fun i => e (neighbors_refl _ i)

theorem Banded.pre (g : Banded U) (h : Fiberwise T) : Banded (U ∘ₗ T) :=
  fun k _ _ e => g k fun l hl => h l fun _ => e hl

theorem Banded.post (h : Banded T) (g : Fiberwise U) : Banded (U ∘ₗ T) :=
  fun k _ _ e => g k fun _ => h _ e

theorem Banded.add (h : Banded T) {S : FOp 3 I J} (g : Banded S) : Banded (T + S) :=
  fun k _ _ e => congrArg₂ (· + ·) (h k e) (g k e)

/-- Frequency regions with a factor-two buffer. -/
def Pads (s : Set (Λ 3 × I)) (t : Set (Λ 3 × J)) : Prop :=
  ∀ ⦃k l⦄, Radial k.1 l.1 → k ∈ s → l ∈ t

theorem Pads.ann (M p : ℝ) : Pads (ann (I := I) M p) (ann (I := J) (2*M) p) := by
  intro k l h hk
  refine ⟨?_, h.2.le.trans ?_⟩
  · rw [mul_comm 2, ← div_div]
    exact (div_le_iff₀' (by norm_num)).mpr (hk.1.trans h.1.le)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hk.2 (by norm_num)

theorem Pads.fball (R : ℝ) : Pads (fball (I := I) R) (fball (I := J) (2*R)) :=
  fun _ _ h hk => h.2.le.trans (mul_le_mul_of_nonneg_left hk (by norm_num))

variable {s : Set (Λ 3 × I)} {t : Set (Λ 3 × J)}

theorem Pads.mono (h : Pads s t) {t'} (ht : t ⊆ t') : Pads s t' :=
  fun _ _ a b => ht (h a b)

theorem Banded.support (h : Banded T) (hp : Pads s t) {x} (hx : Supported s x) :
    Supported t (T x) := by
  intro k hk
  have e : Set.EqOn x 0 (neighbors k.1) :=
    fun l hl => hx l fun hls => hk (hp ⟨hl.2, hl.1⟩ hls)
  simpa only [map_zero, Pi.zero_apply] using h k e

variable {u : Set K}

theorem Banded.pre_box (h : Banded T) (hp : Pads t s)
    {A : Op (Λ 3 × J) K} (hA : Box t u A) : Box s u (A ∘ₗ T) :=
  ⟨.of_read fun _ _ e => hA.1.read fun k hk => h k fun _ hl => e (hp hl hk),
    hA.2.comp T⟩

theorem Banded.post_box (h : Banded T) (hp : Pads s t)
    {A : Op K (Λ 3 × I)} (hA : Box u s A) : Box u t (T ∘ₗ A) :=
  ⟨hA.1.comp T, .of_write fun x => h.support hp (hA.2.write x)⟩

/-- Trim far interactions. -/
def trim (T : FOp 3 I J) : FOp 3 I J where
  toFun x k := T (projOp (neighbors k.1) x) k
  map_add' x y := funext fun k => by dsimp; rw [map_add, map_add]; rfl
  map_smul' c x := funext fun k => by dsimp; rw [map_smul, map_smul]; rfl

theorem Banded.trim (T : FOp 3 I J) : Banded (trim T) :=
  fun k _ _ e => congrArg (T · k) (inSupp_projOp.read e)

private theorem tail_apply (x) (k) :
    (T - trim T) x k = T (projOp (neighbors k.1)ᶜ x) k := by
  rw [← sub_projOp, map_sub]
  rfl

open Classical in
private theorem tail_mat (k l) :
    mat (T - trim T) k l = if Radial k.1 l.1 then 0 else mat T k l := by
  rw [mat, tail_apply]
  change mat (T ∘ₗ projOp (neighbors k.1)ᶜ) k l = _
  rw [projOp, mat_comp_diagOp]
  simp [Set.indicator_apply, neighbors]

private theorem tail_rows {w} (h : ByRows w T) : ByRows w (T - trim T) := by
  classical
  intro x hx k a ha
  rw [tail_apply]
  refine h (hx.proj _) k ?_
  simpa only [tail_mat, projOp_apply, Set.mem_compl_iff, neighbors, Set.mem_ofPred_eq, ite_not,
    ite_mul, mul_ite, zero_mul, mul_zero] using ha

attribute [irreducible] trim

section

variable [QTAPI] [Fintype I] [Fintype J] {a : Paint} [a.Law] [Leak a]
    {b : Budget} {m : ℝ} {F : Hy (FOp 3 I J)}

theorem std_tail (h : InkOp a b m F) (n : ℝ) : StdOp b n (F - trim F) := by
  refine .of_smoothing fun r => .of_mat_decay
    (fun s => (h.ord.byRows s).mono (fun hx => tail_rows hx)) ?_
  intro k l D
  classical
  simp only [tail_mat]
  by_cases hF : Ev (Radial k.1 l.1)
  · exact .of_abs_le (hF.mono fun he => by rw [ite_eq_left he]; simp)
  · have g := ev_not.mpr hF
    exact .trans (.of_ev_eq (g.mono fun he => by rw [ite_eq_right he])) (Leak.decay h k l g D r)

theorem ink_trim (h : InkOp a b m F) : InkOp a b m (trim F) := by
  have g := h.sub (.of_std (std_tail h m))
  simpa only [sub_sub_cancel] using g

end

end

/-!
# Encoding finitely many slots

Any finite list of input and output operators can be run over a shared bus.
This means they can be made purely standard pseudo-differential (on an
enlarged set of components), with all the chart transfers absorbed in
encoding and decoding operators that are *common* to all slots. Moreover the
encoding/decoding are order zero and preserve bands (factor-two padding).
The trick is to add channels for **normalized, trimmed** versions of the
operators. We also allow pass-through channels for the smoothing remainders.

This allows us to directly apply the raw vertex estimates proved for the
standard torus case, and also to reuse an atomic vertex lemma in proving
division estimates.
-/

section
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {I J K : Type} {m n : ℝ}

section Wiring

/-- Rewiring of components, with possible zero channels. -/
private def pull (f : J → Option I) : FOp 3 I J where
  toFun x p := (f p.2).elim 0 (fun i => x (p.1,i))
  map_add' _ _ := funext fun p => by dsimp; cases f p.2 <;> simp
  map_smul' _ _ := funext fun p => by dsimp; cases f p.2 <;> simp

private theorem fiber_pull (f : J → Option I) : Fiberwise (pull f) :=
  fun k _ _ e => congrArg ((f k.2).elim 0) (funext e)

private theorem std_pull [QTAPI] [Fintype I] [Fintype J] (f : J → Option I) :
    StdOp sharp 0 (pull f) := by
  classical
  let M := Matrix.of fun j i => if f j = some i then (1:ℂ) else 0
  have e : pull f = mmulOp (fun _ => M) := by
    ext x ⟨k,j⟩
    rw [show (mmulOp _ x (k,j)) = _ from congrFun (vecAt_mmulOp _ x k) j]
    change (f j).elim 0 (fun i => x (k,i)) = ∑ i, (if f j = some i then (1:ℂ) else 0) * x (k,i)
    cases f j <;> simp
  rw [e]
  exact (Leading.freq_mul (f := fun _ => M) (.const M)).std

private abbrev fst : FOp 3 (I ⊕ J) I := pull (some ∘ .inl)
private abbrev snd : FOp 3 (I ⊕ J) J := pull (some ∘ .inr)
private abbrev inl : FOp 3 I (I ⊕ J) := pull (Sum.elim some (fun _ => none))
private abbrev inr : FOp 3 J (I ⊕ J) := pull (Sum.elim (fun _ => none) some)

private def pairTo (T : FOp 3 K I) (U : FOp 3 K J) : FOp 3 K (I ⊕ J) :=
  (inl ∘ₗ T) + (inr ∘ₗ U)
private def pairFrom (T : FOp 3 I K) (U : FOp 3 J K) : FOp 3 (I ⊕ J) K :=
  (T ∘ₗ fst) + (U ∘ₗ snd)

private theorem pair_eval (T : FOp 3 K I) (U : FOp 3 K J) :
    fst ∘ₗ pairTo T U = T ∧ snd ∘ₗ pairTo T U = U :=
  ⟨LinearMap.ext fun x => funext fun p => add_zero (T x p),
    LinearMap.ext fun x => funext fun p => zero_add (U x p)⟩

private theorem pair_from (T : FOp 3 I K) (U : FOp 3 J K) :
    pairFrom T U ∘ₗ inl = T ∧ pairFrom T U ∘ₗ inr = U := by
  constructor
  · exact LinearMap.ext fun x => show T x + U 0 = T x by rw [map_zero, add_zero]
  · exact LinearMap.ext fun x => show T 0 + U x = U x by rw [map_zero, zero_add]

end Wiring

variable [Fintype I] [Fintype J] [Fintype K] {a : Paint}

/-- Good encoding or decoding operator. -/
structure Cable (a : Paint) (F : Hy (FOp 3 I J)) : Prop where
  ink : InkOp a sharp 0 F
  band [UIdx] : Banded F

/-- Encoding/decoding pair; `Y` is the (usually larger) component index set. -/
structure Bus (a : Paint) (I : Type) [Fintype I] where
  Y : Type
  [fin : Fintype Y]
  E : Hy (FOp 3 I Y)
  D : Hy (FOp 3 Y I)
  enc : Cable a E
  dec : Cable a D

attribute [instance] Bus.fin

namespace Bus

def Read (b : Bus a I) (m : ℝ) (F : Hy (FOp 3 I J)) : Prop :=
  ∃ U : Hy (FOp 3 b.Y J),
    StdOp sharp m U ∧ ∀ [UIdx], F = U ∘ₗ b.E

def Write (b : Bus a I) (m : ℝ) (F : Hy (FOp 3 J I)) : Prop :=
  ∃ U : Hy (FOp 3 J b.Y),
    StdOp sharp m U ∧ ∀ [UIdx], F = b.D ∘ₗ U

/-- Simultaneous bus requests can be combined with conjunction. -/
structure Larger (c b : Bus a I) : Prop where
  read {J : Type} [Fintype J] {m F} : b.Read (J := J) m F → c.Read m F
  write {J : Type} [Fintype J] {m F} : b.Write (J := J) m F → c.Write m F

structure Feasible (P : Bus a I → Prop) : Prop where
  exists_bus : ∃ b, P b
  mono {b c} : P b → Larger c b → P c

end Bus

variable [QTAPI] [a.Law]

namespace Cable

private theorem pull (f : J → Option I) : Cable a (pull f) :=
  ⟨.of_std (std_pull _), (fiber_pull _).banded⟩

private theorem pairTo {F : Hy (FOp 3 K I)} {G : Hy (FOp 3 K J)} (h : Cable a F) (g : Cable a G) :
    Cable a (pairTo F G) :=
  ⟨((InkOp.comp (.of_std (std_pull _)) h.ink).add
      (InkOp.comp (.of_std (std_pull _)) g.ink)).cong_order (zero_add _),
    .add (h.band.post (fiber_pull _)) (g.band.post (fiber_pull _))⟩

private theorem pairFrom {F : Hy (FOp 3 I K)} {G : Hy (FOp 3 J K)} (h : Cable a F) (g : Cable a G) :
    Cable a (pairFrom F G) :=
  ⟨((h.ink.comp (.of_std (std_pull _))).add
      (g.ink.comp (.of_std (std_pull _)))).cong_order (zero_add _),
    .add (h.band.pre (fiber_pull _)) (g.band.pre (fiber_pull _))⟩

omit [QTAPI] in
theorem id : Cable a (LinearMap.id : Hy (FOp 3 I I)) :=
  ⟨.of_std .id, Fiberwise.id.banded⟩

end Cable

namespace Bus

omit [a.Law] in
private theorem larger (c b : Bus a I) {l r}
    (hl : ∀ [UIdx], pull l ∘ₗ c.E = b.E) (hr : ∀ [UIdx], c.D ∘ₗ pull r = b.D) :
    Larger c b where
  read := by
    rintro J _ m F ⟨U, h, e⟩
    exact ⟨U ∘ₗ pull l, (h.comp (std_pull _)).cong_order (add_zero _), by
      intro; dsimp only; rw [e, LinearMap.comp_assoc, hl]⟩
  write := by
    rintro J _ m F ⟨U, h, e⟩
    exact ⟨pull r ∘ₗ U, ((std_pull _).comp h).cong_order (zero_add _), by
      intro; dsimp only; rw [e, ← LinearMap.comp_assoc, hr]⟩

private theorem merge (b c : Bus a I) : ∃ d, Larger d b ∧ Larger d c := by
  refine ⟨⟨b.Y ⊕ c.Y, _, _, b.enc.pairTo c.enc, b.dec.pairFrom c.dec⟩,
    larger _ _ (pair_eval ..).1 (pair_from ..).1,
    larger _ _ (pair_eval ..).2 (pair_from ..).2⟩

theorem Feasible.and {P Q : Bus a I → Prop} (hp : Feasible P) (hq : Feasible Q) :
    Feasible (fun b => P b ∧ Q b) where
  mono h g := ⟨hp.mono h.1 g, hq.mono h.2 g⟩
  exists_bus := by
    obtain ⟨b, hb⟩ := hp.exists_bus
    obtain ⟨c, hc⟩ := hq.exists_bus
    obtain ⟨d, l, r⟩ := merge b c
    exact ⟨d, hp.mono hb l, hq.mono hc r⟩

variable [Leak a]

theorem read {F : Hy (FOp 3 I J)} (h : InkOp a sharp m F) :
    Feasible (fun b : Bus a I => b.Read m F) where
  mono g hc := hc.read g
  exists_bus := by
    have hp : Cable a (weightOp (vsob (-m)) ∘ₗ trim F) :=
      ⟨(InkOp.comp (.of_std (.weight _)) (ink_trim h)).cong_order (neg_add_cancel _),
        (Banded.trim _).post (.diag _)⟩
    refine ⟨⟨I ⊕ J, _, fst, Cable.id.pairTo hp, .pull _⟩,
      ((F - trim F) ∘ₗ fst) + (weightOp (vsob m) ∘ₗ snd), ?_, ?_⟩
    · exact (((std_tail h m).comp (std_pull _)).add
        ((StdOp.weight _).comp (std_pull _))).cong_order (add_zero _)
    · intro
      dsimp only
      rw [LinearMap.add_comp, LinearMap.comp_assoc, (pair_eval ..).1, LinearMap.comp_id,
        LinearMap.comp_assoc, (pair_eval ..).2, vsob_neg]
      apply LinearMap.ext
      intro x
      rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        weightOp_cancel_inv_left, sub_add_cancel]

theorem write {F : Hy (FOp 3 J I)} (h : InkOp a sharp m F) :
    Feasible (fun b : Bus a I => b.Write m F) where
  mono g hc := hc.write g
  exists_bus := by
    have hp : Cable a (trim F ∘ₗ weightOp (vsob (-m))) :=
      ⟨((ink_trim h).comp (.of_std (.weight _))).cong_order (add_neg_cancel _),
        (Banded.trim _).pre (.diag _)⟩
    refine ⟨⟨I ⊕ J, inl, _, .pull _, Cable.id.pairFrom hp⟩,
      (inl ∘ₗ (F - trim F)) + (inr ∘ₗ weightOp (vsob m)), ?_, ?_⟩
    · exact (((std_pull _).comp (std_tail h m)).add
        ((std_pull _).comp (.weight _))).cong_order (zero_add _)
    · intro
      dsimp only
      rw [LinearMap.comp_add, ← LinearMap.comp_assoc, (pair_from ..).1, LinearMap.id_comp,
        ← LinearMap.comp_assoc, (pair_from ..).2, vsob_neg]
      apply LinearMap.ext
      intro x
      rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        weightOp_inv_cancel_left, sub_add_cancel]

end Bus

end

/-!
# Widening the Galerkin cutoff

The enlarged bus is used with an enlarged frequency cutoff, so that
we can forget this new cutoff when transferring estimates back. Here
we check the change of cutoff for estimates of negligibility
(interactions where triangle inequalities fail). Also, operators at
the bus interface, boxed on the enlarged cap, preserve the coordinate
notions of moderation and negligibility.
-/

section

open Stat.Freq (N)

theorem huge_sq {k : ℕ} {r : Hy ℝ} (h : Huge k r) : Huge k (r ^ 2) :=
  fun x hx => ((h x hx).and h.one_lt).mono fun ⟨h₁, h₂⟩ => h₁.trans_le (le_self_pow₀ h₂.le (by decide))

abbrev wide [Freq] : Freq := ⟨N ^ 2, huge_sq Freq.huge⟩

variable [Freq]

theorem wide_later [Later] : @Later wide := @Later.mk wide (huge_sq Later.huge)

private theorem wide_poly : poly = @poly wide := by
  apply le_antisymm
  · exact (Freq.huge.poly_le_iff (Budget.poly_powers ..)).mpr
      (.trans (.of_le (Freq.huge.pos.mono fun h => h.le)
        (Freq.huge.one_lt.mono fun h => le_self_pow₀ h.le (by decide))) wide.huge.same_poly.1)
  · refine (wide.huge.poly_le_iff (Budget.poly_powers ..)).mpr ?_
    have h := Freq.huge.same_poly.1.pow 2
    simp only [one_pow] at h
    exact h

private theorem wide_subpow : subpow = @subpow wide :=
  le_antisymm ((Freq.huge.subpow_le_iff_poly_le wide.huge).mpr wide_poly.le)
    ((wide.huge.subpow_le_iff_poly_le Freq.huge).mpr wide_poly.ge)

variable {p q r o : Hy ℝ}

theorem rise (h : 1 ≺ₛ p) : 1 ≺[@subpow wide] p :=
  wide_subpow ▸ h

theorem triangle_wide (h : @Triangle wide p q o) : Triangle p q o := by
  obtain ⟨fst, snd, out⟩ := h
  exact ⟨fun g => fst (rise g), fun g => snd (rise g), fun g => out (rise g)⟩

theorem quad_wide (h : @Quad wide p q r o) : Quad p q r o := by
  obtain ⟨fst, snd, third, out⟩ := h
  exact ⟨fun g => fst (rise g), fun g => snd (rise g), fun g => third (rise g), fun g => out (rise g)⟩

variable {I J : Type}

abbrev WideMod (u : Hy (Arr I)) : Prop := @ModArr wide I u
abbrev WideFuzz (u : Hy (Arr I)) : Prop := @Fuzz wide I ℂ _ u 0

theorem wide_mod {u : Hy (Arr I)} (h : ModArr u) : WideMod u :=
  fun i => wide_poly ▸ h i

theorem narrow_fuzz {u : Hy (Arr I)} (h : WideFuzz u) : u ≋ 0 :=
  fun i => (show dist (u i) 0 ≺[poly] 1 from wide_poly.symm ▸ h i)

abbrev fringe [UIdx] : Set (Port I) := fball (wide.N ^ 2)

theorem inside : Ev (2 * (3 * N^2) ≤ wide.N ^ 2) :=
  (Freq.huge 6 (.const _)).mono fun h => by
    change _ ≤ (N ^ 2)^2
    rw [← mul_assoc, sq (N ^ 2)]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ)*3 ≤ 6).trans
      (h.le.trans (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 6).trans h.le) (by decide)))) (sq_nonneg _)

structure Gate (A : Hy (FOp 3 I J)) : Prop where
  box : Ev (Box fringe fringe A)
  obd : OBd sharp 1 1 A 1

variable [Fintype I] {A : Hy (FOp 3 I J)}

theorem Gate.boxed [Fintype J] (h : Gate A) : Ev (Boxed A) :=
  h.box.mono fun g => g.boxed (finite_fball _) (finite_fball _)

namespace Gate

variable [Later] {u : Hy (FSeq 3 I)}

private theorem map {R : Hy ℝ → Hy ℝ → Prop} [GRel R poly]
    (h : Gate A) (g : ∀ i : Hy (Port I), R ‖u i‖ 1) :
    RBall R 1 (A u) 1 := by
  classical
  have s : Shelled (projOp fringe u) := by
    refine ⟨_, wide.huge.one_lt.mono (fun h => one_le_pow₀ (n := 2) h.le), ?_, .of_forall (supported_projOp _ _)⟩
    rw [wide_poly]
    have f := wide.huge.same_poly.1.pow 2
    simp only [one_pow] at f
    exact f
  have b : RBall R 1 (projOp fringe u) 1 := by
    refine s.from_entries fun i =>
      GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (g i)
    intro
    rw [projOp_apply]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have d := (h.obd.mono (sharp_le.trans subpow_le_poly)).ap_right b
  simp only [one_mul] at d
  exact d.congr (h.box.mono fun hb => hb.1.proj _)

theorem moderate (h : Gate A) (g : ModArr u) : ModArr (A u) := by
  intro i
  simpa only [Wt.one_apply, one_mul] using (h.map g).coord i

theorem tiny (h : Gate A) (g : u ≋ 0) : A u ≋ 0 :=
  (h.map fun i => (g.norm i).little).to_fuzz

theorem cross (h : Gate A) {B : Hy (FOp 3 I J)} (g : Gate B)
    {x : Hy (Arr (Port I × Port I))} (hx : ModArr x) : ModArr (crossOp A B x) :=
  fun k => by
    dsimp only
    simp only [crossOp_eq, LinearMap.comp_apply, onFst_apply, onSnd_apply]
    exact h.moderate (u := fun i => B (fun j => x (i,j)) k.2)
      (fun i => g.moderate (u := fun j => x (i,j)) (fun j => hx (i,j)) k.2) k.1

end Gate

end

/-!
# Interfacing with the bus

Actual input and output filters, together with encoding or decoding,
factor through slightly looser filters on the bus. The buffered
factorization is exact even with low-pass projected on both sides (we
take a larger cutoff on the bus). The remaining connections around
the outside are harmless gates: sharply bounded and boxed, preserving
moderation and negligibility. Input gates are also bounded for peaks.
-/

section

open Stat.Freq (N)

variable {I J : Type} {p M : Hy ℝ}

variable [Freq] in
/-- Adapter on an input leg (with a filter on scale p). -/
structure Plug (E : Hy (FOp 3 I J)) (p : Hy ℝ) (A : Hy (FOp 3 I I)) where
  f : Hy (FOp 3 J J)
  M : Hy ℝ
  band : Band M p f
  g : Hy (FOp 3 I J)
  gate : Gate g
  peak {b : Budget} : sharp ≤ b → PeakBd b g 1
  fin : Ev (∃ s, Set.Finite s ∧ InSupp s A)
  eqn : Ev (∀ x, E (lpLow (N^2) (A x)) = lpLow (wide.N^2) (f (g x)))

variable [Freq] in
/-- Adapter on an output leg. -/
structure Socket (D : Hy (FOp 3 J I)) (A : Hy (FOp 3 I I)) where
  f : Hy (FOp 3 J J)
  g : Hy (FOp 3 J I)
  gate : Gate g
  eqn : Ev (∀ x, A (lpLow (N^2) (D x)) = g (f (lpLow (wide.N^2) x)))

variable [Fintype I] [Fintype J] {a : Paint} [a.Law] [QTAPI]

/-- Peak estimate through an arbitrary operator on banded input. -/
theorem ink_peak {m : ℝ} {T : Hy (FOp 3 I J)} {A : Hy (FOp 3 I I)} {b : Budget}
    (h : InkOp a sharp m T) (g : Band M p A)
    (fin : Ev (∀ u, FinSupp (T (A u)))) (hb : sharp ≤ b) :
    PeakBd b (T ∘ₗ A) (p ^ m) := by
  intro u U hu
  refine ⟨fin.mono (fun hf => hf u), fun x j => ?_⟩
  have hv : Peak b (A u) U := by
    simpa only [one_mul] using mkPass.peak g.pass b hu
  have s : Annular b p {k | (k, ()) ∈ ann M p} := fun k hk =>
    let z := (Cash.sleeve_band g).same (i := (k, ())) hk
    ⟨z.1.mono hb, z.2.mono hb⟩
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..)))
    ((h.mono_budget hb).sup_band g.one_le s (g.box.mono (fun q => q.2.write u)) (Cash.peak_sup hv) x)

theorem Cable.obd {T : Hy (FOp 3 I J)} (h : Cable a T) : OBd sharp 1 1 T 1 := by
  simpa only [zero_add, vsob_zero] using h.ink.ord.bd 0

/-- Cable used on band-limited input, also used in division. -/
theorem Cable.peak {T : Hy (FOp 3 I J)} (h : Cable a T)
    {A : Hy (FOp 3 I I)} (g : Band M p A) {b : Budget} (hb : sharp ≤ b) :
    PeakBd b (T ∘ₗ A) 1 := by
  simpa only [Real.rpow_zero] using ink_peak h.ink g
    (g.box.mono fun q u =>
      (h.band.support (Pads.ann ..) (q.2.write u)).finSupp (finite_ann ..)) hb

variable [Freq]

omit [Fintype I] [Fintype J] [QTAPI] in
private theorem cap_gap :
    Ev (cap (I := I) N ⊆ fringe ∧ Pads (cap (I := I) N) (fringe (I := J))) :=
  inside.mono fun h => by
    have one : 3 * N ^ 2 ≤ 2 * (3 * N ^ 2) := by rw [two_mul]; exact le_add_of_nonneg_right (by positivity)
    exact ⟨fball_mono (one.trans h), (Pads.fball _).mono (fball_mono h)⟩

private abbrev tap [UIdx] (A : FOp 3 I I) : FOp 3 I I :=
  A ∘ₗ lpLow (N^2)

variable {A : Hy (FOp 3 I I)} {E : Hy (FOp 3 I J)} {D : Hy (FOp 3 J I)}

omit [Fintype I] [QTAPI] in
private theorem tap_box (g : Pass A) : Ev (Box (cap N) (cap N) (tap A)) := by
  filter_upwards [g.comm Wire.capPass, Freq.huge.one_lt] with _ e h
  unfold tap
  exact ⟨(inSupp_lpLow (one_le_pow₀ h.le)).comp _,
    e.symm ▸ (outSupp_lpLow (one_le_pow₀ h.le)).comp _⟩

private theorem gate_in (h : Cable a E) (g : Pass A) : Gate (E ∘ₗ tap A) where
  box := by
    filter_upwards [tap_box g, cap_gap (I := I) (J := J)] with _ hb hg
    exact h.band.post_box hg.2 (hb.mono hg.1 .rfl)
  obd := by
    simpa only [one_mul] using h.obd.comp ((g.comp Wire.capPass).obd sharp 1)

private theorem gate_out (h : Cable a D) (g : Pass A) : Gate (tap A ∘ₗ D) where
  box := by
    filter_upwards [tap_box g, cap_gap (I := I) (J := J)] with _ hb hg
    exact h.band.pre_box hg.2 (hb.mono .rfl hg.1)
  obd := by
    simpa only [one_mul] using ((g.comp Wire.capPass).obd sharp 1).comp h.obd

omit [QTAPI] in
private theorem fringe_pos : Ev (0 < wide.N^2) :=
  wide.huge.pos.mono fun h => pow_pos h _

omit [Freq] [QTAPI] [Fintype I] [Fintype J] in
private theorem pad_width (hw : Ev (1 ≤ M)) : Ev (1 ≤ 2*M) :=
  hw.mono fun h => one_le_mul_of_one_le_of_one_le (by norm_num) h

omit [Freq] [QTAPI] [Fintype I] [Fintype J] in
private theorem pad_band (g : Band M p A) : Band (I := J) (4*(2*M)) p (buf (2*M) p) :=
  .buf (pad_width g.one_le_width) (by
    simpa only [one_mul] using (Budget.Bound.const 2).mul g.width) g.one_le

theorem Cable.plug (h : Cable a E) (g : Band M p A) : Nonempty (Plug E p A) := by
  have z := gate_in h g.pass
  have y := g.comp Wire.capPass
  refine ⟨_, _, pad_band g, _, z, h.peak y, g.box.mono (fun q => ⟨_, finite_ann .., q.1⟩), ?_⟩
  filter_upwards [z.box, y.box, g.pass.comm Wire.capPass, pad_width g.one_le_width,
    g.one_le, fringe_pos] with _ hb hy hc hw hp hf x
  have he : Supported (ann (2*M) p) ((E ∘ₗ tap A) x) :=
    h.band.support (Pads.ann ..) (hy.2.write x)
  rw [buf_eq hw hp he, lpLow_eq hf (hb.2.write x)]
  exact congrArg E (LinearMap.congr_fun hc.symm x)

private theorem socket (h : Cable a D) (g : Pass A) {f : Hy (FOp 3 J J)}
    (hfix : Ev (∀ x, (tap A ∘ₗ D) (f x) = (tap A ∘ₗ D) x)) :
    ∃ b : Socket D A, (fun [UIdx] => b.f) = (fun [UIdx] => f) := by
  have z := gate_out h g
  refine ⟨⟨f, _, z, ?_⟩, rfl⟩
  filter_upwards [hfix, z.box, fringe_pos] with _ e hb hf x
  exact (hb.1.read (lpLow_eqOn hf x)).symm.trans (e _).symm

theorem Cable.full (h : Cable a D) (g : Pass A) :
    ∃ b : Socket D A, (fun [UIdx] => b.f) = (fun [UIdx] => LinearMap.id) :=
  socket h g (.of_forall fun _ => rfl)

theorem Cable.annulus (h : Cable a D) (g : Band M p A) :
    ∃ b : Socket D A, Band (4*(2*M)) p b.f := by
  obtain ⟨b, he⟩ := socket h g.pass (f := buf (2*M) p) (by
    filter_upwards [(g.comp Wire.capPass).box, pad_width g.one_le_width, g.one_le]
      with _ hb hw hp x
    exact (h.band.pre_box (Pads.ann ..) hb).1.read (buf_eqOn hw hp x))
  exact ⟨b, he.symm ▸ pad_band g⟩

omit [Freq] [QTAPI] [Fintype I] in
private theorem diag_box {T : FOp 3 I I} {s} (g : OutSupp s T)
    (h : ∃ d, T = diagOp d) : Box s s T := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨.of_read fun _ _ e => (g.write _).ext (g.write _) fun _ hi =>
    congrArg (_ * ·) (e hi), g⟩

omit [QTAPI] [Fintype I] in
private theorem pad_out (hm : Ev (1 ≤ M)) (hw : M ≲[sharp] 1) (hp : Ev (1 ≤ p)) :
    OutCut (I := I) p (lpLow (2 * (M * p))) := by
  have h : Ev (1 ≤ 2 * (M * p)) := pad_width ((hm.and hp).mono fun ⟨i,j⟩ =>
    one_le_mul_of_one_le_of_one_le i j)
  refine ⟨hp, .low h, 3*(2*M),
    (pad_width hm).mono (fun hi => one_le_mul_of_one_le_of_one_le (by norm_num) hi), ?_, ?_⟩
  · simpa only [one_mul] using (Budget.Bound.const 3).mul ((Budget.Bound.const 2).mul hw)
  · filter_upwards [h] with _ hi
    rw [mul_assoc, mul_assoc 2]
    exact (outSupp_lpLow hi).comp _

theorem Cable.out (h : Cable a D) (g : OutCut p A) :
    ∃ b : Socket D A, @OutCut J wide p b.f := by
  obtain ⟨m, hm, hw, hs⟩ := g.supp
  obtain ⟨b, he⟩ := socket h g.pass (f := lpLow (2 * (m * p))) (by
    filter_upwards [hs, (g.pass.comp Wire.capPass).diag, hm, g.one_le] with _ hb hd hm hp x
    have pos : 0 < 2 * (m * p) :=
      mul_pos zero_lt_two (mul_pos (one_pos.trans_le hm) (one_pos.trans_le hp))
    exact (h.band.pre_box (.fball _) (diag_box hb hd)).1.read (lpLow_eqOn pos x))
  exact ⟨b, he.symm ▸ @pad_out J _ _ wide hm hw g.one_le⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StageVertex
