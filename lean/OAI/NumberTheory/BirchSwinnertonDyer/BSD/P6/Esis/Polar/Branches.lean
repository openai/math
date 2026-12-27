module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Torrent

/-!
# From edge symbols to the Lamp solution

In any fixed degree, coefficients of edge symbols span
all degree-zero sums on nonzero labels.

On a line parallel to an axis and avoiding zero, a finite
difference of order three (repeated any number of times) is
invertible on degree-zero sums. Use that these lines connect.
We argue dually: a potential with a vanishing high finite difference
is constant on each line, hence constant away from zero.

Lifting to forms and to the Lamp primitive. Freshness via a
weight-two distribution condition.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



variable {D : ℕ}

section Potential
variable {E : Type*} [AddCommGroup E]

/-- Constant along off-axis lines. -/
private def Steady (h : Tile D) (f : Tile D → E) :=
  ∀ R, Off h R → f (R+h) = f R

private def diff (h : Tile D) (f : Tile D → E) (R) :=
  f (R+h) - f R

variable {h : Tile D} {f : Tile D → E}

omit [AddCommGroup E] in
private lemma Steady.shift [NeZero D] (s : Steady h f)
    {R : Tile D} (o : Off h R) (a : ZMod D) :
    f (R + a • h) = f R := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod D) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, s _ (o.add _), ih]

variable [Module ℚ E]


private lemma Steady.of_diff [NeZero D] (s : Steady h (diff h f)) :
    Steady h f := by
  intro R o
  have hs : ∑ u : ZMod D, diff h f (R + u • h) = 0 := by
    rw [diff_sum]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun u => by simp [add_smul, add_assoc])
  simp only [s.shift o, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℚ] at hs
  exact sub_eq_zero.mp <|
    (smul_eq_zero.mp hs).resolve_left (by exact_mod_cast NeZero.ne D)
where
  diff_sum (R) : ∑ u : ZMod D, diff h f (R + u • h) =
      (∑ u : ZMod D, f (R + u • h + h)) - ∑ u : ZMod D, f (R + u • h) := by
    simp [diff, Finset.sum_sub_distrib]

private lemma Steady.of_third [NeZero D] (s : Steady h (third h f)) :
    Steady h f := by
  have e (R) : diff h (diff h (diff h f)) R = third h f (R+h) := by
    simp only [diff, third, add_sub_cancel_right]
    module
  apply Steady.of_diff
  apply Steady.of_diff
  apply Steady.of_diff
  intro R o
  rw [e, e]
  exact s _ o.next


private lemma Steady.of_burr [NeZero D] (L : (Tile D → ℚ) →ₗ[ℚ] E)
    (n : ℕ) (s : Steady h (fun R => L (burr n h R))) :
    Steady h (fun R => L (dot R)) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    apply ih
    apply Steady.of_third
    simpa only [Steady, burr, third, map_sub, map_add, map_smul] using s

lemma off_axis {i j : Fin 2} (h : j ≠ i) {P : Tile D} (hp : P j ≠ 0) :
    Off (axis D i) P := by
  intro u he
  rw [he, Pi.smul_apply, axis_else D h, smul_zero] at hp
  contradiction

omit [AddCommGroup E] [Module ℚ E] in
private lemma Steady.connect [NeZero D] (s : ∀ i, Steady (axis D i) f)
    (P : Tile D) (hp : P ≠ 0) : f P = f 1 := by
  have : Nontrivial (ZMod D) := by
    by_contra! h
    exact hp (Subsingleton.elim ..)
  obtain ⟨j,hj⟩ : ∃ j, P j ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  obtain ⟨i,hi⟩ := exists_ne j
  let Q := P + (1 - P i) • axis D i
  have qi : Q i = 1 := by simp [Q]

  have eq : (1 : Tile D) = Q + (1 - Q j) • axis D j := by
    funext k
    rcases show k = i ∨ k = j by omega with rfl | rfl
    · simp [qi, axis_else D hi]
    · simp
  rw [eq, (s j).shift (off_axis hi (by simp [qi]))]
  exact ((s i).shift (off_axis hi.symm hj) _).symm

variable [NeZero D]

lemma Leaf.test (L : (Tile D → ℚ) →ₗ[ℚ] E)
    (n : ℕ) (s : ∀ i R, Off (axis D i) R → L (burr n (axis D i) R) = 0)
    {c : Tile D → ℚ} (h : Leaf c) : L c = 0 := by
  have e (i) : Steady (axis D i) (fun R => L (dot R)) :=
    Steady.of_burr L n (fun R o => (s i _ o.next).trans (s i R o).symm)
  have eq : c = ∑ P, c P • dot P := by ext1; simp [dot]
  rw [eq, map_sum]
  simp only [map_smul]
  calc
    _ = ∑ P, c P • L (dot 1) := Finset.sum_congr rfl fun P _ => by
      rcases eq_or_ne P 0 with rfl|hp
      · simp [h.zero]
      · rw [Steady.connect e P hp]
    _ = _ := by rw [← Finset.sum_smul, h.sum, zero_smul]

end Potential


/-- Degree-zero sums on nonzero tiles are spanned by edge-symbol coefficients. -/
theorem Leaf.mem [NeZero D] (V : Submodule ℚ (Tile D → ℚ)) (n : ℕ)
    (s : ∀ i R, Off (axis D i) R → burr n (axis D i) R ∈ V)
    {c : Tile D → ℚ} (h : Leaf c) : c ∈ V := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact h.test V.mkQ n (fun i R o => (Submodule.Quotient.mk_eq_zero _).mpr (s i R o))


/-! ## Lift linear combinations to forms -/

open Plate

variable {X : Type} [TopologicalSpace X] {B : Scene X}
variable {t : ℕ} [NeZero D] {b : Book D t B}
  {Ad : Submodule ℚ B.Form}

private def litWicks (b : Book D t B) (Ad : Submodule ℚ B.Form) :
    Submodule ℚ (Tile D → ℚ) where
  carrier := {c | ∃ α ∈ Ad, Fits b α c}
  zero_mem' := ⟨0, Ad.zero_mem, Fits.nil⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,la⟩ ⟨d,hd,ld⟩
    exact ⟨_, Ad.add_mem ha hd, la.add ld⟩
  smul_mem' := by
    rintro q _ ⟨a,ha,la⟩
    exact ⟨_, Ad.smul_mem q ha, la.smul q⟩


variable {c : Tile D → ℚ}

lemma HasSymbols.wick (hs : HasSymbols b Ad) (hc : Leaf c) :
    ∃ α ∈ Ad, Fits b α c := by
  suffices c ∈ litWicks b Ad from this
  refine hc.mem _ (t+1) (fun i R o => ?_)
  obtain ⟨a,ha,h⟩ := hs i R o
  refine ⟨(D^t * (t+1).factorial : ℚ) • a, Ad.smul_mem _ ha, burr_zero o _,
    fun M x hx => ?_⟩
  obtain ⟨y,s,e⟩ := h M x hx
  rw [map_rat_smul, Pi.smul_apply, e, ruche_burr o hx s, smul_assoc]


/-! ## Descend primitive -/

def LitShine (b : Book D t B) (g : B.Form) (c : Tile D → ℚ) : Prop :=
  ∀ M (x : Plane t), 0 < x.1.im → b.pull M g x = shine t c M x.1

lemma D_move_snd (γ : Mob) {x : Plane t} (hx : 0 < x.1.im) (y) :
    ((flat t).D (flat t) (move γ) x y).2 = act ↑(γ⁻¹) y.2 := by
  have h := ((move_smooth γ hx).differentiableAt (by simp)).hasFDerivAt.snd
  let c := (act (t := t) ↑(γ⁻¹)).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ ℂ (Fiber t))
  have w := h.unique c.hasFDerivAt
  exact DFunLike.congr_fun w y


lemma litShine (b : Book D t B) (hc : c 0 = 0) : ∃ g, LitShine b g c :=
  b.exists_form (fun M x => shine t c M x.1)
    (fun γ M _ hx => hoist_shine hc M _ γ (D_move_snd γ hx) hx)
    (fun _ _ _ _ => rfl)

variable {g α : B.Form}

lemma litAgree (p : LitShine b g c) (M : Label D) {x : Plane t} (hx : 0 < x.1.im) :
    (flat t).Agree x (b.pull M g) (fun y => shine t c M y.1) :=
  (near_high hx).mono fun _ h => p M _ h

lemma good_shine (hc : c 0 = 0) (M : Label D) {x : Plane t} (hx : 0 < x.1.im) :
    (flat t).Good (fun y => shine t c M y.1) x := by
  rw [Stage.good_room_iff, Stage.smoothAt_room_iff]
  exact (near_high hx).mono fun y hy =>
    (shine_smooth t M hc hy).comp y contDiffAt_fst

lemma LitShine.smooth (p : LitShine b g c) (hc : c 0 = 0) :
    ∀ y, B.Good g y :=
  b.good_iff.mpr fun M _ hx =>
    (good_shine hc M hx).congr (litAgree p M hx).symm

lemma Fits.lit (w : Fits b α c) (M : Label D) (x : Plane t) (hx : 0 < x.1.im) :
    b.pull M α x = wick t c M x.1 := w.chart M x hx

lemma LitShine.d (p : LitShine b g c) (hc : c 0 = 0) (w : Fits b α c) :
    B.d g = imPart B.toStage α := by
  apply b.pull_ext
  intro M x hx
  have pi : b.pull M (imPart B.toStage α) = imPart (flat t) (b.pull M α) :=
    pull_imPart _ _ _ _
  rw [b.pull_d M hx (p.smooth hc _), (flat t).d_congr (litAgree p M hx),
    pi, imPart_apply, w.lit M x hx, wick_eq]
  refine d_azure (good_shine hc M hx) _ _ fun v => ?_
  have h := (shine_deriv t M hc hx).comp x hasFDerivAt_fst
  rw [show (fun y : Plane t => shine t c M y.1) = shine t c M ∘ Prod.fst from rfl, h.fderiv]
  rw [ContinuousLinearMap.comp_apply, loom_apply, azure_def, Blade.bar_smul]
  rfl

lemma lit_frosted (ha : α ∈ Ad) (w : Fits b α c)
    (p : LitShine b g c)
    (ha₀ : t = 0 → b.Fresh α) (hg₀ : t = 0 → b.Fresh g) :
    Frosted b Ad (α,g) := by
  refine ⟨ha, ?_, p.smooth w.zero, ?_, p.d w.zero w, ha₀, hg₀, ?_, ?_⟩
  · refine b.deg_iff.mpr fun M x hx => ?_
    rw [p M x hx]
    exact shine_degree t M w.zero hx
  · refine b.pull_ext fun M x hx => ?_
    rw [Book.pull_bar, Stage.bar_apply, p M x hx]
    exact shine_bar t M w.zero hx
  · refine b.accent_iff.mpr fun J M x hx => ?_
    rw [w.lit M x hx, w.lit M (J.page x) hx, ← Int.cast_smul_eq_zsmul ℂ]
    exact page_wick J c M x.1
  · refine b.accent_iff.mpr fun J M x hx => ?_
    rw [p M x hx, p M (J.page x) hx, ← Int.cast_smul_eq_zsmul ℂ]
    exact page_shine J w.zero M hx


def Vault (r : Rime b Ad) (c : Tile D → ℚ) : Prop :=
  Fits b r.α c ∧ LitShine b r.g c

/-! ## Deck condition at weight two -/

private def halfGlow (D : ℕ) : ℂ →+ ℂ where
  toFun c := factor D 0 * ((c + conj c)/2)
  map_zero' := by simp
  map_add' _ _ := by rw [map_add]; ring

variable {z : ℂ} {P : Tile D}

private lemma glow_dot (M : Label D) (P z v) :
    glow 0 (dot P) M z v =
      halfGlow D (flash M P v) • buoy 0 (rowCast ℝ v) z := by
  rw [glow,amp, glint_polarize, ← glint_bar, glint_dot]
  norm_num; rfl

lemma shine_dist (M : Label D) (hz : 0 < z.im)
    {p : ℕ} (hd : p ∣ D) (hp : P ≠ 0) (h : ∃ Q, p • Q = P) :
    ∑ Q with p • Q = P, shine 0 (dot Q) M z = shine 0 (dot P) M z := by
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) hd⟩
  have s := splits_inside M hd h
  have e : (p:ℂ)*p*((p:ℂ)^2)⁻¹ = 1 := by
    rw [← sq,mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))]

  let F v := buoy 0 (rowCast ℝ v) z
  have k (R : Tile D) (hR : R ≠ 0) :=
    (shine_flurry 0 M (dot_else hR.symm) hz).congr (glow_dot M R z)
  rw [← one_smul ℂ (shine 0 (dot P) M z), ← e]
  refine s.transfer (halfGlow D) F F _ ?_ (fun Q hQ => k _ (s.ne hp hQ)) (k _ hp)
  intro w
  dsimp [F]
  rw [drizzle_self,map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,buoy_scale,Complex.ofReal_natCast]

lemma wick_dist (M : Label D) (hz : 0 < z.im)
    {p : ℕ} (hd : p ∣ D) (hp : P ≠ 0) (h : ∃ Q, p • Q = P) :
    ∑ Q with p • Q = P, wick 0 (dot Q) M z = wick 0 (dot P) M z := by
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne D) hd⟩
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [wick,ruche,Nat.zero_add]
  rw [← Finset.sum_smul, ← Finset.mul_sum,(splits_inside M hd h).ice (by decide) hp hz,
      ← sq,div_self (pow_ne_zero _ hp'),div_self hp',one_mul,one_mul]

lemma shine_redeck (T M : Label D) (P z) :
    shine t (dot P) (T*M) z = shine t (dot (display T P)) M z := by
  unfold shine
  have e : glow t (dot P) (T*M) z = glow t (dot (display T P)) M z := by
    funext; simp [glow,amp,glint_polarize,glint_dot,display_mul]
  rw [e]

lemma wick_redeck (T M : Label D) (P z) :
    wick t (dot P) (T*M) z = wick t (dot (display T P)) M z := by
  have e : glint (T*M) (dot P) = glint M (dot (display T P)) := by
    funext; simp [glint_dot,display_mul]
  rw [wick,wick,ruche,ruche,e]

lemma Apale.vanish {H : Type*} [AddCommGroup H] [Module ℂ H] (hp : Apale P)
    (f : Tile D → H) (hf : ∀ p : ℕ, p ∣ D →
      ∀ R : Tile D, R ≠ 0 → (∃ Q, p • Q = R) → ∑ Q with p • Q = R, f Q = f R) :
    ∑ g, f (display (incl D g) P) = 0 := by
  let b := Module.Free.chooseBasis ℂ H
  apply b.repr.injective
  ext i
  change b.coord i _ = b.coord i 0
  rw [map_sum,map_zero]
  exact hp (fun Q => b.coord i (f Q)) fun p _ hd R hr h => by rw [← map_sum,hf p hd R hr h]

lemma Fits.vault (h : Fits b α (dot P)) (ha : α ∈ Ad) (hp : t = 0 → Apale P) :
    ∃ r : Rime b Ad, Vault r (dot P) := by
  obtain ⟨g,hg⟩ := litShine b h.zero
  refine ⟨⟨(α,g),lit_frosted ha h hg ?_ ?_⟩,h,hg⟩
  · rintro rfl M x hx
    simp_rw [h.lit _ x hx,wick_redeck]
    exact (hp rfl).vanish (fun Q => wick 0 (dot Q) M x.1)
      (fun _ hd _ hr hh => wick_dist M hx hd hr hh)
  · rintro rfl M x hx
    simp_rw [hg _ x hx,shine_redeck]
    exact (hp rfl).vanish (fun Q => shine 0 (dot Q) M x.1)
      (fun _ hd _ hr hh => shine_dist M hx hd hr hh)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
