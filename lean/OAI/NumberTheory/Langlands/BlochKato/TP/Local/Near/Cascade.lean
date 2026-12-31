module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Squeeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow

/-!
# Iterating joint coverage

`Beacon.hoop`: detect joint leg membership by restriction along a
sufficiently thick seam, powered case. `Beacon.plateau`: variant to
kill incidence by augmenting a short seam.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

set_option autoImplicit false

open Local Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {x y : ℕ}
variable {c d : Paint K} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
variable (g : Gleam p (S.spools.warp p) (tack K)) {r s : Light p}
variable (plan : Plan (timer p (tack K x)) (timer p (tack K y)) L)
variable {m : ℕ} {I J : Gap p}
local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation:max "bill" x:arg y:arg t:arg => (seam x y t : Paint K)

section Cascade

open ENV
variable {E : Seam K} {a b A B : ℝ}

structure Span (p : ℕ) (a b : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ b
  short : b ≤ p * a

namespace Bearing
variable (h : Bearing S x y d)
include h

lemma add (E : Seam K) : Bearing S x y (d + seam x y E) :=
  ⟨h.ne, h.free.add (.seam h.ne (by simp) (by simp) _),
    h.skirt.add (.of_seam _ (.inl (by simp)))⟩

lemma sub (E : Seam K) : Bearing S x y (d - seam x y E) := by
  rw [sub_eq_add_neg, ← map_neg]
  exact h.add _

end Bearing

lemma score_link (i : (F m).CapTo L ∅ c L ∅ d) :
    Link (score (g.clock m) plan c) (score (g.clock m) plan d) (Γ i.map) :=
  duet_link ..

namespace Beacon
variable {g} (w : Beacon g)
local notation:max "♪" d:arg => score (g.clock m) plan d

private lemma cascade (E : Seam K) (nn : 0 ≤ E)
    (go : ∀ {d}, Bearing S x y d →
      ∀ {c} (le : c ≤ d), c ≤ d - seam x y E →
        ∀ v, Γ ((F m).capUp L ∅ le) v ∈ (♪d).hole r s)

    (h : Bearing S x y d) {n i j : ℕ} (ij : i + j ≤ n + 1)
    (le : c ≤ d) (sub : c ≤ d - seam x y (n • E)) (v) :
    Γ ((F m).capUp L ∅ le) v ∈ (♪d).hole (r ^ i) (s ^ j) := by
  induction n generalizing i j c with
  | zero =>
    rcases (show i = 0 ∨ j = 0 by omega) with rfl|rfl <;> simp
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
    cases j with
    | zero => simp
    | succ j =>
    let e := d - seam x y (n • E)
    have ee : e ≤ d := sub_le_self _ (seam_nonneg (nsmul_nonneg nn _))
    rw [succ_nsmul, map_add, ← sub_sub] at sub
    have ce : c ≤ e := sub.trans (sub_le_self _ (seam_nonneg nn))
    let f := (F m).capUpTo L ∅ ce
    let f' := (F m).capUpTo L ∅ ee
    have eq : Γ ((F m).capUp L ∅ le) v = Γ f'.map (Γ f.map v) :=
      Subtype.ext (f.map_trans f' v).symm
    rw [eq]
    have z := score_link g plan f'
    apply (♪e).power_step (♪d) (Γ f'.map) (z.x r) (z.y s)
    · exact ih (by omega) ee le_rfl
    · exact ih (by omega) ee le_rfl
    · exact go (h.sub _) ce sub v

include w

lemma currents (h : Bearing S x y d) {n i j : ℕ} (pos : 0 < n) (ij : i + j ≤ n + 1)
    (nn : 0 ≤ E) (ab : Span p a b) (AB : Span p A B)
    (th : Aglow.Thick E n a b A B)
    (le : c ≤ d) (sub : c ≤ d - seam x y E) (v) :
    Γ ((F m).capUp L ∅ le) v ∈ (♪d).hole (leg p a b ^ i) (leg p A B ^ j) := by
  have pos' : (0 : ℝ) < n := by exact_mod_cast pos
  let e := (n : ℝ)⁻¹ • E
  have eq : n • e = E := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ pos'.ne' E
  have nn' : 0 ≤ e := smul_nonneg (inv_nonneg.mpr pos'.le) nn
  refine cascade plan e nn' ?_ h ij le (by rwa [eq]) v
  intro d' h' c' le' sub' v'
  apply Duo.bands _ ab.pos ab.le ab.short AB.pos AB.le AB.short
  intro U V k l u v
  exact w.single plan h' nn' ((thick_hit th u v).scale pos') le' sub' v'

end Beacon

structure Slice (E : Seam K) : Prop where
  nn : 0 ≤ E
  cp : HasCompactSupport E

lemma Slice.leaf (e : Slice E) (ne : x ≠ y) :
    Leaf {x} y (seam x y E) E.flip.mass := .seam_one ne e.nn e.cp

namespace Beacon
variable {g} (w : Beacon g)
local notation:max "♪" d:arg => score (g.clock m) plan d
include w

lemma pay (ne : x ≠ y) (e : Slice E) (m) : Pay (F m) (τ x) (τ y) (bill x y E) :=
  (w.hall.weave m).pay (e.leaf ne) ((w.vic.pair ne e.nn e.cp).xy m)

include plan
lemma edge (ne : x ≠ y) (e : Slice E) :
    (F m).CapTo L ∅ d [τ x] {bill x y E} d :=
  (w.pay ne e m).edge plan

/-- Detect mixed membership by restriction to a sufficiently thick seam. -/
lemma hoop (h : Bearing S x y d) {n i j : ℕ} (pos : 0 < n) (ij : i + j ≤ n + 1)
    (e : Slice E) (ab : Span p a b) (AB : Span p A B)
    (th : Aglow.Thick E n a b A B)
    (hy : (F m).CapSeen (τ y) [τ x] {bill x y E} d)
    (k : (F m).CapTo L ∅ d [τ x] {bill x y E} d)
    (v) :
    Γ k.map v ∈ (joint g x y hy).hole (leg p a b ^ i) (leg p A B ^ j) ↔
    v ∈ (♪d).hole (leg p a b ^ i) (leg p A B ^ j) := by
  have ses := (w.pay h.ne e m).sections plan (sub_le_self d (seam_nonneg e.nn))
    ((w.hall.weave m).van h.ne plan (h.sub E).free)
  have l : Link (♪d) (joint g x y hy) (Γ k.map) := duet_link ..
  apply l.iff ses.surj _ v
  intro u hu
  obtain ⟨t, rfl⟩ := (ses.ex u).mp hu
  exact w.currents plan h pos ij e.nn ab AB th _ le_rfl t

end Beacon

end Cascade

section Listener

open Cell Real ENV
local notation "ζ" => Light.spike p
local notation "canon" => (List.Perm.refl _ : Plan (τ x) (τ y) _)

lemma Bearing.rect (ne : x ≠ y) (eq : d.2 = 0)
    (nn : ∀ i, i ≠ x → i ≠ y → 0 ≤ S.bed.w d i) :
    Bearing S x y d where
  ne := ne
  skirt _ _ _ := by simp [eq]
  free := ⟨fun _ _ _ => by simp [eq],
    fun i hi => by simp at hi; exact nn i hi.1 hi.2⟩

omit [MeasurableSpace K] [BorelSpace K] in
lemma garter {E : Seam K} {l h} (sash : E.Sash l h t) : Slice E :=
  ⟨sash.nonneg, sash.compact⟩

namespace Beacon
variable {g} (w : Beacon g)
variable {P H E : Seam K}
variable {d₀ d₁ : Paint K}
include w

private lemma resonant (b₀ : Bearing S x y d₀) (b₁ : Bearing S x y d₁)
    (s₀ : Slice P) (s₁ : Slice E)
    (nn : 0 ≤ H) (sub : d₀ ≤ d₁ - seam x y H)
    (j : (F m).CapTo [τ x] {bill x y P} d₀ [τ x] {bill x y E} d₁)
    (hy : (F m).CapSeen (τ y) [τ x] {bill x y E} d₁)
    {k i : ℤ} (th : Thick H 1 k i I J) (v) :
    let A := joint g x y hy
    A.mask I J (Γ j.map v) ∈ A.hole (ζ k) (ζ i) := by
  intro A
  have r := w.edge canon (d := d₀) (m := m) b₀.ne s₀
  have u := (F m).capUpTo [τ x, τ y] ∅ j.le
  have r' := w.edge canon (d := d₁) (m := m) b₁.ne s₁
  have l : Link (score (g.clock m) canon d₁) A (Γ r'.map) := duet_link ..
  have epi : Function.Surjective (Γ r.map) :=
    (w.hall.weave m).pay_surj canon (s₀.leaf b₀.ne) (w.pay b₀.ne s₀ m) b₀.free
  obtain ⟨a, rfl⟩ := epi v
  have eq : Γ j.map (Γ r.map a) = Γ r'.map (Γ u.map a) :=
    Subtype.ext (r.diamond j u r' a)
  rw [eq, ← l.mask]
  exact l.hole (w.single canon b₁ nn th j.le sub a)

private structure Line (p : ℕ) [Fact p.Prime] (S : Stage K) (x y : ℕ)
    (P E : Seam K) (d₀ d₁ : Paint K) where
  m : ℕ
  j : ((S.spools.warp p).F m).CapTo [timer p (tack K x)] {seam x y P} d₀
    [timer p (tack K x)] {seam x y E} d₁
  v : (((S.spools.warp p).F m).cap [timer p (tack K x)] {seam x y P} d₀).cycles 0

lemma plateau : Aglow.Plateau S g := by
  intro x y ne a b c pa ab _ P H E np nh eq l h t sash
    l₀ h₀ ll hs hh supp u v lo hi plt d d₀ d₁ rect nn e₀ e₁
  have sash' := sash.mono (show t ≤ t + 1 by linarith)
  have p' := sash'.subedge np (show P ≤ E by rw [eq]; exact le_add_of_nonneg_right nh)
  have sp : P.Sash l₀ h₀ (t + 1) :=
    ⟨np, hs, p'.thick, (sub_le_sub hh ll).trans_lt p'.short, p'.le, supp⟩
  have pos := add_pos_of_nonneg_of_pos sash.thick zero_lt_one
  have src := w.vic.fit ne sp pos
  have tgt := w.vic.fit ne sash' pos
  have based := Bearing.rect ne rect nn
  have b₀ : Bearing S x y d₀ := e₀.symm ▸ based.add P
  have b₁ : Bearing S x y d₁ := e₁.symm ▸ based.add E
  have sub : d₀ ≤ d₁ - seam x y H := by
    rw [e₀, e₁, eq, map_add, ← add_assoc, add_sub_cancel_right]
  have short := sash.short.trans_le (log_le_log (by norm_num)
    (show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le))
  obtain ⟨δ, δp, test⟩ := plateau_thick ll hh short lo hi plt
  let U := Line p S x y P E d₀ d₁
  let A (i : U) := joint g x y (tgt.seenR i.m d₁)
  let out (i : U) := Γ i.j.map i.v
  suffices ∃ m : ℕ, ∀ i, p ^ m • out i ∈ (A i).hole (leg p a b) (leg p 0 c) by
    obtain ⟨m, e⟩ := this
    exact ⟨m, fun n _ j v => e ⟨n, j, v⟩⟩
  apply Duo.Dark.band δp pa ab
  intro I J k wi wj hit
  by_cases hp : ∃ j, Could l₀ h₀ I J j
  · obtain ⟨j, hj⟩ := hp
    obtain ⟨al, z⟩ := test I J wi wj j hj
    have th := z k fun _ hx => (hit _ hx).2
    rw [add_comm j] at th
    obtain ⟨n, cr⟩ := joint_cross tgt al k c
    exact Duo.Dark.of_once n (fun i => cr _ _ _ (w.resonant b₀ b₁ (garter sp)
      (garter sash) nh sub i.j _ th i.v))
  · apply Duo.Dark.of_once 0
    intro i
    have bnd : Link (joint g x y (src.seenR i.m d₀)) (A i) (Γ i.j.map) := duet_link ..
    dsimp only [out]
    rw [← bnd.mask, joint_gap src (not_exists.mp hp)]
    simp

end Beacon

end Listener

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
