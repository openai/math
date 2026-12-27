module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Letters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {R : Type v} [Ring R] [Algebra ℚ R]
variable {M : Arena R} {D : Market R d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}

variable {P : Shifts d} {p : Test P}
  {S : Finset P.Letter} {E : Finset P.EqIdx}
  {B J K q n : ℕ} {r τ η : ℝ} {F : Platform X p η n}
variable {c : ℝ}
open Finsupp (degree)

/-!
# Local removal and equations

First clamp just basics in a vanishing local expression (small
error). Project to the middle cube to obtain the fully clamped
expression with small error: at most one other factor enters any
monomial, and erasure for that factor needs only the narrow purchased
tabs. The hub clearance is too small to perturb the tabs.
Then transport errors by equation certificates.
-/

namespace Bench

variable {m : Mesh P S E B K η n n Set.univ R} (w : Bench F m J q r τ)

/-- Clamp only basics. -/
def partialClamp (i : m.G) :=
  if i ∈ m.basic then w.clamp i else w.gen i

theorem partial_close (h : w.Bought Y c) (i) :
    Y.Close c (margin n) (fee n) (w.gen i) (w.partialClamp i) := by
  unfold partialClamp
  split
  · exact w.clamp_close h ‹_›
  · exact (w.gen_v h.toPosition i).close

variable {e : m.G →₀ ℕ} {f : Poly d m.G}

theorem partial_same (he : Only m.basic e) :
    mpow w.partialClamp e = mpow w.clamp e :=
  mpow_congr fun i hi => _root_.ite_eq_left (he i hi)

def middle (F : Platform X p η n) :=
  X.part mainPage (cube F (rho n + slab n / 2))

theorem middle_v {a} {x : X.A} (hv : Y.V c x a) : Y.V c (middle F x) a := hv.part ..

theorem wider (h : w.Bought Y c) {g} (hg : g ∉ m.basic) :
    Y.V c (X.part mainPage (cube F (rho n + slab n)) (w.gen g) - w.clamp g)
      (margin n) := by
  rw [clamp, radius, _root_.ite_eq_right hg]
  exact slab_cage (fun _ => le_add_of_nonneg_right (slab_pos w.g.np).le) (fun i => h.strata i g)

/-- Linear factor under a narrow coefficient. -/
theorem middle_lin (h : w.Bought Y c) {z : X.A} {a}
    (hz : Y.V c z (-beta n))
    (hc : ∀ i : F.w.Face, X.Conf mainPage z ⟨F.frame.dir i, a⟩) (ha : a < slab n / 2)
    {g} (hg : g ∉ m.basic) :
    Y.V c (middle F (z * w.gen g) - z * w.clamp g) (margin n - beta n) := by
  have fix : middle F (z * w.clamp g) = z * w.clamp g := by
    refine (in_cage.mpr (fun i => ((hc i).mul (w.clamp_conf i g)).mono ?_)).fix
    rw [radius, _root_.ite_eq_right hg, add_comm a]
    exact add_le_add le_rfl ha.le
  rw [← fix, middle, cube, erase_cage (b := fun _ => rho n + slab n)]
  · rw [← map_sub, ← mul_sub]
    exact ((hz.mul (w.wider h hg)).part _ _).mono (by linarith)
  intro i
  exact ⟨a, by simpa using hc i.flip, by linarith⟩

/-- Bound for the 'constant' part of a local monomial: its transfer
factor and a basic monomial. -/
theorem coeff_bound (h : Position F Y c) (hs : Clear (token n) (hub n) f)
    {a} (ha : a ∈ f.coeff.support) (hd : degree e ≤ n) (he : Only m.basic e) :
    Y.V c (F.ticket (hub n) a * mpow w.clamp e) (-beta n) ∧
      ∃ b, b < slab n/2 ∧ ∀ i : F.w.Face,
        X.Conf mainPage (F.ticket (hub n) a * mpow w.clamp e) ⟨F.frame.dir i,b⟩ := by
  constructor
  · refine ((h.ticket ..).mul (v_mpow (fun g _ => w.clamp_v h g))).mono ?_
    rw [zero_add]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) fee_nn)
  refine ⟨_, w.g.move_hub, fun i => (F.hub_travel w.g.es (hs a ha) i).mul ?_⟩
  refine (conf_mpow ?_).mono (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hd) (tiny_pos w.g.np).le)
  intro g hg
  simpa [radius, he g hg] using w.clamp_conf i g

variable (h : w.Bought Y c)
include h

theorem middle_mono (hs : Clear (token n) (hub n) f)
    {a} (ha : a ∈ f.coeff.support) (hd : degree e ≤ n)
    (hl : Poly.linDegree m.basic e ≤ 1) :
    Y.V c (middle F (F.ticket (hub n) a * mpow w.partialClamp e) -
      F.ticket (hub n) a * mpow w.clamp e) (margin n - beta n) := by
  rcases only_or m.basic e with he|⟨g,hg,e,rfl,he⟩
  · rw [w.partial_same he]
    obtain ⟨_,b,hb,hc⟩ := w.coeff_bound h.toPosition hs ha hd he
    rw [middle, cube, In.fix (in_cage.mpr fun i => (hc i).mono
      (show b ≤ rho n + slab n/2 by linarith [rho_pos w.g.np])), sub_self]
    exact v_zero
  have only : Only m.basic e := only_zero (by omega)
  rw [map_add] at hd
  rw [mpow_add, mpow_add, w.partial_same only, mpow_single, mpow_single,
    partialClamp, _root_.ite_eq_right hg, ← mul_assoc, ← mul_assoc]
  obtain ⟨hv,b,hb,hc⟩ := w.coeff_bound h.toPosition hs ha (by omega) only
  exact w.middle_lin h hv hc hb hg

theorem removed (hf : f.LocalRel m.eval m.basic n) :
    Y.V c (F.read w.clamp (hub n) f) (margin n - beta n) := by
  have hv : Y.V c (middle F (F.read w.partialClamp (hub n) f)) (margin n - beta n) := by
    have he := w.read_has (hub_clear hf.deg hf.supp)
    rw [hf.vanishes] at he
    have hc := h.toPosition.close_read (hub n) hf.deg (fun _ _ g _ => w.partial_close h g)
    rw [w.T.unique he (w.T.zero _)] at hc
    apply middle_v
    simpa [beta] using hc.err.neg
  suffices he : Y.V c (middle F (F.read w.partialClamp (hub n) f) -
      F.read w.clamp (hub n) f) (margin n - beta n) by simpa using hv.sub he
  rw [Platform.read_eq, Platform.read_eq, map_sum, ← Finset.sum_sub_distrib]
  refine v_sum fun a ha => ?_
  rw [map_smul, ← smul_sub]
  exact (w.middle_mono h (hub_clear hf.deg hf.supp) ha (hf.deg _ ha) (hf.linear _ ha)).smul _

theorem certified (hf : f ∈ Poly.cert m.eval m.basic n (B*N n)) :
    Y.V c (F.read w.clamp (q*big J n) f) (margin n - 2*beta n) := by
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨m',L,rfl,hd,hs,hL⟩ := hf
    have hh : hub n ≤ q*big J n := by have := w.room; omega
    have eq := pn_mul F.t w.clamp (w.multiplier_clear hd hs) (hub_clear hL.deg hL.supp)
    rw [Nat.sub_add_cancel hh] at eq
    rw [Platform.read,eq]
    exact ((h.toPosition.read _ hd (w.clamp_v h.toPosition)).mul
      (w.removed h hL)).mono (by linarith)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul _ _ _ hx => rw [map_smul]; exact hx.smul _

omit h in
theorem power_rel {e} (he : e ∈ E)
    (hp : ∀ l ∈ P.uses e, l ∈ m.power) (hz : m.val (P.rel e) = 0) :
    num (F.den J) w.letter q (P.rel e) = 0 := by
  have hh := w.T.num_comp (F.den J) w.letter m.val (w.b.q_rel e he) w.den_has (by
    intro l hl
    have hu := P.vars e hl
    have hs := w.b.uses e he hu
    rw [w.letter_power hs (hp l hu)]
    exact w.op_has l hs)
  rw [hz] at hh
  exact w.T.unique hh (w.T.zero _)

variable [Nonempty d] {l : P.Letter}

theorem direct_close (hl : l ∈ S) (hd : l ∈ m.direct) :
    Y.Close c (margin n) (beta n) (w.letter l) (w.direct l) := by
  rw [letter, _root_.ite_eq_left hl]
  split
  · rename_i hp
    rw [← w.direct_eq hl hd]
    obtain ⟨_,hf,_,hb⟩ := m.direct_ok l hl hd
    exact h.toPosition.close_read _ hf (fun a ha g hg =>
      w.clamp_close h (only_zero (hb hp a ha) g hg))
  · exact (w.direct_v h.toPosition hl hd).close

omit h in
theorem direct_rel {e} (he : e ∈ E) (hd : ∀ l ∈ P.uses e, l ∈ m.direct) :
    num (F.den J) w.direct q (P.rel e) =
      F.read w.clamp (q*big J n) (MvPolynomial.aeval m.formula (P.rel e)) := by
  have hh := (polyTrail F.t (token n) w.clamp).trail.num_comp
    (F.den J) w.direct (MvPolynomial.aeval m.formula)
    (w.b.q_rel e he) (pn_unit _ _ _ (big J n)) (by
      intro l hl
      have hu := P.vars e hl
      rw [MvPolynomial.aeval_X]
      exact pn_has _ _ (w.direct_clear (w.b.uses e he hu) (hd _ hu)))
  exact hh.2.symm

theorem equation (e) (he : e ∈ E) :
    Y.V c (num (F.den J) w.letter q (P.rel e)) (beta n/τ) := by
  rcases m.rel _ he with ⟨hp,hz⟩ | ⟨hd,hc⟩
  · rw [w.power_rel he hp hz]; exact v_zero
  have hb := (beta_pos w.g.np).le
  have err := (close_num hb (w.b.q_rel _ he) (h.toPosition.den J)
    (fun l hl => w.direct_close h (w.b.uses e he (P.vars e hl)) (hd _ (P.vars e hl)))).err
  rw [w.direct_rel he hd] at err
  have h1 : beta n/τ ≤ margin n - q*beta n := by linarith [w.g.keep]
  have h2 : beta n/τ ≤ margin n - 2*beta n := by
    linarith [w.g.keep, mul_nonneg (Nat.cast_nonneg q) hb]
  simpa using (err.mono h1).add ((w.certified h hc).mono h2)

end Bench

/-!
## Power-side sharpening

Upgrade the rough tilt that was purchased on truncated letters.
Apply a power identity. Both sides at twice the tilt have at least
a rough bound. Their discrepancy is tiny vertically (from
truncation), hence has a very strong single tilt bound by
interpolation. This lets us import to the letter the sharp tilt
bound from the formula for its power, hence get the required
directional approximation.
-/

private theorem tilt_boost {u : Dir d} {x y : X.A} {α H B L δ : ℝ}
    (ha : 0 ≤ α) (hr : 0 ≤ L) (hd : 0 ≤ δ)
    (hl : X.Conf mainPage x ⟨-u,L⟩) (hx : X.Conf mainPage x ⟨u,L⟩)
    (hsieve : Y.Strips c mainPage u x (-L) L δ (5*α*L))
    {k : ℕ} (hk : 0 < k)
    (hm : Y.Weigh c mainPage u (2*α) x (-(2*α*B)))
    (herr : Y.V c (x^k-y) (4*(α*L)))
    (hy : ∀ γ, γ = α ∨ γ = 2*α → Y.Weigh c mainPage u γ y (k * -(γ*H)))
    (hB : 2*k*B ≤ L) (hH : 2*k*|H| ≤ L) :
    Y.Weigh c mainPage u α x (-(α*H)-α*δ) := by
  have hi : -(α*L) ≤ k * -(2*α*B) := by
    linarith [mul_le_mul_of_nonneg_left hB ha]
  have hs : |2*k*α*H| ≤ α*L := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*k*α by positivity)]
    linarith [mul_le_mul_of_nonneg_left hH ha]
  rw [abs_le] at hs
  have h0 := ((hm.pow (by positivity) k).mono hi).sub ((hy _ (.inr rfl)).mono (by linarith))
  have hpos := mul_nonneg ha hr
  have h1 := h0.mid herr
  have hh : -(α*H)+α*L ≤ 5*α*L := by
    have hh : |H| ≤ L := le_trans (le_mul_of_one_le_left (abs_nonneg _) (by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith)) hH
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 ha]
  refine Masses.sieve (powered hm.short hk ?_) (by simpa) hx hsieve hh ha hd
  rw [← sub_add_cancel (x^k) y]
  exact (h1.mono (by linarith)).add (hy _ (.inl rfl))

private lemma weigh_mpow {G : Type*} {v : G → X.A} {m : G →₀ ℕ}
    {u : Dir d} {γ a : ℝ} (hp : 0 ≤ γ)
    (h : ∀ i ∈ m.support, Y.Weigh c mainPage u γ (v i) a) :
    Y.Weigh c mainPage u γ (mpow v m) (degree m * a) := by
  refine exp_induct_on m h ?_ (fun m i hi ih => ?_)
  · simpa using weigh_one (Y := Y) (c := c) (P := mainPage) (u := u) hp
  rw [mpow_add, mpow_single, map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul]
  exact ih.mul hi hp

namespace Bench

variable {m : Mesh P S E B K η n n Set.univ R} (w : Bench F m J q r τ)

def trunc (g : m.G) := F.trim K (w.gen g)

variable {k : ℕ} {f : Poly d m.G} {l : P.Letter} (h : w.Bought Y c)
include h

theorem trunc_mark (hf : Flight F J τ (P.shape l) k f)
    (hb : f.LinearLE m.basic 0)
    (i : F.w.Face) (γ : ℝ) (hg : γ = angle n ∨ γ = 2*angle n) :
    Y.Weigh c mainPage (F.frame.dir i) γ (F.read w.trunc (k*big J n) f)
      (k * -(γ*(dest J (P.shape l) i.val + τ/4))) := by
  have hγ : 0 ≤ γ := by rcases hg with rfl|rfl <;> linarith [angle_pos w.g.np]
  rw [Platform.read_eq]
  refine weigh_sum fun a ha => Weigh.smul ?_ _
  have only := only_zero (hb _ ha)
  have hc := (hf.trip a ha).frame i.flip
  rw [Frame.dir_flip] at hc
  have ht := (h.toPosition.ticket _ a).weigh hγ hc ((hf.trip a ha).frame i)
  refine (ht.mul (weigh_mpow (v := w.trunc) hγ
    (fun g hh => (h.basics g (only g hh)).weigh i _ hg)) hγ).mono ?_
  have err : degree a.2 * (tiny n/2) ≤ k*(τ/8) := calc
    _ ≤ (n : ℝ)*k * rho n :=
      mul_le_mul (by exact_mod_cast hf.deg a ha) (by linarith [w.g.tiny_rho, tiny_pos w.g.np])
        (by linarith [tiny_pos w.g.np]) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (n : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left w.g.rho_τ (by positivity)
  linarith [mul_le_mul_of_nonneg_left err hγ]

variable [Nonempty d]

theorem trunc_error (hl : l ∈ S) (hp : l ∈ m.power)
    (hf : Flight F J τ (P.shape l) k f) (hb : f.LinearLE m.basic 0)
    (he : w.op l ^ k = F.read w.gen (k*big J n) f) (hk : k ≤ n^K) :
    Y.V c ((F.trim K (w.op l)) ^ k -
      F.read w.trunc (k*big J n) f) (4*(angle n*roof K n)) := by
  have hx := (((h.operators l hl).close (beta_pos w.g.np).le
    (w.op_v h.toPosition hl hp)).pow k).err
  have hy := (h.toPosition.close_read (v' := w.trunc) (k * big J n) hf.deg
    (fun a ha g hg => (h.basics g (only_zero (hb a ha) g hg)).close fee_nn
      (w.gen_v h.toPosition g))).err
  rw [← he, Nat.cast_mul, mul_comm (n : ℝ), mul_assoc (k : ℝ), show (n:ℝ)*fee n = beta n from rfl] at hy
  have hs := hy.sub hx
  rw [sub_sub_sub_cancel_left] at hs
  refine hs.mono ?_
  have hr : k * beta n ≤ angle n * roof K n :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (beta_pos w.g.np).le).trans w.g.roof_error
  linarith

theorem power_near (hl : l ∈ S) (hp : l ∈ m.power) (i : F.w.Face) :
    Y.V c (w.op l - X.proj mainPage ⟨F.frame.dir i,dest J (P.shape l) i.val + τ⟩
      (w.op l)) (beta n/τ) := by
  obtain ⟨k,f,hk,hk',he,hf,hb⟩ := w.power_flight hl hp
  have cap (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ N n + (2*J+2 : ℝ)) :
      2*k*x ≤ roof K n :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') (by norm_num))
      hh hx (by positivity)).trans w.g.roof_big
  have dest_le : |dest J (P.shape l) i.val + τ/4| ≤ N n + (2*J+2 : ℝ) := by
    have h1 : |edge (P.shape l).horiz i.val| ≤ J := by
      by_cases hb : (P.shape l).horiz.pts.Nonempty
      · obtain ⟨⟨z,y⟩,⟨hz,hy⟩,e⟩ := edge_max hb i.val
        obtain rfl : z = 0 := le_antisymm hz.2 hz.1
        rw [← e]
        refine (i.val.abs _).trans ?_
        have hb := w.b.J_shift l hl y hy
        simpa [Prod.norm_def] using (show ‖y‖ ≤ (J : ℝ) by linarith)
      rw [edge_empty hb, abs_neg, abs_one]
      exact_mod_cast w.Jp
    have h2 := (i.val.abs _).trans (drift_norm J)
    unfold dest
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [w.g.tp, w.g.ts]
  have paid := h.operators l hl
  have ha := (angle_pos w.g.np).le
  have hi := tilt_boost ha (roof_pos w.g.np).le (by positivity)
    (F.lower i) (F.upper i) (F.pierce i (h.pierces i l hl)) hk
    (paid.weigh i _ (.inr rfl)) (w.trunc_error h hl hp hf hb he hk')
    (w.trunc_mark h hf hb i) (cap _ (by positivity) (by linarith))
    (cap _ (abs_nonneg _) dest_le)
  refine paid.recover _ ((hi.tail _).mono ?_) ?_
  · linarith [w.g.angle_gain, mul_le_mul_of_nonneg_left w.g.sieve ha]
  · exact (le_trans (le_add_of_nonneg_left (by have := beta_pos w.g.np; positivity))
      w.g.keep).trans w.margin_tail

theorem letter_near (l : P.Letter) :
    Y.V c (w.letter l - X.part mainPage (target F.w F.frame J 1 τ (P.shape l).horiz)
      (w.letter l)) (beta n/τ) := by
  refine near_part (all_cage.mpr fun i => ?_)
  simp only [Nat.cast_one, one_mul]
  let C : Cut d := ⟨F.frame.dir i, dest J (P.shape l) i.val + τ⟩
  apply w.cases_letter (mot := fun x => Y.V c (x-X.proj mainPage C x) (beta n/τ))
  · simp
  · exact fun hl hp => w.power_near h hl hp i
  · intro hl hd
    unfold C
    rw [(w.direct_conf hl hd i).fix, sub_self]
    exact v_zero

omit h in
include w in
theorem resolution : ∃ a : Resolution.{v} p E J q r, F.w ≤ a.w ∧ a.τ = τ := by
  obtain ⟨Y,c,h⟩ := w.contract.procure w.petition
  exact ⟨{
    Op := R
    M := M
    market := D
    space := X
    Y := Y
    c := c
    w := F.w
    frame := F.frame
    τ := τ
    τ_pos := w.g.tp
    β := beta n
    β_pos := beta_pos w.g.np
    D := F.den J
    letter := w.letter
    input := F.input
    den_v := h.toPosition.den _
    den_conf := w.den_conf
    input_v := h.input_v
    input_conf s := in_cage.mpr (fun i => by simpa using F.input_conf s i)
    survival := h.survival
    letter_v := w.letter_v h.toPosition
    letter_near := w.letter_near (w.bought h)
    rel := w.equation (w.bought h)
    test := h.test
  }, le_rfl, rfl⟩

end Bench

/-- Single-mesh Laurent realization with the pressure input ready. -/
structure LiveMesh {d : Type} [Fintype d] (P : Shifts d) (S : Finset P.Letter)
    (E : Finset P.EqIdx) (B K : ℕ) (η : ℝ) (n : ℕ) where
  R : Type v
  [ring : Ring R]
  [alg : Algebra ℚ R]
  [ne : Nontrivial R]
  ready : Ready d R
  mesh : Mesh P S E B K η n n Set.univ R

attribute [instance] LiveMesh.ring LiveMesh.alg LiveMesh.ne

theorem solvable [Nonempty d] (basis : Basis d)
    (supply : ∀ (p : Test P) S J K q, Supply.{v} p S J K q)
    (mesh : ∀ (S : Finset P.Letter) (E : Finset P.EqIdx), (∀ e ∈ E, P.uses e ⊆ S) →
      ∃ B K, ∀ η, 0 < η → ∃ᶠ n in atTop, Nonempty (LiveMesh.{v} P S E B K η n)) :
    Solvable.{v+1} P := by
  intro p E
  let S := E.biUnion P.uses
  have hu : ∀ e ∈ E, P.uses e ⊆ S :=
    fun e he _ hl => Finset.mem_biUnion.mpr ⟨e, he, hl⟩
  obtain ⟨B,K,hm⟩ := mesh S E hu
  obtain ⟨J,q,hb⟩ := bounds p hu B
  obtain ⟨r,hr,hs⟩ := supply p S J K q
  refine Resolution.solve.{v} (J := J) hr hb.q_rel hb.q_test ?_
  intro u δ hδ
  obtain ⟨τ,tp,ts,tδ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ < δ :=
    ⟨min (δ/2) 1, by positivity, min_le_right .., lt_of_le_of_lt (min_le_left ..) (by linarith)⟩
  obtain ⟨η,ep,es,g⟩ := gauge_eventually (d := d) (J := J) (K := K) tp ts hb.qp
  obtain ⟨n,⟨m⟩,hg,hav⟩ := ((hm η ep).and_eventually (g.and (hs u τ η tp ts ep es))).exists
  obtain ⟨_,_,_,_,hu,⟨w⟩⟩ := bench m.mesh basis m.ready hav hb hg
  obtain ⟨a,ha,eq⟩ := w.resolution
  exact ⟨a,hu.trans ha,eq.trans_lt tδ⟩

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
