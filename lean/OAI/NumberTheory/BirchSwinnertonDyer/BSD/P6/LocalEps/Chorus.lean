module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Reckon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.TrayPi

/-!
# Chorus: beam for a word of positive representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open Filter Polynomial

variable {L : Base p}
  (X : Word L) (c : X.Coords) (ρ : L →ₐ[ℚ_[p]] K)

namespace Word

def Test (a : K) : Prop :=
  ∀ i, ClearAt (X.V i) (X.factor ρ a i)

def Shines (b : K) : Prop :=
  ∀ i, (c i).Shines b

lemma eventually_test : ∀ᶠ a in cofinite, X.Test ρ a := by
  unfold Test
  refine eventually_all.2 fun i => ?_
  have hi : Injective fun a => X.factor ρ a i :=
    mul_right_injective₀ ((_root_.map_ne_zero ρ).mpr (X.c i).ne_zero)
  exact hi.tendsto_cofinite.eventually (eventually_clear _)

lemma pitch_test {a t : K} (ha : X.Test ρ a) (ht : X.Test ρ t) (i) :
    pitch p (X.factor ρ a i) - pitch p (X.factor ρ t i) = pitch p a - pitch p t := by
  obtain ⟨hc,ha'⟩ := mul_ne_zero_iff.mp (ha i).ne
  rw [factor, factor, pitch_mul p hc ha', pitch_mul p hc (mul_ne_zero_iff.mp (ht i).ne).2]
  abel

end Word

namespace ColumnDisc
variable (D)

def extCoeff : L →ₐ[ℚ_[p]] D.R := ((D.R.const K).toAlgHom).comp ρ

lemma bot_extCoeff (z) : D.bot (D.extCoeff ρ z) = ρ z := D.bot_const _
lemma top_extCoeff (z) : D.top (D.extCoeff ρ z) = ρ z := D.top_const _

end ColumnDisc

namespace Word

lemma factor_ext (D : ColumnDisc K b) (a) (i) :
    X.factor (D.extCoeff ρ) (algebraMap K D.R a) i =
    algebraMap K D.R (X.factor ρ a i) :=
  (map_mul (algebraMap K D.R) (ρ (X.c i)) a).symm

abbrev tray (D : ColumnDisc K b) (a : K) : Tray D where
  disc := X.cube c (D.extCoeff ρ) (algebraMap K D.R a) D.w
  bot := X.cube c ρ a 0
  top := X.cube c ρ a b
  low := X.cubeMap c D.bot.toAlgHom D.bot.cont (D.bot_extCoeff ρ) (D.bot_const a) D.bot_w
  high := X.cubeMap c D.top.toAlgHom D.top.cont (D.top_extCoeff ρ) (D.top_const a) D.top_w

abbrev partTray (D : ColumnDisc K b) (a : K) (i : X.ι) : Tray D :=
  (c i).trayAt D (X.factor ρ a i) _ (X.factor_ext ρ D a i)

variable {X c}
namespace Shines
variable (h : X.Shines c b)

def up (a : K) : X.coker c b ≃ₗ[K] (X.cube c ρ a b).H1 :=
  (LinearEquiv.piCongrRight (fun i => (h i).up (X.factor ρ a i))).trans
    (Trio.piH1 _).symm

variable {ρ} {a : K}

def down (ha : X.Test ρ a) : X.Parts K ≃ₗ[K] (X.cube c ρ a 0).H1 :=
  (LinearEquiv.piCongrRight (fun i => (h i).down (ha i))).trans (Trio.piH1 _).symm

lemma up_symm (x : (X.cube c ρ a b).H1) :
    (h.up ρ a).symm x = X.proj c ρ a b x := rfl

lemma proj_up (x) :
    X.proj c ρ a b (h.up ρ a x) = x := by
  rw [← h.up_symm]
  exact (h.up ρ a).symm_apply_apply x

include h

lemma proj_bij : Bijective (X.proj c ρ a b) :=
  (h.up ρ a).symm.bijective

lemma down_apply (ha : X.Test ρ a) (x) :
    h.down ha x = X.exp c ρ a x := rfl

lemma partReady (D : ColumnDisc K b) (ha : X.Test ρ a) (i) :
    (X.partTray c ρ D a i).Ready := by
  rw [partTray,Coord.trayAt_eq]
  exact (h i).ready D (ha i)

lemma ready (D : ColumnDisc K b) (ha : X.Test ρ a) :
    (X.tray c ρ D a).Ready :=
  Tray.Ready.pi (h.partReady D ha)

variable {ι κ : Type}

def beam (D : ColumnDisc K b) (ha : X.Test ρ a)
    (x : Basis ι K (X.Parts K)) (y : Basis κ K (X.coker c b)) :=
  (X.tray c ρ D a).gap (x.map (h.down ha)) (y.map (h.up ρ a))

lemma beam_change (D : ColumnDisc K b) {μ ν : Type} [Fintype ι] [Fintype κ]
    (ha : X.Test ρ a)
    (x : Basis ι K (X.Parts K)) (y : Basis κ K (X.coker c b))
    (u : Basis μ K (X.Parts K)) (v : Basis ν K (X.coker c b)) :
    h.beam D ha x y + weigh p x u - weigh p y v = h.beam D ha u v := by
  rw [← weigh_map p x u (h.down ha), ← weigh_map p y v (h.up ρ a)]
  exact (h.ready D ha).change (x.map _) (y.map _) (u.map _) (v.map _)

omit h in
private lemma pi_basis {ι : Type} [Fintype ι] {κ : ι → Type} (A : ι → Trio K)
    {U : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (e : ∀ i, U i ≃ₗ[K] (A i).H1) (x : ∀ i, Basis (κ i) K (U i)) :
    (Pi.basis x).map ((LinearEquiv.piCongrRight e).trans (Trio.piH1 A).symm) =
      Trio.piFrame A (fun i => (x i).map (e i)) := by
  classical
  ext ⟨i,j⟩
  rw [Trio.piFrame, Basis.map_apply, Basis.map_apply,LinearEquiv.trans_apply,
    Pi.basis_apply,Pi.basis_apply,Basis.map_apply]
  apply congrArg
  funext k
  change e k _ = _
  by_cases h : k = i
  · subst k; simp
  · simp [h]

private lemma beam_pi (D : ColumnDisc K b) (ha : X.Test ρ a)
    (x : ∀ i, Basis (c i).ι K (Font (X.V i) K))
    (y : ∀ i, Basis (c i).ι K ((c i).Vert b)) :
    h.beam D ha (Pi.basis x) (Pi.basis y) =
      ∑ i, (h i).beam D (ha i) (x i) (y i) := by
  let A := X.partTray c ρ D a
  let u (i) : Font (X.V i) K ≃ₗ[K] (A i).bot.H1 := (h i).down (ha i)
  let v (i) : (c i).Vert b ≃ₗ[K] (A i).top.H1 := (h i).up (X.factor ρ a i)
  change (Tray.pi A).gap
    ((Pi.basis x).map ((LinearEquiv.piCongrRight u).trans (Trio.piH1 _).symm))
    ((Pi.basis y).map ((LinearEquiv.piCongrRight v).trans (Trio.piH1 _).symm)) = _
  rw [pi_basis,pi_basis,Tray.gap_pi A (h.partReady D ha)]
  exact Finset.sum_congr rfl fun i _ =>
    (c i).gap_trayAt D _ _ (X.factor_ext ρ D a i)
      ((h i).low (ha i) (x i)) ((h i).high _ (y i))

lemma frames :
    Nonempty (Basis (Σ i, (c i).ι) K (X.Parts K)) ∧
    Nonempty (Basis (Σ i, (c i).ι) K (X.coker c b)) :=
  ⟨⟨Pi.basis (fun i => (h i).frames.1.some)⟩, ⟨Pi.basis (fun i => (h i).frames.2.some)⟩⟩

end Shines
variable (X)

def totalDelta (a : K) : ℝ :=
  ∑ i, deltaAt (X.V i) (X.factor ρ a i)

variable {X ρ}

lemma Shines.beam_diff (h : X.Shines c b) (D : ColumnDisc K b) {ι κ : Type}
    {a t : K} (ha : X.Test ρ a) (ht : X.Test ρ t)
    (x : Basis ι K (X.Parts K)) (y : Basis κ K (X.coker c b)) :
    h.beam D ha x y - h.beam D ht x y =
      X.totalDelta ρ a - X.totalDelta ρ t +
        (∑ i, gradient (X.V i) D) * (pitch p a - pitch p t) := by
  let u := fun i => (h i).frames.1.some
  let v := fun i => (h i).frames.2.some
  rw [← h.beam_change D ha (Pi.basis u) (Pi.basis v) x y,
    ← h.beam_change D ht (Pi.basis u) (Pi.basis v) x y,
    sub_sub_sub_cancel_right, add_sub_add_right_eq_sub, h.beam_pi, h.beam_pi,
    ← Finset.sum_sub_distrib,totalDelta,totalDelta,← Finset.sum_sub_distrib,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).beam_diff, X.pitch_test ρ ha ht]

lemma totalDelta_eq {a} (ha : X.Test ρ a) :
    X.totalDelta ρ a =
      pitch p (∏ i, aeval (X.factor ρ a i) (euler (X.V i))) -
      pitch p (∏ i, aeval (X.factor ρ a i)⁻¹ (euler ((X.V i).tateDual p))) := by
  simp only [totalDelta, deltaAt, Finset.sum_sub_distrib]
  rw [pitch_prod p (fun i _ => (ha i).regular.1), pitch_prod p (fun i _ => (ha i).regular.2)]

end Word

namespace Tray

open Pay
variable {A B : Tray D}

lemma Hom.owes {ι : Type} [Fintype ι] (f : A.Hom B)
    {q : ι → D.R} (h : Trio.Arrow f.disc q) (hn : ∀ i, q i ≠ 0) :
    f.Owes (∏ i, q i) := by
  obtain ⟨C,g,s,h₀,h₂,⟨e⟩⟩ := h
  exact ⟨C,g,s,h₀,h₂,(pays_pi (fun i => Slice (q i)) (fun i => pays_slice (hn i))).congr e.symm⟩

lemma Ready.w_divides (ha : A.Ready) {x} (hx : A.low.h1 x = 0) :
    ∃ y, x = D.w • y := by
  obtain ⟨s⟩ := ha.setup
  obtain ⟨x,rfl⟩ := s.e.disc.h1.surjective x
  rw [s.e.low, EmbeddingLike.map_eq_zero_iff] at hx
  obtain ⟨z,rfl⟩ := s.m.low.h1_divides ⟨D.bot_surjective,D.w_ne_zero,D.ker_bot⟩ x hx
  exact ⟨_, map_smul _ _ _⟩

end Tray

lemma ColumnDisc.bottom_shift (D : ColumnDisc K b) (k : ℤ) :
    D.bot (ell p D.w + k) = k := by
  have e : D.bot (ell p D.w) = ell p (D.bot D.w) :=
    map_ell p D.bot.toAlgHom D.bot.cont D.small
  rw [map_add,map_intCast,e,D.bot_w,ell_zero,zero_add]

namespace Lamp
variable (l : Lamp p)

lemma shift_norm (k : ℤ) :
    ‖ell p l.b + k‖ = ‖ell p l.b‖ := by
  have h : ‖(k : l.K)‖ < ‖ell p l.b‖ :=
    lt_of_le_of_lt (IsUltrametricDist.norm_intCast_le_one _ _) l.large
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',max_eq_left h.le]

lemma shift_ne (k : ℤ) : ell p l.b + k ≠ 0 := by
  rw [← norm_pos_iff,l.shift_norm]
  exact zero_lt_one.trans l.large

lemma top_shift (k : ℤ) : l.D.top (ell p l.D.w + k) = ell p l.b + k := by
  have e : l.D.top (ell p l.D.w) = ell p (l.D.top l.D.w) :=
    map_ell p l.D.top.toAlgHom l.D.top.cont l.D.small
  rw [map_add,map_intCast,e,l.D.top_w]

lemma top_shift_ne (k : ℤ) : l.D.top (ell p l.D.w + k) ≠ 0 := by
  rw [l.top_shift]
  exact l.shift_ne k

lemma disc_shift_ne (k : ℤ) : ell p l.D.w + k ≠ 0 :=
  fun e => l.top_shift_ne k (by rw [e,map_zero])

lemma top_shift_pitch (k : ℤ) : pitch p (l.D.top (ell p l.D.w + k)) = pitch p (ell p l.b) := by
  rw [l.top_shift]
  exact pitch_congr p (l.shift_norm k)

end Lamp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
