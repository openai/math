module

public import OAI.NumberTheory.BSD.C11.C.Axis.Matrix

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Axis

open ShaFiniteness Stage Obj

/-- Local arithmetic with central scalars. -/
class Action (C : Stage) (K : Type*) [Field K] where
  scalars : C.Scalars K

variable {K : Type*} [Field K] {C : Stage} [Action C K] {W : C.Obj}

namespace Action

scoped instance : Algebra K W.End :=
  (scalars.map W).toAlgebra' fun a f => (scalars.comm f a).symm

scoped instance : Module K W where
  smul a x := scalars.map W a x
  one_smul x := by change scalars.map W (1 : K) x = x; simp
  mul_smul a b x := by change scalars.map W (a * b) x = _; rw [map_mul]; rfl
  smul_zero a := map_zero (scalars.map W a)
  smul_add a x y := map_add (scalars.map W a) x y
  zero_smul x := by change scalars.map W (0 : K) x = 0; simp
  add_smul a b x := by change scalars.map W (a + b) x = _; rw [map_add]; rfl

lemma bijective [C.Strict] {V : C.Obj} {f : V ⟶ₒ W}
    (hi : Function.Injective f) (vol : V.vol = W.vol) : Function.Bijective f := by
  refine ⟨hi, Hom.range_eq_top.mp (HeckeWeil.AR.eq_of_len_eq le_top ?_)⟩
  rw [← Hom.map_top, Hom.len_map_of_injective hi]
  exact vol

scoped instance [C.Strict] : IsDedekindFiniteMonoid W.End where
  mul_eq_one_symm {f g} h := by
    have hi : Function.LeftInverse f g := fun x => DFunLike.congr_fun h x
    ext x
    obtain ⟨x, rfl⟩ := (bijective hi.injective rfl).2 x
    exact congrArg g (hi x)

end Action
open Action

abbrev Codes (W : C.Obj) := ℕ → AddSubgroup (Tors → W)

structure Good (p : Frame K) (B : ℕ) (D : Codes W) : Prop extends Law p B D where
  adm {n} : B ≤ n → Admissible (D n)

variable {p : Frame K} {B : ℕ} {D : Codes W} {v : Packet W.End}

section Ring

variable {R : Type*} [Ring R] [Algebra K R]

/-- Codes valued in an operator algebra. -/
def opCode (ρ : R →ₐ[K] W.End) (D : Codes W) (n : ℕ) : AddSubgroup (Tors → R) where
  carrier := {f | ∀ x, (fun t => ρ (f t) x) ∈ D n}
  zero_mem' x := by simp; exact (D n).zero_mem
  add_mem' {f g} hf hg x := by simp; exact (D n).add_mem (hf x) (hg x)
  neg_mem' {f} hf x := by simp; exact (D n).neg_mem (hf x)

private lemma op_prolong (ρ : R →ₐ[K] W.End) :
    opCode ρ (prolong p B D) = prolong p B (opCode ρ D) := by
  funext n
  ext f
  symm
  refine prolong_test (fun x f t => ρ (f t) x) ?_ (fun _ _ _ => Iff.rfl) n f
  intro x s g
  funext t
  change s t • ρ (g t) x = ρ (s t • g t) x
  rw [map_smul]
  rfl

private lemma Good.op_law (h : Good p B D)
    (ρ : R →ₐ[K] W.End) (inj : Function.Injective ρ)
    (coeffs : ∀ n, B ≤ n → CoeffsIn (D n) n ρ.range.toSubring) :
    RightLaw p 0 (opCode ρ (prolong p B D)) := by
  rw [op_prolong]
  apply RightLaw.prolonged
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n hn I card v
    obtain ⟨f, hf, eq⟩ := (h.mds hn).operators (h.adm hn) card (fun i => ρ (v i))
    have hr (t) : ∃ x, ρ x = f t := (h.mds hn).operators_mem (h.adm hn) (coeffs n hn)
      card hf (fun i => ⟨v i, (eq i).symm⟩) t
    choose a ha using hr
    refine ⟨a, ⟨fun x => by simpa [ha] using hf x,
      fun i => inj ((ha _).trans (eq i))⟩, ?_⟩
    rintro g ⟨hg, eg⟩
    funext t
    apply inj
    rw [ha]
    ext x
    exact congrFun ((h.mds hn).unique card.ge (hg x) (hf x) fun i => by rw [eq, eg]) t
  · intro n hn f hf a x
    simp only [Pi.smul_apply, map_smul]
    exact h.scalar hn (hf x) a
  · intro n hn f hf x
    simp only [Pi.smul_apply', map_smul]
    exact h.z hn (hf x)
  · intro n hn f hf x
    simp only [Pi.smul_apply', map_smul]
    exact h.x hn (hf x)
  · intro n hn f hf x
    simp only [Pi.smul_apply', map_smul]
    exact h.y hn (hf x)
  · intro n hn f hf a x
    simp only [map_mul]
    exact hf (ρ a x)

end Ring

namespace Good

variable (h : Good p B D)
include h

lemma law : RightLaw p 0 (opCode (AlgHom.id K _) (prolong p B D)) :=
  h.op_law _ Function.injective_id (fun _ _ _ _ _ _ e _ => ⟨e, rfl⟩)

/-- The extracted packet. -/
def pkt : Packet W.End := h.law.exists_solution.choose

lemma solution : Solution p (opCode (AlgHom.id K _) (prolong p B D)) h.pkt :=
  h.law.exists_solution.choose_spec

lemma chord : Chord p h.pkt := h.solution.toChord

lemma avoids [C.Strict] [CharZero K] : Avoids p h.pkt :=
  h.law.avoids h.solution

lemma eq_pkt (ch : Chord p v)
    (hb : ∀ x, (fun t => v.b t x) ∈ prolong p B D 1)
    (hc : ∀ x, (fun t => v.c t x) ∈ prolong p B D 2) : v = h.pkt :=
  h.law.unique ⟨ch, hb, hc⟩ h.solution

lemma naturality {D' : Codes W} (h' : Good p B D') (H : Tors → W.End)
    (map : ∀ n, B ≤ n → ∀ f ∈ D n, (fun t => H t (f t)) ∈ D' n) :
    Arrow h.pkt h'.pkt H := by
  refine h'.law.naturality h.solution h'.solution H ?_
  intro n f hf x
  exact prolong_map (fun g t => H t (g t))
    (fun s g => funext fun t => (scalars.comm_apply (H t) (s t) (g t)).symm)
    map n _ (hf x)

/-- Recovery from systematic coefficients. -/
theorem recover {S : Subring W.End}
    (scalar : ∀ a : K, scalars.map W a ∈ S)
    (coeffs : ∀ n, B ≤ n → CoeffsIn (D n) n S) :
    h.pkt.X ∈ S ∧ h.pkt.Y ∈ S ∧
      ∀ r, h.pkt.b r ∈ S ∧ ∃ a ∈ S, h.pkt.b r * a = 1 := by
  let A : Subalgebra K W.End := { S with algebraMap_mem' := scalar }
  have hA := h.op_law A.val Subtype.val_injective (by rw [A.range_val]; exact coeffs)
  obtain ⟨w, hw⟩ := hA.exists_solution
  let v : Packet W.End := ⟨w.X, w.Y, fun r => w.b r, fun r => w.c r⟩
  have ch : Chord p v := by
    refine ⟨congrArg Subtype.val hw.b_zero, congrArg Subtype.val hw.c_zero, ?_⟩
    intro r hr
    exact congrArg Subtype.val (hw.eqn hr)
  rw [← h.eq_pkt ch hw.b_mem hw.c_mem]
  refine ⟨w.X.prop, w.Y.prop, fun r => ⟨(w.b r).prop, ?_⟩⟩
  have u := hA.unit_b hw r
  let a : A := ↑u.unit⁻¹
  exact ⟨a, a.prop, congrArg Subtype.val u.mul_val_inv⟩

/-- Generation: another code system with multiplication and `b,c` contains
all the original codes. -/
lemma span {D' : Codes W}
    (z : ∀ n, 0 < n → ∀ f ∈ D' n, p.z • f ∈ D' (n + 1))
    (x : ∀ n, 0 < n → ∀ f ∈ D' n, p.x • f ∈ D' (n + 2))
    (hb : ∀ u, (fun t => h.pkt.b t u) ∈ D' 1)
    (hc : ∀ u, (fun t => h.pkt.c t u) ∈ D' 2)
    {n} (hn : B ≤ n) : D n ≤ D' n := by
  let P := prolong p B D
  have hp : Law p 0 P := h.toLaw.prolonged
  have surj (u : W) (m : ℕ) : ∃ g ∈ P (m+1), g ∈ D' (m+1) ∧ g 0 = u := by
    induction m using Nat.twoStepInduction with
    | zero => exact ⟨_, h.solution.b_mem u, hb u, by simp [h.chord.b_zero]⟩
    | one => exact ⟨_, h.solution.c_mem (-u), hc (-u), by simp [h.chord.c_zero]⟩
    | more m ih _ =>
      obtain ⟨g, hg, hg', eq⟩ := ih
      exact ⟨_, hp.x (Nat.zero_le _) hg, x _ (by omega) _ hg',
        by simp [Pi.smul_apply', eq]⟩
  rw [← h.toLaw.prolong_eq hn]
  clear hn
  change P n ≤ _
  have zero (f) (hf : f ∈ P 0) : f = 0 :=
    (hp.mds le_rfl).unique (I := ∅) (Nat.zero_le _) hf (P 0).zero_mem (by simp)
  induction n with
  | zero => exact fun f hf => zero _ hf ▸ (D' 0).zero_mem
  | succ n ih =>
    intro f hf
    obtain ⟨g, hg, hg', eq⟩ := surj (f 0) n
    obtain ⟨e, he, ee⟩ := hp.lift_zero (Nat.zero_le n) ((P _).sub_mem hf hg) (by simp [eq])
    rw [← sub_add_cancel f g, ← ee]
    refine (D' _).add_mem ?_ hg'
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [zero _ he, smul_zero]; exact (D' _).zero_mem
    · exact z _ hn _ (ih he)

end Good

/-- Crossing relations for two packet families.
`u s` is horizontal packet at ordinate `s`; `v r` vertical at abscissa `r`. -/
structure Cross {R : Type*} [Ring R] (u v : Tors → Packet R) : Prop where
  X : Arrow (v 0) (v 0) (fun s => (u s).X)
  Y : Arrow (v 0) (v 0) (fun s => (u s).Y)
  b (r : Tors) : Arrow (v 0) (v r) (fun s => (u s).b r)

/-- Grid filling at all high bidegrees. -/
def Fills (B : ℕ) (D E : Tors → Codes W) : Prop :=
  ∀ I J : Finset Tors, B ≤ I.card → B ≤ J.card →
    ∀ a : I → J → W, ∃ g : Tors → Tors → W,
      (∀ s, (fun r => g r s) ∈ D s I.card) ∧ (∀ r, g r ∈ E r J.card) ∧
      ∀ (i : I) (j : J), g i j = a i j

namespace Fills

variable {d e : Tors → Codes W}
variable (h : Fills B d e) (hd : ∀ s, Good p B (d s)) (he : ∀ r, Good p B (e r))
include h

lemma symm : Fills B e d := by
  intro J I hJ hI a
  obtain ⟨g, gd, ge, eq⟩ := h I J hI hJ (fun i j => a j i)
  exact ⟨fun s r => g r s, ge, gd, fun j i => eq i j⟩

include hd he

private lemma column {J : Finset Tors} (hJ : B ≤ J.card)
    {k : J} {a : Tors → Tors → W.End}
    (ha : ∀ r, IsColumn (e r J.card) k (a r)) (s : Tors) :
    Arrow (hd k).pkt (hd s).pkt (fun r => a r s) := by
  classical
  apply Good.naturality
  intro m hm f hf
  obtain ⟨I, rfl⟩ := Infinite.exists_subset_card_eq Tors m
  obtain ⟨g, gd, ge, eq⟩ := h I J hm hJ (fun i j => if j = k then f i else 0)
  have main : (fun r => g r k) = f :=
    ((hd k).mds hm).unique (I := I) le_rfl (gd k) hf fun i => by simp [eq]
  have off (j : J) (ne : j ≠ k) : (fun r => g r j) = 0 :=
    ((hd j).mds hm).unique (I := I) le_rfl (gd j) (d _ _).zero_mem fun i => by simp [eq, ne]
  have gg (r) : (fun y => a r y (f r)) = g r := by
    refine ((he r).mds hJ).unique (I := J) le_rfl ((ha r).mem _) (ge r) ?_
    intro j
    by_cases hj : j = k
    · rw [hj, (ha r).diag]
      exact (congrFun main r).symm
    · rw [(ha r).off j hj]
      exact (congrFun (off j hj) r).symm
  rw [show (fun r => a r s (f r)) = fun r => g r s from
    funext fun r => congrFun (gg r) s]
  exact gd s

private lemma move (r : Tors) (H : Packet W.End → W.End)
    (nat : ∀ v w A, Arrow v w A → A r * H v = H w * A 0) :
    Arrow (he 0).pkt (he r).pkt (fun s => H (hd s).pkt) := by
  apply Good.naturality
  intro n hn f hf
  obtain ⟨J, rfl⟩ := Infinite.exists_subset_card_eq Tors n
  choose a ha using fun x =>
    ((he x).mds hn).exists_column ((he x).adm hn) (I := J) rfl
  refine (((he r).mds hn).mem_iff rfl (ha r) _).mpr fun s => ?_
  rw [(((he 0).mds hn).mem_iff rfl (ha 0) _).mp hf s, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have arr := h.column hd he hn (a := fun x => a x j) (fun x => ha x j) s
  exact DFunLike.congr_fun (nat _ _ _ arr).symm (f j)

/-- Horizontal and vertical packet operators commute in squares. -/
theorem cross : Cross (fun s => (hd s).pkt) (fun r => (he r).pkt) where
  X := h.move hd he 0 Packet.X (fun _ _ _ a => a.X)
  Y := h.move hd he 0 Packet.Y (fun _ _ _ a => a.Y)
  b r := h.move hd he r (fun v => v.b r) (fun _ _ _ a => a.b r)

end Fills

end OAI.NumberTheory.BSD.C11.Axis
