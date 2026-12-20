module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Piece
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Row

open OAI.NumberTheory.HeckeWeil AR G
open scoped BigOperators

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]
  {I J K : Slots}

lemma capped_lay (e : K × I ≃ J) (x : K → Row W A I)
    (h : ∀ k, Capped (x k)) : Capped (lay e x) := by
  obtain ⟨d,hd⟩ := Band.common x h
  exact ⟨_, _, (inCap_lay ..).mpr hd⟩

lemma Piece.capped {e : I → J} {x : Row W A I} {y} (p : Piece e x y)
    (hy : Capped y) : Capped x := by
  obtain ⟨a,b,h⟩ := hy
  exact ⟨_,_,p.cap h⟩

lemma len_lay (e : K × I ≃ J) (x : K → Row W A I) :
    len (lay e x) = 𝔼 k, len (x k) := by rw [lay, len_act, len_stack]

variable {P : Type*}

structure Amp (T : P → Slots) where
  N : Slots
  K : P → Slots
  grid (p) : K p × T p ≃ N

namespace Amp

variable {T : P → Slots}

lemma exists_amp [Fintype P] (T : P → Slots) : Nonempty (Amp T) := by
  let n := ∏ p, Fintype.card (T p)
  have hn : 0 < n := Finset.prod_pos fun _ _ => Fintype.card_pos
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let N := Slots.of (Fin n)
  have k (p) : ∃ K : Slots, Nonempty (K × T p ≃ N) := by
    obtain ⟨m,hm⟩ : Fintype.card (T p) ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp
      (Nat.pos_of_ne_zero fun h => hn.ne' (by rw [hm,h,Nat.mul_zero]))
    refine ⟨Slots.of (Fin m), ⟨Fintype.equivOfCardEq ?_⟩⟩
    change Fintype.card (Fin m × T p) = Fintype.card (Fin n)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← hm]
  choose K h using k
  exact ⟨⟨N,K,fun p => (h p).some⟩⟩

variable (a : Amp T) {e : ∀ p, T p → J} (he : Divides e)

def color (he : Divides e) (j : J) := (he.equiv.symm j).1

lemma color_apply (p i) : color he (e p i) = p :=
  congrArg Sigma.fst (he.equiv.symm_apply_apply ⟨p,i⟩)

def twist (he : Divides e) (z : J × a.N) : J × a.N :=
  let p := he.equiv.symm z.1
  let q := (a.grid p.1).symm z.2
  (e p.1 q.2, a.grid p.1 (q.1,p.2))

lemma twist_apply (p i j k) :
    a.twist he (e p i, a.grid p (k,j)) = (e p j, a.grid p (k,i)) := by
  have h : he.equiv.symm (e p i) = ⟨p,i⟩ := he.equiv.symm_apply_apply ⟨p,i⟩
  unfold twist
  dsimp only
  rw [h]
  simp

def perm (he : Divides e) : J × a.N ≃ (a.N.prod J) :=
  have h : Function.Involutive (a.twist he) := by
    rintro ⟨j,n⟩
    obtain ⟨p,i,rfl⟩ := he.cover j
    obtain ⟨⟨k,b⟩,rfl⟩ := (a.grid p).surjective n
    rw [twist_apply, twist_apply]
  h.toPerm.trans (Equiv.prodComm ..)

lemma perm_apply (p i j k) :
    a.perm he (e p i, a.grid p (k,j)) = (a.grid p (k,i), e p j) :=
  congrArg Prod.swap (a.twist_apply he p i j k)

def repeatRow (p) (x : Row W A (T p)) := lay (a.grid p) (fun _ => x)

lemma compare [Polished W] (y : Row W A J) (hy : Capped y)
    (x : ∀ p, Row W A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    lay (J := a.N.prod J) (.refl _) (fun _ : a.N => y) =
      lay (a.perm he) (fun j => a.repeatRow (color he j) (x (color he j))) := by
  have cx (p) := (hx p).capped hy
  have cr (p) : Capped (a.repeatRow p (x p)) := capped_lay _ _ fun _ => cx p
  have c := capped_lay (J := a.N.prod J) (.refl _) (fun _ : a.N => y) (fun _ => hy)
  have c' := capped_lay (a.perm he)
    (fun j => a.repeatRow (color he j) (x (color he j))) (fun _ => cr _)
  apply test_eq c c'
  rintro ⟨n,j⟩
  obtain ⟨p,i,rfl⟩ := he.cover j
  refine ⟨T p, fun i => (n, e p i), x p, ⟨i,rfl⟩,
    (hx p).trans (piece_lay (J := a.N.prod J) (.refl _) _ (fun _ => hy) n) c, ?_⟩
  obtain ⟨⟨k,b⟩,rfl⟩ := (a.grid p).surjective n
  have pc := piece_lay (a.perm he)
    (fun j => a.repeatRow (color he j) (x (color he j))) (fun _ => cr _) (e p b)
  rw [color_apply] at pc
  have px := (piece_lay (a.grid p) (fun _ => x p) (fun _ => cx p) k).trans pc c'
  rwa [← funext (fun i => a.perm_apply he p b i k)]

lemma color_expect [Fintype P] (f : P → ℝ) :
    Fintype.card J * (𝔼 j, f (color he j)) =
      ∑ p, Fintype.card (T p) * f p := by
  rw [← Finset.card_univ, Finset.card_mul_expect, ← he.equiv.sum_comp,
    Fintype.sum_sigma]
  change ∑ p, ∑ i, f (color he (e p i)) = _
  simp only [color_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma color_all (q : P → Prop) :
    (∀ j, q (color he j)) ↔ ∀ p, q p :=
  ⟨fun h p => color_apply he p (Classical.ofNonempty) ▸ h _, fun h _ => h _⟩

end Amp

variable {T : P → Slots} {e : ∀ p, T p → J}

theorem len_pack [Fintype P] [Polished W] (he : Divides e)
    (y : Row W A J) (hy : Capped y)
    (x : ∀ p, Row W A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    Fintype.card J * len y = ∑ p, Fintype.card (T p) * len (x p) := by
  obtain ⟨a⟩ := Amp.exists_amp T
  have h := congrArg len (a.compare he y hy x hx)
  simp only [Amp.repeatRow, len_lay, Fintype.expect_const] at h
  rw [h]
  exact Amp.color_expect he (fun p => len (x p))

section degree

variable {D : Type} {ν : D → ℝ} (S : Stage ν) {A : S.F}

lemma finite_lay (f : K × I ≃ J) (x : K → Row S.X A I) :
    S.h (lay f x) ≠ ⊤ ↔ ∀ k, S.h (x k) ≠ ⊤ := by
  rw [lay, S.h_act, S.h_stack]
  constructor
  · intro h k
    suffices ∑ i, S.h (x i) ≠ ⊤ from WithTop.sum_ne_top.mp this k (Finset.mem_univ k)
    intro w
    apply h
    rw [w, WithTop.mul_top]
    simp
  · exact fun h => WithTop.mul_ne_top WithTop.coe_ne_top
      (WithTop.sum_ne_top.mpr (fun i _ => h i))

theorem finite_pack [Finite P] [Polished S.X] (he : Divides e)
    (y : Row S.X A J) (hy : Capped y)
    (x : ∀ p, Row S.X A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    S.h y ≠ ⊤ ↔ ∀ p, S.h (x p) ≠ ⊤ := by
  let := Fintype.ofFinite P
  obtain ⟨a⟩ := Amp.exists_amp T
  have h := congrArg (fun r => S.h r ≠ ⊤) (a.compare he y hy x hx)
  simp only [Amp.repeatRow, finite_lay, forall_const] at h
  rw [h]
  exact Amp.color_all he (fun p => S.h (x p) ≠ ⊤)

abbrev Ref (A : S.F) (I : Slots) := S.Ref (S.F.copy I ▣ A)

def layRef (f : K × I ≃ J) (z : K → Ref S A I) : Ref S A J :=
  fun v => lay f (fun k => z k v)

lemma valid_lay (f : K × I ≃ J) (z : K → Ref S A I) (hz : ∀ k, S.Valid (z k)) :
    S.Valid (layRef S f z) :=
  (Stage.valid_stack K hz).act (layGate A f)

lemma val_lay (f : K × I ≃ J) (z : K → Ref S A I) (x : K → Row S.X A I)
    (hz : ∀ k, S.Valid (z k)) (hx : ∀ k, S.h (x k) ≠ ⊤) :
    S.val (layRef S f z) (lay f x) = 𝔼 k, S.val (z k) (x k) :=
  (S.val_act (layGate A f) (fun v => stack K (fun k => z k v)) (stack K x)).trans
    (S.val_stack K hz hx)

open Amp in
theorem val_pack [Fintype P] [Polished S.X] [∀ v, Polished (S.Y v)] (he : Divides e)
    (y : Row S.X A J) (hy : Capped y) (fy : S.h y ≠ ⊤)
    (z : Ref S A J) (hz : S.Valid z)
    (x : ∀ p, Row S.X A (T p)) (hx : ∀ p, Piece (e p) (x p) y)
    (w : ∀ p, Ref S A (T p)) (vw : ∀ p, S.Valid (w p))
    (hw : ∀ p v, Piece (e p) (w p v) (z v)) :
    Fintype.card J * S.val z y = ∑ p, Fintype.card (T p) * S.val (w p) (x p) := by
  obtain ⟨a⟩ := Amp.exists_amp T
  have fx := (finite_pack S he y hy x hx).mp fy
  let w' (p) := layRef S (a.grid p) (fun _ => w p)
  have vw' (p) : S.Valid (w' p) := valid_lay S _ _ (fun _ => vw p)
  have e' (p) : S.val (w' p) (a.repeatRow p (x p)) = S.val (w p) (x p) :=
    (val_lay S (a.grid p) (fun _ => w p) (fun _ => x p) (fun _ => vw p)
      (fun _ => fx p)).trans (Fintype.expect_const _)
  have rz : layRef S (J := a.N.prod J) (.refl _) (fun _ : a.N => z) =
      layRef S (a.perm he) (fun j => w' (color he j)) := by
    funext v
    exact a.compare he (z v) (hz.cap v) (fun p => w p v) (fun p => hw p v)
  have h := congrArg₂ S.val rz (a.compare he y hy x hx)
  have fx' (p) : S.h (a.repeatRow p (x p)) ≠ ⊤ :=
    (finite_lay S _ _).mpr (fun _ => fx p)
  rw [val_lay S _ _ _ (fun _ => hz) (fun _ => fy), Fintype.expect_const,
    val_lay S _ _ _ (fun _ => vw' _) (fun _ => fx' _)] at h
  simp only [e'] at h
  rw [h]
  exact color_expect he (fun p => S.val (w p) (x p))

end degree
end OAI.NumberTheory.BSD.RADCOM.C02.Row
