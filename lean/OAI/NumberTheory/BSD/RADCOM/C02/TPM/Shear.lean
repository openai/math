module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Bench
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Twist
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ledger

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Shear

variable {K S C D : Type} [Field K]

section
variable [Fintype D] {M : Type} [Finite M]

/-- Differences tensor. -/
def delta (f : M → D → D → K) (z : (M × D) × (M × D)) :=
  f z.1.1 z.1.2 z.2.2 - f z.2.1 z.1.2 z.2.2

lemma delta_res (f : M → D → D → K) (a b : S)
    {d : ℕ} (hd : Nat.card D = 2 ^ d) :
    Obj.Res (line K a b ^ (d+1))
      (entry (Layout.wire a b _) (delta f)) := by
  have h : Nat.card (Fin (d+1) → Bool) = Nat.card (D ⊕ D) := by
    rw [Nat.card_sum,hd]
    simp [pow_succ,mul_two]
  obtain ⟨e⟩ := Finite.card_eq.mp h
  rw [line,Raw.edge_pow,Raw.edge_equiv _ _ _ e]
  change (Layout.wire a b _).Res (wire (D ⊕ D) K) _ _
  let l (p : M × D) := Sum.elim (f p.1 p.2) (fun i => if i = p.2 then 1 else 0)
  let r (p : M × D) := Sum.elim (fun i => if i = p.2 then 1 else 0) (fun i => - f p.1 i p.2)
  refine (Layout.res_iff ..).mpr ⟨fun z => l z.2.1 z.1.1 * r z.2.2 z.1.2,
    Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_), ?_⟩
  · exact fun _ _ g => congrArg₂ l (g.2.1 rfl) (g.1.1 rfl)
  · exact fun _ _ g => congrArg₂ r (g.2.2 rfl) (g.1.2 rfl)
  · intro z
    simp only [Fintype.sum_prod_type,wire,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Fintype.sum_sum_type,l,r,delta,sub_eq_add_neg]

end

/-! The mask-flip identity. -/

@[expose] public section

abbrev Symbol (C : Type) := Slot → C
abbrev Mask (C : Type) := Ray → Symbol C → Bool

def flip (r : Ray) (u : Symbol C) (M : Mask C) : Mask C :=
  fun s t => if r = s ∧ t = u then !(M s t) else M s t

lemma flip_flip (r : Ray) (u : Symbol C) (M : Mask C) :
    flip r u (flip r u M) = M := by
  funext s t; unfold flip; split <;> simp

end

def sign (K : Type) [Field K] (M : Mask C) (u : Symbol C) (e : Edge) : K :=
  if M e.1.2 u then 1 else -1

lemma sign_ne (M : Mask C) (u : Symbol C) (e : Edge) : sign K M u e ≠ 0 := by
  unfold sign; split <;> simp

variable [Fintype C]

def shear (v : C → D → K) (e : Edge) (M : Mask C) (x y : D) :=
  ∑ t, if M e.1.2 t then v (t (e,false)) x * v (t (e,true)) y else 0

lemma shear_delta (v : C → D → K) (e : Edge) (M : Mask C) (u : Symbol C) (x y : D) :
    delta (shear v e) ((flip e.1.1 u M,x),(flip e.1.2 u M,y)) =
      sign K M u e * (v (u (e,true)) y * v (u (e,false)) x) := by
  simp only [delta,shear,flip,e.property,false_and,ite_false,true_and]
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single u]
  · cases h : M e.1.2 u <;> simp [sign,h,mul_comm]
  · intro t ht; simp [ht]

/-! Wires input per bundle supply the pack of deltas. -/

variable [Zero S]

-- Nested finite types
set_option synthInstance.maxSize 512

abbrev Head (C D : Type) := Mask C × D
abbrev Load (C D : Type) := Edge → Head C D × Head C D

abbrev rack (S C D : Type) [Zero S] : Layout (Pages S) (Load C D) :=
  .pi fun e => .wire (tip e.1.1) (tip e.1.2) _

def pack (v : C → D → K) : Load C D → K :=
  tpi fun e => delta (shear v e)

lemma pack_res [Fintype D] {d : ℕ} (hd : Nat.card D = 2 ^ d) (v : C → D → K) :
    Obj.Res (target K S ^ (d+1)) (entry (rack S C D) (pack v)) := by
  rw [target,← Finset.prod_pow,rack,pack,entry_pi]
  exact Obj.Res.prod fun e _ => delta_res _ _ _ hd

def fill (M : Mask C) (z : Slot → D) : Load C D :=
  fun e => ((M,z (e,false)),(M,z (e,true)))

variable {B : Type} [Fintype B]

lemma play_pack (S : Type) [Zero S]
    (m : B → Mask C) (u w : B → Symbol C)
    (p : Ray → Equiv.Perm B)
    (hm : ∀ r b, m (p r b) = flip r (u b) (m b))
    (hw : ∀ r b, w (p r b) = u b)
    (z : B → Slot → D) (v : C → D → K) :
    (∏ b, pack v (shuffle (rack S C D) p (fun b => fill (m b) (z b)) b)) =
      (∏ b, ∏ e, sign K (m b) (u b) e) * ∏ b, ∏ s, v (w b s) (z b s) := by
  let X b := fill (m b) (z b)
  let L := rack S C D
  have pack_eq (b) :
      pack v (shuffle L p X b) =
        (∏ e, sign K (m b) (u b) e) * ∏ s, v (u b s) (z (p (whereAt s) b) s) := by
    unfold pack tpi
    rw [Fintype.prod_prod_type,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    have sh : shuffle L p X b e =
        ((m (p e.1.1 b), z (p e.1.1 b) (e,false)),(m (p e.1.2 b), z (p e.1.2 b) (e,true))) :=
      Prod.ext ((shuffle_rel L p X b _ e).1 rfl) ((shuffle_rel L p X b _ e).2 rfl)
    rw [sh,hm,hm,Fintype.prod_bool]
    exact shear_delta ..
  change (∏ b, pack v (shuffle L p X b)) = _
  simp only [pack_eq,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun s _ =>
    Fintype.prod_equiv (p (whereAt s)) _ _ fun b => by rw [hw]

variable [Fintype D] [Nonempty B] {A : Type} [Fintype A] [Nonempty A]
variable [MetricSpace S] [SMul ℝ S] (P : Parent S K)

@[expose] public section

/-- Where rack contents end up in parent. -/
def leaf (j : P.J) := P.fold j (WithLp.toLp _ (0,1))

abbrev tray (p : A → Ray → Equiv.Perm B) : Bench P where
  D := P.J
  B _ := B
  A := A
  j := id
  perm a _ := p a

end

omit [Fintype C] [Fintype D] in
lemma fill_local {X : Type} {L : Layout P.Y X} {j : P.J} {z : X → Slot → D}
    (M : Mask C) (hz : L.At (leaf P j) z) :
    L.Local ((rack S C D).map (P.site j)) (fun x => fill M (z x)) := by
  intro i x y h t hi e
  subst i
  constructor <;> rintro rfl <;> simp only [hz x y h]

/-- A twist supplies the specified vectors per slot, controlled by
output symbols. The two combinatorial conditions are the mask flip
and output symbol match, for letter-dependent permutations. -/
public theorem route {d : ℕ} (hd : Nat.card D = 2 ^ d)
    (v : P.J → C → D → K)
    (m : B → Mask C) (u : B → Symbol C) (p : A → Ray → Equiv.Perm B)
    {X : Type} [Finite X] (L : Layout P.Y X) (g : X → K)
    (a : X → A) (w : X → B → Symbol C) (z : X → P.J → B → Slot → D)
    (ha : L.At 0 a) (hz : ∀ j b, L.At (leaf P j) (fun x => z x j b)) (hg : L.Pure g)
    (hm : ∀ α r b, m (p α r b) = flip r (u b) (m b))
    (hw : ∀ x, g x ≠ 0 → ∀ r b, w x (p (a x) r b) = u b)
    {T : X → K}
    (hT : ∀ x, T x = g x * ∏ j, ∏ b, ∏ s, v j (w x b s) (z x j b s)) :
    P.H.ice.real L T ≤ (tray P p).ω (fun _ => target K S ^ (d+1)) := by
  let t := tray P p
  refine le_trans ?_ (t.mono (fun j => pack_res hd (v j)))
  rw [Bench.ω_entry]
  apply P.H.ice.mono_res
  let R (_ : t.D) := rack S C D
  let W := t.twist R (fun j => pack (v j))
  let f x := (a x, fun j b => fill (m b) (z x j b))
  have hf : L.Local (t.lay R) f := by
    intro i x y h
    refine ⟨?_,fun j b => fill_local P _ (hz j b) _ h⟩
    rintro rfl; exact ha _ _ h
  let c := ∏ b, ∏ e, sign K (m b) (u b) e
  let k := ∏ _ : P.J, c
  have hk : k ≠ 0 := by simp [k,c,Finset.prod_ne_zero_iff,sign_ne]
  suffices T = fun x => W (f x) * (g x * k⁻¹) by
    rw [this]
    exact Layout.res_pull_mul W hf (hg.mul (L.pure_const _))
  funext x
  rw [hT]
  by_cases hx : g x = 0
  · simp [hx]
  have e : W (f x) = k * ∏ j, ∏ b, ∏ s, v j (w x b s) (z x j b s) := by
    unfold k
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ =>
      play_pack S m u (w x) _ (hm (a x)) (hw x hx) _ (v j)
  rw [e]
  field_simp

end OAI.NumberTheory.BSD.RADCOM.TPM.Shear
