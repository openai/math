module

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitWeight
public import OAI.Geometry.PlaneColoring.Voices.Board.Transport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Voices at centers

On a coherent center block the eigen-equation reduces to the matrix of all
ones minus the involution matrix of opposition. We work out

* the voice supported constantly on a block of size >2,
* rigidity on each coherent center block at the resulting eigenvalue,
* the single-port test voices in the case of two-element blocks.

Recall we allow negative eigenvalues. This lets us take any coherent
center block without choosing its orientation.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

variable {g : Gate} {p q : S.Port} {c : S.V}
variable {x y z : Signal S.Port} {t : ℚ}

lemma active_ok (hx : S.board.Clear t x) (hp : x.f p ≠ 0) : S.Ok x.g p :=
  hx.ok hp

lemma active_coherent (hx : S.board.Clear t x) (hp : x.f p ≠ 0) :
    S.Coherent x.g p.base :=
  S.coherent_iff.mpr (hx.unmarked hp)

lemma block_finite (g : Gate) (c : S.V) :
    Set.Finite {p : S.Port | p.base = c ∧ S.Ok g p} :=
  (S.finite_ports c).subset fun _ hp => hp.1

def block (g : Gate) (c : S.V) : Finset S.Port :=
  (block_finite S g c).toFinset

lemma mem_block : p ∈ S.block g c ↔ p.base = c ∧ S.Ok g p := by
  rw [block, Set.Finite.mem_toFinset]
  exact Iff.rfl

lemma active_mem (hx : S.board.Clear t x) (hp : x.f p ≠ 0) :
    p ∈ S.block x.g p.base :=
  S.mem_block.mpr ⟨rfl,S.active_ok hx hp⟩

def opposite (p : S.Port) : S.Port where
  base := p.base
  slot := S.opp p.base p.slot
  adj hc := S.opp_adj.mpr (p.adj hc)
  self hn := by
    rw [p.self hn]
    exact S.opp_fixed (fun h => S.adj_color h rfl)

lemma opposite_mem (hp : p ∈ S.block g c) : S.opposite p ∈ S.block g c := by
  obtain ⟨he,ho⟩ := S.mem_block.mp hp
  exact S.mem_block.mpr ⟨he, ho.base, fun hc => (S.opp_color ..).trans (ho.slot hc)⟩

lemma opposite_ne (hp : p ∈ S.block g c) (hc : S.Center c) :
    S.opposite p ≠ p := by
  obtain ⟨rfl,_⟩ := S.mem_block.mp hp
  exact fun he => S.opp_ne hc (p.adj hc) (congrArg Port.slot he)

lemma opposite_opposite (p) : S.opposite (S.opposite p) = p := by
  refine Port.ext ?_ ?_
  · rfl
  · exact S.opp_invol _ _

lemma row_block (hp : p ∈ S.block g c) (hc : S.Center c) (hb : S.B p q ≠ 0) :
    q ∈ S.block g c := by
  obtain ⟨rfl,ho⟩ := S.mem_block.mp hp
  obtain ⟨hn,hm⟩ := S.B_ne.mp hb
  have he := S.center_near hc (S.near_symm hn)
  exact S.mem_block.mpr ⟨he.symm, (S.near_color hn).trans ho.base,
    fun hq => (hm hq).1.trans (ho.slot hc)⟩

lemma col_block (hq : q ∈ S.block g c) (hc : S.Center c) (hb : S.B p q ≠ 0) :
    p ∈ S.block g c := by
  obtain ⟨rfl,ho⟩ := S.mem_block.mp hq
  obtain ⟨hn,_⟩ := S.B_ne.mp hb
  exact S.mem_block.mpr ⟨(S.center_near hc hn).symm, S.B_ok hb ho⟩

lemma B_block (hp : p ∈ S.block g c) (hq : q ∈ S.block g c) (hc : S.Center c) :
    S.B p q = if q ≠ S.opposite p then 1 else 0 := by
  obtain ⟨rfl,hpo⟩ := S.mem_block.mp hp
  obtain ⟨he,hqo⟩ := S.mem_block.mp hq
  have hcq : S.Center q.base := he.symm ▸ hc
  unfold B
  refine if_congr ?_ rfl rfl
  rw [and_iff_right (by rw [he]; exact S.near_refl _), imp_iff_right hcq,
    and_iff_right ((hqo.slot hcq).trans (hpo.slot hc).symm)]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have hq : S.opposite q = p := by apply Port.ext; exact he; exact h
    rw [← hq,S.opposite_opposite]
  · exact congrArg Port.slot (show S.opposite q = p by rw [h,S.opposite_opposite])

lemma m_block (hp : p ∈ S.block g c) (hc : S.Center c) (hh : S.Coherent g c) :
    S.m g plus p = S.sign g c := by
  obtain ⟨rfl,hpo⟩ := S.mem_block.mp hp
  exact S.m_center hpo hc hh

lemma block_action (f : S.Port → ℚ) (hp : p ∈ S.block g c)
    (hc : S.Center c) (hh : S.Coherent g c) :
    ∑ᶠ q, S.B p q * (S.m g plus q * f q) =
      S.sign g c * ((∑ q ∈ S.block g c, f q) - f (S.opposite p)) := by
  have hs : support (fun q => S.B p q * (S.m g plus q * f q)) ⊆
      ↑((S.block g c).erase (S.opposite p)) := by
    intro q h
    have hb := left_ne_zero_of_mul h
    have hq := S.row_block hp hc hb
    rw [S.B_block hp hq hc] at hb
    exact Finset.mem_erase.mpr ⟨fun he => hb (ite_eq_right (not_not.mpr he)), hq⟩
  rw [finsum_eq_sum_of_support_subset _ hs,
    ← Finset.sum_erase_eq_sub (S.opposite_mem hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ?_
  obtain ⟨hne,hq⟩ := Finset.mem_erase.mp h
  rw [S.B_block hp hq hc, ite_eq_left hne, one_mul, S.m_block hq hc hh]

lemma block_law (hx : S.board.Clear t x) (hp : p ∈ S.block x.g c)
    (hc : S.Center c) (hh : S.Coherent x.g c) :
    t * x.f p = S.sign x.g c * ((∑ q ∈ S.block x.g c, x.f q) - x.f (S.opposite p)) :=
  (hx.law p).trans (S.block_action x.f hp hc hh)

lemma clear_of_block (hc : S.Center c) (hh : S.Coherent x.g c) (ht : t ≠ 0)
    (hs : ∀ p, x.f p ≠ 0 → p ∈ S.block x.g c)
    (hl : ∀ p ∈ S.block x.g c,
      t * x.f p = S.sign x.g c * ((∑ q ∈ S.block x.g c, x.f q) - x.f (S.opposite p))) :
    S.board.Clear t x := by
  have hb {p} (h : x.f p ≠ 0) : p.base = c := (S.mem_block.mp (hs p h)).1
  refine Voices.Board.Voice.clear ⟨⟨ht, (Finset.finite_toSet _).subset (fun p => hs p), ?_⟩, ?_⟩ ?_
  · intro p
    change _ = ∑ᶠ q, S.B p q * (S.m x.g plus q * x.f q)
    by_cases hp : p ∈ S.block x.g c
    · rw [S.block_action _ hp hc hh, hl p hp]
    · rw [show x.f p = 0 from by_contra (fun h => hp (hs p h)), mul_zero]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun q => by_contra fun hn => hp ?_
      exact S.col_block (hs q (right_ne_zero_of_mul (right_ne_zero_of_mul hn)))
        hc (left_ne_zero_of_mul hn)
  · rintro T ⟨hT,p,hp,hm⟩
    have hh' : S.Coherent x.g p.base := (hb hp).symm ▸ hh
    exact S.coherent_iff.mp hh' T hT hm
  · intro p hp
    exact show S.Center p.base from (hb hp).symm ▸ hc

/-! ## Higher multiplicity case -/

lemma sign_sq (g c) : S.sign g c ^ 2 = 1 := by
  rcases S.sign_cases g c with h|h <;> simp [h]

lemma sign_ne (g c) : S.sign g c ≠ 0 := by
  rcases S.sign_cases g c with h|h <;> simp [h]

lemma const_high (ht : t^2 ≠ 1) (hx : S.board.Clear t x)
    (hc : S.Center c) (hh : S.Coherent x.g c)
    (hp : p ∈ S.block x.g c) (hq : q ∈ S.block x.g c) : x.f p = x.f q := by
  let s := S.sign x.g c
  have hs : s^2 = 1 := S.sign_sq _ _
  have hl : ∀ r ∈ S.block x.g c,
      t * x.f r = s * ((∑ q ∈ S.block x.g c, x.f q) - x.f (S.opposite r)) :=
    fun _ h => S.block_law hx h hc hh
  have hp' := hl _ (S.opposite_mem hp)
  have hq' := hl _ (S.opposite_mem hq)
  rw [opposite_opposite] at hp' hq'
  have hne : t ^ 2 - s ^ 2 ≠ 0 := by rw [hs]; exact sub_ne_zero.mpr ht
  apply mul_left_cancel₀ hne
  linear_combination t * hl p hp - t * hl q hq - s * hp' + s * hq'

lemma exists_high (hc : S.Center c) (hh : S.Coherent g c)
    (hsize : 2 < (S.block g c).card) :
    ∃ (t : ℚ) (x : Signal S.Port) (p : S.Port), t ^ 2 ≠ 1 ∧ S.board.Clear t x ∧
      x.f p ≠ 0 ∧ S.Center p.base := by
  let d : ℚ := (S.block g c).card
  let t := S.sign g c * (d - 1)
  have hd : 2 < d := by dsimp [d]; exact_mod_cast hsize
  have hd' : 1 < d - 1 := by simpa [lt_sub_iff_add_lt, one_add_one_eq_two] using hd
  have ht : t ≠ 0 := mul_ne_zero (S.sign_ne g c) (ne_of_gt (lt_trans zero_lt_one hd'))
  have ht' : t ^ 2 ≠ 1 := by
    dsimp [t]
    rw [mul_pow, S.sign_sq, one_mul]
    exact ne_of_gt (one_lt_pow₀ hd' (by decide))
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.lt_trans (by decide) hsize)
  let x : Signal S.Port := ⟨g,fun q => if q ∈ S.block g c then 1 else 0⟩
  have hx (q) (hq : q ∈ S.block g c) : x.f q = 1 := ite_eq_left hq
  refine ⟨t,x,p,ht', S.clear_of_block hc hh ht ?_ ?_,
    by rw [hx p hp]; exact one_ne_zero, (S.mem_block.mp hp).1.symm ▸ hc⟩
  · intro q hq
    exact by_contra fun hn => hq (ite_eq_right hn)
  · intro q hq
    change _ = S.sign g c * ((∑ q ∈ S.block g c, x.f q) - x.f (S.opposite q))
    rw [hx q hq, hx _ (S.opposite_mem hq), mul_one,
      Finset.sum_congr (rfl : S.block g c = _) hx, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ## Multiplicity-one case -/

def Small : Prop :=
  ∀ (c : S.V) (g : Gate), S.Center c → S.Coherent g c → (S.block g c).card ≤ 2

lemma block_pair (hs : S.Small) (hc : S.Center c) (hh : S.Coherent g c)
    (hp : p ∈ S.block g c) : S.block g c = {p, S.opposite p} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · simp [Finset.insert_subset_iff, hp, S.opposite_mem hp]
  · simpa [(S.opposite_ne hp hc).symm] using hs c g hc hh

lemma block_sub (hs : S.Small) (hc : S.Center c) (hh : S.Coherent g c)
    (hp : p ∈ S.block g c) (f : S.Port → ℚ) :
    (∑ q ∈ S.block g c, f q) - f (S.opposite p) = f p := by
  simp [S.block_pair hs hc hh hp, (S.opposite_ne hp hc).symm]

lemma eigen_eq (hs : S.Small) (hx : S.board.Clear t x) (hc : S.Center p.base)
    (hp : x.f p ≠ 0) : t = S.sign x.g p.base := by
  have hm := S.active_mem hx hp
  have hh := S.active_coherent hx hp
  apply mul_right_cancel₀ hp
  rw [S.block_law hx hm hc hh, S.block_sub hs hc hh hm]

def spike (g : Gate) (p : S.Port) : Signal S.Port :=
  ⟨g,fun q => if q = p then 1 else 0⟩

lemma spike_clear (hs : S.Small) (hc : S.Center p.base)
    (hh : S.Coherent g p.base) (hp : S.Ok g p) :
    S.board.Clear (S.sign g p.base) (S.spike g p) := by
  refine S.clear_of_block hc hh (S.sign_ne _ _) ?_ ?_
  · intro q hq
    have he : q = p := by_contra fun h => hq (ite_eq_right h)
    exact he.symm ▸ S.mem_block.mpr ⟨rfl,hp⟩
  · intro q hq
    exact congrArg (S.sign g p.base * ·) (S.block_sub hs hc hh hq _).symm

lemma active_spike (hs : S.Small) (hx : S.board.Clear t x)
    (hc : S.Center p.base) (hp : x.f p ≠ 0) :
    S.board.Clear t (S.spike x.g p) := by
  rw [S.eigen_eq hs hx hc hp]
  exact S.spike_clear hs hc (S.active_coherent hx hp) (S.active_ok hx hp)

lemma seed_port :
    ∃ (g : Gate) (p : S.Port), S.Center p.base ∧ S.Coherent g p.base ∧ S.Ok g p := by
  obtain ⟨c,l,hc,hi,hn,hcyc⟩ := S.seed
  let g : Gate := ⟨S.color c,l,hi,hn⟩
  have hh : S.Coherent g c := (S.coherent_center hc rfl).mpr hcyc
  obtain ⟨v,hv⟩ := S.center_neighbor hc
  obtain ⟨i,hv'⟩ := g.exists_link (S.adj_color hv).symm
  obtain ⟨p,hp,hpv⟩ := S.exists_pointing (fun _ => hv)
  refine ⟨g.shift i,p,hp.symm ▸ hc, ?_, S.ok_of_points hpv ?_ ?_⟩
  · rwa [hp, S.coherent_shift]
  · rw [hp]; rfl
  · rw [Gate.shift_link, add_zero, hv']

end OAI.Geometry.PlaneColoring.Skeleton
