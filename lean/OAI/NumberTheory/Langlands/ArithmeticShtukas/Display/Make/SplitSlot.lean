module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Reset
import Mathlib.Tactic.LinearCombination

/-!
Thin-slot estimates furnish arbitrarily accurate normalized shards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

namespace Orchard
variable {S : Slots B D U}
variable {X Y : B.N} {c d t ε δ : ℝ}
local notation "G" => U.bconst B
local notation "L" => Wires.eval (Cloud.W E) d
local notation "A" => Running.activeAt (Cloud.R E) d


local notation "K" => Wires.coeff (Cloud.W E)
local notation "WR" => Active.wr (Running.active (Cloud.R E))

variable (a S c d t) in
def splint {n} (z : a.Ends I) (j : D.patch n) :
    Mor ((L) (S.T t)) ((L) (S.patch n j t)) :=
  K (S.proj c (waves z) t n j) d

variable [ExtensionKit.{0,0}]

omit [Serre.Available] [Brew] [ExtensionKit] in
private lemma inf_attach {J : Type} (s : Finset J) {α : Type}
    [SemilatticeInf α] [OrderTop α] (f : J → α) :
    (Finset.univ.inf fun j : s => f j) = s.inf f := by
  refine le_antisymm (Finset.le_inf fun j h => ?_) (Finset.le_inf fun j _ => Finset.inf_le j.2)
  exact Finset.inf_le (f := fun j : s => f j) (Finset.mem_univ (⟨j,h⟩ : s))

omit [Serre.Available] [Brew] [ExtensionKit] in
private lemma small_factor (b : ℝ) (hd : 0 < δ) : ∃ e, 0 < e ∧ e * b ≤ δ := by
  have hp : 0 < max b 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨δ / max b 1, div_pos hd hp, ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_max_left b 1)
    (div_pos hd hp).le).trans_eq (div_mul_cancel₀ _ hp.ne')

variable (d) in
lemma prism_nf (v : S.Valid P) (hc : 0 < c) (hlt : c < a.c) (n : ℕ)
    (hd : 0 < δ) (Z : (E).N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (T : (E).N), t * (E).W.rank T = (D.patch n).card →
      ∀ (e : ∀ j : D.patch n, Tag (E) d (S.patch n j t) T)
        (z : a.Ends I),
        rk (Splitter.null Finset.univ fun j =>
          prism (e j) (splint a S c d t z j) Z) ≤ δ := by
  obtain ⟨b,hb,k⟩ := small_factor ((D.patch n).card * (E).W.rank Z) hd
  filter_upwards [v.proj_iso hc a.C d n hb] with t h
  intro T size e z
  rw [null_prism]
  have hz := h _ (waves_fit z hc hlt) (fun i => (z i).2.2)
  rw [← inf_attach] at hz
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz ((E).W.rank_nonneg Z)) ((E).W.rank_nonneg T)).trans
  rw [← size] at k
  simpa only [mul_assoc, mul_left_comm, mul_comm] using k

lemma prism_line (v : S.Valid P) (hc : 0 < c) (hlt : c < a.c) (ht : 0 < t) {n}
    (j : D.patch n) {T : (E).N} (e : Tag (E) d (S.patch n j t) T) (Z : (E).N) :
    Line P (fun z => prism e (splint a S c d t z j) Z) :=
  ((((bound_of_tame hc hlt (v.tame_proj hc ht n j j.2)).line d).wr Z).wr T).seq
    (.const _)

omit [Serre.Available] [Brew] [ExtensionKit] in
lemma card_pos (D : DiskChart) (n : ℕ) : (0 : ℝ) < (D.patch n).card :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,D.one_mem n⟩)

variable (d) in
lemma shards (v : S.Valid P) (hc : 0 < c) (hlt : c < a.c) (m : Ink P X Y)
    {n : ℕ} (hm : P.At n m.atPt) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (T : (E).N), t * (E).W.rank T = (D.patch n).card →
      Nonempty (Shards P (patch a v.law m d n)
        (fun z => (A).wr (tree a S c d t m z) T) δ) := by
  obtain ⟨b,hb,k⟩ := small_factor (D.patch n).card hd
  filter_upwards [prism_nf d v hc hlt n hd (G X), prism_nf d v hc hlt n hd (G Y),
    self_mem_nhdsWithin, v.proj_eval hc a.C d hm hb] with t nf ng ht h
  change 0 < t at ht
  intro T size
  have rank (j : D.patch n) : (E).W.rank (S.patch n j t) * (E).W.rank T = 1 := by
    rw [v.rank_patch ht n j j.2, div_mul_eq_mul_div, size, div_self (card_pos D n).ne']
  choose e sq using fun j => patchReset (a := a) (d := d) v.law m j (rank j)
  refine ⟨⟨(fun z j => prism (e j) (splint a S c d t z j) (G X)),
    (fun z j => prism (e j) (splint a S c d t z j) (G Y)),
    (fun j => prism_line v hc hlt ht j (e j) (G X)),
    (fun j => prism_line v hc hlt ht j (e j) (G Y)),
    nf T size e, ng T size e, ?_, ?_⟩⟩
  · rw [len_eval, len_eval, (E).R.rank_tensor, (E).R.rank_tensor,
      v.rank ht, Fintype.card_coe, ← size]
    ring
  · intro z j
    apply (err_prism (e j) _ _ _ (sq j z)).trans
    rw [patch_test]
    have hz := h _ (waves_fit z hc hlt) (fun i => (z i).2.2) j j.2
    have sub {M N : (E).N} (p q : (E).W.Mat M N) :
        K (p-q) d = K p d - K q d := ((E).W.win d).map_sub p q
    rw [crk, sub, coeff_seq, coeff_seq, Running.coeff_wr, Running.coeff_wr,
      Running.coeff_wl] at hz
    apply (mul_le_mul_of_nonneg_right hz ((E).W.rank_nonneg T)).trans
    rw [mul_assoc, size]
    exact k

lemma patch_fruit (a : Band D) (v : S.Valid P) (m : Ink P X Y)
    {n : ℕ} (hm : P.At n m.atPt) (hd : 0 < d) (e : 0 < ε) :
    Nonempty ((patch a v.law m d n).Fruit P U ε) := by
  obtain ⟨δ,hδ,small⟩ := small_factor ((D.patch n).card + 1) (half_pos e)
  have de : δ ≤ ε/2 := (le_mul_of_one_le_right hδ.le
    (le_add_of_nonneg_left (card_pos D n).le)).trans small
  obtain ⟨c,hlt,hc,k⟩ : ∃ c < a.c, 0 < c ∧
      ↑(D.patch n).card * P.gauss c d m.atPt <
      ↑(D.patch n).card * P.gauss a.c d m.atPt + ε/2 := by
    have hc : Tendsto (fun c => ↑(D.patch n).card * P.gauss c d m.atPt)
        (𝓝[<] a.c) (𝓝 (↑(D.patch n).card * P.gauss a.c d m.atPt)) :=
      (((v.law.cont m.poly a.pos d).tendsto).const_mul _).mono_left nhdsWithin_le_nhds
    have pos : ∀ᶠ x in 𝓝[<] a.c, 0 < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds a.pos)
    have lt : ∀ᶠ x in 𝓝[<] a.c, x < a.c := self_mem_nhdsWithin
    exact (lt.and (pos.and
        (hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos e)))))).exists
  obtain ⟨t,ht,sh⟩ := (eventually_mem_nhdsWithin.and (shards d v hc hlt m hm hδ)).exists
  change 0 < t at ht
  obtain ⟨r⟩ := shelter v m hc hlt hd ht
  obtain ⟨T,hT⟩ := (E).W.has_rank _ (div_pos (card_pos D n) ht).le
  have size : t * (E).W.rank T = (D.patch n).card := by rw [hT, mul_div_cancel₀ _ ht.ne']
  obtain ⟨s⟩ := sh T size
  have mul (x : ℝ) : t * x * (E).W.rank T = ↑(D.patch n).card * x := by rw [← size]; ring
  apply (r.wr T).fruit s (de.trans (half_le_self e.le))
  · rw [Fintype.card_coe]
    linear_combination small + e/2
  · rw [Fintype.card_coe, mul, Board.capacity, len_eval, max_eq_left hd.le]
    dsimp only [patch]
    linear_combination k + de
  · rw [Fintype.card_coe, mul]
    dsimp only [patch]
    linear_combination k + e/2

lemma crop (a : Band D) (v : S.Valid P) : Crop P a := by
  intro X Y m d hd
  obtain ⟨n,hm⟩ := m.poly
  refine ⟨_, inferInstance, patch a v.law m d n, ⟨1, D.one_mem n⟩, ?_, ?_⟩
  · intro z
    dsimp only [patch]
    rw [D.rot_one]
  · intro δ hδ
    obtain ⟨f⟩ := patch_fruit a v m hm hd (half_pos hδ)
    exact f.harvest _ hδ (half_lt_self hδ)

end Orchard
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
