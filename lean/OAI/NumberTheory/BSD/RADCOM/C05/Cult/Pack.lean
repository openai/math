module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

structure Pack (C : Sheet) (N : ℕ) where
  m : Fin N → C.Arr
  shadow : Fin N → C.Cut

namespace Pack

variable {C : Sheet} {N : ℕ} (p : Pack C N)

def bundle (U : C.Cut) (s : Finset (Fin N)) : C.Cut :=
  s.sup fun i => (p.m i).map U

def send (U : C.Cut) : C.Cut := p.bundle U Finset.univ

def read (i : Fin N) (V : C.Cut) : C.Cut := (p.m i).comap (V ⊔ p.shadow i)

structure Typed (X Y : C.Ob) : Prop where
  on (i) : p.m i :ₒ X ⟶ Y

structure Ready (X Y : C.Ob) : Prop extends p.Typed X Y where
  clear (i) : (p.m i).comap (p.shadow i) = ⊥
  others {i j} : j ≠ i → (p.m j).im ≤ p.shadow i

theorem bundle_insert (U) (i s) : p.bundle U (insert i s) = (p.m i).map U ⊔ p.bundle U s :=
  Finset.sup_insert

theorem mono : Monotone p.send :=
  fun _ _ h => Finset.sup_mono_fun (fun _ _ => map_mono _ h)

variable {p} {X Y : C.Ob} {U V : C.Cut}

theorem Typed.send (h : p.Typed X Y) (U) : p.send U ≤ Y.full := by
  unfold Pack.send bundle
  refine Finset.sup_le fun i _ => ?_
  rw [← (h.on i).tgt]
  exact map_le_full ..

theorem Typed.read (h : p.Typed X Y) (i V) : p.read i V ≤ X.full := by
  rw [← (h.on i).src]
  exact comap_le_full ..

theorem mono_of_clear {f : C.Arr} (h : f.comap U = ⊥) : f.Mono :=
  bot_unique <| (ker_le_comap f U).trans_eq h

namespace Ready

variable (h : p.Ready X Y)
include h

theorem monic (i) : (p.m i).Mono := mono_of_clear (h.clear i)

theorem disjoint_shadow (i) : (p.m i).im ⊓ p.shadow i = ⊥ := by
  rw [← map_comap, h.clear, map_bot]

theorem bundle_le (U) {s} {i} (hi : i ∉ s) : p.bundle U s ≤ p.shadow i :=
  Finset.sup_le fun _ hj => (map_le_im ..).trans (h.others (ne_of_mem_of_not_mem hj hi))

theorem disjoint_bundle (U) {s} {i} (hi : i ∉ s) :
    (p.m i).im ⊓ p.bundle U s = ⊥ :=
  bot_unique <| (inf_le_inf_left _ (h.bundle_le U hi)).trans_eq (h.disjoint_shadow i)

variable [C.Length]

theorem len_bundle (hu : U ≤ X.full) (s) : len (p.bundle U s) = s.card * len U := by
  induction s using Finset.induction with
  | empty => simp [bundle]
  | @insert i s hi ih =>
    have disj : (p.m i).map U ⊓ p.bundle U s = ⊥ :=
      bot_unique <| (inf_le_inf_right _ (map_le_im ..)).trans_eq (h.disjoint_bundle U hi)
    rw [bundle_insert, Cut.len_sup (disjoint_iff.mpr disj), ih, Finset.card_insert_of_notMem hi,
      (h.monic i).len_map ((h.on i).src.symm ▸ hu)]
    push_cast
    ring

theorem len_send (hu : U ≤ X.full) : len (p.send U) = N * len U := by
  simp [send, h.len_bundle hu]

omit h in
private theorem val_aux (M Q V : C.Cut) (disj : M ⊓ Q = ⊥) :
    len ((M ⊔ Q) ⊓ V) = len (M ⊓ (V ⊔ Q)) + len (Q ⊓ V) := by
  have f := len_val M Q
  rw [disj, Cut.len_bot] at f
  have g := len_val (M ⊔ Q) V
  rw [sup_assoc] at g
  rw [sup_comm V]
  linarith only [f,g,len_val M (Q ⊔ V), len_val Q V]

theorem read_bundle (s V) : len (p.bundle X.full s ⊓ V) ≤ ∑ i ∈ s, len (p.read i V) := by
  induction s using Finset.induction with
  | empty => simp [bundle]
  | @insert i s hi ih =>
    rw [bundle_insert, map_full (h.on i).src, Finset.sum_insert hi,
      val_aux _ _ _ (h.disjoint_bundle _ hi), read, (h.monic i).len_comap]
    exact add_le_add (len_mono (inf_le_inf_left _ (sup_le_sup_left (h.bundle_le _ hi) _))) ih

theorem read_estimate (hN : 0 < N) (V) :
    ∃ i, len (p.send X.full ⊓ V) ≤ N * len (p.read i V) := by
  have nonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image _ (fun i => len (p.read i V)) nonempty
  exact ⟨i, (h.read_bundle ..).trans <| (Finset.sum_le_sum hi).trans_eq (by simp)⟩

end Ready

/-- Exact reading when an enlarged shadow still separates and absorbs enough. -/
theorem read_eq [C.Length] [C.Ranked] {i}
    (hu : U ≤ (p.m i).src.full) (hv : (p.m i).map U ≤ V)
    {S} (hs : p.shadow i ≤ S) (sep : (p.m i).comap S = ⊥)
    (absorb : len V ≤ len U + len (V ⊓ S)) :
    p.read i V = U := by
  have le : U ≤ p.read i V := (map_le_iff_le_comap hu).mp (hv.trans le_sup_left)
  by_contra ne
  apply not_le_of_gt (Ranked.strict (le.lt_of_ne (Ne.symm ne)))
  apply (len_mono ((p.m i).comap_mono (sup_le_sup_left hs V))).trans
  have h := (p.m i).gap_comap_le (V ⊔ S) S
  rw [gap, gap, sep, inf_bot_eq, Cut.len_bot, inf_eq_right.mpr le_sup_right] at h
  linarith only [h, len_val V S, absorb]

end Pack
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
