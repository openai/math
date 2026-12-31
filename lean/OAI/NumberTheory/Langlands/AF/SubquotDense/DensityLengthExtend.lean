module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Extending length from generating wires

The length of a subquotient is forced to be the interval length in any presentation.
Independence of presentation is a length identity for a relation: the fiber product
of the two presentations. Additivity then follows by refining the interval.
-/

namespace OAI.NumberTheory.Langlands.AF.SubquotDense

open scoped Ac
open bip

universe u

variable {C D : Ac.{u}} [Abel D] {F : AF C D} {G : Type} [AddCommGroup G]
  (L : F.pp.Length G)

private def val {X : C} (s : Sb (F X)) : G := L s

section

variable {X Z : C} {U Y V : D} {i : Mor U (F X)} {j : Mor V (F Z)}
    {p : Mor U Y} {q : Mor V Y}

private theorem span (i : Mor U (F X)) (p : Mor U Y) (j : Mor V (F Z)) (q : Mor V Y) :
    ∃ R : Sb (F (bip X Z)), ∀ x z, F.pair x z ∈ R ↔
      ∃ u v, p u = q v ∧ i u = x ∧ j v = z := by
  let k : Mor (bip U V) Y := fst ≫ₐ p - snd ≫ₐ q
  let m : Mor (bip U V) (F (bip X Z)) :=
    (fst ≫ₐ i ≫ₐ F.map inl) + (snd ≫ₐ j ≫ₐ F.map inr)
  have hk (w) : w ∈ k.ker ↔ p (fst.act w) = q (snd.act w) := by simp [k, sub_eq_zero]
  have hm (w) : m w = F.pair (i (fst.act w)) (j (snd.act w)) := by simp [m, AF.pair]
  refine ⟨m.push k.ker, fun x z => ?_⟩
  simp only [Mor.mem_push, hk, hm, pair_inj]
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨_,_,h,e⟩
  · rintro ⟨u,v,h,e⟩
    exact ⟨bip.pair u v, by simp [h,e]⟩

private theorem independent (hi : i.Monic) (hp : p.Epic) (hj : j.Monic) (hq : q.Epic) :
    val L i.range - val L (i.push p.ker) = val L j.range - val L (j.push q.ker) := by
  obtain ⟨R,h⟩ := span i p j q
  have hd : (F.map fst).push R = i.range := by
    apply Sb.ext
    intro x
    simp [Mor.mem_push, exists_pair, h, Mor.mem_range]
    apply exists_congr
    intro u
    obtain ⟨v,hv⟩ := hq (p u)
    simp [show ∃ v, p u = q v from ⟨v,hv.symm⟩]
  have hr : (F.map snd).push R = j.range := by
    apply Sb.ext
    intro z
    simp [Mor.mem_push, exists_pair, h, Mor.mem_range]
    rw [exists_comm]
    apply exists_congr
    intro v
    rw [exists_and_right]
    simp [hp (q v)]
  have hk : (F.map inl).pull R = i.push p.ker := by
    apply Sb.ext
    intro x
    have e : (F.map inl).act x = F.pair x (0 : El (F Z)) := by simp [AF.pair]
    rw [Mor.mem_pull, e, h]
    simp [hj.eq_zero, Mor.mem_push]
  have hv : (F.map inr).pull R = j.push q.ker := by
    apply Sb.ext
    intro z
    have e : (F.map inr).act z = F.pair (0 : El (F X)) z := by simp [AF.pair]
    rw [Mor.mem_pull, e, h]
    simp [hi.eq_zero, Mor.mem_push]
    exact exists_congr fun _ => and_congr eq_comm Iff.rfl
  rw [← hd, ← hr, ← hk, ← hv, sub_eq_sub_iff_add_eq_add, add_comm,
    add_comm _ (val L ((F.map inl).pull R))]
  exact (L.mulVal_add_dom R).trans (L.ker_add_ran R).symm

end

private theorem exists_value (d : F.SubquotDense) (Y : D) :
    ∃ n : G, ∀ {X : C} {U : D} {i : Mor U (F X)} {p : Mor U Y},
      i.Monic → p.Epic → n = val L i.range - val L (i.push p.ker) := by
  obtain ⟨_,_,_,_,hi,hp⟩ := d Y
  exact ⟨_, fun hj hq => independent L hi hp hj hq⟩

private theorem restrict {X Y Z U : D} {a : Mor X Y} {b : Mor Y Z}
    (h : ShortExactA a b) {p : Mor U Y} (hp : p.Epic) :
    ∃ q : Mor (p ≫ₐ b).ker.obj X, q.Epic ∧ (p ≫ₐ b).ker.incl.push q.ker = p.ker := by
  obtain ⟨q,e⟩ := h.monic.exists_lift ((p ≫ₐ b).ker.incl ≫ₐ p) (by
    rw [h.exact.range, Mor.range_le_ker_iff, Mor.seq_assoc, Mor.ker_incl_seq])
  have ep (v) : a (q v) = p ((p ≫ₐ b).ker.incl v) := by
    rw [← Mor.seq_apply, e, Mor.seq_apply]
  refine ⟨q, fun x => ?_, Sb.ext fun u => ?_⟩
  · obtain ⟨u,hu⟩ := hp (a x)
    have : u ∈ (p ≫ₐ b).ker := by simp [hu, h.exact.apply_eq_zero]
    obtain ⟨v,rfl⟩ := Sb.mem_iff.mp this
    exact ⟨v,h.monic ((ep v).trans hu)⟩
  · simp only [Mor.mem_push, Mor.mem_ker]
    constructor
    · rintro ⟨v,hv,rfl⟩
      rw [← ep, hv, Mor.map_zero]
    · intro hu
      have : u ∈ (p ≫ₐ b).ker := by simp [hu]
      obtain ⟨v,rfl⟩ := Sb.mem_iff.mp this
      exact ⟨v,h.monic.eq_zero.mp ((ep v).trans hu), rfl⟩

/-- Every monotone length on the PP system induced by subquotient-dense wires
is the restriction of an ambient length. -/
public theorem exists_length [PartialOrder G] [IsOrderedAddMonoid G]
    (d : F.SubquotDense) (L : F.pp.Length G) (hL : L.Mono) :
    ∃ ℓ : Length D G, ∀ {X} (s : Sb (F X)), ℓ.sb s = L s := by
  choose m em using exists_value L d
  refine ⟨⟨m, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨_,_,_,p,hi,hp⟩ := d 0
    rw [em _ hi hp, (IsZeroA.zero D).eq_to p]
    simp
  · intro X Y Z a b h
    obtain ⟨_,_,_,p,hi,hp⟩ := d Y
    obtain ⟨q,hq,e⟩ := restrict h hp
    rw [em Y hi hp, em Z hi (hp.seq h.epic),
        em X ((p ≫ₐ b).ker.incl_monic.seq hi) hq,
        Mor.range_seq, Sb.range_incl, Mor.seq_push, e, add_comm, sub_add_sub_cancel]
  · intro Y
    obtain ⟨_,_,i,p,hi,hp⟩ := d Y
    rw [em _ hi hp]
    exact sub_nonneg.mpr (hL (i.push_le_range p.ker))
  · intro X s
    change m s.obj = val L s
    have hp : (aid s.obj).Epic := fun x => ⟨x,by simp⟩
    rw [em _ s.incl_monic hp, Sb.range_incl, Mor.ker_aid, Mor.push_bot,
        show val L (⊥ : Sb (F X)) = 0 from L.bot, sub_zero]

end OAI.NumberTheory.Langlands.AF.SubquotDense
