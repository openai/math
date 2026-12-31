module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Sector projector basic facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place} {X Y : R.C} {p : Mor X X}
  {q : Mor Y Y}

namespace IsPartProj

lemma natural_left (hp : v.IsPartProj p) (hq : v.IsPartProj q) (f : Mor X Y) :
    (p ≫ₐ f) ≫ₐ q = p ≫ₐ f := by
  rw [← p.factor_incl, Mor.seq_assoc p.factor, Mor.seq_assoc p.factor,
    hq.in_proj hp.isLocal]

lemma natural_right (hp : v.IsPartProj p) (hq : v.IsPartProj q) (f : Mor X Y) :
    p ≫ₐ f ≫ₐ q = f ≫ₐ q := by
  rw [← q.factor_incl, ← Mor.seq_assoc f, ← Mor.seq_assoc,
    hp.proj_out hq.isLocal]

lemma natural (hp : v.IsPartProj p) (hq : v.IsPartProj q) (f : Mor X Y) :
    p ≫ₐ f = f ≫ₐ q := by
  rw [← natural_left hp hq f, Mor.seq_assoc, natural_right hp hq f]

lemma self_seq (hp : v.IsPartProj p) : p ≫ₐ p = p := by
  simpa using hp.natural_left hp (aid _)

lemma unique {p' : Mor X X} (hp : v.IsPartProj p) (hp' : v.IsPartProj p') : p = p' := by
  simpa using hp.natural hp' (aid _)

lemma partProj_eq (hp : v.IsPartProj p) : v.partProj X = p := by
  have he : ∃ t : Mor X X, v.IsPartProj t := ⟨p, hp⟩
  rw [partProj, dite_eq_left he]
  exact he.choose_spec.unique hp

lemma part_eq (hp : v.IsPartProj p) : v.part X = p.range := by rw [part, hp.partProj_eq]

lemma mem_range_iff (hp : v.IsPartProj p) {x : El X} :
    x ∈ p.range ↔ p x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Mor.seq_apply, hp.self_seq]
  · exact fun h => ⟨x, h⟩

lemma mono (hp : v.IsPartProj p) {S : Sb X} (h : v.IsLocal S.obj) : S ≤ p.range := by
  intro x hx
  obtain ⟨y, rfl⟩ := Sb.mem_iff.mp hx
  rw [hp.mem_range_iff, ← Mor.seq_apply, hp.in_proj h]

lemma proj_mem (hp : v.IsPartProj p) {S : Sb X} {q : Mor S.obj S.obj}
    (hq : v.IsPartProj q) {x : El X} (hx : x ∈ S) : p x ∈ S := by
  obtain ⟨y, rfl⟩ := Sb.mem_iff.mp hx
  rw [← Mor.seq_apply, ← hq.natural hp, Mor.seq_apply]
  exact S.incl_mem _

lemma push (hp : v.IsPartProj p) {S : Sb X} {q : Mor S.obj S.obj}
    (hq : v.IsPartProj q) :
    p.push S = p.range ⊓ S := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨⟨_, rfl⟩, hp.proj_mem hq hy⟩
  · exact fun x hx => ⟨x, hx.2, hp.mem_range_iff.mp hx.1⟩

end IsPartProj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
