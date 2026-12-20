module

public import OAI.NumberTheory.EllipticRank.ANG.Enable

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter

namespace Split

variable {k : Sector ι} {f : Face ι} (s : Split k f)
variable {m : ℕ} [NeZero m] {x : E.Ω → ZMod m}

abbrev key (n : ℕ) (name : E.lex.Name n (s.kind m)) : E.lex.Key :=
  ⟨n, s.kind m, name⟩

lemma cases (h : Typed k x) :
    ((∀ u v, x u = x v) ∧ ∀ u v, s.pad x u = s.pad x v) ∨
    ∃ (n : ℕ) (name : E.lex.Name n (s.kind m)),
      (s.key n name).arg = x ∧ (s.key n name).pad = s.pad x ∧
      ∀ᶠ c in E.lex.charts, Spot.key (s.key n name) ∈ c := by
  by_cases hx : ∀ u v, x u = x v
  · left
    refine ⟨hx, ?_⟩
    rw [pad, split_of_const (E := E.lex) (k := s.kind m) hx]
    exact fun _ _ => rfl
  push Not at hx
  obtain ⟨n,name,j⟩ := On.exists_first (E := E.lex) (k := s.kind m) h.on_ hx
  exact .inr ⟨n,name,j.2.1,j.split_eq.symm,(s.enabled h).key_charts j⟩

lemma pad_typed (h : Typed k x) {l : Sector ι}
    (g : ZMod m × ZMod m → A)
    (hg : Hue E.a (E.lex.pad (s.kind m)) l g) :
    Typed l (g ∘ s.pad x) := by
  rcases s.cases h with ⟨_,m⟩ | ⟨n,name,_,p,v⟩
  · exact Typed.const fun _ _ => congrArg g (m _ _)
  rw [← p]
  exact Typed.spot (E := E) (p := .key (s.key n name)) (f := g) v hg

lemma left_typed (h : Typed k x) : Typed s.l (s.L x) :=
  s.pad_typed h Prod.fst (pad_l E (s.kind m))

lemma right_typed (h : Typed k x) : Typed s.r (s.R x) :=
  s.pad_typed h Prod.snd (pad_r E (s.kind m))

lemma pad_on (h : Typed k x) {r : Set E.lex.Root} (m : On r x) :
    On r (s.pad x) :=
  m.split (s.enabled h)

lemma holds_residual (h : Typed k x) (b : Realm E) (d : ℝ → ℝ) :
    b.Holds (x - s.L x - s.R x) (fun v => vert (d v) v) := by
  rcases s.cases h with ⟨hx,m⟩ | ⟨n,name,hx,p,v⟩
  · refine .const fun u v => ?_
    change x u - (s.pad x u).1 - (s.pad x u).2 = x v - (s.pad x v).1 - (s.pad x v).2
    rw [m u v,hx u v]
  · unfold L R
    rw [← p]
    rw [← hx]
    exact b.key _ v d

end Split

lemma Typed.everywhere {k : Sector ι} {x : E.Ω → A} {b : Realm E}
    (t : Typed k x) (h : ∀ d : ℝ → ℝ, b.Holds x (fun v => vert (d v) v))
    (p : Temp ι) : b.Holds x p := by
  choose d hd using fun v => k.compact.bddAbove_image
    (show Continuous (fun s => p v (dir s)) by fun_prop).continuousOn
  exact (h d).move t fun v s m => by
    simpa using hd v (show p v (dir s) ∈ _ from ⟨s,m,rfl⟩)

lemma Split.agree {k : Sector ι} {f : Face ι} (s : Split k f)
    {m : ℕ} [NeZero m] {x : E.Ω → ZMod m} (h : Typed k x) :
    Agree x (s.L x + s.R x) := by
  intro b p
  rw [← sub_sub]
  exact ((h.sub ((s.left_typed h).mono s.l_le)).sub
    ((s.right_typed h).mono s.r_le)).everywhere (s.holds_residual h b) p

end OAI.NumberTheory.EllipticRank.ANG
