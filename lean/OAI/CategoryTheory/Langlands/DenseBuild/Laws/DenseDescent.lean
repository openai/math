module

public import OAI.NumberTheory.Langlands.OfCategory
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Predicate homomorphisms: restriction and descent

Some lemmas used to lift a tensor calculus to the abelian category.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.DenseBuild

open NumberTheory.Langlands

open scoped Ac

universe u
variable {C D : Ac.{u}} [Abel D] {P : PP C} {G H L : AF C D}

/-- Laws of a predicate homomorphism into a concrete functor. -/
structure Laws (P : PP C) (G : AF C D) (s : ∀ {X}, P.pred X → Sb (G X)) : Prop where
  top {X} : s (⊤ : P.pred X) = ⊤
  bot {X} : s (⊥ : P.pred X) = ⊥
  inf {X} (p q : P.pred X) : s (p ⊓ q) = s p ⊓ s q
  pre {X Y} (f : Mor X Y) (p) : s (P.pre f p) = (G.map f).pull (s p)
  map {X Y} (f : Mor X Y) (p) : s (P.map f p) = (G.map f).push (s p)

namespace Laws

variable {s : ∀ {X}, P.pred X → Sb (G X)} {t : ∀ {X}, P.pred X → Sb (H X)}

private lemma sup_eq (P : PP C) {X} (p q : P.pred X) :
    p ⊔ q = P.map (bip.desc (aid X) (aid X)) (P.pre bip.fst p ⊓ P.pre bip.snd q) :=
  (by simpa using P.map_desc_prod (aid X) (aid X) p q :
    P.map _ (P.prod p q) = p ⊔ q).symm

lemma sup (h : Laws P G s) {X} (p q : P.pred X) : s (p ⊔ q) = s p ⊔ s q := by
  rw [sup_eq, h.map, h.inf, h.pre, h.pre]
  exact (sup_eq G.pp _ _).symm

def hom (h : Laws P G s) : P.Hom G.pp :=
  ⟨s, h.top, h.bot, h.sup, h.inf, h.map, h.pre⟩

lemma of_hom (m : P.Hom G.pp) : Laws P G (fun p => m p) :=
  ⟨m.app_top, m.app_bot, m.app_inf, m.app_pre, m.app_map⟩

/-- Restrict to a subfunctor assuming interchange. -/
lemma sub (h : Laws P H t) (a : AT G H) (mono : ∀ X, (a.app X).Monic)
    (eq : ∀ {X} (p : P.pred X), s p = (a.app X).pull (t p))
    (inter : ∀ {X Y} (f : Mor X Y) (p), (H.map f).push (t p ⊓ (a.app X).range) =
      t (P.map f p) ⊓ (a.app Y).range) :
    Laws P G s where
  top {X} := by rw [eq, h.top, Mor.pull_top]
  bot {X} := by rw [eq, h.bot, Mor.pull_bot, (mono _).ker]
  inf p q := by rw [eq, h.inf, Mor.pull_inf, ← eq, ← eq]
  pre f p := by rw [eq, h.pre, eq, ← Mor.seq_pull, ← Mor.seq_pull, a.natural]
  map {X Y} f p := by
    apply (mono _).push_injective
    rw [eq, eq, ← Mor.seq_push, a.natural, Mor.seq_push, Mor.push_pull, Mor.push_pull,
      inter]

/-- Descent to a quotient: if all predicates are cartesian along the inclusion,
then pushing predicates through the quotient preserves all the laws.
Indeed a descent error between lifts satisfying predicates `p` and `q` will
live on the kernel and satisfy the sum predicate, hence can be decomposed
*on the kernel* into two errors so as to correct the lifts. -/
lemma quotient {v : ∀ {X}, P.pred X → Sb (L X)}
    (hs : Laws P G s) (ht : Laws P H t)
    (a : AT G H) (b : AT H L) (e : ∀ X, ShortExactA (a.app X) (b.app X))
    (cart : ∀ {X} (p : P.pred X), s p = (a.app X).pull (t p))
    (eq : ∀ {X} (p : P.pred X), v p = (b.app X).push (t p)) :
    Laws P L v := by
  have nat {X Y} (f : Mor X Y) (x) : b.app Y (H.map f x) = L.map f (b.app X x) := by
    rw [← Mor.seq_apply, b.natural, Mor.seq_apply]
  have correct {X Y} (f : Mor X Y) {p q x y} (hx : x ∈ t p) (hy : y ∈ t q)
      (h : L.map f (b.app X x) = b.app Y y) :
      ∃ x' ∈ t p, H.map f x' ∈ t q ∧ b.app X x' = b.app X x := by
    obtain ⟨z, hz⟩ := ((e Y).exact (H.map f x - y)).mp (by rw [Mor.map_sub, nat, h, sub_self])
    have hz' : z ∈ s (P.map f p ⊔ q) := by
      rw [cart, Mor.mem_pull, hz, ht.sup, ht.map]
      exact ⟨_, ⟨_, hx, rfl⟩, _, (t q).neg_mem hy, (sub_eq_add_neg _ _).symm⟩
    rw [hs.sup, hs.map, cart, cart, Sb.mem_sup_iff] at hz'
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := hz'
    rw [Mor.mem_pull, Mor.map_sub, hz, ← Mor.seq_apply, a.natural, Mor.seq_apply,
      sub_right_comm, ← Mor.map_sub] at hw'
    refine ⟨_, (t p).sub_mem hx hw, ?_, ?_⟩
    · simpa using (t q).add_mem hw' hy
    · rw [Mor.map_sub, ((e X).exact _).mpr ⟨_, rfl⟩, sub_zero]
  exact {
    top {X} := by rw [eq, ht.top, Mor.push_top, (e _).epic.range]
    bot {X} := by rw [eq, ht.bot, Mor.push_bot]
    map f p := by rw [eq, eq, ht.map, ← Mor.seq_push, b.natural, Mor.seq_push]
    inf {X} p q := by
      rw [eq, eq, eq, ht.inf]
      refine le_antisymm (le_inf ((b.app X).push_mono inf_le_left)
        ((b.app X).push_mono inf_le_right)) ?_
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hy'⟩
      obtain ⟨w, hw, hw', hw''⟩ := correct (aid X) hx hy (by simpa using hy'.symm)
      exact ⟨_, ⟨hw, by simpa using hw'⟩, hw''⟩
    pre {X Y} f p := by
      rw [eq, eq, ht.pre]
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, hx, nat f x⟩
      · intro z hz
        obtain ⟨x, rfl⟩ := (e X).epic z
        rw [Mor.mem_pull, Mor.mem_push] at hz
        obtain ⟨y, hy, hy'⟩ := hz
        obtain ⟨w, _, hw, hw'⟩ := correct f (show x ∈ t ⊤ by rw [ht.top]; trivial) hy hy'.symm
        exact ⟨_, hw, hw'⟩
  }

end Laws

end OAI.CategoryTheory.Langlands.DenseBuild
