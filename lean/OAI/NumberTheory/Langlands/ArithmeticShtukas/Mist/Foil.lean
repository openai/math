module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Stripe
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigment
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Through the air

The functor of `Mist` transports subquotient presentations.
Here we allow also changing the wire through annual identifications
(AE).

`Print` handles the old presentation, assembling across old
years. This section extends `ULPlan.sq` in `../../ULPlan/Sq`,
using parts of its proof (but here assembling after using AE properties).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
open Filter LatticeModifications Icarus
open scoped Ac

variable {I : Type} {U : UFrame I}

section
variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{0}]

structure Print (X Y : P.cat) where
  raw (i) : Sb (bip (X.rep i) (Y.rep i))
  ae : ∀ᶠ i in U.f, ∃ q : Sq (X.rep i) (Y.rep i), raw i = q.rel

namespace Print

open ULPlan

variable {P} {X Y : P.cat} (p : Print P X Y)

omit [Serre.Available] in
private theorem pull_aux {D : Ac} [Abel D] {A B : D} (r : Sq A B) :
    bip.inr.pull r.rel = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  simp only [Mor.mem_pull, Sq.mem_rel] at hy
  have h : r.has 0 y := by simpa using hy
  simpa using r.uniq h r.has_zero

omit [Serre.Available] in
private theorem push_aux {D : Ac} [Abel D] {A B : D} (r : Sq A B) :
    bip.snd.push r.rel = ⊤ := by
  apply top_le_iff.mp
  intro y _
  obtain ⟨x,h⟩ := r.exists_has y
  exact ⟨_, h, bip.snd_pair x y⟩

/-- Pass a sequence of subquotient relations to the limit. -/
def sq : Sq X Y where
  rel := P.sub (bip X Y) p.raw
  single := by
    let r := P.sub (bip X Y) p.raw
    have hp : bip.inr.pull r = ⊥ := by
      dsimp only [r]
      rw [← P.map_inr X Y, ← sub_pull]
      rw [← P.sub_bot]
      apply P.sub_congr_ae
      filter_upwards [p.ae] with i ⟨q,h⟩
      rw [h]
      exact pull_aux q
    intro x y z hy hz
    have h : y - z ∈ bip.inr.pull r := by
      rw [Mor.mem_pull]
      have e : bip.inr.act (y - z) = bip.pair x y - bip.pair x z := by
        apply bip.el_ext <;> simp
      exact e.symm ▸ r.sub_mem hy hz
    simpa [hp, sub_eq_zero] using h
  onto y := by
    let r := P.sub (bip X Y) p.raw
    have h : bip.snd.push r = ⊤ := by
      dsimp only [r]
      rw [← P.map_snd X Y, ← sub_push]
      rw [← P.sub_top]
      apply P.sub_congr_ae
      filter_upwards [p.ae] with i ⟨q,h⟩
      rw [h]
      exact push_aux q
    have : y ∈ bip.snd.push r := by rw [h]; trivial
    obtain ⟨z,hz,rfl⟩ := this
    exact ⟨_, (bip.pair_eta z).symm ▸ hz⟩

private theorem rel : p.sq.rel = P.sub (bip X Y) p.raw := rfl

theorem pull (s : ∀ i, Sb (Y.rep i)) (t : ∀ i, Sb (X.rep i))
    (eq : ∀ᶠ i in U.f, ∃ q : Sq (X.rep i) (Y.rep i), p.raw i = q.rel ∧ q.pull (s i) = t i) :
    p.sq.pull (P.sub Y s) = P.sub X t := by
  rw [Sq.pull, rel, ← P.map_snd X Y, ← P.map_fst X Y, ← sub_pull, ← P.sub_inf, ← sub_push]
  apply P.sub_congr_ae
  filter_upwards [eq] with i ⟨q,h,k⟩
  rw [h]
  exact k

theorem rim (t : ∀ i, Sb (X.rep i)) (b)
    (eq : ∀ᶠ i in U.f, ∃ q : Sq (X.rep i) (Y.rep i), p.raw i = q.rel ∧ hem q b = t i) :
    hem p.sq b = P.sub X t := by
  cases b
  · rw [hem,Sq.lo, ← P.sub_bot]
    exact p.pull _ _ eq
  · rw [hem,Sq.hi, ← P.sub_top]
    exact p.pull _ _ eq

theorem square {X' Y'} (p' : Print P X' Y')
    (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i))
    (eq : ∀ᶠ i in U.f, ∃ (q : Sq (X.rep i) (Y.rep i)) (q' : Sq (X'.rep i) (Y'.rep i)),
      p.raw i = q.rel ∧ p'.raw i = q'.rel ∧ q.Square q' (f i) (g i)) :
    p.sq.Square p'.sq (P.map X X' f) (P.map Y Y' g) := by
  rw [Sq.square_iff, rel, rel, ← P.map_bip_map, ← sub_push]
  apply P.sub_mono_ae
  filter_upwards [eq] with i ⟨q,q',a,b,k⟩
  rw [a,b]
  exact (Sq.square_iff ..).mp k

end Print
end

@[expose] section

variable [Serre.Available.{0}]
variable {J : Type} {V : UFrame J} {K : Ac.{0}} [Tensor K]
variable {S : Beacon K U} {T : Beacon K V} {b : U.Branch V} {θ : Dispatch S T b}
variable {X Y : Straws I K}

abbrev echo (_ : Dispatch S T b) :=
  (cull b K).seq T.send

/-- For transporting a subquotient presentation. `X` is the ambient wire
(old family), `A` presented on it in old air, `D` the object in
new air on which we hope to present the image of `A`. -/
structure Foil (θ : Dispatch S T b) (X : Straws I K)
    (A : S.world) (D : T.world) where
  src : Print S.plan (S.send X) A
  post (j) : Mor ((echo θ X).rep j) (D.rep j)
  fit : ∀ᶠ j in V.f, (post j).IsIso

variable {A A' : S.world} {D D' : T.world}

abbrev Foil.edge (p : Foil θ X A D) : IsoA (echo θ X) D :=
  (T.plan.map_isIso _ _ p.fit).iso

namespace Link

variable (l : Link θ) (p : Foil θ X A D) (q : Foil θ Y A' D')

abbrev entry := (l.η.app X).trans p.edge

def sheet : Sq D (l.α A) :=
  head (l.entry p).symm (l.exact.sq p.src.sq)

/-- Transport an arrow between ambient wires. -/
def walk (f : Mor (S.send X) (S.send Y)) : Mor D D' :=
  (l.entry p).inv ≫ₐ l.α.map f ≫ₐ (l.entry q).hom

theorem rim (x : S.Cuts X) (y : T.Cuts (cull b K X)) (h : Tracks θ x y)
    (c : Bool) (s : ∀ j, Sb (D.rep j))
    (src : ∀ᶠ i in U.f, ∃ k : Sq ((S.send X).rep i) (A.rep i),
      p.src.raw i = k.rel ∧ hem k c = x i)
    (dst : ∀ᶠ j in V.f, (p.post j).push (y j) = s j) :
    hem (l.sheet p) c = T.plan.sub D s := by
  have eq : (l.entry p).inv.push (hem (l.sheet p) c) = l.α.sub (S.fuse x) := by
    refine (Camera.head_hem _ _ _).trans ?_
    rw [show S.fuse x = _ from (p.src.rim x c src).symm]
    cases c
    · exact l.exact.sq_lo _
    · exact l.exact.sq_hi _
  have z := l.cuts h
  calc
    _ = (l.entry p).hom.push (l.α.sub (S.fuse x)) := by
      rw [← eq, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
    _ = p.edge.hom.push (T.fuse y) := by
      rw [← z, ← Mor.seq_push]; rfl
    _ = _ :=
      (T.plan.sub_push _ _ p.post y).symm.trans (T.plan.sub_congr_ae _ dst)

theorem square (f : Mor (S.send X) (S.send Y)) (a : Mor A A')
    (h : p.src.sq.Square q.src.sq f a) :
    (l.sheet p).Square (l.sheet q) (l.walk p q f) (l.α.map a) := by
  refine head_square _ _ ?_ (l.exact.square h)
  simp [walk]

theorem entry_walk (f : Mor (S.send X) (S.send Y)) :
    (l.entry p).hom ≫ₐ l.walk p q f = l.α.map f ≫ₐ (l.entry q).hom := by
  simp [walk]

theorem static (g : Mor X Y) (t : ∀ j, Mor (D.rep j) (D'.rep j))
    (h : ∀ᶠ j in V.f,
      p.post j ≫ₐ t j =
        (T.f j).map ((Ac.eval _ (b.base j)).map g) ≫ₐ q.post j) :
    l.walk p q (S.send.map g) = T.plan.map D D' t := by
  have hd : p.edge.hom ≫ₐ T.plan.map D D' t = (echo θ).map g ≫ₐ q.edge.hom :=
    (T.plan.map_seq _ _ _ _ _).symm.trans ((T.plan.map_congr_ae _ _ h).trans
      (T.plan.map_seq (echo θ X) (echo θ Y) D' _ _))
  apply (l.entry p).hom_epic.cancel.mp
  rw [l.entry_walk]
  have n : l.α.map (S.send.map g) ≫ₐ (l.η.app Y).hom =
      (l.η.app X).hom ≫ₐ (echo θ).map g := l.η.natural g
  change _ ≫ₐ ((l.η.app Y).hom ≫ₐ q.edge.hom) =
    ((l.η.app X).hom ≫ₐ p.edge.hom) ≫ₐ _
  rw [← Mor.seq_assoc, n, Mor.seq_assoc, ← hd, Mor.seq_assoc]

end Link
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist
