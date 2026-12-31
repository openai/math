module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
public import OAI.NumberTheory.Langlands.AG.Wing.Slip

/-! # Transforming a coordinate system -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X Y B : Space k}

def scale {M : QC X} (c : (unit X).Sec) (v : M.Sec) : M.Sec where
  eval {A} x := (c.eval x : A) • v.eval x
  naturality φ e := by rw [M.map_smul', v.naturality, c.naturality_unit φ e]

variable {ι : Type} [Fintype ι]

def combine {M : QC X} (c : ι → (unit X).Sec) (v : ι → M.Sec) : M.Sec :=
  ∑ j, scale (c j) (v j)

lemma combining {M : QC X} (c : ι → (unit X).Sec) (v : ι → M.Sec) {A} (x : X A) :
    (combine c v).eval x = ∑ j, ((c j).eval x : A) • (v j).eval x :=
  Sec.eval_sum ..

/-- A tuple of sections transforms according to a matrix on arrows. -/
def Streams {H : GD X} (E : ELine H) (v : ι → E.val.sheaf.Sec)
    (r : ι → ι → (unit H.arr).Sec) : Prop :=
  ∀ {A} {x y : X A} {a} (e : H.Edge a x y) (i : ι),
    E.sheaf.act e (∑ j, ((r i j).eval a : A) • (v j).eval x) = (v i).eval y

open ProjSpace
open Space.prod (fst snd)

namespace Streams

variable {G H : Space k} [Gr G] {a : Gr.Ac G X} {E : ELine a.gd}
  {r : ι → ι → (unit a.gd.arr).Sec}

lemma read {v : ι → E.val.sheaf.Sec} (h : Streams E v r) (i : ι) :
    (Mitt.fromLine E).universal.read (v i) =
      combine (r i) (fun j => (v j).pull a.gd.src) := by
  let s := combine (r i) (fun j => (v j).pull a.gd.src)
  have w : s.map (ahead E.sheaf) = (v i).pull a.gd.tgt :=
    Sec.ext fun _ b => by
      rw [Sec.eval_map, show s.eval b = _ from combining ..]
      exact h (a := b) ⟨rfl, rfl⟩ i
  change ((v i).pull a.gd.tgt).map (asIso (ahead E.sheaf)).inv = s
  rw [← w]
  exact Sec.map_inv_hom _ s

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]

set_option backward.isDefEq.respectTransparency.types false in
/-- Descent, when matrix entries already descend. -/
lemma match_space {x : Glove E.val (O1 B ι)}
    (h : Streams E (fun i => x.read (coord B i)) r)
    {φ : G ⟶ H} (hx : PerfectEquiv p x.point) (hf : PerfectEquiv p φ)
    (b : H ×ₛ ProjSpace B ι ⟶ B)
    (e : a.mor ≫ x.point ≫ π B ι = (Mitt.arrow x φ).point ≫ b)
    (hr : ∀ i j, ∃ t : (unit _).Sec, t.pull (Mitt.arrow x φ).point = r i j) :
    ∃ m : Mitt H (O1 B ι), (Mitt.fromLine E).Match m φ x := by
  refine Mitt.space _ _ hx hf b e (fun i => ?_)
  choose c w using hr i
  refine ⟨combine c (fun j => (coord B j).pull snd), (h.read i).trans ?_⟩
  rw [← funext w]
  refine Sec.ext fun A z => ?_
  rw [combining, Glove.read, Sec.eval_map, Sec.eval_pull, combining]
  let f := (Mitt.arrow x φ).fit.hom
  change _ = f.appL z (∑ j, _)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  symm
  exact f.app_smul z _ _

end Streams

namespace Slip

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] (n : ℕ)

def carry {L : Line X} (x : Glove L (O1 B ι)) :
    Glove (shiftLine p n L) (O1 B ι) :=
  ⟨slip p n x.point, (pull (shift p n X)).mapIso ((QC.baseChange _).mapIso x.fit)⟩

def raised (s : (unit X).Sec) : (unit X).Sec where
  eval {A} x := (s.eval x : A) ^ (p ^ n)
  naturality {A _ x _} φ e := (map_pow φ.hom (s.eval x : A) _).trans
    (congrArg (fun t => t ^ (p ^ n)) (s.naturality_unit φ e))

omit [Fintype ι] in
lemma carry_read {L : Line X} (x : Glove L (O1 B ι)) {A} (y : X A) (i : ι) :
    ((carry p n x).read (coord B i)).eval y =
      (x.read (coord B i)).eval ((shift p n X).app y) := rfl

lemma scaled {H : GD X} {E : ELine H} {r} {x : Glove E.val (O1 B ι)}
    (h : Streams E (fun i => x.read (coord B i)) r) :
    Streams (shiftE p n E) (fun i => (carry p n x).read (coord B i))
      (fun i j => raised p n (r i j)) := by
  intro A a b c k i
  have e (s : (unit H.arr).Sec) :
      ((raised p n s).eval c : A) = s.eval (H.arr.map (up p n A) c) :=
    (up_apply p n (s.eval c : A)).symm.trans (s.naturality _ rfl)
  simp_rw [e]
  exact h (k.map (up p n A)) i

variable {G H : Space k} [Gr G] {a : Gr.Ac G X} {E : ELine a.gd}
    {x : Glove E.val (O1 B ι)} {r : ι → ι → (unit a.gd.arr).Sec}

/-- Match after slipping by a p-power, only requiring descent of the
matrix entries to the base arrow space, not descent of the whole action. -/
lemma found (h : Streams E (fun i => x.read (coord B i)) r)
    {φ : G ⟶ H} (hx : PerfectEquiv p x.point) (hf : PerfectEquiv p φ)
    (b : H ×ₛ B ⟶ B)
    (e : a.mor ≫ x.point ≫ π B ι = Space.prod.map φ (x.point ≫ π B ι) ≫ b)
    (hr : ∀ i j, ∃ t : (unit (H ×ₛ B)).Sec,
      t.pull (Space.prod.map φ (x.point ≫ π B ι)) = raised p n (r i j)) :
    ∃ m : Mitt H (O1 B ι),
      (Mitt.fromLine (shiftE p n E)).Match m φ (carry p n x) :=
  let f := Space.prod.map (𝟙 H) (π B ι)
  Streams.match_space (E := shiftE p n E) (r := fun i j => raised p n (r i j))
     (x := carry p n x) (scaled p n (E := E) (r := r) (x := x) h) (slip_pe p n x.point hx) hf (f ≫ b) e fun i j => by
    obtain ⟨t, ht⟩ := hr i j
    exact ⟨t.pull f, ht⟩

end Slip
end OAI.NumberTheory.Langlands.AG.Wing
