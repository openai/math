module

public import OAI.NumberTheory.Langlands.AG.Wing.Deck
public import OAI.NumberTheory.Langlands.AG.Wing.Stream
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.Section

/-! # The p-power slip stage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open Filter Gr ProjSpace

variable {k : Type} [Field k] {X Y : Space k} (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

-- As in exists_perfect_homeomorph, recording eventual powers.
omit [PerfectRing k p] in
private lemma cover (A : CommAlgCat.{0} k) :
    ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p) (φ : A ⟶ B),
      IsHomeomorph (primeMap φ) ∧ ∀ b : B, ∃ n : ℕ, ∃ a, φ a = b ^ (p ^ n) := by
  cases subsingleton_or_nontrivial A
  · exact ⟨A, ⟨Function.bijective_of_subsingleton _⟩, 𝟙 _, IsHomeomorph.id,
      fun _ => ⟨0, _, rfl⟩⟩
  have := ZeroCast.charP A p
  let r := PerfectClosure.of A p
  let := (r.comp (algebraMap k A)).toAlgebra
  let φ : A ⟶ CommAlgCat.of k (PerfectClosure A p) :=
    CommAlgCat.ofHom ({ r with commutes' := fun _ ↦ rfl } : A →ₐ[k] PerfectClosure A p)
  have powers (b : PerfectClosure A p) : ∃ n : ℕ, ∃ a, r a = b ^ (p ^ n) := by
    obtain ⟨⟨n, a⟩, rfl⟩ := PerfectClosure.mk_surjective A p b
    exact ⟨n, a, by rw [← iterate_frobenius, PerfectClosure.iterate_frobenius_mk]⟩
  refine ⟨_, inferInstanceAs (PerfectRing (PerfectClosure A p) p), φ,
    PrimeSpectrum.isHomeomorph_comap r ?_ ?_, powers⟩
  · intro b
    obtain ⟨n, a, e⟩ := powers b
    exact ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _, a, e⟩
  · intro x hx
    obtain ⟨n, e⟩ := (PerfectClosure.mk_eq_iff A p (0, x) (0, 0)).mp hx
    have : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [mem_nilradical]
    exact ⟨p ^ n, by simpa only [iterate_frobenius, zero_add, zero_pow this] using e⟩

omit [PerfectRing k p] in
private lemma retrieve (hx : Reduced X) (hy : IsAffine Y) {f : X ⟶ Y}
    (hf : PerfectEquiv p f) (s : (unit X).Sec) :
    ∀ᶠ n in atTop, ∃ t : (unit Y).Sec, t.pull f = Slip.raised p n s := by
  obtain ⟨A, ⟨e⟩⟩ := hy
  obtain ⟨B, _, φ, u, ps⟩ := cover p A
  have g := hf.comp (.of_isIso p e.inv)
  obtain ⟨x, w⟩ := (g B).2 φ
  have c : Function.Surjective (point x) := by
    intro t
    let y := ptMap (f ≫ e.inv) t
    obtain ⟨q, hq⟩ := u.surjective (ptSpec A y)
    refine ⟨q, g.isHomeomorph.injective ?_⟩
    rw [ptMap_point, w]
    apply (ptSpec A).injective; erw [ptSpec_point]; exact hq
  obtain ⟨n, a, v⟩ := ps (s.eval x)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
  let t : (unit (Spec A)).Sec :=
    ⟨fun y => (ConcreteCategory.hom (y : A ⟶ _)) (a ^ (p ^ m)), by rintro _ _ y _ φ rfl; rfl⟩
  let tx : (unit X).Sec := (t.pull e.inv).pull f
  let d := tx - Slip.raised p (n+m) s
  have dx : d.eval x = 0 := by
    rw [Sec.eval_sub, sub_eq_zero]
    change t.eval ((f ≫ e.inv).app x) = _
    rw [w]
    change φ.hom _ = (s.eval x : B) ^ (p ^ (n+m))
    rw [map_pow, pow_add, pow_mul, ← v]
  refine ⟨t.pull e.inv, show tx = Slip.raised p (n+m) s from sub_eq_zero.mp ?_⟩
  apply Line.zero_of_dense_zeroSet (Line.one X) d hx
  refine c.denseRange.mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨point (X := d.zeros.space) ⟨x, dx⟩ q, ptMap_point ..⟩

open perfection (proj)

variable {p} {ι : Type} [Fintype ι] {G B Z : Space k} [Gr G]
  {a : Ac (G.perfection p) X} {E : ELine a.gd}

/-- Criterion for an ordinary stage model in the presence of linear
transformation laws on the projective coordinates. The coefficients come
from some perfected base, and the projection action is defined downstairs.
Replace the projective coordinates by high p-power coordinates, then
descend the action with its linearization to that ordinary space. -/
lemma crest [AmpleAPI] [Grass.API] (hg : Actor G)
    (hb : IsAffine B) {d} (h : Body (ProjSpace B ι) d)
    (x : Glove E.val (O1 B ι)) (hx : PerfectEquiv p x.point)
    (z : Z ⟶ G ×ₛ B) (hz : PerfectEquiv p z) (hr : Reduced Z)
    (j : a.gd.arr ⟶ Z)
    (w : j ≫ z = Space.prod.map (proj p G) (x.point ≫ π B ι))
    (b : G ×ₛ B ⟶ B)
    (w' : a.mor ≫ x.point ≫ π B ι = j ≫ z ≫ b)
    (r : ι → ι → (unit Z).Sec)
    (s : Streams E (fun i => x.read (coord B i)) (fun i k => (r i k).pull j)) :
    ∃ (a' : Ac G (ProjSpace B ι)) (i : X ⟶ ProjSpace B ι),
      a'.Stage ∧ PerfectEquiv p i ∧
      ∀ {A} (g : G.perfection p A) (t : X A),
        i.app (a.act g t) = a'.act ((proj p G).app g) (i.app t) := by
  have aff := IsAffine.of_pullback (Space.prod.isPullback G B) hg.affine hb .pt
  obtain ⟨n, hs⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun k => retrieve p hr aff hz (r i k)).exists
  rw [← Category.assoc j, w] at w'
  obtain ⟨m, M⟩ := Slip.found p n (E := E) (x := x) (r := fun i k => (r i k).pull j)
    s hx (.proj p G) b w' (fun i k => by
      obtain ⟨t, e⟩ := hs i k
      refine ⟨t, ?_⟩
      rw [← w]
      exact congrArg (Sec.pull j) e)
  have hl := Slip.slip_pe p n x.point hx
  have amp := ample_O1 hb ι
  have law := M.law (Mitt.lawful (Slip.shiftE p n E)) hl (.proj p G)
    (perfection_projHom p) amp.separated (reduced h.smooth)
      (reduced (smooth_product hg.smooth (smooth_product hg.smooth h.smooth)))
  exact ⟨law.ac, Slip.slip p n x.point, h.stage law.eline amp, hl,
    fun g t => M.point g t⟩

end OAI.NumberTheory.Langlands.AG.Wing
