module

public import OAI.NumberTheory.Langlands.AG.CArt.Sharp

/-!
# The quotient module and the Koszul pair
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

variable (s)

/-- Module of `A/s`. -/
def salt (s : EStamp G) : MD G.mesh where
  obj x := scalar (ring (q s x))
  map {A B φ x y} a :=
    ⟨⟨ring (forward s a).f, map_add _⟩, fun c v => by
      change Q s x at v
      change ring (forward s a).f (ring (q s x) c * v) =
        ring (q s y) (ring φ c) * ring (forward s a).f v
      erw [map_mul, comm]⟩
  comp {A B C φ ψ x y z} a b v := by
    change ring (forward s b).f (ring (forward s a).f v) = ring (forward s (G.mesh.comp a b)).f v
    obtain ⟨v, rfl⟩ := (cut s x).sur v
    change ring (forward s b).f (ring (forward s a).f (ring (q s x) v)) =
      ring (forward s (G.mesh.comp a b)).f (ring (q s x) v)
    erw [comm, comm, comm]
    rfl

lemma salt_cart : (salt s).Cart := by
  intro A B φ x y a
  exact IsBC.res (forward_sq s a) (unit_bc (ring (forward s a).f))

def reduce : one G ⟶ salt s where
  app x :=
    ⟨⟨ring (q s x), map_add _⟩, map_mul (ring (q s x))⟩
  nat a := comm s a

lemma reduce_sur (x : X A) : Surjective ((reduce s).app x) := (cut s x).sur

lemma reduce_exact (x : X A) : Exact ((inc s).app x) ((reduce s).app x) := by
  intro v
  change v ∈ RingHom.ker (cut s x).q.hom ↔ v ∈ I s x
  rw [(cut s x).ker]

lemma salt_perf {x : X A} (h : s.SharpAt x) : PerfLength A 1 ((salt s).obj x) :=
  PerfLength.intro (i := (inc s).app x) (p := (reduce s).app x)
    ⟨h, reduce_exact s x, reduce_sur s x⟩ ((ELine.one G).bun.fp x)
    (PerfLength.zero_iff.mpr (s.L.bun.fp x))

section

variable {L M N : MD G.mesh} {f : L ⟶ M} {g : M ⟶ N}

lemma pair_cart (f : L ⟶ M) (p : L.Cart) (q : M.Cart) : (MD.pair f).Cart := by
  intro A B φ x y a
  apply isCart_of_isBC
  refine bc_coneMap ?_ (p a) (q a)
  exact map_ext (f.nat a)

def foldPair (f : L ⟶ M) (g : M ⟶ N)
    (zero : ∀ ⦃A⦄ (x : X A) v, g.app x (f.app x v) = 0) :
    MD.pair f ⟶ N.single 0 where
  app x := coneQuot (f := (f.single 0).app x) (g := (g.single 0).app x) (zero x)
  nat a := rel_ext (fun _ => g.nat a _)

lemma fold_qi (h : ShortSeq (f.app x) (g.app x)) {z} :
    ((foldPair f g z).app x).QI :=
  (show SES ((f.single 0).app x) ((g.single 0).app x)
    from ses_single h.inj h.exact h.surj 0).qi

lemma c_single (h : L.Cart) : (L.single 0).Cart :=
  fun _ _ _ _ _ a => isCart_of_isBC (h a)

end

abbrev brine := (salt s).single 0
abbrev pair := MD.pair (inc s)

def collapse : pair s ⟶ brine s :=
  foldPair _ (reduce s) (fun _ x _ => (reduce_exact s x _).mpr ⟨_, rfl⟩)

lemma pair_perf : (pair s).Perf := (WPerf.koszE s).perf_cd

lemma pair_cartesian : (pair s).Cart := (WPerf.koszE s).cart_cd

lemma brine_cart : (brine s).Cart := c_single (salt_cart s)

lemma collapse_qi (h : s.SharpAt x) : ((collapse s).app x).QI := by
  unfold collapse
  apply fold_qi
  exact ⟨h, reduce_exact s x, reduce_sur s x⟩

lemma brine_solid (a : G.Step φ x y) (h : s.SharpAt x) (j : s.SharpAt y) :
    Solid (scalarC (ring φ)) ((brine s).obj x) :=
  ⟨_, pair_perf s _, _, collapse_qi s h,
    (qi_base ((collapse s).nat a) (pair_cartesian s a) (brine_cart s a)).mpr
      (collapse_qi s j)⟩

lemma resident_solid (P : WPerf s.cut s.cutGD.steps)
    (a : G.Step φ x y) (h : s.SharpAt x) (j : s.SharpAt y) :
    Solid (scalarC (ring φ)) ((resident P.cd).obj x) :=
  solid_band (M := (salt s).obj x) (brine_solid s a h j) (salt_perf s h)
    (band_restrict (P.perf (pt s x)) _)

end CArt
end OAI.NumberTheory.Langlands.AG
