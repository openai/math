module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Packet
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Interface: comparison via evaluation

A `Reel` supplies geometric cochains with a natural evaluation on packets
of local Galois cochains. Global inputs go to zero. Thus we can compare
the geometric cohomology to Galois cohomology with compact support.
The differential convention is that evaluation on degree-n local cochains
lands in degree n+1, and d commutes with evaluation (no minus sign).

`Exhibits` summarizes the geometric results needed to measure exams:
* sufficient surjectivity in degree one;
* degree three local generation in a length sense;
* an obstruction formula.

`GCXAPI` is the separator for going from these properties to
`Album.Benchmark` (using purely Galois results among other things).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
noncomputable section

open scoped DC ENNReal

variable {R : Type} [Ring R]

/-- Geometric cochains and evaluation of local packets. -/
structure Reel (W : Nominal R) (S : Finset VPlace) where
  geo : Coat S → DC R
  map {A B : Coat S} (g : A.M →+ B.M) (_ : A.dye.Maps B.dye g) : geo A ⟶d geo B
  shoot (A : Coat S) (n : ℕ) : Packets W A n →ₗ[R] geo A
  zero (A) (x) : (geo A).p 0 x = 0
  id (A : Coat S) (h : A.dye.Maps A.dye (AddMonoidHom.id A.M)) (x) :
    (map _ h).f x = x

  comp {A B C : Coat S} (g : B.M →+ C.M) (f : A.M →+ B.M)
    (hg : B.dye.Maps C.dye g) (hf : A.dye.Maps B.dye f)
    (h : A.dye.Maps C.dye (g.comp f)) (x) :
    (map _ h).f x = (map g hg).f ((map f hf).f x)
  short {A B C : Coat S} (f : A.M →+ B.M) (g : B.M →+ C.M)
    (hf : A.dye.Maps B.dye f) (hg : B.dye.Maps C.dye g) :
    Function.Injective f → Function.Exact f g → Function.Surjective g →
      DC.Short (map f hf) (map g hg)
  p (A) (n : ℕ) (f) : (geo A).p (n+1) (shoot A n f) = shoot A n f
  d (A n f) : (geo A).d (shoot A n f) = shoot A (n+1) (Packets.d f)
  natural (e : W.Exact) {A B : Coat S} (g : A.M →+ B.M) (h : A.dye.Maps B.dye g)
    (n f) : (map g h).f (shoot A n f) = shoot B n (Packets.map e g h f)
  kills (A n) (f : Packets W A n) : f.Global → shoot A n f = 0
  faith (A) (f : Packets W A 0) : shoot A 0 f = 0 → f.Global

namespace Reel

variable {W : Nominal R} {S : Finset VPlace}
variable (r : Reel W S) (e : W.Exact)
variable (A : Coat S) {T : Coef}

variable (v : ↥S) (l : Lens T A.M) (h : l.Good A.dye v)

def lensShot : W.val T →ₗ[R] (r.geo A).cycles 2 :=
  (r.shoot A 1 ∘ₗ Packets.single A v ∘ₗ packet.lens e l h).codRestrict _
    (fun t => ⟨r.p A 1 _, by
      change (r.geo A).d (r.shoot A 1 (Packets.single A v (packet.lens e l h t))) = 0
      rw [r.d, Packets.d_single, packet.d_lens, map_zero, map_zero]⟩)

/-- Lens obstruction. -/
def obs : W.val T →ₗ[R] (r.geo A).H 2 :=
  (r.geo A).mkH 2 ∘ₗ r.lensShot e A v l h

lemma obs_apply (t) : r.obs e A v l h t =
    (r.geo A).cls 2 (r.shoot A 1 (Packets.single A v (packet.lens e l h t))) :=
  ((r.geo A).cls_val 2 (r.lensShot e A v l h t)).symm

end Reel

variable {E : Point} {W : Nominal E.R}

/-- Geometric input for comparison with Galois. -/
structure Reel.Exhibits {S : Finset VPlace}
    (r : Reel W S) (B : Album W) (N : Level) (p : ℕ) : Prop where
  count (e : W.Exact) (A : Coat S) (v : ↥S) {T : Coef} (l : Lens T A.M)
    (hl : l.Good A.dye v) {h : ℝ} {J : Finset ℕ} :
    Scene S h → 4 ≤ J.card →
      E.length (B.exam S h A.dye v l J) =
        E.length ((r.geo A).H 1) + E.length (r.obs e A v l hl).ker

  recover (A : Coat S) : A.TrivialOn N → ∀ x : (r.geo A).H 1,
    ∃ f : Packets W A 0, (Packets.d f).Global ∧
      (r.geo A).cls 1 (r.shoot A 0 f) = x
  lower (A : Coat S) : A.dye.Tate p 1 →
    ∀ U : Submodule E.R ((r.geo A).H 3),
      (∀ f : Packets W A 2, Packets.d f = 0 →
        (r.geo A).cls 3 (r.shoot A 2 f) ∈ U) →
      ENNReal.ofReal (Real.log (p : ℝ)) ≤ E.length U

/-- Reel existence before computing exam dimensions via Galois. -/
def Album.Projects (B : Album W) (p : ℕ) : Prop :=
  ∀ N : Level, ∀ᶠ S in Filter.atTop, (p = 2 ∨ B.Boot p S) →
    ∃ r : Reel W S, r.Exhibits B N p

class GCXAPI : Prop where
  benchmark {E : Point} {W : Nominal E.R} (B : Album W) (p : ℕ) :
    p.Prime → W.Exact → W.Scale → B.Projects p → B.Benchmark p

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
