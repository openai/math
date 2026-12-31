module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.EtaleStatement
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Derived
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook.Local
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure

/-!
# Exhibit resolutions reading as rational étale cohomology

Apply the divisible replacement before the Godement construction.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook

open CategoryTheory Divisible

set_option autoImplicit false

/-! ## Points -/

variable (ℓ n : ℕ) {X : Base}

def Point.pack (p : Point X) : etale.Pt X := ⟨GeoFld.of p.F, p.pt⟩

def reindex (D : etale.Pt X → Ab) :
    (∀ q, D q) ≃+ (∀ p : Point X, D p.pack) where
  toFun x p := x p.pack
  invFun y q := y ⟨q.probe, q.x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma Point.fromNhd (p : Point X) (N : etale.Nhd p.pack.x) :
    (Point.mk p.F N.t).map N.u = p :=
  congrArg (Point.mk p.F) N.w

/-! ## Resolution -/

variable (X)

abbrev M := Ab.residue (ℓ^(n+1))

def up : ZMod (ℓ^(n+1)) ≃+ M ℓ n := ULift.ringEquiv.symm.toAddEquiv

abbrev F := (Sh.const etale X (M ℓ n)).psh
abbrev B := total etale (F ℓ n X)
abbrev step : (F ℓ (n+1) X).Hom (F ℓ n X) := ((Adic.unit ℓ etale X).step n).psh
abbrev lower := totalMap etale (step ℓ n X)

abbrev ε : (Local.A etale X (M ℓ n)).Hom (B ℓ n X) := aug etale (F ℓ n X)

lemma local_ε : (ε ℓ n X).Local etale := local_aug etale (F ℓ n X)

@[instance_reducible]
def resolution [Concrete] : Resolution ℓ where
  term n X := (B ℓ n X).Ob
  pull n {_ Y} := (B ℓ n Y).ρ
  reduce n X := (lower ℓ n X).atX
  pull_id n X := by ext i x; exact (B ℓ n X).ρ_id i x
  pull_comp n {_ _ Z} f g := by ext i x; exact ((B ℓ n Z).r_ρ g f i x).symm
  pull_reduce n {_ Y} f := by ext i x; exact (lower ℓ n Y).natural (𝟙 _) f i x
  unit n X := (Local.unit (ε ℓ n X)).comp (up ℓ n)
  closed n X z := Local.closed (ε ℓ n X) (up ℓ n z)
  pull_unit n {_ Y} f z := Local.pull (ε ℓ n Y) f (up ℓ n z)
  reduce_unit n X z :=
    totalMap_aug etale (step ℓ n X) 0 (Local.constants _ _ _ (up ℓ (n+1) z))
  inj n X p := (Local.injective (local_ε ℓ n X) p.pack).comp (up ℓ n).injective
  exact_zero n X p x hx := by
    obtain ⟨N, z, h⟩ := Local.exact_zero (local_ε ℓ n X) p.pack hx
    exact ⟨_, N.u, _, Concrete.et N.chart, p.fromNhd N, z.down, h⟩
  exact_succ n X p i x hx := by
    obtain ⟨N, y, h⟩ := Local.exact_succ (local_ε ℓ n X) p.pack hx
    exact ⟨_, N.u, _, Concrete.et N.chart, p.fromNhd N, y, h⟩
  skyscrapers n Y i := by
    obtain ⟨D⟩ := (complex (F ℓ n Y)).discontinuous_derived etale i
    exact ⟨fun p => D.pt p.pack,
      fun _ u h => (AddEquiv.ofBijective _ (D.bij (etChart h))).trans
        (reindex (fun q => D.pt (q.map u))),
      fun _ _ _ f hu hv x q => D.natural f (etChart hu) (etChart hv) x q.pack⟩
  divisible n X i _ := divisible_total etale (F ℓ n X) i

/-! ## Rational readout

Take the very same limits and tensors as for `etaleCohomology`;
change the projection maps via the finite level comparison.
-/

variable [Concrete]

abbrev T (i : ℕ) := (Adic.unit ℓ etale X).H i

def compare (i) :
    (T ℓ X i).obj n ≃+ ((resolution ℓ).term n X).H i :=
  Divisible.iso etale (F ℓ n X) i

lemma reduce_compare (i x) :
    ((resolution ℓ).reduce n X).H i (compare ℓ (n+1) X i x) =
      compare ℓ n X i ((T ℓ X i).step n x) :=
  totalMap_iso etale (step ℓ n X) i x

def reads [Fact ℓ.Prime] : Reads (resolution ℓ) etaleCohomology where
  killed Y i n x := by
    obtain ⟨y, rfl⟩ := (compare ℓ n Y i).surjective x
    rw [← map_nsmul, Tower.killed, map_zero]
  lim Y i := .of _ (T ℓ Y i).lim
  π Y i n := (compare ℓ n Y i).toAddMonoidHom.comp ((T ℓ Y i).π n)
  compat Y i n y := (reduce_compare ℓ n Y i _).trans (congrArg _ (Tower.lim.compat y n))
  limit Y i x hx := by
    choose y hy using fun n => (compare ℓ n Y i).surjective (x n)
    have cmp n : (T ℓ Y i).step n (y (n+1)) = y n :=
      (compare ℓ n Y i).injective (by rw [← reduce_compare, hy, hx, hy])
    exact ⟨⟨y, cmp⟩, hy, fun z hz => Tower.lim.ext' fun n =>
      (compare ℓ n Y i).injective ((hz n).trans (hy n).symm)⟩
  iso _ _ := LinearEquiv.refl _ _
  pull {_ Y} f i y :=
    let g := (Adic.unit ℓ etale Y).pullH f i
    ⟨g.lim y, fun n => pull_iso etale (F ℓ n Y) f i ((T ℓ Y i).π n y), g.Q_of y⟩

public theorem construction : Textbook etaleCohomology :=
  fun ℓ _ => ⟨resolution ℓ, ⟨reads ℓ⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Textbook

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

public theorem textbook : Textbook etaleCohomology :=
  @Textbook.construction concrete

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
