module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Divide.Divide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Walls
import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Signature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Session
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LatForm

/-!
# Nominal placement; splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section


open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas

open Env Rect
open _root_.HomologicalComplex HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

universe u v

variable {p : Cfg} [fl : Flooring p] {M : Type} [Finite M] {A : Set ℝ}

section
variable {C : Type*} [Category* C] [Abelian C]
  (X : Paint p M A C)

/-- Last marked cohomology of a finite block. -/
abbrev last (J : Finset ℝ) : PIP C :=
  (X.sketch.chain (J : Set ℝ)).homology J.card

variable {J K : Finset ℝ} {I : Slabs}

/-- The crest (top cube cohomology) is split off last marked cohomology;
itself contains copies of Lie. -/
def Rich (L : C) (J : Finset ℝ) (I : Slabs) (k : ℕ) : Prop :=
  ∃ c : Fort (X.valid .main) J I, Nonempty (L ≅ c.foot) ∧
    Nonempty (Retract (copies L (k ^ J.card)) (crest c.cube)) ∧
    Nonempty (Retract (PIP.const.obj (crest c.cube)) (last X J))

private def washCrest {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (Y : Subsets J ⥤ C) : F.obj (crest Y) ≅ crest (Y ⋙ F) :=
  ((((cubeFr J).cochain Y).sc J.card).mapHomologyIso F).symm ≪≫
    (homologyFunctor _ _ _).mapIso ((cubeFr J).cochainIso F _)

lemma enters (s : Sentinels (X.valid .main) A) (b : Fort (X.valid .main) K I)
    (ne : J.Nonempty) (l : J ⊂ K) (hk : ↑K ⊆ A) (hi : p.level ≤ I.lo) :
    ∃ f : PIP.const.obj (crest (b.sub l.1).cube) ⟶ last X J, Mono f := by
  obtain ⟨i,p,r,z⟩ := b.detector hi l ne
  have := s.ratio_mono
  have : AB4StarOfSize.{0} (PIP C) := AB4Star.of_AB5Star _
  exact ⟨_, mono_comp' (inferInstance : (Mono (washCrest PIP.const (b.sub l.1).cube).hom))
    (Divide.survives X.sketch (X.valid .main).RV s.ratio l.1 hk i p r z)⟩

lemma homology_pp (n : ℤ) :
    (Pro.map Ind.yoneda).essImage (X.chain.homology n) := by
  refine ObjectProperty.prop_of_isColimit _ (X.chain.sc n).homologyIsCokernel ?_
  rintro (_|_)
  · exact X.pp _
  refine ObjectProperty.prop_of_isLimit _ (X.chain.sc n).cyclesIsKernel ?_
  rintro (_|_) <;> exact X.pp _

lemma last_pp {J : Finset ℝ} (h : ↑J ⊆ A) :
    (Pro.map Ind.yoneda).essImage (last X J) :=
  homology_pp (X.restrict h) _

private lemma split
    {D H : Type*} [Category* D] [Category* H]
    (F : D ⥤ H) [F.Full] [F.Faithful]
    (I : D) (inj : Injective I) (Y Z : H)
    (e : F.obj I ≅ Y)
    (f : Y ⟶ Z) [Mono f] (h : F.essImage Z) :
    Nonempty (Retract Y Z) := by
  obtain ⟨Z',⟨a⟩⟩ := h
  obtain ⟨i,ii⟩ := F.map_surjective (e.hom ≫ f ≫ a.inv)
  have : Mono (F.map i) := ii.symm ▸ inferInstanceAs (Mono (e.hom ≫ f ≫ a.inv))
  have : Mono i := F.mono_of_mono_map this
  obtain ⟨r,j⟩ := inj.factors (𝟙 I) i
  let t : Retract I Z' := ⟨i,r,j⟩
  exact ⟨e.symm.retract.trans ((t.map F).trans a.retract)⟩

end

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  (X : Canvas p M A (empty E)) (L : E)
  (ha : A.Infinite) (s : Sentinels (X.native.valid .main) A)
  (t : Payload (X.native.valid .main) A ((free E).obj L))
  {J K : Finset ℝ} {I : Slabs}

omit [Finite M] fl in
private lemma crest_inj (b : Fort (X.native.valid .main) J I) (ne : J.Nonempty) :
    Injective (Pro.const.obj (Pro.const.obj (crest b.cube))) := by
  obtain ⟨i,-,h⟩ := crown_section b.rem
  let r : Retract (crest b.cube) (b.cube.obj (peak J)) := ⟨i,_,h⟩
  have s := (r.trans ((b.side.app ⟨J,le_rfl,ne⟩).symm.retract)).map (Pro.const ⋙ Pro.const)
  exact @Retract.injective _ _ _ _ s (Packet.injective_propro _)

include ha s t in
lemma lodges (ne : J.Nonempty) (h : ↑J ⊆ A) (U : Slab) (hi : p.level ≤ U.flat.lo)
    (k : ℕ) (hk : b₀ * (k+1 : ℝ) < Real.exp U.hi - Real.exp U.lo) :
    Rich X.native ((free E).obj L) J U.flat k := by
  obtain ⟨K,l,hK,-⟩ := enlarge h ha
  obtain ⟨b,z,d⟩ := t J K ne l hK U k hk
  refine ⟨b.sub l.1, z, d.survive _, ?_⟩
  obtain ⟨f,m⟩ := enters X.native s b ne l hK hi
  exact split (Pro.map Ind.yoneda) _ (crest_inj X (b.sub l.1) ne) _ _
    ((Pro.constCompMapIso Ind.yoneda).app _) f (last_pp X.native h)

variable {C : Type*} [Category.{max u v} C] [Abelian C] (W : Wash (empty E) C)

private def rinse :
    (X.native.valid .main).sight.pane J I ⋙ W.tunnel.base ≅
      ((X.paint W).valid .main).sight.pane J I :=
  NatIso.ofComponents (fun s => (asIso W.unit).app
    ((X.ink.pigment .main).sight.cell (I.plate s.val s.property.2)))
    (fun {s t} f => W.unit.naturality
      ((X.ink.pigment .main).sight.act (A := I.plate s.val s.property.2)
        (B := I.plate t.val t.property.2) ⟨f.le,fun _ _ => le_rfl⟩))

private def air (b : Fort (X.native.valid .main) J I) :
    Fort ((X.paint W).valid .main) J I where
  cube := b.cube ⋙ W.tunnel.base
  side := (rinse X W).symm ≪≫ (Functor.isoWhiskerRight b.side W.tunnel.base)
  rem := b.rem.map W.tunnel.base

lemma release (h : ↑J ⊆ A) {k : ℕ} (r : Rich X.native ((free E).obj L) J I k) :
    Rich (X.paint W) (W.functor.obj L) J I k := by
  obtain ⟨b,⟨z⟩,⟨r⟩,⟨u⟩⟩ := r
  let e := (asIso W.unit).app L
  let c := air X W b
  let a : W.tunnel.base.obj (crest b.cube) ≅ crest c.cube := washCrest _ _
  refine ⟨c, ⟨e.symm ≪≫ W.tunnel.base.mapIso z⟩, ?_, ?_⟩
  · let p := W.tunnel.base.mapBiproduct (fun _ : Fin (k ^ J.card) => (free E).obj L) ≪≫
      biproduct.mapIso (fun _ => e)
    exact ⟨p.symm.retract.trans ((r.map W.tunnel.base).trans a.retract)⟩
  · let l := W.tunnel.basePIP.app _ ≪≫ PIP.const.mapIso a
    let d : W.tunnel.pip.obj (last X.native J) ≅ last (X.paint W) J :=
      (((X.restrict h).native.chain.sc J.card).mapHomologyIso W.tunnel.pip).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ _).mapIso (asIso ((X.restrict h).leave W))
    exact ⟨l.symm.retract.trans ((u.map W.tunnel.pip).trans d.retract)⟩

section
variable {D : Type*} [Category* D] [Abelian D]

lemma copies_fewer (Z : D) {k n : ℕ} (l : k ≤ n) :
    Nonempty (Retract (copies Z k) (copies Z n)) := by
  let f := Fin.castLEEmb l
  let U := fun _ : Fin k => Z
  let V := fun _ : Fin n => Z
  change Nonempty (Retract (⨁ U) (⨁ V))
  refine ⟨⟨biproduct.desc (fun i => biproduct.ι V (f i)),
    biproduct.lift (fun i => biproduct.π V (f i)), ?_⟩⟩
  refine biproduct.hom_ext' (f := U) _ _ fun i => biproduct.hom_ext (f := U) _ _ fun j => ?_
  by_cases h : i = j
  · subst j; simp [U,V]
  · simp [h, f.injective.ne h]

end

lemma room (k : ℕ) (x : ℝ) :
    ∃ H : ℕ, b₀ * (k+1 : ℝ) < Real.exp (x + H) - Real.exp x := by
  obtain ⟨H,h⟩ := exists_nat_gt (b₀ * (k+1 : ℝ) + Real.exp x - x)
  exact ⟨H, by linarith [Real.add_one_le_exp (x + H)]⟩

end BSD.P4.Sharp

end

section


open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas Env Rect P3.Vol
open scoped BottomWeight

variable (B : Basin) {p : Site} {M : Type} (w : Swatch p M)

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev adeles : QA B.toContext ⥤ QForm B.R.sat :=
  Lat.evalRaw B.R.W.actAQ ⋙ Lat.toQFunctor _

abbrev standard := whole (Backdrop.nominal_standard_basin B) w

abbrev nominal := (standard B w).apply (adeles B)

abbrev graph := (nominal B w).sketch

abbrev packed (Y : Primary) := (B.R.W.evalA.obj (B.pool.J Y)).toQ

/-- Identification of the mark sources with the nominal unit W. -/
def wireIso : (nominal B w).ink.paper ≅ B.R.W.toQ :=
  let e := B.R.W.evalA.mapIso (P3.Raw.Sheet.flame B.toContext)
  let t := e ≪≫ (Lat.rawFrame B.R.W.actA _).unitIso
  let i := (Lat.toQFunctor _).mapIso t
  i

variable [Finite M]

abbrev star (A : Set ℝ) := (graph B w).chain A

/-- Crest of the augmented cube (MS T_H); all sufficiently long slabs
above the floor. -/
theorem treasure [fl : Flooring p.cfg] {J : Finset ℝ}
    (ne : J.Nonempty) (h : ↑J ⊆ B.model.axes) (U : Slab) (hi : p.cfg.level ≤ U.flat.lo)
    (k : ℕ) (hk : b₀ * (k+1 : ℝ) < Real.exp U.hi - Real.exp U.lo) :
    Rich (fl := fl) (nominal B w) (packed B w.Y) J U.flat k :=
  release (standard B w) ((payQ _).obj (B.pool.J w.Y)) (Wash.free (adeles B)) h
    (lodges _ _ B.model.infinite_axes
      (whole_posts (Backdrop.nominal_standard_basin B) w (free _))
      (Backdrop.payload B w.main B.pool (free _)) ne h U hi k hk)

theorem summands_any [fl : Flooring p.cfg] {J : Finset ℝ}
    (ne : J.Nonempty) (h : ↑J ⊆ B.model.axes) (k : ℕ) :
    Nonempty (Retract
      (PIP.const.obj (copies (packed B w.Y) k)) (last (fl := fl) (nominal B w) J)) := by
  obtain ⟨H,hk⟩ := room k fl.cap
  obtain ⟨_, -, ⟨r⟩, ⟨u⟩⟩ := treasure (fl := fl) B w ne h ⟨fl.cap,fl.cap + H⟩ fl.bound k hk
  have v : k ≤ k ^ J.card := Nat.le_self_pow (Finset.card_pos.mpr ne).ne' _
  obtain ⟨q⟩ := copies_fewer (packed B w.Y) v
  exact ⟨((q.trans r).map PIP.const).trans u⟩

theorem summands {J : Finset ℝ} (ne : J.Nonempty) (h : ↑J ⊆ B.model.axes) (k : ℕ) :
    Nonempty (Retract
      (PIP.const.obj (copies (packed B w.Y) k))
      ((star B w J).homology J.card)) :=
  summands_any B w ne h k

/-- Accuracy on finite blocks in sharp range. -/
structure TrueMarks : Prop where
  low {J : Finset ℝ} (h : ↑J ⊆ B.model.axes)
    (n : ℤ) (l : n < J.card) : (star B w J).ExactAt n

variable {B w}

/-- The ordered marks recover the two-vertex fiber product.
Use wireIso to identify the common source with copies of W. -/
theorem TrueMarks.two (t : TrueMarks B w) {i j : ℝ}
    (hi : i ∈ B.model.axes) (hj : j ∈ B.model.axes) (l : i < j) :
    IsPullback (tap (graph B w) i) (tap (graph B w) j)
      ((graph B w).V.map (@FaceBig.fst _ _ i j))
      ((graph B w).V.map FaceBig.snd) := by
  let J : Finset ℝ := {i,j}
  have h : (J : Set ℝ) = {i,j} := by simp [J]
  have ha : ↑J ⊆ B.model.axes := by simp [h,Set.insert_subset_iff,hi,hj]
  have c : J.card = 2 := by simp [J,l.ne]
  apply recover _ l <;> rw [← h] <;> exact t.low ha _ (by omega)

end BSD.P4.Sharp

end

end OAI.NumberTheory.BirchSwinnertonDyer
