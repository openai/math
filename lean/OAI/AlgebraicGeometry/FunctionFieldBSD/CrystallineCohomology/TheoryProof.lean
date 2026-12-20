module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Theory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WeakUniversality
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Display
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ModelInitial

/-!
# Assembling the crystal

Initiality of a crystalline lift shell in the lifting case
uses weak universality for the universal vector extension.
The summand presentation supplied by `Model` gives initiality
for the original group, and the calculus for initial shells
gives the theory.
-/

noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber
open scoped Matrix

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}
  {T T' S : Type} [CommRing T] [CommRing T'] [CommRing S]
  {s : R →+* T} {s' : R →+* T'} {ρ : T →+* S} {a : k →+* S}

namespace Initial

open scoped Classical in
def total {F : Type} [Zero F] {P : Prop} (x : P → F) : F :=
  if h : P then x h else 0

lemma yes {F : Type} [Zero F] {P : Prop} (h : P) {x : P → F} :
    total x = x h := dite_eq_left h

variable [Fact p.Prime] (H : Initial m.base)

def qc : QCData m where
  Q s := AddCommGrpCat.of (H.Q s)
  ins s := total (fun g : GoodTest p _ => H.ins g.wTest s)
  map i hs := total (fun g : GoodTest p _ ∧ GoodTest p _ =>
    H.mapQ g.1.wTest g.2.wTest i hs)
  red ρ a e := total (fun g : GoodTest p _ => H.reduce g.wTest ρ (zero_map m.kill a) e)
  G s δ := total (fun g => H.G g s δ)
  θ s δ := total (fun g => (H.theta g s δ).comp (H.Q s).subtype)
  P s σ := total (fun g : GoodTest p _ ∧ FrobLift p σ => H.P g.1 s g.2)
  d s σ := total (fun g : GoodTest p _ ∧ FrobLift p σ => H.d g.1 s g.2)

variable (g : GoodTest p T) (g' : GoodTest p T')

lemma qc_ins (s : R →+* T) :
    H.qc.ins s = H.ins g.wTest s := by
  simp only [qc, yes g]
  rfl

lemma qc_map (i : T →+* T') (hs : i.comp s = s') :
    H.qc.map i hs = H.mapQ g.wTest g'.wTest i hs := by
  simp only [qc, yes (And.intro g g')]
  rfl

lemma qc_red (e : ρ.comp s = a.comp π) :
    H.qc.red ρ a e = H.reduce g.wTest ρ (zero_map m.kill a) e := by
  simp only [qc, yes g]
  rfl

lemma qc_point (e : ρ.comp s = a.comp π) :
    H.qc.point ρ a e = H.point g.wTest ρ (zero_map m.kill a) e := by
  rw [QCData.point,H.qc_red g]; rfl

lemma qc_G (s : R →+* T) (δ : Derivation ℤ T T) :
    H.qc.G s δ = H.G g s δ := by simp only [qc,yes g]

lemma qc_nabla (s : R →+* T) (δ : Derivation ℤ T T) (v : m.Idx → T) :
    H.qc.nabla s δ v = H.nabla g s δ v := by rw [QCData.nabla,H.qc_G g,nabla_G]

lemma qc_theta (δ : Derivation ℤ T T) (q : H.qc.Q s) :
    H.qc.θ s δ q = H.theta g s δ (show ↥(H.Q s) from q).val := by
  simp only [qc, yes g]
  rfl

variable {σ : T →+* T}

lemma qc_P (h : FrobLift p σ) (s : R →+* T) :
    H.qc.P s σ = H.P g s h := by simp only [qc,yes (And.intro g h)]

lemma qc_d (h : FrobLift p σ) (s : R →+* T) :
    H.qc.d s σ = H.d g s h := by
  simp only [qc, yes (And.intro g h)]
  rfl

lemma qc_V (h : FrobLift p σ) (s : R →+* T) :
    H.qc.V s σ = (H.V g.wTest s h).toMatrix' := by
  rw [QCData.V,H.qc_P g h,H.V_PE g]

include g

lemma localLaw (s : R →+* T) : H.qc.LocalLaw s where
  ins_injective := by rw [H.qc_ins g]; exact H.ins_inj g s
  map_id q := by rw [H.qc_map g g]; exact H.mapQ_id _ q
  P_unit h := by rw [H.qc_P g h]; exact H.P_unit g s h
  d_ins h v := by rw [H.qc_d g h,H.qc_ins g,H.qc_P g h]; exact H.d_ins g h v
  θ_ins δ v := by
    rw [H.qc_nabla g,H.qc_theta g,H.qc_ins g]
    rfl
  nabla_d δ _ h rel q := by
    rw [H.qc_nabla g,H.qc_theta g,H.qc_d g h,H.qc_V g h,LinearMap.toMatrix'_mulVec]
    exact H.nabla_d g δ h rel q
  nabla_P δ _ h rel v := by
    rw [H.qc_nabla g,H.qc_nabla g,H.qc_P g h,H.qc_V g h,LinearMap.toMatrix'_mulVec]
    exact H.nabla_P g δ h rel v

lemma redLaw (r : Reduction p ρ) (e : ρ.comp s = a.comp π) :
    H.qc.RedLaw ρ a e where
  red_ins v := by rw [H.qc_red g,H.qc_ins g]; exact H.reduce_ins _ _ _ e v
  red_surjective := by rw [H.qc_red g]; exact H.reduce_surj _ r e
  exact := by rw [H.qc_ins g,H.qc_point g]; exact H.exact _ r e
  point_surjective := by rw [H.qc_point g]; exact H.point_surj _ r e

include g' in
lemma mapLaw (i : T →+* T') (hs : i.comp s = s') : H.qc.MapLaw i hs where
  map_ins v := by rw [H.qc_map g g',H.qc_ins g,H.qc_ins g']; exact H.mapQ_ins _ _ _ hs v
  P_map h h' w := by rw [H.qc_P g h,H.qc_P g' h']; exact H.P_map g g' i hs h h' w
  d_map h h' w q := by
    rw [H.qc_d g h,H.qc_d g' h',H.qc_map g g']
    exact H.d_map g g' i hs h h' w q
  G_map δ δ' c := by rw [H.qc_G g,H.qc_G g']; exact H.G_map g g' i hs δ δ' c
  θ_map δ δ' c q := by
    rw [H.qc_theta g,H.qc_theta g',H.qc_map g g']
    exact H.theta_map g g' i hs δ δ' c _
  red_map ρ a e ρ' a' e' ψ h w q := by
    rw [H.qc_red g,H.qc_red g',H.qc_map g g']
    exact H.reduce_mapQ g.wTest g'.wTest i hs ρ (zero_map m.kill a) e ρ' e' ψ h w q
  map_map g'' _ ψ h q := by
    rw [H.qc_map g g',H.qc_map g' g'',H.qc_map g g'']
    exact H.mapQ_mapQ _ _ _ i hs ψ h q

lemma modLaw (h : FrobLift p σ) (r : Reduction p ρ)
    (e : ρ.comp s = a.comp π) {a' : k →+* S} (f : (fro p r.kill).comp a = a') :
    H.qc.ModLaw m.base.coord r.kill e f σ where
  fst_P x := by rw [H.qc_P g h]; exact H.fst_P g h r e f x
  d_pc q x hd := by
    rw [H.qc_d g h,H.qc_P g h] at hd
    rw [H.qc_red g]
    exact H.d_pc g h r e q x hd
  θ_vtil δ δ' _ comm fix q x hx := by
    rw [H.qc_red g] at hx
    rw [H.qc_theta g,H.qc_P g h]
    exact H.theta_vtil g h r e f δ δ' comm fix q x hx

omit g

def package : Package m where
  toQCData := H.qc
  toCoord := m.base.coord
  law := {
    localLaw := H.localLaw
    redLaw := by intros; exact H.redLaw ‹_› ‹_› ‹_›
    mapLaw := by intros; exact H.mapLaw ‹_› ‹_› _ _
  }
  modLaw g _ _ r _ _ e f _ h := H.modLaw g h r e f
  inf_d g _ _ r _ e _ h hε q hq i := by
    rw [H.qc_map g.dual g] at hq
    rw [H.qc_d g.dual h,H.qc_point g.dual]
    exact H.inf_d g r e h hε q hq i

end Initial

section
variable [WeakUniversality]

abbrev Model.Pt.I (_ : m.Pt ρ) : Initial m.base := m.initial

def family : FamilyData where
  package m := by
    have := Fact.mk m.prime
    exact m.initial.package

def comparison (g : GoodTest p T) (r : Reduction p ρ) : Comparison family p ρ where
  map x y := x.I.cmp y.I g.wTest r x.comm y.comm
  map_id x := x.I.cmp_id g.wTest r x.comm
  map_comp x y z f k := x.I.cmp_comp y.I g.wTest z.I r x.comm y.comm z.comm k f
  reduction x y f v := x.I.cmp_red y.I g.wTest r x.comm y.comm f v
  map_versch x y _ h hs _ e :=
    (x.I.cmp_versch g.wTest r h hs x.comm y.comm e).trans (x.I.qc_V g h x.s).symm

end

@[no_expose] public instance theoryInst [WeakUniversality] : Theory where
  data := family
  comparison g _ r := comparison g r

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
