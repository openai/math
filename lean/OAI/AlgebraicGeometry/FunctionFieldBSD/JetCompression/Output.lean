module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Coordinates
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Project
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Boundary
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection

/-!
# Output after final Frobenius

We have an approximation for the code; to read the result, do a final push of
size P and take any strict coordinatization.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Carrier Coding

variable {k : Type} [Field k] [Fact (ringChar k).Prime] {d : ℕ}
local notation "p" => ringChar k

section
variable (U : Panel k d) (a : ℕ)

structure FinalFrob {m h : ℕ} (f : U.D m ⟶ U.D h) : Prop where
  val_ι : f ≫ U.ι h = U.ι m ≫ U.X.iterateFrobenius p (U.π.charP p) a
  inducing : Topology.IsInducing f
  mark (hm : 0 < m) (hh : 0 < h) (b) : f (U.pointD hm b) = U.pointD hh b
  line : f.lineMap (U.HD h) = U.HD m ^ p ^ a
  raw (s : U.X.Raw) : f.rawMap ((U.ι h).rawMap s) = (U.ι m).rawMap s ^ p ^ a

lemma finalFrob {m h : ℕ} (hm : m = h * p ^ a) :
    ∃ f : U.D m ⟶ U.D h, U.FinalFrob a f := by
  subst m
  exact ⟨U.frobD a h, Scheme.thickFrob_ι .., U.carrier_frob_inducing a h,
    fun _ hh b => U.carrier_frob_pointD a hh b,
    Scheme.thickFrob_lineMap .., fun _ => Scheme.thickFrob_rawMap ..⟩

lemma push_congr (r : ℕ) (G : U.X.TB (Fin r)) {m h : ℕ}
    (hm : m = h * p ^ a) (f : U.D m ⟶ U.D h)
    (hf : f ≫ U.ι h = U.ι m ≫ U.X.iterateFrobenius p (U.π.charP p) a) :
    (U.F.boundarySh G m).fwd f = U.pushed G a h := by
  subst m
  rw [show f = U.frobD a h by rw [← cancel_mono (U.ι h), hf, Scheme.thickFrob_ι]]

end

variable {U : Panel k d} {q : Setup d} {a : ℕ}
    {f : U.D q.m ⟶ U.D q.h}

namespace FinalFrob

def pushed (hf : U.FinalFrob a f) (hp : q.P = p ^ a)
    {r : ℕ} (G : U.X.TB (Fin r)) (e : ℕ) :
    ((U.pushed G e q.m).fwd f).Equiv (U.pushed G (e+a) q.h) := by
  rw [← U.push_congr (e+a) r G
    (by rw [Setup.m,hp,pow_add]; ring) (U.frobD e q.m ≫ f)
    (by rw [Category.assoc,hf.val_ι,Scheme.thickFrob_ι_assoc,Scheme.iterateFrobenius_add])]
  exact ModSh.fwdComp ..

lemma models (hf : U.FinalFrob a f) (hp : q.P = p ^ a)
    {σ : k ≃+* k} (hs : ∀ c, σ c = c ^ q.P)
    (M : (U.D q.m).Mod) {N : (U.D q.h).Mod}
    (e : N.Equiv ((M.fwd f).twist (U.HD q.h ^ (q.h + 6)))) :
    Models U q σ (U.code q M) N := by
  let B := M.twist (U.HD q.m ^ q.s)
  let v : N.Equiv (B.fwd f) := e.trans ((M.fwdTwist ..).trans ((M.twistCongr
    (by rw [map_pow, hf.line, ← pow_mul, ← hp, Setup.s, Nat.mul_comm])).fwd _))
  let u := (B.counit f).precomp v.toHom
  have hu : u.IsPush := ((B.isPush_counit f).precomp_iff _).mpr fun x => (v x).bijective
  choose lift h using hu.bijective_sections.2
  refine ⟨lift, fun i y hy => ?_⟩
  let j := U.node q
  let x := j.point i
  obtain rfl : y = f x := hy.trans (hf.mark _ _ _).symm
  have raw (r) : f.map𝒪 x ((U.ι q.h).rawMap r (f x)) =
      (U.ι q.m).rawMap r x ^ q.P := by
    rw [hp]
    exact congrFun (hf.raw r) x
  refine ⟨Channel.make q.P q.l σ (spot U q i (f x)) (j.spot i) (u x)
    (hu.bijective_of_isInducing hf.inducing x)
    (raw U.F.x) (raw (U.F.axis (siteMark i).1)) ?_, ?_⟩
  · intro c
    rw [hs, map_pow]
    change f.map𝒪 x ((U.ι q.h ≫ U.π).spCoord c (f x)) = (U.ι q.m ≫ U.π).spCoord c x ^ q.P
    rw [Scheme.Hom.comp_spCoord, Scheme.Hom.comp_spCoord, raw]
  · intro s
    exact congrArg ((U.code q M).ev i) (h s)

end FinalFrob

lemma output (hp : q.P = p ^ a)
    {σ : k ≃+* k} (hs : ∀ c, σ c = c ^ q.P)
    {r N e : ℕ} {G : U.X.TB (Fin r)}
    {C : Catalog k q.Λ} (x : Extractor k q)
    (good : (U.code q (U.pushed G e q.m)).Good q (r * (p ^ e)^2))
    (app : App C (1/N) (x.out (U.code q (U.pushed G e q.m)))) :
    HitsCarrier U q.h_pos N C σ (e+a) G := by
  obtain ⟨f,hf⟩ := U.finalFrob a (m := q.m) (h := q.h) (by rw [Setup.m, hp])
  intro I _ _ hi E hE he
  let e' := he.trans (hf.pushed hp G e).symm
  let F := dress U q E
  have h : F.Neutral := hE.twist _
  have models := hf.models hp hs _ ((hE.twistSheaf (U.HD q.h ^ (q.h+6))).trans
    (e'.twist _))
  obtain ⟨T,H,V,t,iso⟩ :=
    models.sectionTransition (I := I) h.vb (x.frames good)
      (by rw [x.dim good, hi, hp, pow_add]; ring)
  exact ⟨T, t.framed hE, app.iso iso⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
