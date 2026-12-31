module

public import OAI.NumberTheory.Langlands.AG.LinePic
import OAI.NumberTheory.Langlands.AG.QC.Equivalence
import OAI.NumberTheory.Langlands.AG.QC.TensorLinear
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.Entry

/-!
# Transport of frames

Formal transport of frames of all lines between two rational points
(in analogy with the Picard groupoid). Given a starting point x, a `Walk x`
consists of an endpoint with such a transport. This is strictly functorial
on pointed spaces. Thus given transport on a source we get compatible
evaluations of sections at the endpoint throughout spaces mapped to.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Line

abbrev Base (k : Type) [CommRing k] := CommAlgCat.of k k

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Formal transport of frames to a point. -/
structure Walk (x : X (Base k)) where
  pt : X (Base k)
  go {L : Line X} : L.Frame x → L.Frame pt
  go_one : go (Frame.one x) = Frame.one pt
  go_mul {L M : Line X} (e : L.Frame x) (d : M.Frame x) :
    go (e.mul d) = (go e).mul (go d)
  to_go {L M : Line X} {e : L.Frame x} {d : M.Frame x} (i : L.sheaf ≅ M.sheaf)
    (h : e.To d i.hom) : (go e).To (go d) i.hom

namespace Walk

variable {x : X (Base k)} {y : Y (Base k)} {z : Z (Base k)}

variable (p : Walk x)

lemma go_dual {L : Line X} (e : L.Frame x) : p.go e.dual = (p.go e).dual := by
  apply (Frame.mul_right_bijective _ (p.go e)).1
  have h := (p.to_go (e := e.dual.mul e) (d := Frame.one x) L.evalIso (Frame.To.eval e)).inv
  rw [p.go_one, p.go_mul] at h

  have h' : ((p.go e).dual.mul (p.go e)).To (Frame.one p.pt) L.evalIso.hom := Frame.To.eval _
  exact h.target_eq h'.inv

lemma go_pow {L : Line X} (e : L.Frame x) (n : ℤ) :
    p.go (e.pow n) = (p.go e).pow n := by
  refine Frame.pow_induction L (fun _ _ F => p.go (F e) = F (p.go e))
    p.go_one rfl (p.go_dual e) ?_ ?_ n
  · intro _ _ _ ih
    rw [p.go_mul, ih]
  · intro _ _ _ ih
    rw [p.go_mul, ih, p.go_dual]

/-- Transport is functorial in pointed spaces. -/
def apply (f : X ⟶ Y) : Walk (f.app x) where
  pt := f.app p.pt
  go e := ⟨(p.go (e.pull f)).coeffL⟩
  go_one := by
    apply Frame.ext
    have h := congrArg Frame.vec p.go_one
    exact h
  go_mul e d := by
    apply Frame.ext
    have h := congrArg Frame.vec (p.go_mul (e.pull f) (d.pull f))
    exact h
  to_go {L M e d} i h := by
    have h' := p.to_go (e := e.pull f) (d := d.pull f) ((QC.pull f).mapIso i) (Frame.To.pull f h)
    exact h'

def map (f : X ⟶ Y) (h : f.app x = y) : Walk y := h ▸ p.apply f

@[simp] lemma pt_map (f : X ⟶ Y) (h : f.app x = y) :
    (p.map f h).pt = f.app p.pt := by subst y; rfl

lemma map_map (f : X ⟶ Y) (hf : f.app x = y) (g : Y ⟶ Z) (hg : g.app y = z) :
    (p.map f hf).map g hg = p.map (f ≫ g) (by rw [Space.comp_app, hf, hg]) := by
  subst y z
  rfl

@[simp] lemma map_id : p.map (𝟙 X) rfl = p := rfl

/-- Pull a frame along a pointed map. -/
def framePull (f : X ⟶ Y) (h : f.app x = y) {M : Line Y} (e : M.Frame y) :
    (M.pull f).Frame x := (show M.Frame (f.app x) from h.symm ▸ e).pull f

variable {L M : Line X}

/-- Evaluation of sections at the endpoint, expressed in the transported frame. -/
def eval (e : L.Frame x) : L.sheaf.Sec →ₗ[k] k where
  toFun s := (p.go e).coeff (s.eval p.pt)
  map_add' := by simp
  map_smul' a s := by simp; exact Frame.coeff_smul ..

lemma eval_tensor (e : L.Frame x) (d : M.Frame x)
    (s : L.sheaf.Sec) (t : M.sheaf.Sec) :
    p.eval (e.mul d) (s.tensor t) = p.eval e s * p.eval d t := by
  simp [eval, p.go_mul]
  exact Frame.coeff_mul ..

lemma eval_powSec (e : L.Frame x) (s : L.sheaf.Sec) (n : ℕ) :
    p.eval (e.pow n) (L.powSec s n) = p.eval e s ^ n := by
  simp [eval, p.go_pow]

lemma eval_one : p.eval (Frame.one x) (1 : (unit X).Sec) = 1 := by
  simp [eval, p.go_one]

lemma eval_pull (f : X ⟶ Y) (h : f.app x = y) {L : Line Y}
    (e : L.Frame y) (s : L.sheaf.Sec) :
    p.eval (framePull f h e) (s.pull f) = (p.map f h).eval e s := by
  subst y; rfl

lemma eval_iso {e : L.Frame x} {d : M.Frame x} (i : L.sheaf ≅ M.sheaf)
    (h : e.To d i.hom) (s : L.sheaf.Sec) :
    p.eval d (s.map i.hom) = p.eval e s :=
  (p.to_go i h).coeff _

lemma eval_ofHom (e : L.Frame x) (s : unit X ⟶ L.sheaf) :
    p.eval e (Sec.ofHom s) =
      Frame.entry (Frame.one p.pt) (p.go e) s := rfl

lemma entry_pull (f : X ⟶ Y) (h : f.app x = y) {L M : Line Y}
    (e : L.Frame y) (d : M.Frame y) (g : L.sheaf ⟶ M.sheaf) :
    Frame.entry (p.go (framePull f h e)) (p.go (framePull f h d)) ((QC.pull f).map g) =
      Frame.entry ((p.map f h).go e) ((p.map f h).go d) g := by
  subst y; rfl

end Walk

/-- Lines are rigid (all global functions scalar). -/
def Constants (X : Space k) : Prop :=
  Function.Surjective (algebraMap k (unit X).Sec)

namespace Constants

lemma smul_id (h : Constants X) (L : Line X) (f : L.sheaf ⟶ L.sheaf) :
    ∃ a : k, f = a • 𝟙 _ := by
  let e := tensorLid L.sheaf
  obtain ⟨g, hg⟩ := (tensorRight L.sheaf).map_surjective (e.hom ≫ f ≫ e.inv)
  obtain ⟨a, ha⟩ := h (Sec.ofHom g)
  have he : g = a • 𝟙 _ := by
    apply (Sec.ofHomEquiv _).injective
    change Sec.ofHom g = _
    rw [← ha, map_smul]
    change algebraMap k _ a = a • (1 : (unit X).Sec)
    rw [Algebra.smul_def, mul_one]
  refine ⟨a, ?_⟩
  rw [he, Functor.map_smul, CategoryTheory.Functor.map_id] at hg
  simpa using congrArg (fun v => e.inv ≫ v ≫ e.hom) hg.symm

variable {L M : Line X} {x : X (Base k)}
lemma id_of_to (h : Constants X) {e : L.Frame x} {f : L.sheaf ⟶ L.sheaf}
    (hf : e.To e f) : f = 𝟙 _ := by
  obtain ⟨a, rfl⟩ := h.smul_id L f
  have he := congrArg e.coeff hf.vec
  change Frame.entry e e (a • 𝟙 _) = _ at he
  rw [Frame.entry_smul, Frame.entry_id, e.coeff_vec] at he
  change a * 1 = _ at he
  rw [mul_one] at he
  rw [show a = 1 from he, one_smul]

end Constants

lemma exists_to {L M : Line X} {x : X (Base k)} (e : L.Frame x) (d : M.Frame x)
    (h : L.cls = M.cls) :
    ∃ i : L.sheaf ≅ M.sheaf, e.To d i.hom := by
  obtain ⟨i⟩ := (Line.cls_eq_iff ..).mp h
  let a : kˣ := (e.transport i).ratio d
  refine ⟨⟨(a : k) • i.hom, (a⁻¹ : kˣ).val • i.inv, ?_, ?_⟩, ?_⟩
  · simp [smul_smul]
  · simp [smul_smul]
  · have ha := congrArg Frame.vec (Frame.scale_ratio (e.transport i) d)
    rw [Frame.vec_scale, Frame.vec_transport] at ha
    change (((a : k) • i.hom).app x e.vec) = _
    simp
    exact ha

lemma Constants.unique (h : Constants X) {L M : Line X} {x : X (Base k)}
    {e : L.Frame x} {d : M.Frame x} {f g : L.sheaf ⟶ M.sheaf} [IsIso f]
    (hf : e.To d f) (hg : e.To d g) : f = g := by
  have hf' : e.To d (asIso f).hom := hf
  exact (cancel_mono (inv f)).mp ((IsIso.hom_inv_id f).trans (h.id_of_to (hg.comp hf'.inv)).symm)

end OAI.NumberTheory.Langlands.ED
