module

public import OAI.NumberTheory.BSD.C02.Launch.API
public import OAI.NumberTheory.BSD.C02.Launch.RawAPI
public import OAI.NumberTheory.BSD.C02.Rig.Spec
public import OAI.NumberTheory.BSD.C03.Realize.API
import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C02.Launch.Unpack
import OAI.NumberTheory.BSD.C02.Launch.Rigid
import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G Mosaic Shape

variable {V : Type} {ν : V → ℝ} {S : Stage ν} {G H : ShaFiniteness.Stage}

variable (j : ShaFiniteness.Stage.AddFun G H) [j.Exact] [j.Vol]

def Pixel.move {A : S.F} {X : G.Obj} (p : Pixel S A X) : Pixel S A (j.obj X) where
  cut x := j.cut (p x)
  map_bot := by simp
  map_top := by simp
  map_inf x y := by rw [p.map_inf, j.cut_inf]
  map_sup x y := by rw [p.map_sup, j.cut_sup]
  len_cut x := by simp
  pos := by simpa using p.pos

namespace ArrayLaunch

omit [j.Vol] in
private lemma cut_finset_sup {X : G.Obj} {ι : Type} (s : Finset ι) (f : ι → X.Cut) :
    j.cut (s.sup f) = s.sup fun i => j.cut (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

open ShaFiniteness.Stage.Obj

variable [G.Tensor] [H.Tensor] [j.Monoidal]
variable {M : (seed S.F).Model G} [M.Monoidal]

def transfer (L : ArrayLaunch S M) : ArrayLaunch S (M.post j) where
  post I a := (L.post I a).move j
  vol_array I a := by
    change (j.obj _).vol = _
    simpa using L.vol_array I a
  perm I J a e z := by
    dsimp only [Pixel.move]
    rw [L.perm, j.cut_map]; rfl
  ctrl I a b g z := by
    dsimp only [Pixel.move]
    rw [L.ctrl, j.cut_map]; rfl
  mix I a g z := by
    dsimp only [Pixel.move]
    rw [L.mix, j.cut_map]; rfl
  block I J a z := by
    dsimp only [Pixel.move]
    rw [L.block, cut_finset_sup]
    simp_rw [j.cut_map]
    rfl
  cylR I J a b z := by
    dsimp only [Pixel.move]
    rw [L.cylR, j.cut_map, j.cut_tens, j.cut_top,
      ShaFiniteness.AddSeed.Model.post_tensIso, Iso.symm_trans, Iso.trans_hom, Hom.comp_map,
      ← j.mapIso_symm, j.mapIso_hom]
  cylL I J a b z := by
    dsimp only [Pixel.move]
    rw [L.cylL, j.cut_map, j.cut_tens, j.cut_top,
      ShaFiniteness.AddSeed.Model.post_tensIso, Iso.symm_trans, Iso.trans_hom, Hom.comp_map,
      ← j.mapIso_symm, j.mapIso_hom]

end ArrayLaunch

namespace RawLaunch

open Launch Unpack LaunchPad AC ShaFiniteness.Stage.Obj

lemma covers {A : AC} {B D : A.Bundle} {i : B.fiber ≅ₒ D.fiber}
    (h : B.form.transport i = D.form) : Covers B D i :=
  ⟨_, (B.transportFormIso D i h).comm⟩

variable {Λ : ℝ} {R : Shaped ν S.F} {A : AC} [A.Tensor]
  (hΛ : 0 < Λ) (L : RawLaunch S Λ R)
  (E : R.raw.Embedding A)

abbrev realModel : (seed S.F).Model A.G := R.model.post E.j
abbrev realForm (x : Shape S.F) : A.Form ((realModel E).obj x) := E.form x
abbrev realArray : ArrayLaunch S (realModel E) :=
  L.toArrayLaunch.transfer E.j

lemma integral {x y : Shape S.F} (f : Shape.Hom x y) :
    (realForm E x).Integral (realForm E y) ((realModel E).map f) :=
  E.integral f

lemma transport {x y : Shape S.F} (f : (seed S.F).Iso x y) :
    (realForm E x).transport ((realModel E).mapIso f) = realForm E y := by
  rw [Form.transport_eq_iff]
  refine ⟨integral E f.hom, ?_⟩
  have h : ((realModel E).mapIso f).symm.hom = (realModel E).map f.inv :=
    Hom.ext ((realModel E).mapIso_symm_apply f)
  rw [h]
  exact integral E f.inv

lemma covers_gate {a b : S.F} (g : a ⟶ᵍ b) :
    Covers (realForm E (reg a)).bundle (realForm E (reg b)).bundle (Unpack.gate (realModel E) g) := by
  apply covers
  rw [Form.bundle_form, Form.bundle_form, Unpack.gate, transport]

lemma covers_tens (a b : S.F) :
    Covers (realForm E (reg (a ▣ b))).bundle
      ((realForm E (reg a)).bundle ⊗ᵦ (realForm E (reg b)).bundle)
      (Unpack.tens (realModel E) a b) := by
  apply covers
  rw [Form.bundle_form, Unpack.tens, Unpack.pair, Form.transport_trans, transport]
  exact E.tens (reg a) (reg b)

lemma covers_unit :
    Covers (realForm E (reg S.F.unit)).bundle A.unit (realModel E).unitIso := by
  apply covers
  rw [Form.bundle_form]
  exact E.unit

lemma covers_pack (I : Slots) (a : S.F) :
    Covers (realForm E (row I a)).bundle (Bundle.pi fun _ : I => (realForm E (reg a)).bundle)
      (Unpack.pack (realModel E) I a) := by
  classical
  apply covers
  rw [Form.bundle_form]
  change _ = Form.pi (fun _ => realForm E (reg a))
  rw [Form.transport_eq_iff, Form.integral_pi_iff, Form.pi_integral_iff]
  constructor
  · intro i
    exact integral E (Unpack.get I a i)
  · intro i
    rw [← Unpack.pack_put', ← Hom.assoc]
    simpa using integral E (Unpack.put I a i)

lemma rank (x : Shape S.F) :
    (realForm E x).bundle.rank = (R.raw.F.obj x).vol := by
  change (E.j.obj _).vol = _
  simp

include hΛ in
lemma badge_row (I : Slots) (a : Atom S.F) :
    Badge Λ E.place (realForm E (array I a)).bundle ((realArray L E).post I a) where
  neutral := E.neutral _
  deg x := by
    rw [rank, ← (L.card I a).h_cut]
    exact E.deg _ _
  dlen_inf_spec v t ht x y := by
    rw [rank, mul_assoc, ← (L.card I a).local_inf v ht]
    exact E.dlen_inf_spec _ v (mul_nonneg hΛ.le ht) _ _

def realize (hΛ : 0 < Λ) (L : RawLaunch S Λ R) (E : R.raw.Embedding A) :
    Launch S Λ A where
  toLaunchBase := Unpack.base (realArray L E)
  pos := hΛ
  place := E.place
  weight := E.weight
  coprime := E.coprime
  form a := realForm E (reg a)
  covers_gate := covers_gate E
  covers_tens := covers_tens E
  covers_unit := covers_unit E
  badge a := (badge_row hΛ L E nil (atom a)).pre _
  badge_arr a I := (badge_row hΛ L E I (atom a)).reindex (covers_pack E I a).iso
  scale a r hr := by
    let b : Atom S.F := ⟨a, r, hr⟩
    exact ⟨(realForm E (one b)).bundle, _, Unpack.vol_one (realArray L E) b,
      (badge_row hΛ L E nil b).pre (bare a)⟩

end RawLaunch

public theorem launchAPI [RawLaunchAPI] [Rig.API] [Realize.Theorem] : LaunchAPI where
  make S _ ht hr hw Λ hΛ := by
    obtain ⟨R, laws, ⟨L⟩⟩ := RawLaunchAPI.make S ht hr Λ hΛ
    obtain ⟨A, tensor, ambient, dense, scalable, ⟨E⟩⟩ :=
      Realize.Theorem.embed R.raw (L.rigid hw hΛ)
    exact ⟨A, tensor, ambient, dense, scalable, ⟨RawLaunch.realize hΛ L E⟩⟩

end OAI.NumberTheory.BSD.C02
