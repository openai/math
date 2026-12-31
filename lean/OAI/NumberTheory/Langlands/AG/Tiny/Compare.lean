module

public import OAI.NumberTheory.Langlands.AG.Tiny.Panel.Transition
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-! # Ratios compatible after dividing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp
structure Cover (f : X ⟶ Y) : Prop where
  charted : Charted X
  etale : Etale f
  fpqc : FpqcSurj f

lemma Cover.pb [ChartedAPI k] {f : X ⟶ Y} (h : Cover f)
    (c : Charted Y) (b : Charted Z) (u : Z ⟶ Y) : Cover (pb.snd f u) :=
  ⟨h.charted.pb b c _ _, ChartedAPI.etale_base h.etale (pb.isPullback ..),
    h.fpqc.base (pb.isPullback ..)⟩

lemma Cover.comp [ChartedAPI k] {f : X ⟶ Y} {g : Y ⟶ Z} (h : Cover f) (e : Cover g) :
    Cover (f ≫ g) :=
  ⟨h.charted, ChartedAPI.etale_comp h.etale e.etale, h.fpqc.comp e.fpqc⟩

namespace Panel

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable (P : Panel z L s) (E : Edge I z L s) (i : ι) {S T : Space k}

/-- Ratio comparison for all tests lying in the panel chart. -/
def Compares (j : QIdeal X) : Prop :=
  ∀ {S : Space k} (u : S ⟶ E.U) (x y : S ⟶ P.U)
    (hx : u ≫ E.f = x ≫ P.a) (hy : u ≫ E.g = y ≫ P.a)
    {D : Stamp S} (_ : Firm D) (_ : j.pull (u ≫ E.f) ≤ D.ideal)
    (v w : D.L.sheaf.Sec)
    (_ : v.map D.e = (P.t i).pull x)
    (_ : w.map D.e = (P.t i).pull y)
    {T : Space k} (d : T ⟶ S) (b : T ⟶ E.V) (sq : b ≫ E.v = d ≫ u),
    ((P.vec i (P.hitF E sq hx)).map ((pull b).map (E.e i).hom)).tensor (v.pull d)
      = (P.vec i (P.hitG E sq hy)).tensor (w.pull d)

variable [ChartedAPI k]

lemma cov : Cover P.a :=
  ⟨P.chart.domain.charted, P.chart.etale, P.cover⟩

variable [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]

private lemma bound_local [ChartedExtra k] (c : Charted X) :
    ∀ᶠ n in atTop, ∀ {S : Space k} (_ : Charted S) (u : S ⟶ E.U) (x y : S ⟶ P.U)
    (_ : u ≫ E.f = x ≫ P.a) (_ : u ≫ E.g = y ≫ P.a),
    ∃ (O : Space k) (g : O ⟶ S), Cover g ∧
      P.Bound E i (pad c I n) (g ≫ u) (g ≫ x) (g ≫ y) := by
  let v := pb.snd P.a E.f
  let t := pb.snd P.a (v ≫ E.g)
  let U := t ≫ v
  let m := t ≫ pb.fst P.a E.f
  let r := pb.fst P.a (v ≫ E.g)
  have cm : U ≫ E.f = m ≫ P.a :=
    congrArg (t ≫ ·) (pb.condition P.a E.f).symm
  have cr : U ≫ E.g = r ≫ P.a := (pb.condition ..).symm
  have cs := (P.cov.pb c (P.cov.pb c E.hv.total E.f).charted (v ≫ E.g)).charted
  obtain ⟨A, a, ha, hf⟩ := affine cs
  filter_upwards [eventually_bound P E i c ha.domain.charted (a ≫ U) (a ≫ m) (a ≫ r)
    (congrArg (a ≫ ·) cm) (congrArg (a ≫ ·) cr)] with n h S b u x y hx hy
  let z := pb.lift y (pb.lift x u hx.symm)
    (show y ≫ P.a = _ ≫ v ≫ E.g from hy.symm)
  refine ⟨_, _, (Cover.mk ha.domain.charted ha.etale hf).pb cs b z, ?_⟩
  change P.Bound _ _ _ ((pb.snd a z ≫ z) ≫ U) ((pb.snd a z ≫ z) ≫ m) ((pb.snd a z ≫ z) ≫ r)
  rw [← pb.condition]
  exact h.pull _

variable [CartierAPI]

private lemma direct (c : Charted X) (n : ℕ) (u : S ⟶ E.U) (x y : S ⟶ P.U)
    (h : P.Bound E i (pad c I n) u x y)
    {D : Stamp S} (hd : Firm D) (le : (pad c I n).pull (u ≫ E.f) ≤ D.ideal)
    (v w : D.L.sheaf.Sec)
    (hv : v.map D.e = (P.t i).pull x)
    (hw : w.map D.e = (P.t i).pull y)
    (d : T ⟶ S) (b : T ⟶ E.V) (sq : b ≫ E.v = d ≫ u)
    (hx : (b ≫ E.F) ≫ z = (d ≫ x) ≫ P.a)
    (hy : (b ≫ E.G) ≫ z = (d ≫ y) ≫ P.a) :
    ((P.vec i hx).map ((pull b).map (E.e i).hom)).tensor (v.pull d)
      = (P.vec i hy).tensor (w.pull d) := by
  obtain ⟨r, f, g⟩ := h
  let K := (pad c I n).pull (u ≫ E.f)
  have k : K.pull d = ⊥ := by
    unfold K
    rw [← QIdeal.pull_comp, ← Category.assoc, ← sq, Category.assoc, QIdeal.pull_comp]
    rw [QIdeal.pull_comp, pull_pad _ E.hv.total, E.hv.pull_pad, pull_bot]
  have q : cut D.L (sc r v - w) ≤ K := by
    apply hd.back
    rw [← cut_map]
    have t : (sc r v - w).map D.e = r * (P.t i).pullUnit x - (P.t i).pullUnit y := by
      have a : (sc r v - w).map D.e = (sc r v).map D.e - w.map D.e :=
        map_sub (Sec.mapL D.e) _ _
      erw [a, sc_map, hv, hw]; rfl
    erw [t]
    exact f.trans (fun _ m => Ideal.mul_mono (le m) le_rfl)
  have z := bot_unique ((pull_mono d q).trans k.le)
  beta_reduce at z
  erw [pull_cut, cut_bot] at z
  erw [g d b sq hx hy, sc_tensor]
  exact congrArg ((P.vec i hy).tensor ·) (sub_eq_zero.mp z)

lemma eventually_compares [ChartedExtra k] (c : Charted X) :
    ∀ᶠ n in atTop, P.Compares E i (pad c I n) := by
  filter_upwards [bound_local P E i c] with n h S u x y hx hy D hd le v w hv hw T d b sq
  obtain ⟨O, g, hg, t⟩ := h hd.charted u x y hx hy
  have e {T' : Space k} (p : T' ⟶ O) (d' : T' ⟶ S) (r : d' = p ≫ g) (b' : T' ⟶ E.V)
      (sq' : b' ≫ E.v = d' ≫ u) :
      ((P.vec i (P.hitF E sq' hx)).map ((pull b').map (E.e i).hom)).tensor (v.pull d') =
        (P.vec i (P.hitG E sq' hy)).tensor (w.pull d') := by
    subst d'
    exact P.direct E i c n _ _ _ t (hd.etale hg.etale hg.charted) (pull_mono g le)
      (v.pull g) (w.pull g) (congrArg (Sec.pull g) hv) (congrArg (Sec.pull g) hw)
      p b' sq' (P.hitF E (d := p ≫ g) (x := x) sq' hx)
      (P.hitG E (d := p ≫ g) (y := y) sq' hy)
  exact (hg.fpqc.base (pb.isPullback g d)).joint.sec_ext fun _ =>
    e _ _ (pb.condition ..).symm (pb.snd _ _ ≫ b)
      (congrArg (pb.snd _ _ ≫ ·) sq)

end Panel
end Tiny
end OAI.NumberTheory.Langlands.AG
