module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Answer
public import OAI.NumberTheory.Langlands.WireSys.GenerateAttain
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Listening for one month

We look only at the legacy cuts (positive), via an `inc`; and
the active cuts gotten by shutting those. Arbitrary representatives of
the seal at targets with decoders. Each year's assay links a target
to its observed cuts. Compare by generating axes; recover all active
comparisons by the decoder rule.

Naming: "month" is typically a year of a Year Era, or the inner
part of a zoom/year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open Filter Topology WireSys Diagonal

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {J : ChartBook S} {M : PackOn J K}
variable {P H : WireSys K} {A : Stock K.op S}

/-- Day target with decoder. -/
structure Desk (M : PackOn J K) where
  sys : WireSys K
  decode (i : J.Chart) {X} : sys.pred (M.bat i ⊗ₒ X) → sys.pred X

/-- Seal representatives. -/
structure Seal (P : WireSys K) (A : Stock K.op S) (D : Desk M) where
  pos {X} : P.pred X → D.sys.pred X
  hot {X : K} : A.sys.pred X.op → D.sys.pred X

/-- One actual assay. -/
structure Test (g : Console M.op P.op A) (D : Desk M) where
  obs : WireSys K
  link : D.sys.Emb obs
  note : P.Spec obs
  hot {X : K} : A.sys.pred X.op → obs.pred X
  dist_hot (i) {X} (x y : P.pred (M.bat i ⊗ₒ X)) :
    dist (hot (shut g i x)) (hot (shut g i y)) = dist (note.sp x) (note.sp y)
  decode (i) {X} (x : P.pred (M.bat i ⊗ₒ X)) (p : D.sys.pred (M.bat i ⊗ₒ X)) :
    dist (hot (shut g i x)) (link (D.decode i p)) = dist (note.sp x) (link p)

variable {I : Type} (U : UFrame I) (g : Console M.op P.op A)
variable {D : I → Desk M} (inc : H.Emb P)
variable (s : ∀ i, Seal P A (D i))
variable (t : ∀ i, Test g (D i))

/-- Validity of seals on legacy inside one month. No assumption
about the rest of `P`. -/
structure Carries : Prop where
  legacy {Y : WireSys K} (L : UL U (fun i => (D i).sys) Y) :
    ∃ e : H.Emb Y, ∀ {X} (x : H.pred X), e x = L.cls (fun i => (s i).pos (inc x))
  decoded (j) {X} (x : H.pred (M.bat j ⊗ₒ X)) :
    Tendsto (fun i => dist ((s i).hot (shut g j (inc x)))
      ((D i).decode j ((s i).pos (inc x)))) U.f (𝓝 0)

variable {g}

def Hears {X} (x : P.pred X) : Prop :=
  Tendsto (fun i => dist ((t i).note.sp x) ((t i).link ((s i).pos x))) U.f (𝓝 0)

/-- Gains match on legacy. -/
def Gain : Prop :=
  ∀ {X} (x y : H.pred X),
    Tendsto (fun i => dist ((t i).note.sp (inc x)) ((t i).note.sp (inc y)))
      U.f (𝓝 (dist x y))

lemma obs_bdd : Bdd U (fun i => (t i).obs) := by
  intro X
  refine ⟨P.mass X, Eventually.of_forall fun i => le_of_eq ?_⟩
  let n := (t i).note
  exact (congrArg rk (n.sp_top (X := X))).symm.trans (n.rk_sp _)

include t in
lemma desk_bdd : Bdd U (fun i => (D i).sys) := by
  intro X
  obtain ⟨c, hc⟩ := obs_bdd U t X
  exact ⟨c, hc.mono fun i hi => ((t i).link.mass_eq X).trans_le hi⟩

variable {U inc s t} {X : K}

theorem Hears.hot (hc : Carries U g inc s) {j}
    {x : H.pred (M.bat j ⊗ₒ X)} (h : Hears U s t (inc x)) :
    Tendsto (fun i => dist ((t i).hot (shut g j (inc x)))
      ((t i).link ((s i).hot (shut g j (inc x))))) U.f (𝓝 0) := by
  have hl := Tendsto.add h (hc.decoded j x)
  rw [zero_add] at hl
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hl
  exact (dist_triangle_right ..).trans_eq (congrArg₂ (· + ·)
    ((t i).decode ..) ((t i).link.dist_app ..))

theorem Gain.hot (h : Gain U inc t) (j) (x y : H.pred (M.bat j ⊗ₒ X)) :
    Tendsto (fun i => dist ((t i).hot (shut g j (inc x))) ((t i).hot (shut g j (inc y))))
      U.f (𝓝 (dist (shut g j (inc x)) (shut g j (inc y)))) := by
  simp only [dist_shut, inc.dist_app, Test.dist_hot]
  exact h x y

theorem Carries.detect [RankQuotients.{0}]
    {B : Type} -- B indexes generators
    {N : WireSys K} (a : B → N.Emb H)
    (gen : (⨆ j, (a j).range).attain = ⊤)
    (hc : Carries U g inc s)
    (onGrid : ∀ j {X} (x : N.pred X), Hears U s t (inc (a j x))) :
    Gain U inc t ∧ ∀ {X} (x : H.pred X), Hears U s t (inc x) := by
  obtain ⟨Y, L⟩ := exists_ul _ _ (desk_bdd U t)
  obtain ⟨Z, W⟩ := exists_ul _ _ (obs_bdd U t)
  obtain ⟨L⟩ := L
  obtain ⟨W⟩ := W
  obtain ⟨e, he⟩ := hc.legacy L
  obtain ⟨m, hm⟩ := L.exists_map W (fun i => (t i).link)
  let f := (W.liftSpec (fun i => (t i).note)).comp inc.spec
  have key {X} (x : H.pred X) :
      f.sp x = (m.comp e) x ↔ Hears U s t (inc x) := by
    rw [Emb.comp_app, he, hm]
    exact W.eq_iff
  have eq : f = (m.comp e).spec := by
    have : (⨆ j, (a j).range) ≤ f.eqLocus (m.comp e) :=
      iSup_le fun j => Emb.range_le_iff.mpr fun x => (key _).mpr (onGrid j x)
    exact f.ext_of_attain_top _ gen (fun _ _ h => this h)
  refine ⟨fun x y => ?_, fun x => (key x).mp (by rw [eq]; rfl)⟩
  have h : dist (f.sp x) (f.sp y) = dist x y := by rw [eq]; exact (m.comp e).dist_app x y
  rw [← h]
  exact W.tendsto_dist ..

/-- Quote `x` at the old desk by `x'`. -/
def Quotes (U : UFrame I) (t : ∀ i, Test g (D i)) (x x' : P.pred X) : Prop :=
  Tendsto (fun i => dist ((t i).note.sp x) ((t i).note.sp x')) U.f (𝓝 0)

theorem Quotes.hot {j} {x x' : P.pred (M.bat j ⊗ₒ X)} (h : Quotes U t x x') :
    Tendsto (fun i => dist ((t i).hot (shut g j x)) ((t i).hot (shut g j x'))) U.f (𝓝 0) := by
  simp only [Test.dist_hot]
  exact h

/-- `x` and `x'` heard at same seal. -/
theorem quotes_of_close (x x' : P.pred X) (p : ∀ i, (D i).sys.pred X)
    (h : Tendsto (fun i => dist ((t i).note.sp x) ((t i).link (p i))) U.f (𝓝 0))
    (h' : Tendsto (fun i => dist ((t i).note.sp x') ((t i).link (p i))) U.f (𝓝 0)) :
    Quotes U t x x' := by
  have hh := h.add h'
  rw [zero_add] at hh
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle_right ..) hh

/-- Can propagate quotes on-axis to quotes everywhere via a residue
criterion on `step = inc ∘ res`. -/
def Locking (inc : H.Emb P) (res : P.Spec H) {N : WireSys K}
    (c : N.Emb P) : Prop :=
  ∀ {Z : WireSys K} (f : P.Spec Z) (e : H.Emb Z),
    (∀ {X} (x : H.pred X), f.sp (inc x) = e x) →
    (∀ {X} (x : N.pred X), f.sp (c x) = e (res.sp (c x))) →
    ∀ {X} (x : P.pred X), f.sp x = e (res.sp x)

theorem Gain.requote [RankQuotients.{0}] (h : Gain U inc t)
    (res : P.Spec H) {N : WireSys K} (c : N.Emb P)
    (lock : Locking inc res c)
    (hy : ∀ {X} (x : N.pred X), Quotes U t (c x) (inc (res.sp (c x)))) (x : P.pred X) :
    Quotes U t x (inc (res.sp x)) := by
  obtain ⟨_, ⟨W⟩⟩ := exists_ul _ _ (obs_bdd U t)
  let f := W.liftSpec (fun i => (t i).note)
  let e := (f.comp inc.spec).isoEmb (fun x y =>
      tendsto_nhds_unique (W.tendsto_dist ..) (h x y))
  exact W.eq_iff.mp (lock f e (fun _ => rfl) (fun x => W.eq_iff.mpr (hy x)) x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
